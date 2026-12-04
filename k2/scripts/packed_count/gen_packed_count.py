#!/usr/bin/env python3
"""Generate the tilted SWAR packed support-count trajectory modules `OrdAuditChunks/PC<T>*.lean`
and rewrite the sweeps in `OrdAuditChunks/OrdCh*.lean` to use them.

Usage (from k2/):  python3 scripts/packed_count/gen_packed_count.py <dumpdir>
where <dumpdir> holds the output of dump_count_bins.lean. Integer arithmetic only.
"""
import os, re, sys
sys.set_int_max_str_digits(0)

STEP_BUDGET = 15_000_000        # kernel work per S module (coefficient terms x slots)
CUT_BUDGET = 5_000_000          # kernel work per run theorem
DATA_BYTES = 3_000_000          # target size of a data module
ORD_S18 = 10**18
SCI18_HI = 10**19
ROOT = 'BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks'
MOD = 'BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks'
TRAJ = {'T1Hi': (1, 1962), 'T1Lo': (1, 919), 'T2': (2, 961), 'T4': (4, 745),
        'T8L': (8, 982), 'T8LF': (8, 561), 'T8Q': (8, 457), 'T16': (16, 461)}
# Per-trajectory (W, S, B, num, den): exact untitled integer SWAR (S=0, tilt=1/1) for T16..T4,
# rational tilt for T2, T1Lo, T1Hi.
PARAMS = {
    'T16':  (32,  0,   24,  1,  1),
    'T8Q':  (104, 0,   64,  1,  1),
    'T8LF': (144, 0,   84,  1,  1),
    'T8L':  (288, 0,   160, 1,  1),
    'T4':   (480, 0,   256, 1,  1),
    'T2':   (272, 128, 136, 37, 61),
    'T1Lo': (272, 128, 136, 32, 87),
    'T1Hi': (272, 128, 136, 32, 87),
}
HDR = """set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
"""

def cdiv(n, d): return -((-n) // d)

def minCap(side, r, cost):
    if side == 0: return (2 * ((r - 1) // 2) + 3) * cost + 1
    if r == 1: return cost
    return (2 * ((r - 2) // 2) + 4) * cost + 1

def sci_norm(m, e):
    if m <= 0: return (0, 0)
    f = 64
    while f > 0 and m < ORD_S18:
        m *= 10; e -= 1; f -= 1
    f = 400
    while f > 0 and m >= SCI18_HI:
        m = cdiv(m, 10); e += 1; f -= 1
    return (m, e)

def sci_of_nat(n): return sci_norm(n, 0)

def sci_mul(a, b):
    am, ae = a; bm, be = b
    if am == 0 or bm == 0: return (0, 0)
    prod = am * bm
    if prod >= SCI18_HI:
        return sci_norm(cdiv(prod, ORD_S18), ae + be + 18)
    return sci_norm(prod, ae + be)

def sci_div_nat(a, d):
    am, ae = a
    if am == 0 or d == 0: return (0, 0)
    return sci_norm(cdiv(am, d), ae)

def sci_pow(a, k):
    acc = (ORD_S18, -18)
    base = a
    for _ in range(16):
        if k == 0: break
        if k & 1: acc = sci_mul(acc, base)
        base = sci_mul(base, base)
        k >>= 1
    return acc

def sci_ceil_mul_pow2(a, S):
    am, ae = a
    one = 1 << S
    if am <= 0: return 0
    if ae >= 0:
        return am * (10**ae) * one
    k = -ae
    if k > 80:
        assert am <= SCI18_HI and S <= 200
        return 1
    return cdiv(am * one, 10**k)

def load(fn):
    bins = {}
    for l in open(fn):
        if l[0] == 'H': continue
        parts = l.strip().split(' ', 2)
        j = int(parts[0]); cnt = int(parts[1])
        if cnt == 0:
            bins[j] = []
        else:
            cs = []
            for tok in parts[2].split(','):
                m, e = tok.split(':')
                cs.append((int(m), int(e)))
            bins[j] = cs
    return bins

class Packed:
    def __init__(self, n, W, S, B):
        self.n = n; self.W = W; self.S = S; self.B = B; self.ONE = 1 << S
        self.ones = sum(1 << (W * i) for i in range(n))
        self.MN = (1 << (W * n)) - 1
        self.L = (self.ONE - 1) * self.ones
        self.H = ((1 << W) - (1 << B)) * self.ones
    def pack(self, arr):
        v = 0
        for i in range(self.n - 1, -1, -1):
            v = (v << self.W) | arr[i]
        return v
    def low(self, x, a): return x & ((1 << (self.W * a)) - 1)
    def mg(self, a, x): return x - self.low(x, a)
    def sh(self, t, x): return (x << (self.W * t)) & self.MN
    def ceil(self, x):
        M = x + self.L
        return (M - (M & self.L)) >> self.S
    def step(self, j, E, Y):
        if not E: return Y
        out = []
        for side in (0, 1):
            acc = Y[side] * self.ONE
            for i, e in enumerate(E):
                src = Y[1 - side] if i % 2 == 0 else Y[side]
                acc += e * self.mg(minCap(side, i + 1, j), self.sh((i + 1) * j, src))
            out.append(self.ceil(acc))
        Es = sum(E); M = (1 << self.B) * self.ONE + Es * (1 << self.B)
        assert M + self.ONE <= 1 << self.W, 'okC'
        assert out[0] & self.H == 0 and out[1] & self.H == 0, 'fitsB'
        return tuple(out)

def lit(v):
    ch = []
    while v:
        ch.append(v & ((1 << 8192) - 1)); v >>= 8192
    return '0' if not ch else 'PackedCount.ofChunks [%s]' % ', '.join('0x%x' % c for c in ch)

def needed_checkpoints():
    need = {t: set() for t in TRAJ}
    for f in sorted(os.listdir(ROOT)):
        if re.fullmatch(r'OrdCh\d\d\.lean', f):
            for t, z in re.findall(r'Traj(T\w+?)\.c_(\d+)\b', open(os.path.join(ROOT, f)).read()):
                need[t].add(int(z))
    return need

def gen_traj(t, dumpdir, zs):
    si, cap = TRAJ[t]; n = cap + 1; W, S, B, num, den = PARAMS[t]; P = Packed(n, W, S, B)
    bins = load(os.path.join(dumpdir, t + '.txt'))
    zmax = max(zs)
    rSci = sci_div_nat(sci_of_nat(num), den)
    # Build initial packed state
    p = (ORD_S18, -18)
    init_slots = []
    for _ in range(n):
        e = sci_ceil_mul_pow2(p, S)
        assert e < (1 << B), 'init fitsB'
        init_slots.append(e)
        p = sci_mul(p, rSci)
    Y0_val = P.pack(init_slots)
    assert Y0_val < (1 << (W * n))
    assert (Y0_val & P.H) == 0
    Y0 = (Y0_val, Y0_val)
    # Build tilted bin lists E for j = 1 .. zmax
    bl = []
    for j in range(1, zmax + 1):
        cs = bins[j]
        if not cs:
            bl.append([])
        else:
            rJ = sci_pow(rSci, j)
            rp = rJ
            E = []
            for c in cs:
                E.append(sci_ceil_mul_pow2(sci_mul(c, rp), S))
                rp = sci_mul(rp, rJ)
            bl.append(E)
    wt = [0] + [0 if not E else (len(E) + 2) * n for E in bl]
    cuts = [0]; acc = 0
    for j in range(1, zmax + 1):
        acc += wt[j]
        if j in zs or acc > CUT_BUDGET or j == zmax:
            cuts.append(j); acc = 0
    st = {0: Y0}; Y = Y0
    for j in range(1, zmax + 1):
        if bl[j - 1]: Y = P.step(j, bl[j - 1], Y)
        if j in cuts: st[j] = Y
    ns = 'PC' + t
    files = []
    # bins module
    L = ['import BuchstabSwitchingK2.FiniteSlabs.PackedCount.Sound',
         'import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data', '', HDR,
         'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '',
         '/-- Tilted packed support-count bin data of bins `1 .. %d` (`stepInv = %d`, `cap = %d`, `tilt = %d/%d`). -/' % (zmax, si, cap, num, den),
         'def bins : List (List Nat) := [\n  %s]' % ',\n  '.join('[' + ', '.join(map(str, E)) + ']' for E in bl), '',
         'theorem bins_ok : PackedCount.binsOK (bins18For %d) %d %d %d %d 1 bins = true := by decide +kernel' % (si, S, cap, num, den), '',
         'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
    files.append((ns + '_Bins', '\n'.join(L)))
    # data modules
    dmod = {}; groups = []; cur = []; size = 0
    for z in cuts:
        txt = 'def P_%d : Nat × Nat :=\n  (%s,\n   %s)\n' % (z, lit(st[z][0]), lit(st[z][1]))
        if cur and size + len(txt) > DATA_BYTES:
            groups.append(cur); cur = []; size = 0
        cur.append((z, txt)); size += len(txt)
    groups.append(cur)
    for k, g in enumerate(groups):
        name = '%s_D%d' % (ns, k)
        for z, _ in g: dmod[z] = name
        L = ['import BuchstabSwitchingK2.FiniteSlabs.PackedCount.Step', '', HDR,
             'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, ''] + \
            [txt for _, txt in g] + ['end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
        files.append((name, '\n'.join(L)))
    # step modules
    steps = [(cuts[i], cuts[i + 1], sum(wt[cuts[i] + 1:cuts[i + 1] + 1])) for i in range(len(cuts) - 1)]
    sgroups = []; cur = []; acc = 0
    for a, b, w in steps:
        if cur and acc + w > STEP_BUDGET:
            sgroups.append(cur); cur = []; acc = 0
        cur.append((a, b)); acc += w
    sgroups.append(cur)
    smods = []
    for k, g in enumerate(sgroups):
        name = '%s_S%d' % (ns, k); smods.append(name)
        imps = sorted({dmod[a] for a, _ in g} | {dmod[b] for _, b in g} | ({dmod[0]} if k == 0 else set()))
        L = ['import %s.%s_Bins' % (MOD, ns)] + ['import %s.%s' % (MOD, d) for d in imps] + ['', HDR,
             'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '']
        if k == 0:
            L.append('theorem init_ok : PackedCount.initOK %d %d %d %d %d %d P_0 = true := by\n  decide +kernel' % (W, n, S, B, num, den))
        for a, b in g:
            L.append('theorem run_%d : PackedCount.runC %d %d %d %d (%d + 1) ((bins.drop %d).take (%d - %d)) P_%d = some P_%d := by\n  decide +kernel' % (b, W, n, S, B, a, a, b, a, a, b))
        L += ['', 'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
        files.append((name, '\n'.join(L)))
    # aggregator
    L = ['import %s.%s' % (MOD, m) for m in smods] + ['', HDR,
         'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '',
         '/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/',
         'theorem ok_0 : PackedCount.PackedCountOK (bins18For %d) %d %d %d %d %d %d %d 0 P_0 :=\n  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok' % (si, W, n, S, B, num, den, si)]
    for a, b, _ in steps:
        L.append('theorem ok_%d : PackedCount.PackedCountOK (bins18For %d) %d %d %d %d %d %d %d %d P_%d :=\n  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok\n    (by decide) (by decide) (by decide) run_%d ok_%d' % (b, si, W, n, S, B, num, den, si, b, b, b, a))
    L += ['', 'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
    files.append((ns, '\n'.join(L)))
    return files, n

def rewrite_ordch():
    for f in sorted(os.listdir(ROOT)):
        if not re.fullmatch(r'OrdCh\d\d\.lean', f): continue
        p = os.path.join(ROOT, f); s = open(p).read()
        def imp(m):
            return 'import %s.PC%s' % (MOD, m.group(1))
        s = re.sub(r'import %s\.Traj(T\w+?)_C_Ch\d+' % re.escape(MOD), imp, s)
        lines = s.split('\n'); seen = set(); out = []
        for l in lines:
            if l.startswith('import '):
                if l in seen: continue
                seen.add(l)
            out.append(l)
        s = '\n'.join(out)
        def sw_sub(m):
            t = m.group(1)
            W, S, B, num, den = PARAMS[t]
            return m.group(0) + ' %d %d %d %d %d PC%s.bins' % (W, S, B, num, den, t)
        s = re.sub(r'PG(T\w+?)\.bins\b', sw_sub, s)
        s = re.sub(r'\(fun (216 \d+ 96 108 PG\w+\.bins \d+ \d+ \d+ \d+ \d+ PC\w+\.bins) _ => 0\)',
                   r'(fun _ => 0) \1', s)
        def snd_sub(m):
            t = m.group(1)
            return m.group(0) + ' (by decide) (by decide) (by decide) (by decide) (by decide) PC%s.bins_ok' % t
        s = re.sub(r'PG(T\w+?)\.bins_ok\b', snd_sub, s)
        s = re.sub(r'Traj(T\w+?)\.c_(\d+)_eq\b', r'PC\1.ok_\2', s)
        s = re.sub(r'Traj(T\w+?)\.c_(\d+)\b', r'PC\1.P_\2', s)
        open(p, 'w').write(s)

def main():
    dumpdir = sys.argv[1]
    need = needed_checkpoints()
    total_files = 0
    for t in TRAJ:
        if not need[t]: continue
        files, _ = gen_traj(t, dumpdir, need[t])
        total_files += len(files)
        for name, txt in files:
            open(os.path.join(ROOT, name + '.lean'), 'w').write(txt)
        print(t, 'checkpoints', len(need[t]), 'modules', len(files), flush=True)
    rewrite_ordch()
    print('Total PC modules generated:', total_files, flush=True)

if __name__ == '__main__':
    main()
