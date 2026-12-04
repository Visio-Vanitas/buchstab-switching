import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data

/-! Dump `binCountCoeffs18` of every ordinary support-count trajectory, one file per trajectory,
for `gen_packed_count.py`. Run from `k2/`:
`lake env lean --run scripts/packed_count/dump_count_bins.lean <outdir>` -/

open BuchstabSwitchingK2.FiniteSlabs

def trajs : List (String × Nat × Nat × Nat) :=
  [("T1Hi", 1, 1962, 348), ("T1Lo", 1, 919, 163), ("T2", 2, 961, 170), ("T4", 4, 745, 132),
   ("T8L", 8, 982, 174), ("T8LF", 8, 561, 97), ("T8Q", 8, 457, 79), ("T16", 16, 461, 76)]

def fmtSci (a : SciHi18) : String :=
  s!"{a.mant}:{a.exp10}"

def main (args : List String) : IO Unit := do
  let out := args.headD "."
  for (nm, si, cap, zmax) in trajs do
    let h ← IO.FS.Handle.mk s!"{out}/{nm}.txt" .write
    h.putStrLn s!"H {si} {cap} {zmax}"
    for j in List.range' 1 zmax do
      let b := bins18For si j
      let rMax := cap / j
      let cs := if rMax == 0 then [] else binCountCoeffs18 b rMax
      let s := String.intercalate "," (cs.map fmtSci)
      h.putStrLn s!"{j} {cs.length} {s}"
