import ChenRay.Rosser.PackedDP
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck

/-!
# Tilted SWAR packed Rosser support-count DP (computation)

The two rows of `runCountDp18` (side 0 = `false`, side 1 = `true`) are tilted by a rational factor
`r = num / den` (`0 < num`, `0 < den`, with `num / den ≈ exp(-1 / stepInv)`) and stored as two
packed arrays of `n = cap + 1` slots of `W` bits, read as:

  `r ^ k * rosserSupportCount side k ≤ Y(side, k) / 2 ^ s`.

A bin of cost `j` with tilted coefficients `E i ≥ 2 ^ s * C(n_j, i + 1) * r ^ ((i + 1) * j)` maps
the packed state through:

  `numC(side, k) = Y(side, k) * 2 ^ s + ∑_i E i * [minCapOrd side (i + 1) j ≤ k] * Y(src, k - (i + 1) * j)`,
  `Y'(side, k) = ⌈numC(side, k) / 2 ^ s⌉`.

Decoding `rowsOf` multiplies slot `k` by `(1 / 2 ^ s) * (den / num) ^ k` in outward `SciHi18`
arithmetic, yielding `CountRowsOK`. Zero transcendental functions are needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCount

open ChenRay.Rosser.Packed

/-- Source row of coefficient `i` (`r = i + 1`) on `side`: the other side for odd `r`. -/
def srcP (side i Yt Yf : ℕ) : ℕ :=
  if i % 2 = 0 then (if side = 0 then Yf else Yt) else (if side = 0 then Yt else Yf)

/-- Packed contribution of coefficient `i` (`r = i + 1`). -/
def termC (W n side cost : ℕ) (E : List ℕ) (Yt Yf i : ℕ) : ℕ :=
  E.getD i 0 * maskGE W (minCapOrd side (i + 1) cost) (shiftT W n ((i + 1) * cost) (srcP side i Yt Yf))

/-- Packed numerator on `side`. -/
def numC (W n s cost : ℕ) (E : List ℕ) (Yt Yf side : ℕ) : ℕ :=
  (List.range E.length).foldl (fun acc i => acc + termC W n side cost E Yt Yf i)
    ((if side = 0 then Yt else Yf) * 2 ^ s)

/-- One packed bin step (no survival-product division, one `ceilSlots` per side). -/
def stepC (W n s cost : ℕ) (E : List ℕ) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (numC W n s cost E Y.1 Y.2 0),
   ceilSlots W n s (numC W n s cost E Y.1 Y.2 1))

/-- Slot-size side condition of a step whose input slots are below `2 ^ b`. -/
def okC (W s b : ℕ) (E : List ℕ) : Bool :=
  decide (2 ^ b * 2 ^ s + E.sum * 2 ^ b + 2 ^ s ≤ 2 ^ W)

/-- Run bins `j, j + 1, …` (`[]` = empty bin, state unchanged), checking `okC` and `fitsB`. -/
def runC (W n s b : ℕ) : ℕ → List (List ℕ) → ℕ × ℕ → Option (ℕ × ℕ)
  | _, [], Y => some Y
  | j, [] :: bs, Y => runC W n s b (j + 1) bs Y
  | j, E :: bs, Y =>
    let Y' := stepC W n s j E Y
    if okC W s b E && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runC W n s b (j + 1) bs Y' else none

/-- Binary exponentiation for `SciHi18` with fuel `f` (exact for `k < 2 ^ f`). -/
def sciPowGo : ℕ → SciHi18 → SciHi18 → ℕ → SciHi18
  | 0, acc, _, _ => acc
  | f + 1, acc, base, k =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then acc.mul base else acc
      sciPowGo f acc' (base.mul base) (k / 2)

/-- Outward `SciHi18` power `a ^ k` (valid for all `k < 2 ^ 16 = 65536`). -/
def sciPow (a : SciHi18) (k : ℕ) : SciHi18 :=
  sciPowGo 16 SciHi18.one a k

/-- Checks `a.val ≤ (e : ℝ) / 2 ^ s` for `a : SciHi18` with `0 ≤ a.mant`. -/
def leNatDivPow2 (a : SciHi18) (e s : ℕ) : Bool :=
  if bleInt a.mant 0 then true
  else if bleInt 0 a.exp10 then
    bleInt (a.mant * pow10Int a.exp10.toNat * ((2 ^ s : ℕ) : Int)) (e : Int)
  else
    let k := (-a.exp10).toNat
    if Nat.ble k 80 then
      bleInt (a.mant * ((2 ^ s : ℕ) : Int)) ((e : Int) * pow10Int k)
    else
      bleInt a.mant SCI18_HI && Nat.ble 1 e && Nat.ble s 200

/-- Checks the initial tilted packed state `Y` at `z = 0`: every slot `< 2 ^ b`, `Y < 2 ^ (W * n)`,
and `(num / den) ^ k ≤ slot W Y k / 2 ^ s` for all `k < n`. -/
def initOKGo (W s : ℕ) (rSci : SciHi18) (Y : ℕ × ℕ) : ℕ → ℕ → SciHi18 → Bool
  | 0, _, _ => true
  | rem + 1, k, p =>
    leNatDivPow2 p (slot W Y.1 k) s &&
    leNatDivPow2 p (slot W Y.2 k) s &&
    initOKGo W s rSci Y rem (k + 1) (p.mul rSci)

def initOK (W n s b num den : ℕ) (Y : ℕ × ℕ) : Bool :=
  ((Y.1 >>> (W * n)) == 0) && ((Y.2 >>> (W * n)) == 0) &&
  fitsB W n b Y.1 && fitsB W n b Y.2 &&
  let rSci := SciHi18.divNatCeil (SciHi18.ofNat num) den
  initOKGo W s rSci Y n 0 SciHi18.one

/-- Checks that `E` covers `(binCountCoeffs18 (bins18 j) (cap / j))` tilted by `r ^ (r' * j)`
at scale `2 ^ s`. -/
def binOKLoop (s : ℕ) (rJ : SciHi18) : List SciHi18 → List ℕ → SciHi18 → Bool
  | [], [], _ => true
  | c :: cs, e :: es, rp =>
    leNatDivPow2 (c.mul rp) e s && binOKLoop s rJ cs es (rp.mul rJ)
  | _, _, _ => false

def binOK (bins18 : ℕ → PrimeBin18) (s cap num den j : ℕ) (E : List ℕ) : Bool :=
  let cs := binCountCoeffs18 (bins18 j) (cap / j)
  if cs.isEmpty then E.isEmpty
  else
    let rSci := SciHi18.divNatCeil (SciHi18.ofNat num) den
    let rJ := sciPow rSci j
    decide (E.length = cs.length) && binOKLoop s rJ cs E rJ

/-- All bins `j, j + 1, …` of a list are valid. -/
def binsOK (bins18 : ℕ → PrimeBin18) (s cap num den : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, E :: bs => binOK bins18 s cap num den j E && binsOK bins18 s cap num den (j + 1) bs

/-- A big literal assembled from `8192`-bit pieces, low first (fast to elaborate). -/
def ofChunks : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 ^ 8192 * ofChunks as

/-- Outward `SciHi18` upper bound for `1 / 2 ^ s`. -/
def invTwoPowSci (s : ℕ) : SciHi18 :=
  let p := s / 2 + 20
  SciHi18.normPos (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : Int)) (-(p : Int))

/-- Decode a tilted packed row to `SciHi18` by multiplying slot `k` by `(1 / 2 ^ s) * (den / num) ^ k`. -/
def rowOfGo (W : ℕ) (invR : SciHi18) (x : ℕ) : ℕ → ℕ → SciHi18 → List SciHi18
  | 0, _, _ => []
  | rem + 1, k, p =>
    (SciHi18.ofNat (slot W x k)).mul p :: rowOfGo W invR x rem (k + 1) (p.mul invR)

def rowOf (W n s num den x : ℕ) : List SciHi18 :=
  match n with
  | 0 => []
  | n' + 1 =>
    let invR := SciHi18.divNatCeil (SciHi18.ofNat den) num
    let p0 := invTwoPowSci s
    let v0 := if slot W x 0 == 2 ^ s then SciHi18.one else (SciHi18.ofNat (slot W x 0)).mul p0
    v0 :: rowOfGo W invR x n' 1 (p0.mul invR)

/-- Decode both rows. -/
def rowsOf (W n s num den : ℕ) (Y : ℕ × ℕ) : List SciHi18 × List SciHi18 :=
  (rowOf W n s num den Y.1, rowOf W n s num den Y.2)

end BuchstabSwitchingK2.FiniteSlabs.PackedCount
