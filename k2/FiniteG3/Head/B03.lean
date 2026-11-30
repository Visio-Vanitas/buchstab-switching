import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 132 through 246

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B03

def p00 : List ℕ := []

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 132 ≤ q) (hh : q < 136) :
    q ∈ p00 := by
  exact listed (lo := 132) (hi := 136) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 132 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 136 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 357) ≤ (132 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [137, 139]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 136 ≤ q) (hh : q < 141) :
    q ∈ p01 := by
  exact listed (lo := 136) (hi := 141) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 136 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 141 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 356) ≤ (136 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := []

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 141 ≤ q) (hh : q < 145) :
    q ∈ p02 := by
  exact listed (lo := 141) (hi := 145) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 141 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 145 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 355) ≤ (141 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [149]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 145 ≤ q) (hh : q < 150) :
    q ∈ p03 := by
  exact listed (lo := 145) (hi := 150) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 145 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 150 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 354) ≤ (145 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [151]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 150 ≤ q) (hh : q < 154) :
    q ∈ p04 := by
  exact listed (lo := 150) (hi := 154) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 150 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 154 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 353) ≤ (150 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [157]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 154 ≤ q) (hh : q < 159) :
    q ∈ p05 := by
  exact listed (lo := 154) (hi := 159) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 154 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 159 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 352) ≤ (154 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [163]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 159 ≤ q) (hh : q < 164) :
    q ∈ p06 := by
  exact listed (lo := 159) (hi := 164) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 159 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 164 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 351) ≤ (159 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [167]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 164 ≤ q) (hh : q < 170) :
    q ∈ p07 := by
  exact listed (lo := 164) (hi := 170) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 164 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 170 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 350) ≤ (164 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [173]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 170 ≤ q) (hh : q < 175) :
    q ∈ p08 := by
  exact listed (lo := 170) (hi := 175) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 170 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 175 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 349) ≤ (170 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [179]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 175 ≤ q) (hh : q < 181) :
    q ∈ p09 := by
  exact listed (lo := 175) (hi := 181) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 175 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 181 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 348) ≤ (175 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [181]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 181 ≤ q) (hh : q < 187) :
    q ∈ p10 := by
  exact listed (lo := 181) (hi := 187) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 181 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 187 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 347) ≤ (181 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [191]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 187 ≤ q) (hh : q < 192) :
    q ∈ p11 := by
  exact listed (lo := 187) (hi := 192) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 187 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 192 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 346) ≤ (187 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [193, 197]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 192 ≤ q) (hh : q < 199) :
    q ∈ p12 := by
  exact listed (lo := 192) (hi := 199) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 192 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 199 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 345) ≤ (192 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [199]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 199 ≤ q) (hh : q < 205) :
    q ∈ p13 := by
  exact listed (lo := 199) (hi := 205) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 199 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 205 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 344) ≤ (199 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := []

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 205 ≤ q) (hh : q < 211) :
    q ∈ p14 := by
  exact listed (lo := 205) (hi := 211) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 205 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 211 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 343) ≤ (205 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [211]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 211 ≤ q) (hh : q < 218) :
    q ∈ p15 := by
  exact listed (lo := 211) (hi := 218) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 211 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 218 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 342) ≤ (211 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := [223]

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 218 ≤ q) (hh : q < 225) :
    q ∈ p16 := by
  exact listed (lo := 218) (hi := 225) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 218 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 225 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 341) ≤ (218 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := [227, 229]

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 225 ≤ q) (hh : q < 232) :
    q ∈ p17 := by
  exact listed (lo := 225) (hi := 232) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 225 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 232 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 340) ≤ (225 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [233, 239]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 232 ≤ q) (hh : q < 240) :
    q ∈ p18 := by
  exact listed (lo := 232) (hi := 240) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 232 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 240 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 339) ≤ (232 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [241]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 240 ≤ q) (hh : q < 247) :
    q ∈ p19 := by
  exact listed (lo := 240) (hi := 247) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 240 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 247 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 338) ≤ (240 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B03
