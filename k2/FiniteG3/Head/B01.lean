import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 38 through 70

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B01

def p00 : List ℕ := []

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 38 ≤ q) (hh : q < 39) :
    q ∈ p00 := by
  exact listed (lo := 38) (hi := 39) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 38 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 39 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 397) ≤ (38 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := []

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 39 ≤ q) (hh : q < 40) :
    q ∈ p01 := by
  exact listed (lo := 39) (hi := 40) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 39 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 40 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 396) ≤ (39 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [41]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 40 ≤ q) (hh : q < 42) :
    q ∈ p02 := by
  exact listed (lo := 40) (hi := 42) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 40 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 42 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 395) ≤ (40 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := []

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 42 ≤ q) (hh : q < 43) :
    q ∈ p03 := by
  exact listed (lo := 42) (hi := 43) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 42 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 43 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 394) ≤ (42 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [43]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 43 ≤ q) (hh : q < 44) :
    q ∈ p04 := by
  exact listed (lo := 43) (hi := 44) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 43 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 44 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 393) ≤ (43 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := []

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 44 ≤ q) (hh : q < 46) :
    q ∈ p05 := by
  exact listed (lo := 44) (hi := 46) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 44 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 46 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 392) ≤ (44 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := []

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 46 ≤ q) (hh : q < 47) :
    q ∈ p06 := by
  exact listed (lo := 46) (hi := 47) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 46 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 47 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 391) ≤ (46 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [47]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 47 ≤ q) (hh : q < 49) :
    q ∈ p07 := by
  exact listed (lo := 47) (hi := 49) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 47 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 49 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 390) ≤ (47 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := []

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 49 ≤ q) (hh : q < 50) :
    q ∈ p08 := by
  exact listed (lo := 49) (hi := 50) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 49 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 50 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 389) ≤ (49 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := []

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 50 ≤ q) (hh : q < 52) :
    q ∈ p09 := by
  exact listed (lo := 50) (hi := 52) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 50 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 52 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 388) ≤ (50 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := []

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 52 ≤ q) (hh : q < 53) :
    q ∈ p10 := by
  exact listed (lo := 52) (hi := 53) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 52 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 53 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 387) ≤ (52 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [53]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 53 ≤ q) (hh : q < 55) :
    q ∈ p11 := by
  exact listed (lo := 53) (hi := 55) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 53 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 55 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 386) ≤ (53 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := []

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 55 ≤ q) (hh : q < 57) :
    q ∈ p12 := by
  exact listed (lo := 55) (hi := 57) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 55 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 57 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 385) ≤ (55 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := []

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 57 ≤ q) (hh : q < 59) :
    q ∈ p13 := by
  exact listed (lo := 57) (hi := 59) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 57 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 59 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 384) ≤ (57 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [59]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 59 ≤ q) (hh : q < 60) :
    q ∈ p14 := by
  exact listed (lo := 59) (hi := 60) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 59 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 60 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 383) ≤ (59 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [61]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 60 ≤ q) (hh : q < 62) :
    q ∈ p15 := by
  exact listed (lo := 60) (hi := 62) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 60 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 62 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 382) ≤ (60 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := []

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 62 ≤ q) (hh : q < 64) :
    q ∈ p16 := by
  exact listed (lo := 62) (hi := 64) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 62 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 64 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 381) ≤ (62 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := []

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 64 ≤ q) (hh : q < 66) :
    q ∈ p17 := by
  exact listed (lo := 64) (hi := 66) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 64 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 66 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 380) ≤ (64 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [67]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 66 ≤ q) (hh : q < 68) :
    q ∈ p18 := by
  exact listed (lo := 66) (hi := 68) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 66 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 68 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 379) ≤ (66 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := []

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 68 ≤ q) (hh : q < 71) :
    q ∈ p19 := by
  exact listed (lo := 68) (hi := 71) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 68 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 71 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 378) ≤ (68 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B01
