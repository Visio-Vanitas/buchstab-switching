import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 71 through 131

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B02

def p00 : List ℕ := [71]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 71 ≤ q) (hh : q < 73) :
    q ∈ p00 := by
  exact listed (lo := 71) (hi := 73) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 71 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 73 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 377) ≤ (71 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [73]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 73 ≤ q) (hh : q < 75) :
    q ∈ p01 := by
  exact listed (lo := 73) (hi := 75) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 73 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 75 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 376) ≤ (73 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := []

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 75 ≤ q) (hh : q < 78) :
    q ∈ p02 := by
  exact listed (lo := 75) (hi := 78) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 75 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 78 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 375) ≤ (75 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [79]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 78 ≤ q) (hh : q < 80) :
    q ∈ p03 := by
  exact listed (lo := 78) (hi := 80) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 78 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 80 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 374) ≤ (78 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := []

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 80 ≤ q) (hh : q < 83) :
    q ∈ p04 := by
  exact listed (lo := 80) (hi := 83) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 80 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 83 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 373) ≤ (80 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [83]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 83 ≤ q) (hh : q < 85) :
    q ∈ p05 := by
  exact listed (lo := 83) (hi := 85) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 83 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 85 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 372) ≤ (83 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := []

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 85 ≤ q) (hh : q < 88) :
    q ∈ p06 := by
  exact listed (lo := 85) (hi := 88) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 85 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 88 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 371) ≤ (85 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [89]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 88 ≤ q) (hh : q < 91) :
    q ∈ p07 := by
  exact listed (lo := 88) (hi := 91) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 88 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 91 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 370) ≤ (88 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := []

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 91 ≤ q) (hh : q < 94) :
    q ∈ p08 := by
  exact listed (lo := 91) (hi := 94) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 91 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 94 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 369) ≤ (91 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := []

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 94 ≤ q) (hh : q < 97) :
    q ∈ p09 := by
  exact listed (lo := 94) (hi := 97) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 94 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 97 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 368) ≤ (94 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [97]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 97 ≤ q) (hh : q < 100) :
    q ∈ p10 := by
  exact listed (lo := 97) (hi := 100) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 97 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 100 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 367) ≤ (97 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [101]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 100 ≤ q) (hh : q < 103) :
    q ∈ p11 := by
  exact listed (lo := 100) (hi := 103) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 100 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 103 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 366) ≤ (100 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [103]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 103 ≤ q) (hh : q < 106) :
    q ∈ p12 := by
  exact listed (lo := 103) (hi := 106) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 103 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 106 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 365) ≤ (103 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [107]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 106 ≤ q) (hh : q < 109) :
    q ∈ p13 := by
  exact listed (lo := 106) (hi := 109) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 106 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 109 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 364) ≤ (106 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [109]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 109 ≤ q) (hh : q < 113) :
    q ∈ p14 := by
  exact listed (lo := 109) (hi := 113) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 109 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 113 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 363) ≤ (109 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [113]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 113 ≤ q) (hh : q < 116) :
    q ∈ p15 := by
  exact listed (lo := 113) (hi := 116) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 113 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 116 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 362) ≤ (113 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := []

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 116 ≤ q) (hh : q < 120) :
    q ∈ p16 := by
  exact listed (lo := 116) (hi := 120) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 116 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 120 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 361) ≤ (116 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := []

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 120 ≤ q) (hh : q < 124) :
    q ∈ p17 := by
  exact listed (lo := 120) (hi := 124) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 120 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 124 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 360) ≤ (120 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [127]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 124 ≤ q) (hh : q < 128) :
    q ∈ p18 := by
  exact listed (lo := 124) (hi := 128) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 124 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 128 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 359) ≤ (124 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [131]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 128 ≤ q) (hh : q < 132) :
    q ∈ p19 := by
  exact listed (lo := 128) (hi := 132) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 128 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 132 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 358) ≤ (128 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B02
