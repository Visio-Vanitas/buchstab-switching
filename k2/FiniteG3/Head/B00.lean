import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 17 through 37

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B00

def p00 : List ℕ := [17]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 17 ≤ q) (hh : q < 18) :
    q ∈ p00 := by
  exact listed (lo := 17) (hi := 18) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 17 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 18 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 423) ≤ (17 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := []

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 18 ≤ q) (hh : q < 19) :
    q ∈ p01 := by
  exact listed (lo := 18) (hi := 19) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 18 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 19 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 421) ≤ (18 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [19]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 19 ≤ q) (hh : q < 20) :
    q ∈ p02 := by
  exact listed (lo := 19) (hi := 20) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 19 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 20 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 419) ≤ (19 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := []

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 20 ≤ q) (hh : q < 21) :
    q ∈ p03 := by
  exact listed (lo := 20) (hi := 21) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 20 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 21 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 417) ≤ (20 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := []

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 21 ≤ q) (hh : q < 22) :
    q ∈ p04 := by
  exact listed (lo := 21) (hi := 22) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 21 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 22 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 416) ≤ (21 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := []

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 22 ≤ q) (hh : q < 23) :
    q ∈ p05 := by
  exact listed (lo := 22) (hi := 23) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 22 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 23 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 414) ≤ (22 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [23]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 23 ≤ q) (hh : q < 24) :
    q ∈ p06 := by
  exact listed (lo := 23) (hi := 24) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 23 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 24 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 413) ≤ (23 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := []

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 24 ≤ q) (hh : q < 25) :
    q ∈ p07 := by
  exact listed (lo := 24) (hi := 25) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 24 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 25 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 412) ≤ (24 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := []

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 25 ≤ q) (hh : q < 26) :
    q ∈ p08 := by
  exact listed (lo := 25) (hi := 26) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 25 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 26 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 410) ≤ (25 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := []

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 26 ≤ q) (hh : q < 27) :
    q ∈ p09 := by
  exact listed (lo := 26) (hi := 27) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 26 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 27 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 409) ≤ (26 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := []

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 27 ≤ q) (hh : q < 28) :
    q ∈ p10 := by
  exact listed (lo := 27) (hi := 28) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 27 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 28 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 408) ≤ (27 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := []

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 28 ≤ q) (hh : q < 29) :
    q ∈ p11 := by
  exact listed (lo := 28) (hi := 29) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 28 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 29 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 407) ≤ (28 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [29]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 29 ≤ q) (hh : q < 30) :
    q ∈ p12 := by
  exact listed (lo := 29) (hi := 30) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 29 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 30 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 406) ≤ (29 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := []

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 30 ≤ q) (hh : q < 31) :
    q ∈ p13 := by
  exact listed (lo := 30) (hi := 31) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 30 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 31 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 404) ≤ (30 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [31]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 31 ≤ q) (hh : q < 32) :
    q ∈ p14 := by
  exact listed (lo := 31) (hi := 32) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 31 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 32 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 403) ≤ (31 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := []

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 32 ≤ q) (hh : q < 33) :
    q ∈ p15 := by
  exact listed (lo := 32) (hi := 33) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 32 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 33 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 402) ≤ (32 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := []

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 33 ≤ q) (hh : q < 34) :
    q ∈ p16 := by
  exact listed (lo := 33) (hi := 34) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 33 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 34 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 401) ≤ (33 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := []

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 34 ≤ q) (hh : q < 36) :
    q ∈ p17 := by
  exact listed (lo := 34) (hi := 36) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 34 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 36 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 400) ≤ (34 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := []

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 36 ≤ q) (hh : q < 37) :
    q ∈ p18 := by
  exact listed (lo := 36) (hi := 37) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 36 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 37 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 399) ≤ (36 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [37]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 37 ≤ q) (hh : q < 38) :
    q ∈ p19 := by
  exact listed (lo := 37) (hi := 38) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 37 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 38 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 398) ≤ (37 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B00
