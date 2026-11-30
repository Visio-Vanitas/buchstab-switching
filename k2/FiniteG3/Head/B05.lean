import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 464 through 869

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B05

def p00 : List ℕ := [467]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 464 ≤ q) (hh : q < 479) :
    q ∈ p00 := by
  exact listed (lo := 464) (hi := 479) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 464 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 479 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 317) ≤ (464 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [479, 487, 491]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 479 ≤ q) (hh : q < 494) :
    q ∈ p01 := by
  exact listed (lo := 479) (hi := 494) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 479 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 494 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 316) ≤ (479 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [499, 503, 509]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 494 ≤ q) (hh : q < 510) :
    q ∈ p02 := by
  exact listed (lo := 494) (hi := 510) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 494 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 510 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 315) ≤ (494 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [521, 523]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 510 ≤ q) (hh : q < 526) :
    q ∈ p03 := by
  exact listed (lo := 510) (hi := 526) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 510 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 526 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 314) ≤ (510 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [541]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 526 ≤ q) (hh : q < 543) :
    q ∈ p04 := by
  exact listed (lo := 526) (hi := 543) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 526 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 543 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 313) ≤ (526 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [547, 557]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 543 ≤ q) (hh : q < 560) :
    q ∈ p05 := by
  exact listed (lo := 543) (hi := 560) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 543 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 560 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 312) ≤ (543 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [563, 569, 571, 577]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 560 ≤ q) (hh : q < 578) :
    q ∈ p06 := by
  exact listed (lo := 560) (hi := 578) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 560 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 578 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 311) ≤ (560 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [587, 593]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 578 ≤ q) (hh : q < 597) :
    q ∈ p07 := by
  exact listed (lo := 578) (hi := 597) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 578 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 597 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 310) ≤ (578 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [599, 601, 607, 613]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 597 ≤ q) (hh : q < 616) :
    q ∈ p08 := by
  exact listed (lo := 597) (hi := 616) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 597 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 616 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 309) ≤ (597 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [617, 619, 631]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 616 ≤ q) (hh : q < 635) :
    q ∈ p09 := by
  exact listed (lo := 616) (hi := 635) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 616 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 635 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 308) ≤ (616 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [641, 643, 647, 653]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 635 ≤ q) (hh : q < 656) :
    q ∈ p10 := by
  exact listed (lo := 635) (hi := 656) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 635 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 656 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 307) ≤ (635 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [659, 661, 673]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 656 ≤ q) (hh : q < 677) :
    q ∈ p11 := by
  exact listed (lo := 656) (hi := 677) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 656 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 677 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 306) ≤ (656 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [677, 683, 691]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 677 ≤ q) (hh : q < 698) :
    q ∈ p12 := by
  exact listed (lo := 677) (hi := 698) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 677 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 698 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 305) ≤ (677 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [701, 709, 719]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 698 ≤ q) (hh : q < 721) :
    q ∈ p13 := by
  exact listed (lo := 698) (hi := 721) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 698 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 721 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 304) ≤ (698 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [727, 733, 739, 743]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 721 ≤ q) (hh : q < 744) :
    q ∈ p14 := by
  exact listed (lo := 721) (hi := 744) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 721 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 744 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 303) ≤ (721 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [751, 757, 761]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 744 ≤ q) (hh : q < 767) :
    q ∈ p15 := by
  exact listed (lo := 744) (hi := 767) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 744 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 767 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 302) ≤ (744 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := [769, 773, 787]

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 767 ≤ q) (hh : q < 792) :
    q ∈ p16 := by
  exact listed (lo := 767) (hi := 792) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 767 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 792 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 301) ≤ (767 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := [797, 809, 811]

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 792 ≤ q) (hh : q < 817) :
    q ∈ p17 := by
  exact listed (lo := 792) (hi := 817) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 792 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 817 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 300) ≤ (792 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [821, 823, 827, 829, 839]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 817 ≤ q) (hh : q < 843) :
    q ∈ p18 := by
  exact listed (lo := 817) (hi := 843) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 817 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 843 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 299) ≤ (817 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [853, 857, 859, 863]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 843 ≤ q) (hh : q < 870) :
    q ∈ p19 := by
  exact listed (lo := 843) (hi := 870) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 843 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 870 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 298) ≤ (843 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B05
