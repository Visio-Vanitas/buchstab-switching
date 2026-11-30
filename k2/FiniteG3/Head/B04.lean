import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 247 through 463

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B04

def p00 : List ℕ := [251]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 247 ≤ q) (hh : q < 255) :
    q ∈ p00 := by
  exact listed (lo := 247) (hi := 255) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 247 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 255 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 337) ≤ (247 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [257]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 255 ≤ q) (hh : q < 263) :
    q ∈ p01 := by
  exact listed (lo := 255) (hi := 263) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 255 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 263 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 336) ≤ (255 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [263, 269, 271]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 263 ≤ q) (hh : q < 272) :
    q ∈ p02 := by
  exact listed (lo := 263) (hi := 272) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 263 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 272 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 335) ≤ (263 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [277]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 272 ≤ q) (hh : q < 281) :
    q ∈ p03 := by
  exact listed (lo := 272) (hi := 281) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 272 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 281 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 334) ≤ (272 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [281, 283]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 281 ≤ q) (hh : q < 290) :
    q ∈ p04 := by
  exact listed (lo := 281) (hi := 290) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 281 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 290 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 333) ≤ (281 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [293]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 290 ≤ q) (hh : q < 299) :
    q ∈ p05 := by
  exact listed (lo := 290) (hi := 299) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 290 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 299 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 332) ≤ (290 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [307]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 299 ≤ q) (hh : q < 308) :
    q ∈ p06 := by
  exact listed (lo := 299) (hi := 308) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 299 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 308 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 331) ≤ (299 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [311, 313, 317]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 308 ≤ q) (hh : q < 318) :
    q ∈ p07 := by
  exact listed (lo := 308) (hi := 318) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 308 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 318 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 330) ≤ (308 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := []

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 318 ≤ q) (hh : q < 328) :
    q ∈ p08 := by
  exact listed (lo := 318) (hi := 328) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 318 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 328 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 329) ≤ (318 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [331, 337]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 328 ≤ q) (hh : q < 339) :
    q ∈ p09 := by
  exact listed (lo := 328) (hi := 339) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 328 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 339 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 328) ≤ (328 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [347, 349]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 339 ≤ q) (hh : q < 350) :
    q ∈ p10 := by
  exact listed (lo := 339) (hi := 350) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 339 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 350 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 327) ≤ (339 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [353, 359]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 350 ≤ q) (hh : q < 361) :
    q ∈ p11 := by
  exact listed (lo := 350) (hi := 361) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 350 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 361 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 326) ≤ (350 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [367]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 361 ≤ q) (hh : q < 372) :
    q ∈ p12 := by
  exact listed (lo := 361) (hi := 372) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 361 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 372 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 325) ≤ (361 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [373, 379, 383]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 372 ≤ q) (hh : q < 384) :
    q ∈ p13 := by
  exact listed (lo := 372) (hi := 384) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 372 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 384 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 324) ≤ (372 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [389]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 384 ≤ q) (hh : q < 396) :
    q ∈ p14 := by
  exact listed (lo := 384) (hi := 396) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 384 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 396 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 323) ≤ (384 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [397, 401]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 396 ≤ q) (hh : q < 409) :
    q ∈ p15 := by
  exact listed (lo := 396) (hi := 409) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 396 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 409 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 322) ≤ (396 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := [409, 419, 421]

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 409 ≤ q) (hh : q < 422) :
    q ∈ p16 := by
  exact listed (lo := 409) (hi := 422) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 409 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 422 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 321) ≤ (409 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := [431, 433]

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 422 ≤ q) (hh : q < 436) :
    q ∈ p17 := by
  exact listed (lo := 422) (hi := 436) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 422 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 436 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 320) ≤ (422 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [439, 443, 449]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 436 ≤ q) (hh : q < 450) :
    q ∈ p18 := by
  exact listed (lo := 436) (hi := 450) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 436 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 450 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 319) ≤ (436 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [457, 461, 463]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 450 ≤ q) (hh : q < 464) :
    q ∈ p19 := by
  exact listed (lo := 450) (hi := 464) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 450 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 464 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 318) ≤ (450 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B04
