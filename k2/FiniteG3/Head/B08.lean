import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 3065 through 5070

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B08

def p00 : List ℕ := [3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 3065 ≤ q) (hh : q < 3163) :
    q ∈ p00 := by
  exact listed (lo := 3065) (hi := 3163) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 3065 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3163 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 257) ≤ (3065 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 3163 ≤ q) (hh : q < 3264) :
    q ∈ p01 := by
  exact listed (lo := 3163) (hi := 3264) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 3163 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3264 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 256) ≤ (3163 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 3264 ≤ q) (hh : q < 3368) :
    q ∈ p02 := by
  exact listed (lo := 3264) (hi := 3368) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 3264 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3368 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 255) ≤ (3264 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 3368 ≤ q) (hh : q < 3476) :
    q ∈ p03 := by
  exact listed (lo := 3368) (hi := 3476) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 3368 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3476 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 254) ≤ (3368 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 3476 ≤ q) (hh : q < 3587) :
    q ∈ p04 := by
  exact listed (lo := 3476) (hi := 3587) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 3476 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3587 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 253) ≤ (3476 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 3587 ≤ q) (hh : q < 3702) :
    q ∈ p05 := by
  exact listed (lo := 3587) (hi := 3702) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 3587 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3702 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 252) ≤ (3587 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 3702 ≤ q) (hh : q < 3820) :
    q ∈ p06 := by
  exact listed (lo := 3702) (hi := 3820) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 3702 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3820 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 251) ≤ (3702 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 3820 ≤ q) (hh : q < 3942) :
    q ∈ p07 := by
  exact listed (lo := 3820) (hi := 3942) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 3820 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3942 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 250) ≤ (3820 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 3942 ≤ q) (hh : q < 4068) :
    q ∈ p08 := by
  exact listed (lo := 3942) (hi := 4068) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 3942 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4068 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 249) ≤ (3942 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 4068 ≤ q) (hh : q < 4199) :
    q ∈ p09 := by
  exact listed (lo := 4068) (hi := 4199) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 4068 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4199 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 248) ≤ (4068 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 4199 ≤ q) (hh : q < 4333) :
    q ∈ p10 := by
  exact listed (lo := 4199) (hi := 4333) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 4199 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4333 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 247) ≤ (4199 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 4333 ≤ q) (hh : q < 4471) :
    q ∈ p11 := by
  exact listed (lo := 4333) (hi := 4471) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 4333 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4471 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 246) ≤ (4333 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 4471 ≤ q) (hh : q < 4614) :
    q ∈ p12 := by
  exact listed (lo := 4471) (hi := 4614) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 4471 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4614 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 245) ≤ (4471 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 4614 ≤ q) (hh : q < 4762) :
    q ∈ p13 := by
  exact listed (lo := 4614) (hi := 4762) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 4614 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4762 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 244) ≤ (4614 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 4762 ≤ q) (hh : q < 4914) :
    q ∈ p14 := by
  exact listed (lo := 4762) (hi := 4914) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 4762 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 4914 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 243) ≤ (4762 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 4914 ≤ q) (hh : q < 5071) :
    q ∈ p15 := by
  exact listed (lo := 4914) (hi := 5071) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 4914 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5071 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 242) ≤ (4914 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B08
