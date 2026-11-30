import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 27757 through 29559

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B19

def p00 : List ℕ := [27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 27757 ≤ q) (hh : q < 28644) :
    q ∈ p00 := by
  exact listed (lo := 27757) (hi := 28644) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 27757 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 28644 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 187) ≤ (27757 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [28649, 28657, 28661, 28663, 28669, 28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 28644 ≤ q) (hh : q < 29560) :
    q ∈ p01 := by
  exact listed (lo := 28644) (hi := 29560) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 28644 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 29560 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 186) ≤ (28644 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B19
