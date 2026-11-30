import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 29560 through 31480

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B20

def p00 : List ℕ := [29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717, 29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203, 30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 29560 ≤ q) (hh : q < 30506) :
    q ∈ p00 := by
  exact listed (lo := 29560) (hi := 30506) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 29560 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 30506 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 185) ≤ (29560 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [30509, 30517, 30529, 30539, 30553, 30557, 30559, 30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039, 31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219, 31223, 31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393, 31397, 31469, 31477]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 30506 ≤ q) (hh : q < 31481) :
    q ∈ p01 := by
  exact listed (lo := 30506) (hi := 31481) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 30506 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 31481 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 184) ≤ (30506 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B20
