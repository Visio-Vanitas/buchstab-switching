import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 22979 through 25254

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B17

def p00 : List ℕ := [22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 22979 ≤ q) (hh : q < 23714) :
    q ∈ p00 := by
  exact listed (lo := 22979) (hi := 23714) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 22979 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 23714 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 193) ≤ (22979 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 23714 ≤ q) (hh : q < 24473) :
    q ∈ p01 := by
  exact listed (lo := 23714) (hi := 24473) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 23714 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 24473 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 192) ≤ (23714 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 24473 ≤ q) (hh : q < 25255) :
    q ∈ p02 := by
  exact listed (lo := 24473) (hi := 25255) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 24473 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 25255 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 191) ≤ (24473 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B17
