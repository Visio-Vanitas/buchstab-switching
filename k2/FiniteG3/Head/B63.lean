import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 123377 through 125779

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B63

def p00 : List ℕ := [123377, 123379, 123397, 123401, 123407, 123419, 123427, 123433, 123439, 123449, 123457, 123479, 123491, 123493, 123499, 123503, 123517, 123527, 123547, 123551, 123553, 123581, 123583, 123593, 123601, 123619, 123631, 123637, 123653, 123661, 123667, 123677, 123701, 123707, 123719, 123727, 123731, 123733, 123737, 123757, 123787, 123791, 123803, 123817, 123821, 123829, 123833, 123853, 123863, 123887, 123911, 123923, 123931, 123941, 123953, 123973, 123979, 123983, 123989, 123997, 124001, 124021, 124067, 124087, 124097, 124121, 124123, 124133, 124139, 124147, 124153, 124171, 124181, 124183, 124193, 124199, 124213, 124231, 124247, 124249, 124277, 124291, 124297, 124301, 124303, 124309, 124337, 124339, 124343, 124349, 124351, 124363, 124367, 124427, 124429, 124433, 124447, 124459, 124471, 124477, 124489, 124493, 124513, 124529, 124541, 124543, 124561, 124567, 124577, 124601, 124633, 124643, 124669, 124673, 124679, 124693, 124699, 124703, 124717, 124721, 124739, 124753, 124759, 124769, 124771, 124777, 124781, 124783]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 123377 ≤ q) (hh : q < 124793) :
    q ∈ p00 := by
  exact listed (lo := 123377) (hi := 124793) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 123377 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 124793 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 140) ≤ (123377 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [124793, 124799, 124819, 124823, 124847, 124853, 124897, 124907, 124909, 124919, 124951, 124979, 124981, 124987, 124991, 125003, 125017, 125029, 125053, 125063, 125093, 125101, 125107, 125113, 125117, 125119, 125131, 125141, 125149, 125183, 125197, 125201, 125207, 125219, 125221, 125231, 125243, 125261, 125269, 125287, 125299, 125303, 125311, 125329, 125339, 125353, 125371, 125383, 125387, 125399, 125407, 125423, 125429, 125441, 125453, 125471, 125497, 125507, 125509, 125527, 125539, 125551, 125591, 125597, 125617, 125621, 125627, 125639, 125641, 125651, 125659, 125669, 125683, 125687, 125693, 125707, 125711, 125717, 125731, 125737, 125743, 125753, 125777]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 124793 ≤ q) (hh : q < 125780) :
    q ∈ p01 := by
  exact listed (lo := 124793) (hi := 125780) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 124793 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 125780 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 140) ≤ (124793 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B63
