import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 69159 through 71369

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B40

def p00 : List ℕ := [69163, 69191, 69193, 69197, 69203, 69221, 69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431, 69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539, 69557, 69593, 69623, 69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829, 69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229, 70237, 70241, 70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429, 70439, 70451, 70457, 70459, 70481, 70487, 70489, 70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 69159 ≤ q) (hh : q < 70621) :
    q ∈ p00 := by
  exact listed (lo := 69159) (hi := 70621) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 69159 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 70621 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 158) ≤ (69159 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [70621, 70627, 70639, 70657, 70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823, 70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921, 70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991, 70997, 70999, 71011, 71023, 71039, 71059, 71069, 71081, 71089, 71119, 71129, 71143, 71147, 71153, 71161, 71167, 71171, 71191, 71209, 71233, 71237, 71249, 71257, 71261, 71263, 71287, 71293, 71317, 71327, 71329, 71333, 71339, 71341]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 70621 ≤ q) (hh : q < 71346) :
    q ∈ p01 := by
  exact listed (lo := 70621) (hi := 71346) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 70621 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 71346 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 158) ≤ (70621 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [71347, 71353, 71359, 71363]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 71346 ≤ q) (hh : q < 71370) :
    q ∈ p02 := by
  exact listed (lo := 71346) (hi := 71370) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 71346 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 71370 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 158) ≤ (71346 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B40
