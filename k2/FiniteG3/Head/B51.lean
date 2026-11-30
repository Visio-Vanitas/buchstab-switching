import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 96157 through 97776

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B51

def p00 : List ℕ := [96157, 96167, 96179, 96181, 96199, 96211, 96221, 96223, 96233, 96259, 96263, 96269, 96281, 96289, 96293, 96323, 96329, 96331, 96337, 96353, 96377, 96401, 96419, 96431, 96443, 96451, 96457, 96461, 96469, 96479, 96487, 96493, 96497, 96517, 96527, 96553, 96557, 96581, 96587, 96589, 96601, 96643, 96661, 96667, 96671, 96697, 96703, 96731, 96737, 96739, 96749, 96757, 96763, 96769, 96779, 96787, 96797, 96799, 96821, 96823, 96827, 96847, 96851, 96857, 96893, 96907, 96911, 96931, 96953, 96959, 96973, 96979, 96989, 96997, 97001, 97003, 97007, 97021, 97039, 97073, 97081, 97103, 97117, 97127, 97151, 97157, 97159, 97169, 97171, 97177, 97187, 97213, 97231, 97241, 97259, 97283, 97301, 97303, 97327, 97367, 97369, 97373, 97379, 97381, 97387, 97397, 97423, 97429, 97441, 97453, 97459, 97463, 97499, 97501, 97511, 97523, 97547, 97549, 97553, 97561, 97571, 97577, 97579, 97583, 97607, 97609, 97613, 97649]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 96157 ≤ q) (hh : q < 97651) :
    q ∈ p00 := by
  exact listed (lo := 96157) (hi := 97651) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 96157 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 97651 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 148) ≤ (96157 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [97651, 97673, 97687, 97711, 97729, 97771]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 97651 ≤ q) (hh : q < 97777) :
    q ∈ p01 := by
  exact listed (lo := 97651) (hi := 97777) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 97651 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 97777 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 148) ≤ (97651 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B51
