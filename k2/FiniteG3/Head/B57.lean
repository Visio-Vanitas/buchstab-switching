import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 108959 through 110897

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B57

def p00 : List ℕ := [108959, 108961, 108967, 108971, 108991, 109001, 109013, 109037, 109049, 109063, 109073, 109097, 109103, 109111, 109121, 109133, 109139, 109141, 109147, 109159, 109169, 109171, 109199, 109201, 109211, 109229, 109253, 109267, 109279, 109297, 109303, 109313, 109321, 109331, 109357, 109363, 109367, 109379, 109387, 109391, 109397, 109423, 109433, 109441, 109451, 109453, 109469, 109471, 109481, 109507, 109517, 109519, 109537, 109541, 109547, 109567, 109579, 109583, 109589, 109597, 109609, 109619, 109621, 109639, 109661, 109663, 109673, 109717, 109721, 109741, 109751, 109789, 109793, 109807, 109819, 109829, 109831, 109841, 109843, 109847, 109849, 109859, 109873, 109883, 109891, 109897, 109903, 109913, 109919, 109937, 109943, 109961, 109987, 110017, 110023, 110039, 110051, 110059, 110063, 110069, 110083, 110119, 110129, 110161, 110183, 110221, 110233, 110237, 110251, 110261, 110269, 110273, 110281, 110291, 110311, 110321, 110323, 110339, 110359, 110419, 110431, 110437, 110441, 110459, 110477, 110479, 110491, 110501]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 108959 ≤ q) (hh : q < 110503) :
    q ∈ p00 := by
  exact listed (lo := 108959) (hi := 110503) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 108959 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 110503 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 144) ≤ (108959 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [110503, 110527, 110533, 110543, 110557, 110563, 110567, 110569, 110573, 110581, 110587, 110597, 110603, 110609, 110623, 110629, 110641, 110647, 110651, 110681, 110711, 110729, 110731, 110749, 110753, 110771, 110777, 110807, 110813, 110819, 110821, 110849, 110863, 110879, 110881]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 110503 ≤ q) (hh : q < 110898) :
    q ∈ p01 := by
  exact listed (lo := 110503) (hi := 110898) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 110503 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 110898 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 144) ≤ (110503 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B57
