import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 48917 through 50480

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B29

def p00 : List ℕ := [48947, 48953, 48973, 48989, 48991, 49003, 49009, 49019, 49031, 49033, 49037, 49043, 49057, 49069, 49081, 49103, 49109, 49117, 49121, 49123, 49139, 49157, 49169, 49171, 49177, 49193, 49199, 49201, 49207, 49211, 49223, 49253, 49261, 49277, 49279, 49297, 49307, 49331, 49333, 49339, 49363, 49367, 49369, 49391, 49393, 49409, 49411, 49417, 49429, 49433, 49451, 49459, 49463, 49477, 49481, 49499, 49523, 49529, 49531, 49537, 49547, 49549, 49559, 49597, 49603, 49613, 49627, 49633, 49639, 49663, 49667, 49669, 49681, 49697, 49711, 49727, 49739, 49741, 49747, 49757, 49783, 49787, 49789, 49801, 49807, 49811, 49823, 49831, 49843, 49853, 49871, 49877, 49891, 49919, 49921, 49927, 49937, 49939, 49943, 49957, 49991, 49993, 49999, 50021, 50023, 50033, 50047, 50051, 50053, 50069, 50077, 50087, 50093, 50101, 50111, 50119, 50123, 50129, 50131, 50147, 50153, 50159, 50177, 50207, 50221, 50227, 50231, 50261]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 48917 ≤ q) (hh : q < 50263) :
    q ∈ p00 := by
  exact listed (lo := 48917) (hi := 50263) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 48917 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 50263 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 169) ≤ (48917 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [50263, 50273, 50287, 50291, 50311, 50321, 50329, 50333, 50341, 50359, 50363, 50377, 50383, 50387, 50411, 50417, 50423, 50441, 50459, 50461]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 50263 ≤ q) (hh : q < 50481) :
    q ∈ p01 := by
  exact listed (lo := 50263) (hi := 50481) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 50263 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 50481 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 169) ≤ (50263 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B29
