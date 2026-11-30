import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 16254 through 18434

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B14

def p00 : List ℕ := [16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 16254 ≤ q) (hh : q < 16773) :
    q ∈ p00 := by
  exact listed (lo := 16254) (hi := 16773) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 16254 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 16773 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 204) ≤ (16254 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 16773 ≤ q) (hh : q < 17310) :
    q ∈ p01 := by
  exact listed (lo := 16773) (hi := 17310) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 16773 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 17310 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 203) ≤ (16773 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 17310 ≤ q) (hh : q < 17863) :
    q ∈ p02 := by
  exact listed (lo := 17310) (hi := 17863) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 17310 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 17863 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 202) ≤ (17310 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 17863 ≤ q) (hh : q < 18435) :
    q ∈ p03 := by
  exact listed (lo := 17863) (hi := 18435) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 17863 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 18435 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 201) ≤ (17863 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B14
