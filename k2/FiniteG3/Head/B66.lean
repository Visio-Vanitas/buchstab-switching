import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 131381 through 133953

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B66

def p00 : List ℕ := [131381, 131413, 131431, 131437, 131441, 131447, 131449, 131477, 131479, 131489, 131497, 131501, 131507, 131519, 131543, 131561, 131581, 131591, 131611, 131617, 131627, 131639, 131641, 131671, 131687, 131701, 131707, 131711, 131713, 131731, 131743, 131749, 131759, 131771, 131777, 131779, 131783, 131797, 131837, 131839, 131849, 131861, 131891, 131893, 131899, 131909, 131927, 131933, 131939, 131941, 131947, 131959, 131969, 132001, 132019, 132047, 132049, 132059, 132071, 132103, 132109, 132113, 132137, 132151, 132157, 132169, 132173, 132199, 132229, 132233, 132241, 132247, 132257, 132263, 132283, 132287, 132299, 132313, 132329, 132331, 132347, 132361, 132367, 132371, 132383, 132403, 132409, 132421, 132437, 132439, 132469, 132491, 132499, 132511, 132523, 132527, 132529, 132533, 132541, 132547, 132589, 132607, 132611, 132619, 132623, 132631, 132637, 132647, 132661, 132667, 132679, 132689, 132697, 132701, 132707, 132709, 132721, 132739, 132749, 132751, 132757, 132761, 132763, 132817, 132833, 132851, 132857, 132859]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 131381 ≤ q) (hh : q < 132863) :
    q ∈ p00 := by
  exact listed (lo := 131381) (hi := 132863) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 131381 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 132863 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 138) ≤ (131381 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [132863, 132887, 132893, 132911, 132929, 132947, 132949, 132953, 132961, 132967, 132971, 132989, 133013, 133033, 133039, 133051, 133069, 133073, 133087, 133097, 133103, 133109, 133117, 133121, 133153, 133157, 133169, 133183, 133187, 133201, 133213, 133241, 133253, 133261, 133271, 133277, 133279, 133283, 133303, 133319, 133321, 133327, 133337, 133349, 133351, 133379, 133387, 133391, 133403, 133417, 133439, 133447, 133451, 133481, 133493, 133499, 133519, 133541, 133543, 133559, 133571, 133583, 133597, 133631, 133633, 133649, 133657, 133669, 133673, 133691, 133697, 133709, 133711, 133717, 133723, 133733, 133769, 133781, 133801, 133811, 133813, 133831, 133843, 133853, 133873, 133877, 133919, 133949]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 132863 ≤ q) (hh : q < 133954) :
    q ∈ p01 := by
  exact listed (lo := 132863) (hi := 133954) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 132863 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 133954 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 138) ≤ (132863 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B66
