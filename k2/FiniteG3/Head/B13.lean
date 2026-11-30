import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 13887 through 16253

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B13

def p00 : List ℕ := [13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 13887 ≤ q) (hh : q < 14331) :
    q ∈ p00 := by
  exact listed (lo := 13887) (hi := 14331) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 13887 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 14331 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 209) ≤ (13887 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 14331 ≤ q) (hh : q < 14789) :
    q ∈ p01 := by
  exact listed (lo := 14331) (hi := 14789) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 14331 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 14789 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 208) ≤ (14331 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 14789 ≤ q) (hh : q < 15262) :
    q ∈ p02 := by
  exact listed (lo := 14789) (hi := 15262) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 14789 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 15262 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 207) ≤ (14789 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 15262 ≤ q) (hh : q < 15750) :
    q ∈ p03 := by
  exact listed (lo := 15262) (hi := 15750) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 15262 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 15750 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 206) ≤ (15262 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 15750 ≤ q) (hh : q < 16254) :
    q ∈ p04 := by
  exact listed (lo := 15750) (hi := 16254) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 15750 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 16254 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 205) ≤ (15750 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B13
