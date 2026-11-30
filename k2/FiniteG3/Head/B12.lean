import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 11497 through 13886

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B12

def p00 : List ℕ := [11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 11497 ≤ q) (hh : q < 11864) :
    q ∈ p00 := by
  exact listed (lo := 11497) (hi := 11864) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 11497 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 11864 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 215) ≤ (11497 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 11864 ≤ q) (hh : q < 12244) :
    q ∈ p01 := by
  exact listed (lo := 11864) (hi := 12244) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 11864 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 12244 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 214) ≤ (11864 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 12244 ≤ q) (hh : q < 12635) :
    q ∈ p02 := by
  exact listed (lo := 12244) (hi := 12635) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 12244 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 12635 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 213) ≤ (12244 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 12635 ≤ q) (hh : q < 13039) :
    q ∈ p03 := by
  exact listed (lo := 12635) (hi := 13039) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 12635 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 13039 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 212) ≤ (12635 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 13039 ≤ q) (hh : q < 13456) :
    q ∈ p04 := by
  exact listed (lo := 13039) (hi := 13456) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 13039 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 13456 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 211) ≤ (13039 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 13456 ≤ q) (hh : q < 13887) :
    q ∈ p05 := by
  exact listed (lo := 13456) (hi := 13887) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 13456 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 13887 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 210) ≤ (13456 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B12
