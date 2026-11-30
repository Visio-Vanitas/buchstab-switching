import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 5071 through 7169

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B09

def p00 : List ℕ := [5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 5071 ≤ q) (hh : q < 5233) :
    q ∈ p00 := by
  exact listed (lo := 5071) (hi := 5233) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 5071 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5233 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 241) ≤ (5071 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 5233 ≤ q) (hh : q < 5401) :
    q ∈ p01 := by
  exact listed (lo := 5233) (hi := 5401) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 5233 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5401 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 240) ≤ (5233 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 5401 ≤ q) (hh : q < 5574) :
    q ∈ p02 := by
  exact listed (lo := 5401) (hi := 5574) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 5401 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5574 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 239) ≤ (5401 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 5574 ≤ q) (hh : q < 5752) :
    q ∈ p03 := by
  exact listed (lo := 5574) (hi := 5752) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 5574 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5752 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 238) ≤ (5574 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 5752 ≤ q) (hh : q < 5936) :
    q ∈ p04 := by
  exact listed (lo := 5752) (hi := 5936) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 5752 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 5936 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 237) ≤ (5752 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 5936 ≤ q) (hh : q < 6126) :
    q ∈ p05 := by
  exact listed (lo := 5936) (hi := 6126) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 5936 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 6126 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 236) ≤ (5936 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 6126 ≤ q) (hh : q < 6321) :
    q ∈ p06 := by
  exact listed (lo := 6126) (hi := 6321) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 6126 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 6321 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 235) ≤ (6126 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 6321 ≤ q) (hh : q < 6524) :
    q ∈ p07 := by
  exact listed (lo := 6321) (hi := 6524) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 6321 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 6524 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 234) ≤ (6321 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 6524 ≤ q) (hh : q < 6732) :
    q ∈ p08 := by
  exact listed (lo := 6524) (hi := 6732) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 6524 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 6732 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 233) ≤ (6524 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 6732 ≤ q) (hh : q < 6947) :
    q ∈ p09 := by
  exact listed (lo := 6732) (hi := 6947) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 6732 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 6947 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 232) ≤ (6732 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 6947 ≤ q) (hh : q < 7170) :
    q ∈ p10 := by
  exact listed (lo := 6947) (hi := 7170) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 6947 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 7170 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 231) ≤ (6947 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B09
