import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 18435 through 20908

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B15

def p00 : List ℕ := [18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 18435 ≤ q) (hh : q < 19024) :
    q ∈ p00 := by
  exact listed (lo := 18435) (hi := 19024) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 18435 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 19024 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 200) ≤ (18435 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 19024 ≤ q) (hh : q < 19633) :
    q ∈ p01 := by
  exact listed (lo := 19024) (hi := 19633) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 19024 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 19633 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 199) ≤ (19024 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 19633 ≤ q) (hh : q < 20261) :
    q ∈ p02 := by
  exact listed (lo := 19633) (hi := 20261) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 19633 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 20261 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 198) ≤ (19633 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 20261 ≤ q) (hh : q < 20909) :
    q ∈ p03 := by
  exact listed (lo := 20261) (hi := 20909) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 20261 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 20909 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 197) ≤ (20261 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B15
