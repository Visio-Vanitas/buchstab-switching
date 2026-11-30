import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 20909 through 22978

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B16

def p00 : List ℕ := [20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 20909 ≤ q) (hh : q < 21577) :
    q ∈ p00 := by
  exact listed (lo := 20909) (hi := 21577) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 20909 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 21577 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 196) ≤ (20909 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 21577 ≤ q) (hh : q < 22267) :
    q ∈ p01 := by
  exact listed (lo := 21577) (hi := 22267) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 21577 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 22267 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 195) ≤ (21577 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 22267 ≤ q) (hh : q < 22979) :
    q ∈ p02 := by
  exact listed (lo := 22267) (hi := 22979) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 22267 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 22979 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 194) ≤ (22267 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B16
