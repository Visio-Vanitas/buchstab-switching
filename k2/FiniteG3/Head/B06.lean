import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 870 through 1632

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B06

def p00 : List ℕ := [877, 881, 883, 887]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 870 ≤ q) (hh : q < 898) :
    q ∈ p00 := by
  exact listed (lo := 870) (hi := 898) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 870 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 898 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 297) ≤ (870 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [907, 911, 919]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 898 ≤ q) (hh : q < 927) :
    q ∈ p01 := by
  exact listed (lo := 898) (hi := 927) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 898 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 927 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 296) ≤ (898 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [929, 937, 941, 947, 953]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 927 ≤ q) (hh : q < 957) :
    q ∈ p02 := by
  exact listed (lo := 927) (hi := 957) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 927 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 957 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 295) ≤ (927 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [967, 971, 977, 983]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 957 ≤ q) (hh : q < 987) :
    q ∈ p03 := by
  exact listed (lo := 957) (hi := 987) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 957 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 987 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 294) ≤ (957 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [991, 997, 1009, 1013]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 987 ≤ q) (hh : q < 1019) :
    q ∈ p04 := by
  exact listed (lo := 987) (hi := 1019) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 987 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1019 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 293) ≤ (987 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [1019, 1021, 1031, 1033, 1039, 1049]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 1019 ≤ q) (hh : q < 1051) :
    q ∈ p05 := by
  exact listed (lo := 1019) (hi := 1051) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 1019 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1051 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 292) ≤ (1019 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [1051, 1061, 1063, 1069]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 1051 ≤ q) (hh : q < 1085) :
    q ∈ p06 := by
  exact listed (lo := 1051) (hi := 1085) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 1051 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1085 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 291) ≤ (1051 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [1087, 1091, 1093, 1097, 1103, 1109, 1117]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 1085 ≤ q) (hh : q < 1119) :
    q ∈ p07 := by
  exact listed (lo := 1085) (hi := 1119) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 1085 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1119 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 290) ≤ (1085 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [1123, 1129, 1151, 1153]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 1119 ≤ q) (hh : q < 1155) :
    q ∈ p08 := by
  exact listed (lo := 1119) (hi := 1155) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 1119 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1155 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 289) ≤ (1119 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [1163, 1171, 1181, 1187]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 1155 ≤ q) (hh : q < 1192) :
    q ∈ p09 := by
  exact listed (lo := 1155) (hi := 1192) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 1155 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1192 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 288) ≤ (1155 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [1193, 1201, 1213, 1217, 1223, 1229]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 1192 ≤ q) (hh : q < 1230) :
    q ∈ p10 := by
  exact listed (lo := 1192) (hi := 1230) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 1192 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1230 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 287) ≤ (1192 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [1231, 1237, 1249, 1259]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 1230 ≤ q) (hh : q < 1270) :
    q ∈ p11 := by
  exact listed (lo := 1230) (hi := 1270) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 1230 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1270 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 286) ≤ (1230 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 1270 ≤ q) (hh : q < 1310) :
    q ∈ p12 := by
  exact listed (lo := 1270) (hi := 1310) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 1270 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1310 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 285) ≤ (1270 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [1319, 1321, 1327]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 1310 ≤ q) (hh : q < 1352) :
    q ∈ p13 := by
  exact listed (lo := 1310) (hi := 1352) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 1310 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1352 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 284) ≤ (1310 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [1361, 1367, 1373, 1381]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 1352 ≤ q) (hh : q < 1395) :
    q ∈ p14 := by
  exact listed (lo := 1352) (hi := 1395) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 1352 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1395 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 283) ≤ (1352 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [1399, 1409, 1423, 1427, 1429, 1433, 1439]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 1395 ≤ q) (hh : q < 1440) :
    q ∈ p15 := by
  exact listed (lo := 1395) (hi := 1440) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 1395 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1440 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 282) ≤ (1395 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := [1447, 1451, 1453, 1459, 1471, 1481, 1483]

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 1440 ≤ q) (hh : q < 1486) :
    q ∈ p16 := by
  exact listed (lo := 1440) (hi := 1486) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 1440 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1486 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 281) ≤ (1440 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := [1487, 1489, 1493, 1499, 1511, 1523, 1531]

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 1486 ≤ q) (hh : q < 1534) :
    q ∈ p17 := by
  exact listed (lo := 1486) (hi := 1534) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 1486 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1534 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 280) ≤ (1486 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 1534 ≤ q) (hh : q < 1583) :
    q ∈ p18 := by
  exact listed (lo := 1534) (hi := 1583) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 1534 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1583 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 279) ≤ (1534 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 1583 ≤ q) (hh : q < 1633) :
    q ∈ p19 := by
  exact listed (lo := 1583) (hi := 1633) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 1583 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1633 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 278) ≤ (1583 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B06
