import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 7170 through 9222

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B10

def p00 : List ℕ := [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 7170 ≤ q) (hh : q < 7399) :
    q ∈ p00 := by
  exact listed (lo := 7170) (hi := 7399) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 7170 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 7399 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 230) ≤ (7170 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 7399 ≤ q) (hh : q < 7636) :
    q ∈ p01 := by
  exact listed (lo := 7399) (hi := 7636) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 7399 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 7636 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 229) ≤ (7399 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 7636 ≤ q) (hh : q < 7880) :
    q ∈ p02 := by
  exact listed (lo := 7636) (hi := 7880) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 7636 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 7880 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 228) ≤ (7636 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 7880 ≤ q) (hh : q < 8132) :
    q ∈ p03 := by
  exact listed (lo := 7880) (hi := 8132) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 7880 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 8132 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 227) ≤ (7880 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 8132 ≤ q) (hh : q < 8392) :
    q ∈ p04 := by
  exact listed (lo := 8132) (hi := 8392) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 8132 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 8392 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 226) ≤ (8132 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 8392 ≤ q) (hh : q < 8660) :
    q ∈ p05 := by
  exact listed (lo := 8392) (hi := 8660) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 8392 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 8660 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 225) ≤ (8392 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 8660 ≤ q) (hh : q < 8937) :
    q ∈ p06 := by
  exact listed (lo := 8660) (hi := 8937) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 8660 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 8937 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 224) ≤ (8660 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 8937 ≤ q) (hh : q < 9223) :
    q ∈ p07 := by
  exact listed (lo := 8937) (hi := 9223) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 8937 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 9223 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 223) ≤ (8937 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B10
