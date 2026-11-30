import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 1633 through 3064

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B07

def p00 : List ℕ := [1637, 1657, 1663, 1667, 1669]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 1633 ≤ q) (hh : q < 1685) :
    q ∈ p00 := by
  exact listed (lo := 1633) (hi := 1685) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 1633 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1685 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 277) ≤ (1633 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [1693, 1697, 1699, 1709, 1721, 1723, 1733]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 1685 ≤ q) (hh : q < 1739) :
    q ∈ p01 := by
  exact listed (lo := 1685) (hi := 1739) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 1685 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1739 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 276) ≤ (1685 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 1739 ≤ q) (hh : q < 1795) :
    q ∈ p02 := by
  exact listed (lo := 1739) (hi := 1795) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 1739 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1795 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 275) ≤ (1739 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [1801, 1811, 1823, 1831, 1847]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 1795 ≤ q) (hh : q < 1852) :
    q ∈ p03 := by
  exact listed (lo := 1795) (hi := 1852) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 1795 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1852 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 274) ≤ (1795 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 1852 ≤ q) (hh : q < 1911) :
    q ∈ p04 := by
  exact listed (lo := 1852) (hi := 1911) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 1852 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1911 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 273) ≤ (1852 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [1913, 1931, 1933, 1949, 1951]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 1911 ≤ q) (hh : q < 1973) :
    q ∈ p05 := by
  exact listed (lo := 1911) (hi := 1973) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 1911 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 1973 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 272) ≤ (1911 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 1973 ≤ q) (hh : q < 2036) :
    q ∈ p06 := by
  exact listed (lo := 1973) (hi := 2036) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 1973 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2036 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 271) ≤ (1973 : ℕ)^scale := by decide +kernel

def p07 : List ℕ := [2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099]

theorem complete07 (q : ℕ) (hp : q.Prime) (hl : 2036 ≤ q) (hh : q < 2101) :
    q ∈ p07 := by
  exact listed (lo := 2036) (hi := 2101) (qs := p07) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p07.all fun p => 2036 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2101 ≤ 10000000) h hq) hl hh hp

theorem weight07 : weightEnd ^ (scale - 270) ≤ (2036 : ℕ)^scale := by decide +kernel

def p08 : List ℕ := [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]

theorem complete08 (q : ℕ) (hp : q.Prime) (hl : 2101 ≤ q) (hh : q < 2168) :
    q ∈ p08 := by
  exact listed (lo := 2101) (hi := 2168) (qs := p08) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p08.all fun p => 2101 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2168 ≤ 10000000) h hq) hl hh hp

theorem weight08 : weightEnd ^ (scale - 269) ≤ (2101 : ℕ)^scale := by decide +kernel

def p09 : List ℕ := [2179, 2203, 2207, 2213, 2221]

theorem complete09 (q : ℕ) (hp : q.Prime) (hl : 2168 ≤ q) (hh : q < 2237) :
    q ∈ p09 := by
  exact listed (lo := 2168) (hi := 2237) (qs := p09) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p09.all fun p => 2168 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2237 ≤ 10000000) h hq) hl hh hp

theorem weight09 : weightEnd ^ (scale - 268) ≤ (2168 : ℕ)^scale := by decide +kernel

def p10 : List ℕ := [2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]

theorem complete10 (q : ℕ) (hp : q.Prime) (hl : 2237 ≤ q) (hh : q < 2309) :
    q ∈ p10 := by
  exact listed (lo := 2237) (hi := 2309) (qs := p10) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p10.all fun p => 2237 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2309 ≤ 10000000) h hq) hl hh hp

theorem weight10 : weightEnd ^ (scale - 267) ≤ (2237 : ℕ)^scale := by decide +kernel

def p11 : List ℕ := [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381]

theorem complete11 (q : ℕ) (hp : q.Prime) (hl : 2309 ≤ q) (hh : q < 2383) :
    q ∈ p11 := by
  exact listed (lo := 2309) (hi := 2383) (qs := p11) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p11.all fun p => 2309 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2383 ≤ 10000000) h hq) hl hh hp

theorem weight11 : weightEnd ^ (scale - 266) ≤ (2309 : ℕ)^scale := by decide +kernel

def p12 : List ℕ := [2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447]

theorem complete12 (q : ℕ) (hp : q.Prime) (hl : 2383 ≤ q) (hh : q < 2459) :
    q ∈ p12 := by
  exact listed (lo := 2383) (hi := 2459) (qs := p12) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p12.all fun p => 2383 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2459 ≤ 10000000) h hq) hl hh hp

theorem weight12 : weightEnd ^ (scale - 265) ≤ (2383 : ℕ)^scale := by decide +kernel

def p13 : List ℕ := [2459, 2467, 2473, 2477, 2503, 2521, 2531]

theorem complete13 (q : ℕ) (hp : q.Prime) (hl : 2459 ≤ q) (hh : q < 2537) :
    q ∈ p13 := by
  exact listed (lo := 2459) (hi := 2537) (qs := p13) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p13.all fun p => 2459 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2537 ≤ 10000000) h hq) hl hh hp

theorem weight13 : weightEnd ^ (scale - 264) ≤ (2459 : ℕ)^scale := by decide +kernel

def p14 : List ℕ := [2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617]

theorem complete14 (q : ℕ) (hp : q.Prime) (hl : 2537 ≤ q) (hh : q < 2618) :
    q ∈ p14 := by
  exact listed (lo := 2537) (hi := 2618) (qs := p14) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p14.all fun p => 2537 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2618 ≤ 10000000) h hq) hl hh hp

theorem weight14 : weightEnd ^ (scale - 263) ≤ (2537 : ℕ)^scale := by decide +kernel

def p15 : List ℕ := [2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]

theorem complete15 (q : ℕ) (hp : q.Prime) (hl : 2618 ≤ q) (hh : q < 2702) :
    q ∈ p15 := by
  exact listed (lo := 2618) (hi := 2702) (qs := p15) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p15.all fun p => 2618 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2702 ≤ 10000000) h hq) hl hh hp

theorem weight15 : weightEnd ^ (scale - 262) ≤ (2618 : ℕ)^scale := by decide +kernel

def p16 : List ℕ := [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777]

theorem complete16 (q : ℕ) (hp : q.Prime) (hl : 2702 ≤ q) (hh : q < 2789) :
    q ∈ p16 := by
  exact listed (lo := 2702) (hi := 2789) (qs := p16) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p16.all fun p => 2702 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2789 ≤ 10000000) h hq) hl hh hp

theorem weight16 : weightEnd ^ (scale - 261) ≤ (2702 : ℕ)^scale := by decide +kernel

def p17 : List ℕ := [2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861]

theorem complete17 (q : ℕ) (hp : q.Prime) (hl : 2789 ≤ q) (hh : q < 2878) :
    q ∈ p17 := by
  exact listed (lo := 2789) (hi := 2878) (qs := p17) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p17.all fun p => 2789 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2878 ≤ 10000000) h hq) hl hh hp

theorem weight17 : weightEnd ^ (scale - 260) ≤ (2789 : ℕ)^scale := by decide +kernel

def p18 : List ℕ := [2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969]

theorem complete18 (q : ℕ) (hp : q.Prime) (hl : 2878 ≤ q) (hh : q < 2970) :
    q ∈ p18 := by
  exact listed (lo := 2878) (hi := 2970) (qs := p18) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p18.all fun p => 2878 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 2970 ≤ 10000000) h hq) hl hh hp

theorem weight18 : weightEnd ^ (scale - 259) ≤ (2878 : ℕ)^scale := by decide +kernel

def p19 : List ℕ := [2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061]

theorem complete19 (q : ℕ) (hp : q.Prime) (hl : 2970 ≤ q) (hh : q < 3065) :
    q ∈ p19 := by
  exact listed (lo := 2970) (hi := 3065) (qs := p19) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p19.all fun p => 2970 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 3065 ≤ 10000000) h hq) hl hh hp

theorem weight19 : weightEnd ^ (scale - 258) ≤ (2970 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B07
