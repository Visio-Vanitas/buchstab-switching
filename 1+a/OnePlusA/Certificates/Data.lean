import OnePlusA.Certificates.Types

/-!
# Certified Pure-Integer Numerical Data (`10^9`-scaled exact outward bounds from `certify_x34_thm14_goldbach_d12.py`)
-/

namespace OnePlusA

/-- Certified `K₁ = 2 e^{-γ} (G₁ - Δ_ex) ≤ 6.808808`. -/
def certK1Hi : ℚ := 6808808 / 1000000

/-- Certified `K_raw = 2 e^{-γ} G₁ ≤ 6.812694`. -/
def certKRawHi : ℚ := 6812694 / 1000000

/-- Classical Pan–Ding `BV-New` level-`1/2` constant `K_class = 8`. -/
def certKClass : ℚ := 8

/-- Pair A `(100/1149, 50/309)` under `G_eff ≤ 6.063490` (`9dp` outward bounds from `10^18`). -/
def pairACert_eff : WuPairCert where
  k1_num := 100
  k1_den := 1149
  k2_num := 50
  k2_den := 309
  terms_num
    | ⟨0, _⟩ => 12902094990
    | ⟨1, _⟩ => 6534874001
    | ⟨2, _⟩ => 10447597238
    | ⟨3, _⟩ => 3277125752
    | ⟨4, _⟩ => 243644293
    | ⟨5, _⟩ => 4157099300
    | ⟨6, _⟩ => 2658923116
    | ⟨7, _⟩ => 2372474130
    | ⟨8, _⟩ => 1348486602
    | ⟨9, _⟩ => 998964102
    | ⟨10, _⟩ => 1305317513
    | ⟨11, _⟩ => 3908677595
    | ⟨12, _⟩ => 2832362714
    | ⟨13, _⟩ => 197721845
    | ⟨14, _⟩ => 186837490
  four_d12_num := 8992862198
  d12_num := 2248215000
  den := 1000000000

/-- Pair B `(2/25, 5/32)` under `G_eff ≤ 6.063490` (`9dp` outward bounds; exact closed form on `S_11, S_12, S_13`). -/
def pairBCert_eff : WuPairCert where
  k1_num := 2
  k1_den := 25
  k2_num := 5
  k2_den := 32
  terms_num
    | ⟨0, _⟩ => 14036356315
    | ⟨1, _⟩ => 6876221295
    | ⟨2, _⟩ => 12534831573
    | ⟨3, _⟩ => 3512079689
    | ⟨4, _⟩ => 256983796
    | ⟨5, _⟩ => 4239500250
    | ⟨6, _⟩ => 4083075582
    | ⟨7, _⟩ => 3096721005
    | ⟨8, _⟩ => 1995623481
    | ⟨9, _⟩ => 1820534256
    | ⟨10, _⟩ => 768224705
    | ⟨11, _⟩ => 4258787679
    | ⟨12, _⟩ => 3140669227
    | ⟨13, _⟩ => 255300929
    | ⟨14, _⟩ => 479529321
  four_d12_num := 9066129953
  d12_num := 2266532000
  den := 1000000000

/-- Pair B `(2/25, 5/32)` under raw `G₁ ≤ 6.066950` (`9dp` outward bounds without `Δ_ex`). -/
def pairBCert_raw : WuPairCert where
  k1_num := 2
  k1_den := 25
  k2_num := 5
  k2_den := 32
  terms_num
    | ⟨0, _⟩ => 14036356315
    | ⟨1, _⟩ => 6876215369
    | ⟨2, _⟩ => 12534831573
    | ⟨3, _⟩ => 3512079689
    | ⟨4, _⟩ => 256983796
    | ⟨5, _⟩ => 4239500250
    | ⟨6, _⟩ => 4083075582
    | ⟨7, _⟩ => 3096721005
    | ⟨8, _⟩ => 1995623481
    | ⟨9, _⟩ => 1820534256
    | ⟨10, _⟩ => 768663173
    | ⟨11, _⟩ => 4261218406
    | ⟨12, _⟩ => 3142461782
    | ⟨13, _⟩ => 255380059
    | ⟨14, _⟩ => 479768074
  four_d12_num := 9060705926
  d12_num := 2265176000
  den := 1000000000

theorem pairACert_eff_valid : pairACert_eff.valid = true := by decide
theorem pairBCert_eff_valid : pairBCert_eff.valid = true := by decide
theorem pairBCert_raw_valid : pairBCert_raw.valid = true := by decide

/-- Pair B `K₁` target: `a = 1.717`, `ε = 10^{-5}`, certified margin `≥ 1071/10^6`. -/
def targetB_K1_1717 : D1aTargetCert where
  d12 := 2266532 / 1000000
  k_hi := 6808808 / 1000000
  a := 1717 / 1000
  eps := 1 / 100000
  log_hi := 83180139 / 250000000
  margin := 1071 / 1000000
  astar_hi := 1716855 / 1000000

/-- Pair B `K_raw` target: `a = 1.718`, `ε = 10^{-5}`, certified margin `≥ 7917/10^6`. -/
def targetB_KRaw_1718 : D1aTargetCert where
  d12 := 2265176 / 1000000
  k_hi := 6812694 / 1000000
  a := 1718 / 1000
  eps := 1 / 100000
  log_hi := 165663409 / 500000000
  margin := 7917 / 1000000
  astar_hi := 1717134 / 1000000

/-- Pair B classical `K = 8` (`BV-New`) target: `a = 1.754`, `ε = 10^{-5}`, certified margin `≥ 7276/10^6`. -/
def targetB_K8_1754 : D1aTargetCert where
  d12 := 2266532 / 1000000
  k_hi := 8
  a := 1754 / 1000
  eps := 1 / 100000
  log_hi := 141201857 / 500000000
  margin := 7276 / 1000000
  astar_hi := 1753282 / 1000000

/-- Pair A `K₁` target: `a = 1.719`, `ε = 10^{-5}`, certified margin `≥ 1721/10^6`. -/
def targetA_K1_1719 : D1aTargetCert where
  d12 := 2248215 / 1000000
  k_hi := 6808808 / 1000000
  a := 1719 / 1000
  eps := 1 / 100000
  log_hi := 16496751 / 50000000
  margin := 1721 / 1000000
  astar_hi := 1718786 / 1000000

end OnePlusA
