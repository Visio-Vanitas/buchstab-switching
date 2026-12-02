import OnePlusA.Core.Definitions

/-!
# Zero-Premise Formalization of the Repaired 15-Term Wu Weighted Sieve

Proves `wu_15term_decomposition_proved` from first principles (zero external axioms/premises)
for every generalized admissible triple `(k₁, k₂, σ)` satisfying `Wu3Admissible k₁ k₂ σ`.
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

/-- Concrete total sum of term `i` (`0 ≤ i < 15`) over `{p < N | p.Prime ∧ (N - p, N) = 1}`. -/
noncomputable def wuConcreteSum (k1 k2 σ : ℚ) (N : ℕ) (i : Fin 15) : ℝ :=
  ((∑ p ∈ coprimeShiftedPrimes N, wuTerm3 k1 k2 σ N i (N - p)) : ℝ)

private lemma mem_cfilter' {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred _) s x

private lemma siftGe_mono {z₁ z₂ : ℝ} {q : ℕ} (hle : z₁ ≤ z₂) (h : siftGe z₂ q) :
    siftGe z₁ q :=
  fun p hp hd => le_trans hle (h p hp hd)

private lemma qcast_lt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
private lemma qcast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h

private lemma rpow_mono_exp {N : ℕ} (hN : 1 < N) {a b : ℝ} (hab : a < b) :
    (N : ℝ) ^ a < (N : ℝ) ^ b :=
  Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN) hab

private lemma dvd_div_iff_of_squarefree {m d q : ℕ} (hm : Squarefree m) (hd : d ∣ m)
    (hq : q.Prime) : q ∣ m / d ↔ q ∣ m ∧ ¬ q ∣ d := by
  have hd_dvd : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
  constructor
  · intro hqm
    have hq_m : q ∣ m := dvd_trans hqm (Nat.div_dvd_of_dvd hd)
    refine ⟨hq_m, ?_⟩
    intro hqd
    have hqq : q * q ∣ d * (m / d) := mul_dvd_mul hqd hqm
    rw [← hd_dvd] at hqq
    exact absurd (hm q hqq) hq.not_isUnit
  · rintro ⟨hqm, hnqd⟩
    rw [hd_dvd] at hqm
    exact (hq.dvd_mul.mp hqm).resolve_left hnqd

private lemma coprime_primes_prod_dvd {m : ℕ} (_hm0 : m ≠ 0) :
    ∀ s : Finset ℕ, (s ⊆ m.primeFactors) → (∏ p ∈ s, p) ∣ m := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hps ih =>
    intro hsub
    rw [Finset.prod_insert hps]
    have hp_mem : p ∈ m.primeFactors := hsub (Finset.mem_insert_self p s)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hrest : (∏ q ∈ s, q) ∣ m :=
      ih (fun q hq => hsub (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hq))
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hq_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hpm hrest

private lemma prod_le_of_subset_primeFactors {m : ℕ} (hm0 : 0 < m) {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : ∏ p ∈ s, p ≤ m :=
  Nat.le_of_dvd hm0 (coprime_primes_prod_dvd hm0.ne' s hs)

private lemma mul2_dvd_of_mem_primeFactors {m p₁ p₂ : ℕ} (hm0 : m ≠ 0)
    (hp₁ : p₁ ∈ m.primeFactors) (hp₂ : p₂ ∈ m.primeFactors) (hne : p₁ ≠ p₂) :
    p₁ * p₂ ∣ m := by
  have hs : ({p₁, p₂} : Finset ℕ) ⊆ m.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hdvd := coprime_primes_prod_dvd hm0 {p₁, p₂} hs
  simpa [Finset.prod_pair hne] using hdvd

private lemma mul4_dvd_of_mem_primeFactors {m p₁ p₂ p₃ p₄ : ℕ} (hm0 : m ≠ 0)
    (h1 : p₁ ∈ m.primeFactors) (h2 : p₂ ∈ m.primeFactors)
    (h3 : p₃ ∈ m.primeFactors) (h4 : p₄ ∈ m.primeFactors)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) :
    p₁ * p₂ * p₃ * p₄ ∣ m := by
  have hs : ({p₁, p₂, p₃, p₄} : Finset ℕ) ⊆ m.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hdvd := coprime_primes_prod_dvd hm0 {p₁, p₂, p₃, p₄} hs
  have h1s : p₁ ∉ ({p₂, p₃, p₄} : Finset ℕ) := by simp; omega
  have h2s : p₂ ∉ ({p₃, p₄} : Finset ℕ) := by simp; omega
  have h3s : p₃ ∉ ({p₄} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert h1s, Finset.prod_insert h2s, Finset.prod_pair (by omega : p₃ ≠ p₄)] at hdvd
  simpa [mul_assoc] using hdvd

private lemma siftGe_div_self {m d : ℕ} (hd : d ∣ m) {z : ℝ} (h : siftGe z m) :
    siftGe z (m / d) :=
  fun p hp hpd => h p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hd))

private lemma nodup_of_squarefree_prod :
    ∀ L : List ℕ, Squarefree L.prod → (∀ p ∈ L, p.Prime) → L.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hsq, hpr => by
    have ha_pr : a.Prime := hpr a List.mem_cons_self
    have hl_sq : Squarefree l.prod := hsq.squarefree_of_dvd (dvd_mul_left l.prod a)
    have hl_nd : l.Nodup := nodup_of_squarefree_prod l hl_sq fun p hp => hpr p (List.mem_cons_of_mem a hp)
    refine List.nodup_cons.mpr ⟨fun ha => ?_, hl_nd⟩
    have ha_dvd : a * a ∣ (a :: l).prod := by
      rw [List.prod_cons]
      exact mul_dvd_mul_left a (List.dvd_prod ha)
    exact absurd (hsq a ha_dvd) ha_pr.not_isUnit

private lemma omega_eq_card_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Ω m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hnodup : m.primeFactorsList.Nodup :=
    nodup_of_squarefree_prod m.primeFactorsList (by simpa [Nat.prod_primeFactorsList hm.ne_zero] using hm)
      fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have htofin : m.primeFactorsList.toFinset = m.primeFactors := rfl
  rw [← htofin, List.toFinset_card_of_nodup hnodup]

private lemma card_lt_pairs_mul_two (s : Finset ℕ) :
    2 * ((s ×ˢ s).filter (fun xy => xy.1 < xy.2)).card =
      s.card * (s.card - 1) := by
  set slt := (s ×ˢ s).filter (fun xy => xy.1 < xy.2)
  set sgt := (s ×ˢ s).filter (fun xy => xy.2 < xy.1)
  set seq := (s ×ˢ s).filter (fun xy => xy.1 = xy.2)
  have hbij : slt.card = sgt.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [slt, sgt, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2⟩
    · intro x y _ _ hxy
      ext <;> simp_all [Prod.ext_iff]
    · intro xy hxy
      refine ⟨(xy.2, xy.1), ?_, by ext <;> rfl⟩
      simp only [slt, sgt, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2⟩
  have hseq : seq.card = s.card := by
    refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · intro xy hxy
      simp only [seq, Finset.mem_filter, Finset.mem_product] at hxy
      exact hxy.1.1
    · intro x hx y hy heq
      simp only [seq, Finset.mem_filter] at hx hy
      exact Prod.ext heq (hx.2.symm.trans (heq.trans hy.2))
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp only [seq, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, ha⟩, trivial⟩
  have hunion : s ×ˢ s = slt ∪ sgt ∪ seq := by
    ext ⟨a, b⟩
    simp only [slt, sgt, seq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro ⟨ha, hb⟩
      rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨⟨ha, hb⟩, h1⟩)
      · exact Or.inr ⟨⟨ha, hb⟩, h2⟩
      · exact Or.inl (Or.inr ⟨⟨ha, hb⟩, h3⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint slt sgt := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [slt, sgt, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (slt ∪ sgt) seq := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, slt, sgt, seq, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have htot : s.card * s.card = slt.card + sgt.card + seq.card := by
    rw [← Finset.card_product, hunion, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  rw [← hbij, hseq] at htot
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · have hslt0 : slt.card = 0 := by rw [h0] at htot; omega
    rw [h0, hslt0]
  · have hmul : s.card * (s.card - 1) + s.card = s.card * s.card := by
      calc s.card * (s.card - 1) + s.card
          = s.card * (s.card - 1 + 1) := by ring
        _ = s.card * s.card := by rw [Nat.sub_add_cancel hpos]
    omega

private lemma dvd_prime_neq {p q₁ q₂ : ℕ} (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h1 : p ≠ q₁) (h2 : p ≠ q₂) : ¬ (p ∣ q₁ * q₂) := by
  intro h
  rcases hp.dvd_mul.mp h with hd1 | hd2
  · exact h1 ((Nat.dvd_prime hq₁).mp hd1 |>.resolve_left hp.ne_one)
  · exact h2 ((Nat.dvd_prime hq₂).mp hd2 |>.resolve_left hp.ne_one)

private lemma dvd_prime_quad_neq {p q₁ q₂ q₃ q₄ : ℕ} (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime) (hq₄ : q₄.Prime)
    (h1 : p ≠ q₁) (h2 : p ≠ q₂) (h3 : p ≠ q₃) (h4 : p ≠ q₄) :
    ¬ (p ∣ q₁ * q₂ * q₃ * q₄) := by
  intro h
  have hd : p ∣ (q₁ * q₂) * (q₃ * q₄) := by simpa [mul_assoc] using h
  rcases hp.dvd_mul.mp hd with hd12 | hd34
  · exact dvd_prime_neq hp hq₁ hq₂ h1 h2 hd12
  · exact dvd_prime_neq hp hq₃ hq₄ h3 h4 hd34

private lemma exists_two_min (S : Finset ℕ) (hS : 2 ≤ S.card) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ < q₂ ∧ ∀ p ∈ S, p = q₁ ∨ p = q₂ ∨ q₂ < p := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let q₁ := S.min' hne1
  have hq₁ : q₁ ∈ S := Finset.min'_mem S hne1
  have hcard' : 1 ≤ (S.erase q₁).card := by
    rw [Finset.card_erase_of_mem hq₁]; omega
  have hne2 : (S.erase q₁).Nonempty := Finset.card_pos.mp hcard'
  let q₂ := (S.erase q₁).min' hne2
  have hq₂e : q₂ ∈ S.erase q₁ := Finset.min'_mem (S.erase q₁) hne2
  have hq₂ : q₂ ∈ S := Finset.mem_of_mem_erase hq₂e
  have hne12 : q₁ ≠ q₂ := (Finset.ne_of_mem_erase hq₂e).symm
  have hle12 : q₁ ≤ q₂ := Finset.min'_le S q₂ hq₂
  refine ⟨q₁, hq₁, q₂, hq₂, lt_of_le_of_ne hle12 hne12, fun p hp => ?_⟩
  by_cases hp1 : p = q₁
  · exact Or.inl hp1
  · by_cases hp2 : p = q₂
    · exact Or.inr (Or.inl hp2)
    · have hmem' : p ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨hp1, hp⟩
      have hle2 : q₂ ≤ p := Finset.min'_le (S.erase q₁) p hmem'
      exact Or.inr (Or.inr (lt_of_le_of_ne hle2 (Ne.symm hp2)))

private lemma exists_three_distinct (S : Finset ℕ) (hS : 3 ≤ S.card) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, q₁ < q₂ ∧ q₂ < q₃ := by
  rcases exists_two_min S (by omega) with ⟨q₁, hq₁, q₂, hq₂, h12, hmin⟩
  have hcard'' : 1 ≤ ((S.erase q₁).erase q₂).card := by
    have hq₂' : q₂ ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨h12.ne', hq₂⟩
    rw [Finset.card_erase_of_mem hq₂', Finset.card_erase_of_mem hq₁]
    omega
  obtain ⟨q₃, hq₃''⟩ := Finset.card_pos.mp hcard''
  have hq₃' : q₃ ∈ S.erase q₁ := Finset.mem_of_mem_erase hq₃''
  have hq₃ : q₃ ∈ S := Finset.mem_of_mem_erase hq₃'
  have hne1 : q₃ ≠ q₁ := Finset.ne_of_mem_erase hq₃'
  have hne2 : q₃ ≠ q₂ := Finset.ne_of_mem_erase hq₃''
  rcases hmin q₃ hq₃ with rfl | rfl | h23
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h23⟩

private lemma wu_sum15_eq (f : Fin 15 → ℤ) :
    ∑ i : Fin 15, wuSign i * f i =
      3 * f 0 + f 1 - 2 * f 2 - f 3 - f 4 - f 5 - f 6 +
        f 7 + f 8 + f 9 - 2 * f 10 - f 11 - f 12 - f 13 - f 14 := by
  have h15 : ∑ i : Fin 15, wuSign i * f i =
      ∑ k ∈ Finset.range 15, if h : k < 15 then wuSign ⟨k, h⟩ * f ⟨k, h⟩ else 0 := by
    refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun a _ b _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => ?_)
    rw [dif_pos i.isLt]
  rw [h15]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.lt_succ_self, Nat.reduceLT, dite_true, wuSign]
  have e0 : (⟨0, by decide⟩ : Fin 15) = 0 := rfl
  have e1 : (⟨1, by decide⟩ : Fin 15) = 1 := rfl
  have e2 : (⟨2, by decide⟩ : Fin 15) = 2 := rfl
  have e3 : (⟨3, by decide⟩ : Fin 15) = 3 := rfl
  have e4 : (⟨4, by decide⟩ : Fin 15) = 4 := rfl
  have e5 : (⟨5, by decide⟩ : Fin 15) = 5 := rfl
  have e6 : (⟨6, by decide⟩ : Fin 15) = 6 := rfl
  have e7 : (⟨7, by decide⟩ : Fin 15) = 7 := rfl
  have e8 : (⟨8, by decide⟩ : Fin 15) = 8 := rfl
  have e9 : (⟨9, by decide⟩ : Fin 15) = 9 := rfl
  have e10 : (⟨10, by decide⟩ : Fin 15) = 10 := rfl
  have e11 : (⟨11, by decide⟩ : Fin 15) = 11 := rfl
  have e12 : (⟨12, by decide⟩ : Fin 15) = 12 := rfl
  have e13 : (⟨13, by decide⟩ : Fin 15) = 13 := rfl
  have e14 : (⟨14, by decide⟩ : Fin 15) = 14 := rfl
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  ring

private lemma wu_signed_sum_unsifted {k1 k2 σ : ℚ} {N m : ℕ} (hN : 4 ≤ N) (hm0 : m ≠ 0)
    (hAdm : Wu3Admissible k1 k2 σ) (hnsift : ¬ siftGe ((N : ℝ) ^ (k1 : ℝ)) m) :
    ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i m : ℤ) ≤ 0 := by
  rcases hAdm with ⟨_, _, hk12, hk2_25, _, _, _⟩
  simp only [siftGe, not_forall, not_le] at hnsift
  rcases hnsift with ⟨q₀, hq₀_pr, hq₀_dvd, hq₀_lt⟩
  have h0 : wuTerm3 k1 k2 σ N 0 m = 0 := by
    simp only [wuTerm3]
    split_ifs with h
    · exfalso; exact absurd (h q₀ hq₀_pr hq₀_dvd) (not_le_of_gt hq₀_lt)
    · rfl
  have h1 : wuTerm3 k1 k2 σ N 1 m = 0 := by
    simp only [wuTerm3]
    split_ifs with h
    · exfalso
      have hlt : (N : ℝ) ^ (k1 : ℝ) < (N : ℝ) ^ (k2 : ℝ) :=
        rpow_mono_exp (by omega) (by exact_mod_cast hk12)
      exact absurd (h q₀ hq₀_pr hq₀_dvd) (not_le_of_gt (lt_trans hq₀_lt hlt))
    · rfl
  have hp_nsift : ∀ p₁ p₂ : ℕ, p₁ ∈ m.primeFactors → p₂ ∈ m.primeFactors →
      p₁ ≠ p₂ → ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₁ : ℝ) → ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₂ : ℝ) →
      ¬ siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / (p₁ * p₂)) := by
    intro p₁ p₂ hp₁m hp₂m hne hp₁ hp₂ hsift
    have hp₁_pr := Nat.prime_of_mem_primeFactors hp₁m
    have hp₂_pr := Nat.prime_of_mem_primeFactors hp₂m
    have hq₀_ne1 : q₀ ≠ p₁ := fun h => absurd (h ▸ hp₁) (not_le_of_gt hq₀_lt)
    have hq₀_ne2 : q₀ ≠ p₂ := fun h => absurd (h ▸ hp₂) (not_le_of_gt hq₀_lt)
    have hnd : ¬ q₀ ∣ p₁ * p₂ := dvd_prime_neq hq₀_pr hp₁_pr hp₂_pr hq₀_ne1 hq₀_ne2
    have hd12 : p₁ * p₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0 hp₁m hp₂m hne
    have hmul : m = (p₁ * p₂) * (m / (p₁ * p₂)) := (Nat.mul_div_cancel' hd12).symm
    have hqdvd : q₀ ∣ m / (p₁ * p₂) :=
      (hq₀_pr.dvd_mul.mp (hmul ▸ hq₀_dvd)).resolve_left hnd
    exact absurd (hsift q₀ hq₀_pr hqdvd) (not_le_of_gt hq₀_lt)
  have h7 : wuTerm3 k1 k2 σ N 7 m = 0 := by
    simp only [wuTerm3, Finset.card_eq_zero]
    rw [@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
    intro ⟨p₁, p₂⟩ hp hpred
    rw [Finset.mem_product] at hp
    rcases hpred with ⟨hp₁, hlt, _, hs⟩
    have hp₂ : (N : ℝ) ^ (k1 : ℝ) ≤ (p₂ : ℝ) :=
      le_trans hp₁ (le_of_lt (by exact_mod_cast hlt))
    exact hp_nsift p₁ p₂ hp.1 hp.2 hlt.ne hp₁ hp₂ hs
  have h8 : wuTerm3 k1 k2 σ N 8 m = 0 := by
    simp only [wuTerm3, Finset.card_eq_zero]
    rw [@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
    intro ⟨p₁, p₂⟩ hp hpred
    rw [Finset.mem_product] at hp
    rcases hpred with ⟨hp₁, hp₁lt, hp₂ge, _, hs⟩
    have h12 : (N : ℝ) ^ (k1 : ℝ) < (N : ℝ) ^ (k2 : ℝ) :=
      rpow_mono_exp (by omega) (by exact_mod_cast hk12)
    have hne : p₁ ≠ p₂ := fun h => by
      subst h
      linarith
    exact hp_nsift p₁ p₂ hp.1 hp.2 hne hp₁ (le_trans h12.le hp₂ge) hs
  have h9 : wuTerm3 k1 k2 σ N 9 m = 0 := by
    simp only [wuTerm3, Finset.card_eq_zero]
    rw [@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
    intro ⟨p₁, p₂⟩ hp hpred
    rw [Finset.mem_product] at hp
    rcases hpred with ⟨hp₁, hp₁lt, hp₂ge, _, hs⟩
    have h125 : (N : ℝ) ^ (k1 : ℝ) < (N : ℝ) ^ ((25 : ℝ) / 128) :=
      rpow_mono_exp (by omega) (by simpa using qcast_lt (lt_trans hk12 hk2_25))
    have h2_25 : (N : ℝ) ^ (k2 : ℝ) < (N : ℝ) ^ ((25 : ℝ) / 128) :=
      rpow_mono_exp (by omega) (by simpa using qcast_lt hk2_25)
    have hne : p₁ ≠ p₂ := fun h => by
      subst h
      linarith
    exact hp_nsift p₁ p₂ hp.1 hp.2 hne hp₁ (le_trans h125.le hp₂ge) hs
  rw [wu_sum15_eq]
  rw [h0, h1, h7, h8, h9]
  omega

private lemma wu_alg_le2 {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 a b c d : ℤ}
    (h0 : t0 = 1) (h1 : t1 = if a = 0 then 1 else 0)
    (h2345 : t2 + t3 + t4 + t5 = a + b + c) (h26 : t2 + t6 = a + b)
    (h7 : 2 * t7 = a * (a - 1)) (h89 : t8 + t9 = a * b)
    (hn10 : 0 ≤ t10) (hn11 : 0 ≤ t11) (hn12 : 0 ≤ t12) (hn13 : 0 ≤ t13) (hn14 : 0 ≤ t14)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hP : a + b + c + d ≤ 2) :
    3 * t0 + t1 - 2 * t2 - t3 - t4 - t5 - t6 + t7 + t8 + t9 -
      2 * t10 - t11 - t12 - t13 - t14 ≤ 4 := by
  rcases le_or_gt a 0 with ha0 | ha1
  · have hae : a = 0 := by omega
    subst hae; simp at h1 h7 h89; linarith
  · have h10 : t1 = 0 := by rw [h1, if_neg (by omega)]
    rcases eq_or_lt_of_le (by omega : 1 ≤ a) with haeq | ha2
    · have ha1' : a = 1 := haeq.symm
      subst ha1'; simp at h7 h89; linarith
    · have ha2' : a = 2 := by omega
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha2' hb0 hc0; simp at h7 h89; linarith

private lemma wu_alg_ge3 {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 a b c d : ℤ}
    (h0 : t0 = 1) (h1 : t1 = if a = 0 then 1 else 0)
    (h2345 : t2 + t3 + t4 + t5 = a + b + c) (h26 : t2 + t6 = a + b)
    (h7 : 2 * t7 = a * (a - 1)) (h89 : t8 + t9 = a * b)
    (hn10 : 0 ≤ t10) (hn11 : 0 ≤ t11) (hn12 : 0 ≤ t12) (hn13 : 0 ≤ t13) (hn14 : 0 ≤ t14)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hP : 3 ≤ a + b + c + d)
    (hextra :
      (2 ≤ a ∧ (a - 2) * (a - 3) ≤ 2 * t13 ∧ (a - 2) * b ≤ t14) ∨
      (a = 1 ∧ (1 ≤ b + c ∨ 1 ≤ t11)) ∨
      (a = 0 ∧ (2 ≤ b ∨ (b = 1 ∧ (2 ≤ c ∨ (c = 1 ∧ 1 ≤ t12) ∨ (c = 0 ∧ 1 ≤ t11 ∧ 1 ≤ t12))) ∨
        (b = 0 ∧ ((2 ≤ c ∧ 1 ≤ t10) ∨ (c = 1 ∧ 1 ≤ t10 ∧ 1 ≤ t11)))))) :
    3 * t0 + t1 - 2 * t2 - t3 - t4 - t5 - t6 + t7 + t8 + t9 -
      2 * t10 - t11 - t12 - t13 - t14 ≤ 0 := by
  rcases hextra with ⟨ha2, ht13, ht14⟩ | ⟨ha1, hc1⟩ | ⟨ha0, hbcase⟩
  · have h10 : t1 = 0 := by rw [h1, if_neg (by omega)]
    linarith
  · subst ha1
    have h10 : t1 = 0 := by rw [h1]; norm_num
    simp at h7 h89
    rcases hc1 with hbc | ht11 <;> linarith
  · subst ha0
    have h11 : t1 = 1 := by rw [h1]; norm_num
    simp at h7 h89
    rcases hbcase with hb2 | ⟨hb1, hccase⟩ | ⟨hb0, hccase⟩
    · linarith
    · subst hb1; rcases hccase with hc2 | ⟨hc1, ht12⟩ | ⟨hc0, ht11, ht12⟩ <;> linarith
    · subst hb0; rcases hccase with ⟨hc2, ht10⟩ | ⟨hc1, ht10, ht11⟩ <;> linarith

private theorem wu_pointwise_squarefree {k1 k2 σ : ℚ} {N m : ℕ}
    (hN : 4 ≤ N) (hm2 : 2 ≤ m) (hmN : m < N) (hm_sq : Squarefree m)
    (hAdm : Wu3Admissible k1 k2 σ) :
    ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i m : ℤ) ≤
      if Ω m ≤ 2 then 4 else 0 := by
  by_cases hsift : siftGe ((N : ℝ) ^ (k1 : ℝ)) m
  · have hm0 : 0 < m := by omega
    have hN1 : 1 < N := by omega
    rcases hAdm with ⟨hk1_lo, hk1_hi, hk12, hk2_25, h25_s, hs_13, hk2s⟩
    set z1 : ℝ := (N : ℝ) ^ (k1 : ℝ)
    set z2 : ℝ := (N : ℝ) ^ (k2 : ℝ)
    set z25 : ℝ := (N : ℝ) ^ ((25 : ℝ) / 128)
    set z14 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
    set z57 : ℝ := (N : ℝ) ^ ((57 : ℝ) / 224)
    set zs : ℝ := (N : ℝ) ^ (σ : ℝ)
    set z13 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    have hz12 : z1 < z2 := rpow_mono_exp hN1 (qcast_lt hk12)
    have hz2_25 : z2 < z25 := rpow_mono_exp hN1 (by simpa using qcast_lt hk2_25)
    have hz25_s : z25 < zs := rpow_mono_exp hN1 (by simpa using qcast_lt h25_s)
    have hzs_13 : zs < z13 := rpow_mono_exp hN1 (by simpa using qcast_lt hs_13)
    have hz25_14 : z25 < z14 := rpow_mono_exp hN1 (by norm_num)
    have hz14_57 : z14 < z57 := rpow_mono_exp hN1 (by norm_num)
    have hz57_13 : z57 < z13 := rpow_mono_exp hN1 (by norm_num)
    have hz1_25 : z1 < z25 := lt_trans hz12 hz2_25
    have hz2_s : z2 < zs := lt_trans hz2_25 hz25_s
    have hz1_s : z1 < zs := lt_trans hz12 hz2_s
    have hz1_13 : z1 < z13 := lt_trans hz1_s hzs_13
    set P := m.primeFactors
    set A := @Finset.filter ℕ (fun p => z1 ≤ (p : ℝ) ∧ (p : ℝ) < z2) (Classical.decPred _) P
    set B := @Finset.filter ℕ (fun p => z2 ≤ (p : ℝ) ∧ (p : ℝ) < zs) (Classical.decPred _) P
    set C := @Finset.filter ℕ (fun p => zs ≤ (p : ℝ) ∧ (p : ℝ) < z13) (Classical.decPred _) P
    set D := @Finset.filter ℕ (fun p => z13 ≤ (p : ℝ)) (Classical.decPred _) P
    have hP_ge : ∀ p ∈ P, z1 ≤ (p : ℝ) := fun p hp =>
      hsift p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p hA hB
      rw [mem_cfilter'] at hA hB; linarith
    have hABC_disj : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]; intro p hAB hC
      rw [Finset.mem_union] at hAB
      rw [mem_cfilter'] at hC
      rcases hAB with hA | hB
      · rw [mem_cfilter'] at hA; linarith
      · rw [mem_cfilter'] at hB; linarith
    have hABCD_disj : Disjoint (A ∪ B ∪ C) D := by
      rw [Finset.disjoint_left]; intro p hABC hD
      rw [Finset.mem_union, Finset.mem_union] at hABC
      rw [mem_cfilter'] at hD
      rcases hABC with ((hA | hB) | hC)
      · rw [mem_cfilter'] at hA; linarith
      · rw [mem_cfilter'] at hB; linarith
      · rw [mem_cfilter'] at hC; linarith
    have hP_eq : P = A ∪ B ∪ C ∪ D := by
      ext p; simp only [Finset.mem_union, mem_cfilter', A, B, C, D]
      constructor
      · intro hp
        have hpz1 := hP_ge p hp
        by_cases h2 : (p : ℝ) < z2
        · exact Or.inl (Or.inl (Or.inl ⟨hp, hpz1, h2⟩))
        · by_cases hs : (p : ℝ) < zs
          · exact Or.inl (Or.inl (Or.inr ⟨hp, le_of_not_gt h2, hs⟩))
          · by_cases h13 : (p : ℝ) < z13
            · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hs, h13⟩)
            · exact Or.inr ⟨hp, le_of_not_gt h13⟩
      · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hP_card : P.card = A.card + B.card + C.card + D.card := by
      rw [hP_eq, Finset.card_union_of_disjoint hABCD_disj,
        Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB_disj]
    have hsift_p : ∀ p ∈ P, siftGe z1 (m / p) := fun p hp =>
      siftGe_div_self (Nat.dvd_of_mem_primeFactors hp) hsift
    have hsift_pq : ∀ p q, p ∈ P → q ∈ P → p ≠ q → siftGe z1 (m / (p * q)) :=
      fun p q hp hq hne => siftGe_div_self (mul2_dvd_of_mem_primeFactors hm0.ne' hp hq hne) hsift
    have hT0 : wuTerm3 k1 k2 σ N 0 m = 1 := by
      simp only [wuTerm3]; exact if_pos hsift
    have hT1 : wuTerm3 k1 k2 σ N 1 m = if A.card = 0 then 1 else 0 := by
      simp only [wuTerm3]
      by_cases hA : A.card = 0
      · have hAz : A = ∅ := Finset.card_eq_zero.mp hA
        have hs2 : siftGe z2 m := by
          intro p hp hpm
          have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩
          by_contra hlt
          have hlt' : (p : ℝ) < z2 := lt_of_not_ge hlt
          have hpA : p ∈ A := mem_cfilter'.mpr ⟨hpP, hP_ge p hpP, hlt'⟩
          rw [hAz] at hpA; exact Finset.notMem_empty p hpA
        rw [if_pos hA, if_pos hs2]
      · obtain ⟨p, hpA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA)
        rw [mem_cfilter'] at hpA
        have hns2 : ¬ siftGe z2 m := fun h =>
          absurd (h p (Nat.prime_of_mem_primeFactors hpA.1) (Nat.dvd_of_mem_primeFactors hpA.1))
            (not_le_of_gt hpA.2.2)
        rw [if_neg hA, if_neg hns2]
    -- Helper sets for partitioning `T2..T5`, `T2+T6`, `T8+T9`
    have hT2345 : wuTerm3 k1 k2 σ N 2 m + wuTerm3 k1 k2 σ N 3 m +
        wuTerm3 k1 k2 σ N 4 m + wuTerm3 k1 k2 σ N 5 m =
        A.card + B.card + C.card := by
      let S2 := @Finset.filter ℕ (fun p => z1 ≤ (p : ℝ) ∧ (p : ℝ) < z25) (Classical.decPred _) P
      let S3 := @Finset.filter ℕ (fun p => z25 ≤ (p : ℝ) ∧ (p : ℝ) < z14) (Classical.decPred _) P
      let S4 := @Finset.filter ℕ (fun p => z14 ≤ (p : ℝ) ∧ (p : ℝ) < z57) (Classical.decPred _) P
      let S5 := @Finset.filter ℕ (fun p => z57 ≤ (p : ℝ) ∧ (p : ℝ) < z13) (Classical.decPred _) P
      have e2 : wuTerm3 k1 k2 σ N 2 m = S2.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S2]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have e3 : wuTerm3 k1 k2 σ N 3 m = S3.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S3]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have e4 : wuTerm3 k1 k2 σ N 4 m = S4.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S4]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have e5 : wuTerm3 k1 k2 σ N 5 m = S5.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S5]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have d23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_cfilter'] at h1 h2; linarith
      have d234 : Disjoint (S2 ∪ S3) S4 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_union] at h1; rw [mem_cfilter'] at h2
        rcases h1 with h | h <;> rw [mem_cfilter'] at h <;> linarith
      have d2345 : Disjoint (S2 ∪ S3 ∪ S4) S5 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_union, Finset.mem_union] at h1; rw [mem_cfilter'] at h2
        rcases h1 with ((h | h) | h) <;> rw [mem_cfilter'] at h <;> linarith
      have hunion : S2 ∪ S3 ∪ S4 ∪ S5 = A ∪ B ∪ C := by
        ext p; simp only [Finset.mem_union, mem_cfilter', S2, S3, S4, S5, A, B, C]
        constructor
        · rintro (((⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩)
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl (Or.inl ⟨hp, h1, hlt2⟩)
            · by_cases hlts : (p : ℝ) < zs
              · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hlt2, hlts⟩)
              · exact Or.inr ⟨hp, le_of_not_gt hlts, lt_trans h2 (lt_trans hz25_14 (lt_trans hz14_57 hz57_13))⟩
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl (Or.inl ⟨hp, hP_ge p hp, hlt2⟩)
            · by_cases hlts : (p : ℝ) < zs
              · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hlt2, hlts⟩)
              · exact Or.inr ⟨hp, le_of_not_gt hlts, lt_trans h2 (lt_trans hz14_57 hz57_13)⟩
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl (Or.inl ⟨hp, hP_ge p hp, hlt2⟩)
            · by_cases hlts : (p : ℝ) < zs
              · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hlt2, hlts⟩)
              · exact Or.inr ⟨hp, le_of_not_gt hlts, lt_trans h2 hz57_13⟩
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl (Or.inl ⟨hp, hP_ge p hp, hlt2⟩)
            · by_cases hlts : (p : ℝ) < zs
              · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hlt2, hlts⟩)
              · exact Or.inr ⟨hp, le_of_not_gt hlts, h2⟩
        · rintro ((⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) | ⟨hp, h1, h2⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, lt_trans h2 hz2_25⟩))
          · by_cases h25 : (p : ℝ) < z25
            · exact Or.inl (Or.inl (Or.inl ⟨hp, hP_ge p hp, h25⟩))
            · by_cases h14 : (p : ℝ) < z14
              · exact Or.inl (Or.inl (Or.inr ⟨hp, le_of_not_gt h25, h14⟩))
              · by_cases h57 : (p : ℝ) < z57
                · exact Or.inl (Or.inr ⟨hp, le_of_not_gt h14, h57⟩)
                · exact Or.inr ⟨hp, le_of_not_gt h57, lt_trans h2 hzs_13⟩
          · by_cases h14 : (p : ℝ) < z14
            · exact Or.inl (Or.inl (Or.inr ⟨hp, le_trans hz25_s.le h1, h14⟩))
            · by_cases h57 : (p : ℝ) < z57
              · exact Or.inl (Or.inr ⟨hp, le_of_not_gt h14, h57⟩)
              · exact Or.inr ⟨hp, le_of_not_gt h57, h2⟩
      rw [e2, e3, e4, e5, ← Finset.card_union_of_disjoint d23,
        ← Finset.card_union_of_disjoint d234, ← Finset.card_union_of_disjoint d2345, hunion,
        Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB_disj]
    have hT26 : wuTerm3 k1 k2 σ N 2 m + wuTerm3 k1 k2 σ N 6 m =
        A.card + B.card := by
      let S2 := @Finset.filter ℕ (fun p => z1 ≤ (p : ℝ) ∧ (p : ℝ) < z25) (Classical.decPred _) P
      let S6 := @Finset.filter ℕ (fun p => z25 ≤ (p : ℝ) ∧ (p : ℝ) < zs) (Classical.decPred _) P
      have e2 : wuTerm3 k1 k2 σ N 2 m = S2.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S2]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have e6 : wuTerm3 k1 k2 σ N 6 m = S6.card := by
        simp only [wuTerm3]; congr 1; ext p; simp only [mem_cfilter', S6]
        exact ⟨fun ⟨hp, h1, h2, _⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨hp, h1, h2, hsift_p p hp⟩⟩
      have d26 : Disjoint S2 S6 := by
        rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_cfilter'] at h1 h2; linarith
      have hunion : S2 ∪ S6 = A ∪ B := by
        ext p; simp only [Finset.mem_union, mem_cfilter', S2, S6, A, B]
        constructor
        · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl ⟨hp, h1, hlt2⟩
            · exact Or.inr ⟨hp, le_of_not_gt hlt2, lt_trans h2 hz25_s⟩
          · by_cases hlt2 : (p : ℝ) < z2
            · exact Or.inl ⟨hp, hP_ge p hp, hlt2⟩
            · exact Or.inr ⟨hp, le_of_not_gt hlt2, h2⟩
        · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
          · exact Or.inl ⟨hp, h1, lt_trans h2 hz2_25⟩
          · by_cases h25 : (p : ℝ) < z25
            · exact Or.inl ⟨hp, hP_ge p hp, h25⟩
            · exact Or.inr ⟨hp, le_of_not_gt h25, h2⟩
      rw [e2, e6, ← Finset.card_union_of_disjoint d26, hunion, Finset.card_union_of_disjoint hAB_disj]
    have hT7 : 2 * wuTerm3 k1 k2 σ N 7 m = A.card * (A.card - 1) := by
      have eq7 : wuTerm3 k1 k2 σ N 7 m =
          ((A ×ˢ A).filter (fun xy => xy.1 < xy.2)).card := by
        simp only [wuTerm3]
        congr 1
        ext ⟨p₁, p₂⟩
        simp only [mem_cfilter', Finset.mem_filter, Finset.mem_product, A]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hz1, h12, hlt2, _⟩
          have hp1_lt2 : (p₁ : ℝ) < z2 := lt_trans (by exact_mod_cast h12) hlt2
          have hp2_ge1 : z1 ≤ (p₂ : ℝ) := hP_ge p₂ hp2
          exact ⟨⟨⟨hp1, hz1, hp1_lt2⟩, ⟨hp2, hp2_ge1, hlt2⟩⟩, h12⟩
        · rintro ⟨⟨⟨hp1, hz1, _⟩, ⟨hp2, _, hlt2⟩⟩, h12⟩
          exact ⟨⟨hp1, hp2⟩, hz1, h12, hlt2, hsift_pq p₁ p₂ hp1 hp2 h12.ne⟩
      rw [eq7, card_lt_pairs_mul_two A]
    have hT89 : wuTerm3 k1 k2 σ N 8 m + wuTerm3 k1 k2 σ N 9 m =
        A.card * B.card := by
      let B25 := @Finset.filter ℕ (fun p => z2 ≤ (p : ℝ) ∧ (p : ℝ) < z25) (Classical.decPred _) P
      let Bσ := @Finset.filter ℕ (fun p => z25 ≤ (p : ℝ) ∧ (p : ℝ) < zs) (Classical.decPred _) P
      have e8 : wuTerm3 k1 k2 σ N 8 m = (A ×ˢ B25).card := by
        simp only [wuTerm3]; congr 1; ext ⟨p₁, p₂⟩
        simp only [mem_cfilter', Finset.mem_product, A, B25]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, h1, h1lt, h2ge, h2lt, _⟩
          exact ⟨⟨hp1, h1, h1lt⟩, ⟨hp2, h2ge, h2lt⟩⟩
        · rintro ⟨⟨hp1, h1, h1lt⟩, ⟨hp2, h2ge, h2lt⟩⟩
          have hne : p₁ ≠ p₂ := fun h => by subst h; linarith
          exact ⟨⟨hp1, hp2⟩, h1, h1lt, h2ge, h2lt, hsift_pq p₁ p₂ hp1 hp2 hne⟩
      have e9 : wuTerm3 k1 k2 σ N 9 m = (A ×ˢ Bσ).card := by
        simp only [wuTerm3]; congr 1; ext ⟨p₁, p₂⟩
        simp only [mem_cfilter', Finset.mem_product, A, Bσ]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, h1, h1lt, h2ge, h2lt, _⟩
          exact ⟨⟨hp1, h1, h1lt⟩, ⟨hp2, h2ge, h2lt⟩⟩
        · rintro ⟨⟨hp1, h1, h1lt⟩, ⟨hp2, h2ge, h2lt⟩⟩
          have hne : p₁ ≠ p₂ := fun h => by subst h; linarith [hz2_25]
          exact ⟨⟨hp1, hp2⟩, h1, h1lt, h2ge, h2lt, hsift_pq p₁ p₂ hp1 hp2 hne⟩
      have dB : Disjoint B25 Bσ := by
        rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_cfilter'] at h1 h2; linarith
      have uB : B25 ∪ Bσ = B := by
        ext p; simp only [Finset.mem_union, mem_cfilter', B25, Bσ, B]
        constructor
        · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
          · exact ⟨hp, h1, lt_trans h2 hz25_s⟩
          · exact ⟨hp, le_trans hz2_25.le h1, h2⟩
        · rintro ⟨hp, h1, h2⟩
          by_cases h25 : (p : ℝ) < z25
          · exact Or.inl ⟨hp, h1, h25⟩
          · exact Or.inr ⟨hp, le_of_not_gt h25, h2⟩
      rw [e8, e9, Finset.card_product, Finset.card_product, ← mul_add,
        ← Finset.card_union_of_disjoint dB, uB]
    have hω_eq : Ω m = P.card := omega_eq_card_primeFactors_of_squarefree hm_sq
    have hsum_card : Ω m = A.card + B.card + C.card + D.card := hω_eq.trans hP_card
    rw [wu_sum15_eq]
    have hT0Z : (wuTerm3 k1 k2 σ N 0 m : ℤ) = 1 := by exact_mod_cast hT0
    have hT1Z : (wuTerm3 k1 k2 σ N 1 m : ℤ) = if (A.card : ℤ) = 0 then 1 else 0 := by
      by_cases hAz : A.card = 0
      · have h1 : (A.card : ℤ) = 0 := by exact_mod_cast hAz
        rw [if_pos h1]
        exact_mod_cast (by rw [hT1, if_pos hAz])
      · have h1 : (A.card : ℤ) ≠ 0 := by exact_mod_cast hAz
        rw [if_neg h1]
        exact_mod_cast (by rw [hT1, if_neg hAz])
    have hT2345Z : (wuTerm3 k1 k2 σ N 2 m : ℤ) + (wuTerm3 k1 k2 σ N 3 m : ℤ) +
        (wuTerm3 k1 k2 σ N 4 m : ℤ) + (wuTerm3 k1 k2 σ N 5 m : ℤ) =
        (A.card : ℤ) + B.card + C.card := by
      exact_mod_cast hT2345
    have hT26Z : (wuTerm3 k1 k2 σ N 2 m : ℤ) + (wuTerm3 k1 k2 σ N 6 m : ℤ) =
        (A.card : ℤ) + B.card := by
      exact_mod_cast hT26
    have hT7Z : 2 * (wuTerm3 k1 k2 σ N 7 m : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos A.card with h0 | hpos
      · have h0' : 2 * wuTerm3 k1 k2 σ N 7 m = 0 := by rw [hT7, h0]
        have h0Z : 2 * (wuTerm3 k1 k2 σ N 7 m : ℤ) = 0 := by exact_mod_cast h0'
        rw [h0Z, h0]; ring
      · have hcast : ((A.card - 1 : ℕ) : ℤ) = (A.card : ℤ) - 1 := by omega
        have h' : 2 * (wuTerm3 k1 k2 σ N 7 m : ℤ) = (A.card : ℤ) * ((A.card - 1 : ℕ) : ℤ) := by
          exact_mod_cast hT7
        rw [hcast] at h'; exact h'
    have hT89Z : (wuTerm3 k1 k2 σ N 8 m : ℤ) + (wuTerm3 k1 k2 σ N 9 m : ℤ) =
        (A.card : ℤ) * B.card := by
      exact_mod_cast hT89
    by_cases hω2 : Ω m ≤ 2
    · rw [if_pos hω2]
      have hP2 : A.card + B.card + C.card + D.card ≤ 2 := by omega
      exact wu_alg_le2 hT0Z hT1Z hT2345Z hT26Z hT7Z hT89Z
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg D.card) (by exact_mod_cast hP2)
    · rw [if_neg hω2]
      have hP3 : 3 ≤ A.card + B.card + C.card + D.card := by omega
      refine wu_alg_ge3 hT0Z hT1Z hT2345Z hT26Z hT7Z hT89Z
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg D.card) (by exact_mod_cast hP3) ?_
      by_cases hA2 : 2 ≤ A.card
      · left
        refine ⟨by exact_mod_cast hA2, ?_, ?_⟩
        · rcases exists_two_min A hA2 with ⟨q₁, hq₁A, q₂, hq₂A, h12, hminA⟩
          have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁A).1
          have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂A).1
          have hq₂z : (q₂ : ℝ) < z2 := (mem_cfilter'.mp hq₂A).2.2
          have hq₁_gt : z1 ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁A).2.1
          have hq₂_gt_all : ∀ p ∈ P, p ≠ q₁ → p ≠ q₂ → q₂ < p := by
            intro p hp hn1 hn2
            by_cases hpA : p ∈ A
            · rcases hminA p hpA with rfl | rfl | hgt
              · exact absurd rfl hn1
              · exact absurd rfl hn2
              · exact hgt
            · have hp_ge2 : z2 ≤ (p : ℝ) := by
                by_contra hlt
                exact hpA (mem_cfilter'.mpr ⟨hp, hP_ge p hp, lt_of_not_ge hlt⟩)
              have : (q₂ : ℝ) < (p : ℝ) := lt_of_lt_of_le hq₂z hp_ge2
              exact_mod_cast this
          set A' := (A.erase q₁).erase q₂
          have hA'card : A'.card = A.card - 2 := by
            have h2 : q₂ ∈ A.erase q₁ := Finset.mem_erase.mpr ⟨h12.ne', hq₂A⟩
            rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hq₁A]; omega
          set pairs := (A' ×ˢ A').filter (fun xy => xy.1 < xy.2)
          have hinj : pairs.card ≤ wuTerm3 k1 k2 σ N 13 m := by
            refine Finset.card_le_card_of_injOn (fun xy => ((q₁, q₂), xy)) ?_ ?_
            · intro ⟨p₃, p₄⟩ hxy
              rw [Finset.mem_coe] at hxy ⊢
              simp only [pairs, Finset.mem_filter, Finset.mem_product] at hxy
              rcases hxy with ⟨⟨hp3, hp4⟩, h34⟩
              have hp3A : p₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3)
              have hp4A : p₄ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp4)
              have hp3_ne1 : p₃ ≠ q₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp3)
              have hp3_ne2 : p₃ ≠ q₂ := Finset.ne_of_mem_erase hp3
              have hp4_ne1 : p₄ ≠ q₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp4)
              have hp4_ne2 : p₄ ≠ q₂ := Finset.ne_of_mem_erase hp4
              have h23 : q₂ < p₃ := hq₂_gt_all p₃ (mem_cfilter'.mp hp3A).1 hp3_ne1 hp3_ne2
              have hp4_lt : (p₄ : ℝ) < z2 := (mem_cfilter'.mp hp4A).2.2
              have hdvd4 : q₁ * q₂ * p₃ * p₄ ∣ m :=
                mul4_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P
                  (mem_cfilter'.mp hp3A).1 (mem_cfilter'.mp hp4A).1 h12 h23 h34
              have hsift4 : siftGtNat q₂ (m / (q₁ * q₂ * p₃ * p₄)) := by
                intro q hq_pr hqdvd
                have hqP : q ∈ P := Nat.mem_primeFactors.mpr
                  ⟨hq_pr, dvd_trans hqdvd (Nat.div_dvd_of_dvd hdvd4), hm0.ne'⟩
                have hnq1 : q ≠ q₁ := by
                  intro heq; subst heq
                  exact ((dvd_div_iff_of_squarefree hm_sq hdvd4 hq_pr).mp hqdvd).2 ⟨q₂ * p₃ * p₄, by ring⟩
                have hnq2 : q ≠ q₂ := by
                  intro heq; subst heq
                  exact ((dvd_div_iff_of_squarefree hm_sq hdvd4 hq_pr).mp hqdvd).2 ⟨q₁ * p₃ * p₄, by ring⟩
                exact hq₂_gt_all q hqP hnq1 hnq2
              simp only [wuTerm3, mem_cfilter', Finset.mem_product]
              exact ⟨⟨⟨hq₁P, hq₂P⟩, ⟨(mem_cfilter'.mp hp3A).1, (mem_cfilter'.mp hp4A).1⟩⟩,
                hq₁_gt, h12, h23, h34, hp4_lt, hsift4⟩
            · intro x _ y _ hxy; simpa [Prod.ext_iff] using hxy
          have hmul2 : 2 * pairs.card = A'.card * (A'.card - 1) := card_lt_pairs_mul_two A'
          have hmul2Z : ((A'.card * (A'.card - 1) : ℕ) : ℤ) ≤ 2 * (wuTerm3 k1 k2 σ N 13 m : ℤ) := by
            exact_mod_cast (hmul2 ▸ Nat.mul_le_mul_left 2 hinj)
          have hA'Z : (A'.card : ℤ) = (A.card : ℤ) - 2 := by rw [hA'card]; omega
          rcases Nat.eq_zero_or_pos A'.card with h0 | hpos
          · rw [h0] at hA'Z hmul2Z
            have : (A.card : ℤ) - 2 = 0 := hA'Z.symm
            rw [this]
            simpa using hmul2Z
          · have hcast : ((A'.card - 1 : ℕ) : ℤ) = (A'.card : ℤ) - 1 := by omega
            push_cast at hmul2Z
            rw [hcast, hA'Z] at hmul2Z
            simpa [sub_sub] using hmul2Z
        · rcases exists_two_min A hA2 with ⟨q₁, hq₁A, q₂, hq₂A, h12, hminA⟩
          have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁A).1
          have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂A).1
          have hq₂z : (q₂ : ℝ) < z2 := (mem_cfilter'.mp hq₂A).2.2
          have hq₁_gt : z1 ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁A).2.1
          have hq₂_gt_all : ∀ p ∈ P, p ≠ q₁ → p ≠ q₂ → q₂ < p := by
            intro p hp hn1 hn2
            by_cases hpA : p ∈ A
            · rcases hminA p hpA with rfl | rfl | hgt
              · exact absurd rfl hn1
              · exact absurd rfl hn2
              · exact hgt
            · have hp_ge2 : z2 ≤ (p : ℝ) := by
                by_contra hlt
                exact hpA (mem_cfilter'.mpr ⟨hp, hP_ge p hp, lt_of_not_ge hlt⟩)
              have : (q₂ : ℝ) < (p : ℝ) := lt_of_lt_of_le hq₂z hp_ge2
              exact_mod_cast this
          set A' := (A.erase q₁).erase q₂
          have hA'card : A'.card = A.card - 2 := by
            have h2 : q₂ ∈ A.erase q₁ := Finset.mem_erase.mpr ⟨h12.ne', hq₂A⟩
            rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hq₁A]; omega
          have hinj : (A' ×ˢ B).card ≤ wuTerm3 k1 k2 σ N 14 m := by
            refine Finset.card_le_card_of_injOn (fun xy => ((q₁, q₂), xy)) ?_ ?_
            · intro ⟨p₃, p₄⟩ hxy
              rw [Finset.mem_coe] at hxy ⊢
              simp only [Finset.mem_product] at hxy
              rcases hxy with ⟨hp3, hp4⟩
              have hp3A : p₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3)
              have hp3_ne1 : p₃ ≠ q₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp3)
              have hp3_ne2 : p₃ ≠ q₂ := Finset.ne_of_mem_erase hp3
              have h23 : q₂ < p₃ := hq₂_gt_all p₃ (mem_cfilter'.mp hp3A).1 hp3_ne1 hp3_ne2
              have hp3_lt : (p₃ : ℝ) < z2 := (mem_cfilter'.mp hp3A).2.2
              have hp4_ge : z2 ≤ (p₄ : ℝ) := (mem_cfilter'.mp hp4).2.1
              have hp4_lt : (p₄ : ℝ) < zs := (mem_cfilter'.mp hp4).2.2
              have h34 : p₃ < p₄ := by exact_mod_cast lt_of_lt_of_le hp3_lt hp4_ge
              have hdvd4 : q₁ * q₂ * p₃ * p₄ ∣ m :=
                mul4_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P
                  (mem_cfilter'.mp hp3A).1 (mem_cfilter'.mp hp4).1 h12 h23 h34
              have hsift4 : siftGtNat q₂ (m / (q₁ * q₂ * p₃ * p₄)) := by
                intro q hq_pr hqdvd
                have hqP : q ∈ P := Nat.mem_primeFactors.mpr
                  ⟨hq_pr, dvd_trans hqdvd (Nat.div_dvd_of_dvd hdvd4), hm0.ne'⟩
                have hnq1 : q ≠ q₁ := by
                  intro heq; subst heq
                  exact ((dvd_div_iff_of_squarefree hm_sq hdvd4 hq_pr).mp hqdvd).2 ⟨q₂ * p₃ * p₄, by ring⟩
                have hnq2 : q ≠ q₂ := by
                  intro heq; subst heq
                  exact ((dvd_div_iff_of_squarefree hm_sq hdvd4 hq_pr).mp hqdvd).2 ⟨q₁ * p₃ * p₄, by ring⟩
                exact hq₂_gt_all q hqP hnq1 hnq2
              simp only [wuTerm3, mem_cfilter', Finset.mem_product]
              exact ⟨⟨⟨hq₁P, hq₂P⟩, ⟨(mem_cfilter'.mp hp3A).1, (mem_cfilter'.mp hp4).1⟩⟩,
                hq₁_gt, h12, h23, hp3_lt, hp4_ge, hp4_lt, hsift4⟩
            · intro x _ y _ hxy; simpa [Prod.ext_iff] using hxy
          rw [Finset.card_product] at hinj
          have hA'Z : (A'.card : ℤ) = (A.card : ℤ) - 2 := by rw [hA'card]; omega
          rw [← hA'Z]
          exact_mod_cast hinj
      · right
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_not_ge hA2)) with hA1 | hA0
        · left
          refine ⟨by exact_mod_cast hA1, ?_⟩
          by_cases hBC : 1 ≤ B.card + C.card
          · left; exact_mod_cast hBC
          · right
            have hB0 : B.card = 0 := by omega
            have hC0 : C.card = 0 := by omega
            have hD2 : 2 ≤ D.card := by omega
            obtain ⟨q₁, hq₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            rcases exists_two_min D hD2 with ⟨q₂, hq₂D, q₃, hq₃D, h23, hminD⟩
            have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁A).1
            have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂D).1
            have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
            have hq₁_ge : z1 ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁A).2.1
            have hq₁_lt : (q₁ : ℝ) < z2 := (mem_cfilter'.mp hq₁A).2.2
            have hq₂_ge : z13 ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂D).2
            have hq₁_lt13 : (q₁ : ℝ) < z13 := lt_trans hq₁_lt (lt_trans hz2_s hzs_13)
            have h12 : q₁ < q₂ := by exact_mod_cast lt_of_lt_of_le hq₁_lt13 hq₂_ge
            have hprod_le : q₁ * q₂ * q₃ ≤ m := by
              have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl <;> assumption
              have hle := prod_le_of_subset_primeFactors hm0 hsub
              have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
              rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
              simpa [mul_assoc] using hle
            have h122_lt : q₁ * q₂ ^ 2 < N := by
              calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                _ ≤ m := hprod_le
                _ < N := hmN
            exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
              simp only [wuTerm3, mem_cfilter', Finset.mem_product]
              refine ⟨⟨hq₁P, hq₂P⟩, hq₁_ge, hq₁_lt13, hq₂_ge, h122_lt, ?_⟩
              intro q hq_pr hqdvd
              have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
              have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
              have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
              have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
              have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
              have hqD : q ∈ D := by
                rw [hP_eq] at hqP
                simp only [Finset.mem_union] at hqP
                rcases hqP with ((hqA | hqB) | hqC) | hqD
                · have hA_eq : A = {q₁} :=
                    Finset.card_eq_one.mp hA1 |> fun ⟨x, hx⟩ => by
                      rw [hx] at hq₁A ⊢; rw [Finset.mem_singleton.mp hq₁A]
                  rw [hA_eq, Finset.mem_singleton] at hqA; exact absurd hqA hnq1
                · rw [Finset.card_eq_zero.mp hB0] at hqB; exact absurd hqB (Finset.notMem_empty q)
                · rw [Finset.card_eq_zero.mp hC0] at hqC; exact absurd hqC (Finset.notMem_empty q)
                · exact hqD
              rcases hminD q hqD with rfl | rfl | hgt
              · exact absurd rfl hnq2
              · exact h23
              · exact lt_trans h23 hgt⟩
        · right
          have hAe : A.card = 0 := by omega
          refine ⟨by exact_mod_cast hAe, ?_⟩
          by_cases hB2 : 2 ≤ B.card
          · left; exact_mod_cast hB2
          · right
            by_cases hB1 : B.card = 1
            · left
              refine ⟨by exact_mod_cast hB1, ?_⟩
              by_cases hC2 : 2 ≤ C.card
              · left; exact_mod_cast hC2
              · right
                obtain ⟨q₁, hq₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
                have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁B).1
                have hq₁_ge : z2 ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁B).2.1
                have hq₁_lt : (q₁ : ℝ) < zs := (mem_cfilter'.mp hq₁B).2.2
                by_cases hC1 : C.card = 1
                · left
                  refine ⟨by exact_mod_cast hC1, ?_⟩
                  have hD1 : 1 ≤ D.card := by omega
                  obtain ⟨q₂, hq₂C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
                  obtain ⟨q₃, hq₃D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
                  have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂C).1
                  have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
                  have hq₂_ge : zs ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂C).2.1
                  have hq₂_lt : (q₂ : ℝ) < z13 := (mem_cfilter'.mp hq₂C).2.2
                  have hq₃_ge : z13 ≤ (q₃ : ℝ) := (mem_cfilter'.mp hq₃D).2
                  have h12 : q₁ < q₂ := by exact_mod_cast lt_of_lt_of_le hq₁_lt hq₂_ge
                  have h23 : q₂ < q₃ := by exact_mod_cast lt_of_lt_of_le hq₂_lt hq₃_ge
                  have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                    have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl | rfl <;> assumption
                    have hle := prod_le_of_subset_primeFactors hm0 hsub
                    have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                    rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                    simpa [mul_assoc] using hle
                  have h122_lt : q₁ * q₂ ^ 2 < N := by
                    calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                      _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                      _ ≤ m := hprod_le
                      _ < N := hmN
                  exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                    simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                    refine ⟨⟨hq₁P, hq₂P⟩, hq₁_ge, hq₁_lt, hq₂_ge, h122_lt, ?_⟩
                    intro q hq_pr hqdvd
                    have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
                    have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
                    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
                    have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
                    have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
                    have hqD : q ∈ D := by
                      rw [hP_eq] at hqP
                      simp only [Finset.mem_union] at hqP
                      rcases hqP with ((hqA | hqB) | hqC) | hqD
                      · rw [Finset.card_eq_zero.mp hAe] at hqA; exact absurd hqA (Finset.notMem_empty q)
                      · have hB_eq : B = {q₁} :=
                          Finset.card_eq_one.mp hB1 |> fun ⟨x, hx⟩ => by
                            rw [hx] at hq₁B ⊢; rw [Finset.mem_singleton.mp hq₁B]
                        rw [hB_eq, Finset.mem_singleton] at hqB; exact absurd hqB hnq1
                      · have hC_eq : C = {q₂} :=
                          Finset.card_eq_one.mp hC1 |> fun ⟨x, hx⟩ => by
                            rw [hx] at hq₂C ⊢; rw [Finset.mem_singleton.mp hq₂C]
                        rw [hC_eq, Finset.mem_singleton] at hqC; exact absurd hqC hnq2
                      · exact hqD
                    have hq_ge : z13 ≤ (q : ℝ) := (mem_cfilter'.mp hqD).2
                    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
                    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) :=
                      by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₁P).pos
                    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) :=
                      by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₂P).pos
                    have hprod12_ge : z13 ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
                      have hk2sR : (1 : ℝ) / 3 ≤ (k2 : ℝ) + (σ : ℝ) := by
                        have h := Rat.cast_le (K := ℝ).mpr hk2s
                        push_cast at h
                        exact h
                      have hpow : z13 ≤ z2 * zs := by
                        dsimp [z13, z2, zs]
                        rw [← Real.rpow_add hNpos]
                        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) hk2sR
                      exact le_trans hpow (mul_le_mul hq₁_ge hq₂_ge (by positivity) (by positivity))
                    have hsqrt_le : Real.sqrt ((N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) ≤ z13 := by
                      rw [Real.sqrt_le_left (by positivity)]
                      rw [div_le_iff₀ (mul_pos hq₁_pos hq₂_pos)]
                      have hcube : z13 ^ 2 * z13 = (N : ℝ) := by
                        dsimp [z13]
                        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
                        norm_num
                      calc (N : ℝ) = z13 ^ 2 * z13 := hcube.symm
                        _ ≤ z13 ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ)) :=
                            mul_le_mul_of_nonneg_left hprod12_ge (sq_nonneg _)
                    exact le_trans hsqrt_le hq_ge⟩
                · right
                  have hC0 : C.card = 0 := by omega
                  refine ⟨by exact_mod_cast hC0, ?_, ?_⟩
                  · have hD2 : 2 ≤ D.card := by omega
                    rcases exists_two_min D hD2 with ⟨q₂, hq₂D, q₃, hq₃D, h23, hminD⟩
                    have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂D).1
                    have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
                    have hq₂_ge : z13 ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂D).2
                    have hq₁_lt13 : (q₁ : ℝ) < z13 := lt_trans hq₁_lt hzs_13
                    have h12 : q₁ < q₂ := by exact_mod_cast lt_of_lt_of_le hq₁_lt13 hq₂_ge
                    have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                      have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl | rfl <;> assumption
                      have hle := prod_le_of_subset_primeFactors hm0 hsub
                      have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                      rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                      simpa [mul_assoc] using hle
                    have h122_lt : q₁ * q₂ ^ 2 < N := by
                      calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                        _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                        _ ≤ m := hprod_le
                        _ < N := hmN
                    exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                      simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                      refine ⟨⟨hq₁P, hq₂P⟩, le_trans hz12.le hq₁_ge, hq₁_lt13, hq₂_ge, h122_lt, ?_⟩
                      intro q hq_pr hqdvd
                      have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
                      have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
                      have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
                      have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
                      have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
                      have hqD : q ∈ D := by
                        rw [hP_eq] at hqP
                        simp only [Finset.mem_union] at hqP
                        rcases hqP with ((hqA | hqB) | hqC) | hqD
                        · rw [Finset.card_eq_zero.mp hAe] at hqA; exact absurd hqA (Finset.notMem_empty q)
                        · have hB_eq : B = {q₁} :=
                            Finset.card_eq_one.mp hB1 |> fun ⟨x, hx⟩ => by
                              rw [hx] at hq₁B ⊢; rw [Finset.mem_singleton.mp hq₁B]
                          rw [hB_eq, Finset.mem_singleton] at hqB; exact absurd hqB hnq1
                        · rw [Finset.card_eq_zero.mp hC0] at hqC; exact absurd hqC (Finset.notMem_empty q)
                        · exact hqD
                      rcases hminD q hqD with rfl | rfl | hgt
                      · exact absurd rfl hnq2
                      · exact h23
                      · exact lt_trans h23 hgt⟩
                  · have hD2 : 2 ≤ D.card := by omega
                    rcases exists_two_min D hD2 with ⟨q₂, hq₂D, q₃, hq₃D, h23, _⟩
                    have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂D).1
                    have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
                    have hq₂_ge : z13 ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂D).2
                    have hq₁_lt13 : (q₁ : ℝ) < z13 := lt_trans hq₁_lt hzs_13
                    have h12 : q₁ < q₂ := by exact_mod_cast lt_of_lt_of_le hq₁_lt13 hq₂_ge
                    have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                      have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl | rfl <;> assumption
                      have hle := prod_le_of_subset_primeFactors hm0 hsub
                      have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                      rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                      simpa [mul_assoc] using hle
                    have h122_lt : q₁ * q₂ ^ 2 < N := by
                      calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                        _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                        _ ≤ m := hprod_le
                        _ < N := hmN
                    exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                      simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                      refine ⟨⟨hq₁P, hq₂P⟩, hq₁_ge, hq₁_lt, le_trans hzs_13.le hq₂_ge, h122_lt, ?_⟩
                      intro q hq_pr hqdvd
                      have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
                      have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
                      have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
                      have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
                      have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
                      have hqD : q ∈ D := by
                        rw [hP_eq] at hqP
                        simp only [Finset.mem_union] at hqP
                        rcases hqP with ((hqA | hqB) | hqC) | hqD
                        · rw [Finset.card_eq_zero.mp hAe] at hqA; exact absurd hqA (Finset.notMem_empty q)
                        · have hB_eq : B = {q₁} :=
                            Finset.card_eq_one.mp hB1 |> fun ⟨x, hx⟩ => by
                              rw [hx] at hq₁B ⊢; rw [Finset.mem_singleton.mp hq₁B]
                          rw [hB_eq, Finset.mem_singleton] at hqB; exact absurd hqB hnq1
                        · rw [Finset.card_eq_zero.mp hC0] at hqC; exact absurd hqC (Finset.notMem_empty q)
                        · exact hqD
                      have hq_ge : z13 ≤ (q : ℝ) := (mem_cfilter'.mp hqD).2
                      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
                      have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) :=
                        by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₁P).pos
                      have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) :=
                        by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₂P).pos
                      have hprod12_ge : z13 ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
                        have hk2sR : (1 : ℝ) / 3 ≤ (k2 : ℝ) + (σ : ℝ) := by
                          have h := Rat.cast_le (K := ℝ).mpr hk2s
                          push_cast at h
                          exact h
                        have hpow : z13 ≤ z2 * zs := by
                          dsimp [z13, z2, zs]
                          rw [← Real.rpow_add hNpos]
                          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) hk2sR
                        exact le_trans hpow
                          (mul_le_mul hq₁_ge (le_trans hzs_13.le hq₂_ge) (by positivity) (by positivity))
                      have hsqrt_le : Real.sqrt ((N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) ≤ z13 := by
                        rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (mul_pos hq₁_pos hq₂_pos)]
                        have hcube : z13 ^ 2 * z13 = (N : ℝ) := by
                          dsimp [z13]
                          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
                          norm_num
                        calc (N : ℝ) = z13 ^ 2 * z13 := hcube.symm
                          _ ≤ z13 ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ)) :=
                              mul_le_mul_of_nonneg_left hprod12_ge (sq_nonneg _)
                      exact le_trans hsqrt_le hq_ge⟩
            · right
              have hB0 : B.card = 0 := by omega
              refine ⟨by exact_mod_cast hB0, ?_⟩
              by_cases hC2 : 2 ≤ C.card
              · left
                refine ⟨by exact_mod_cast hC2, ?_⟩
                rcases exists_two_min P (by omega) with ⟨q₁, hq₁P, q₂, hq₂P, h12, hminP⟩
                have hcard'' : 1 ≤ ((P.erase q₁).erase q₂).card := by
                  have hq₂' : q₂ ∈ P.erase q₁ := Finset.mem_erase.mpr ⟨h12.ne', hq₂P⟩
                  rw [Finset.card_erase_of_mem hq₂', Finset.card_erase_of_mem hq₁P]; omega
                obtain ⟨q₃, hq₃''⟩ := Finset.card_pos.mp hcard''
                have hq₃' : q₃ ∈ P.erase q₁ := Finset.mem_of_mem_erase hq₃''
                have hq₃P : q₃ ∈ P := Finset.mem_of_mem_erase hq₃'
                have h23 : q₂ < q₃ := by
                  rcases hminP q₃ hq₃P with rfl | rfl | hgt
                  · exact absurd rfl (Finset.ne_of_mem_erase hq₃')
                  · exact absurd rfl (Finset.ne_of_mem_erase hq₃'')
                  · exact hgt
                have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                  have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl <;> assumption
                  have hle := prod_le_of_subset_primeFactors hm0 hsub
                  have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                  rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                  simpa [mul_assoc] using hle
                have h122_lt : q₁ * q₂ ^ 2 < N := by
                  calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                    _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                    _ ≤ m := hprod_le
                    _ < N := hmN
                have hq₁_zs : zs ≤ (q₁ : ℝ) := by
                  rw [hP_eq] at hq₁P; simp only [Finset.mem_union] at hq₁P
                  rcases hq₁P with ((hqA | hqB) | hqC) | hqD
                  · rw [Finset.card_eq_zero.mp hAe] at hqA; exact absurd hqA (Finset.notMem_empty q₁)
                  · rw [Finset.card_eq_zero.mp hB0] at hqB; exact absurd hqB (Finset.notMem_empty q₁)
                  · exact (mem_cfilter'.mp hqC).2.1
                  · exact le_trans hzs_13.le (mem_cfilter'.mp hqD).2
                exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                  simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                  refine ⟨⟨hq₁P, hq₂P⟩, hq₁_zs, h12, h122_lt, ?_⟩
                  intro q hq_pr hqdvd
                  have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
                  have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
                  have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
                  have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
                  have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
                  rcases hminP q hqP with rfl | rfl | hgt
                  · exact absurd rfl hnq1
                  · exact absurd rfl hnq2
                  · exact hgt⟩
              · by_cases hC1 : C.card = 1
                · right
                  have hD2 : 2 ≤ D.card := by omega
                  obtain ⟨q₁, hq₁C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
                  rcases exists_two_min D hD2 with ⟨q₂, hq₂D, q₃, hq₃D, h23, hminD⟩
                  have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁C).1
                  have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂D).1
                  have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
                  have hq₁_ge : zs ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁C).2.1
                  have hq₁_lt : (q₁ : ℝ) < z13 := (mem_cfilter'.mp hq₁C).2.2
                  have hq₂_ge : z13 ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂D).2
                  have h12 : q₁ < q₂ := by exact_mod_cast lt_of_lt_of_le hq₁_lt hq₂_ge
                  have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                    have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl | rfl <;> assumption
                    have hle := prod_le_of_subset_primeFactors hm0 hsub
                    have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                    rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                    simpa [mul_assoc] using hle
                  have h122_lt : q₁ * q₂ ^ 2 < N := by
                    calc q₁ * q₂ ^ 2 = q₁ * q₂ * q₂ := by ring
                      _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) h23.le
                      _ ≤ m := hprod_le
                      _ < N := hmN
                  have hall_gt : siftGtNat q₂ (m / (q₁ * q₂)) := by
                    intro q hq_pr hqdvd
                    have hd12 : q₁ * q₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0.ne' hq₁P hq₂P h12.ne
                    have hqm := (dvd_div_iff_of_squarefree hm_sq hd12 hq_pr).mp hqdvd
                    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, hqm.1, hm0.ne'⟩
                    have hnq1 : q ≠ q₁ := fun heq => hqm.2 (heq ▸ dvd_mul_right q₁ q₂)
                    have hnq2 : q ≠ q₂ := fun heq => hqm.2 (heq ▸ dvd_mul_left q₂ q₁)
                    have hqD : q ∈ D := by
                      rw [hP_eq] at hqP; simp only [Finset.mem_union] at hqP
                      rcases hqP with ((hqA | hqB) | hqC) | hqD
                      · rw [Finset.card_eq_zero.mp hAe] at hqA; exact absurd hqA (Finset.notMem_empty q)
                      · rw [Finset.card_eq_zero.mp hB0] at hqB; exact absurd hqB (Finset.notMem_empty q)
                      · have hC_eq : C = {q₁} :=
                          Finset.card_eq_one.mp hC1 |> fun ⟨x, hx⟩ => by
                            rw [hx] at hq₁C ⊢; rw [Finset.mem_singleton.mp hq₁C]
                        rw [hC_eq, Finset.mem_singleton] at hqC; exact absurd hqC hnq1
                      · exact hqD
                    rcases hminD q hqD with rfl | rfl | hgt
                    · exact absurd rfl hnq2
                    · exact h23
                    · exact lt_trans h23 hgt
                  refine ⟨by exact_mod_cast hC1, ?_, ?_⟩
                  · exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                      simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                      exact ⟨⟨hq₁P, hq₂P⟩, hq₁_ge, h12, h122_lt, hall_gt⟩⟩
                  · exact_mod_cast Finset.card_pos.mpr ⟨(q₁, q₂), by
                      simp only [wuTerm3, mem_cfilter', Finset.mem_product]
                      exact ⟨⟨hq₁P, hq₂P⟩, le_trans hz1_s.le hq₁_ge, hq₁_lt, hq₂_ge, h122_lt, hall_gt⟩⟩
                · exfalso
                  have hD3 : 3 ≤ D.card := by omega
                  rcases exists_three_distinct D hD3 with ⟨q₁, hq₁D, q₂, hq₂D, q₃, hq₃D, h12, h23⟩
                  have hq₁P : q₁ ∈ P := (mem_cfilter'.mp hq₁D).1
                  have hq₂P : q₂ ∈ P := (mem_cfilter'.mp hq₂D).1
                  have hq₃P : q₃ ∈ P := (mem_cfilter'.mp hq₃D).1
                  have hq₁_ge : z13 ≤ (q₁ : ℝ) := (mem_cfilter'.mp hq₁D).2
                  have hq₂_ge : z13 ≤ (q₂ : ℝ) := (mem_cfilter'.mp hq₂D).2
                  have hq₃_ge : z13 ≤ (q₃ : ℝ) := (mem_cfilter'.mp hq₃D).2
                  have hprod_le : q₁ * q₂ * q₃ ≤ m := by
                    have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P := by
                      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl | rfl <;> assumption
                    have hle := prod_le_of_subset_primeFactors hm0 hsub
                    have hnot1 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp; omega
                    rw [Finset.prod_insert hnot1, Finset.prod_pair (by omega : q₂ ≠ q₃)] at hle
                    simpa [mul_assoc] using hle
                  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
                  have hcube : (N : ℝ) = z13 * z13 * z13 := by
                    dsimp [z13]
                    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
                    norm_num
                  have hgeN : (N : ℝ) ≤ ((q₁ * q₂ * q₃ : ℕ) : ℝ) := by
                    push_cast
                    rw [hcube]
                    exact mul_le_mul (mul_le_mul hq₁_ge hq₂_ge (by positivity) (by positivity))
                      hq₃_ge (by positivity) (by positivity)
                  have hltN : ((q₁ * q₂ * q₃ : ℕ) : ℝ) < (N : ℝ) := by
                    exact_mod_cast lt_of_le_of_lt hprod_le hmN
                  linarith
  · -- Case `¬ siftGe (N^k1) m`
    by_cases hω2 : Ω m ≤ 2
    · rw [if_pos hω2]
      exact le_trans (wu_signed_sum_unsifted hN hm_sq.ne_zero hAdm hsift) (by norm_num)
    · rw [if_neg hω2]
      exact wu_signed_sum_unsifted hN hm_sq.ne_zero hAdm hsift

private lemma wuTerm3_nonzero_sifted {k1 k2 σ : ℚ} {N m : ℕ} (hN : 4 ≤ N)
    (hm1 : 1 ≤ m) (hmN : m < N) (hAdm : Wu3Admissible k1 k2 σ)
    (i : Fin 15) (hi : wuTerm3 k1 k2 σ N i m ≠ 0) :
    siftGe ((N : ℝ) ^ (k1 : ℝ)) m := by
  rcases hAdm with ⟨hk1_lo, hk1_hi, hk12, hk2_25, h25_s, hs_13, _⟩
  have hN1 : 1 < N := by omega
  have hm0 : m ≠ 0 := by omega
  have h_one_prime : ∀ p : ℕ, p ∈ m.primeFactors → ((N : ℝ) ^ (k1 : ℝ)) ≤ (p : ℝ) →
      siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p) → siftGe ((N : ℝ) ^ (k1 : ℝ)) m := by
    intro p hp hpz hs q hq_pr hqm
    by_cases hqp : q = p
    · exact hqp ▸ hpz
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
      have hnqp : ¬ q ∣ p := fun h => hqp ((Nat.dvd_prime hp_pr).mp h |>.resolve_left hq_pr.ne_one)
      have hqd : q ∣ m / p := (hq_pr.dvd_mul.mp (hm_eq ▸ hqm)).resolve_left hnqp
      exact hs q hq_pr hqd
  have h_two_primes_ge : ∀ p₁ p₂ : ℕ, p₁ ∈ m.primeFactors → p₂ ∈ m.primeFactors → p₁ ≠ p₂ →
      ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₁ : ℝ) → ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₂ : ℝ) →
      siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / (p₁ * p₂)) → siftGe ((N : ℝ) ^ (k1 : ℝ)) m := by
    intro p₁ p₂ hp1 hp2 hne h1z h2z hs q hq_pr hqm
    by_cases hq1 : q = p₁
    · exact hq1 ▸ h1z
    · by_cases hq2 : q = p₂
      · exact hq2 ▸ h2z
      · have hd12 : p₁ * p₂ ∣ m := mul2_dvd_of_mem_primeFactors hm0 hp1 hp2 hne
        have hm_eq : m = (p₁ * p₂) * (m / (p₁ * p₂)) := (Nat.mul_div_cancel' hd12).symm
        have hnd : ¬ q ∣ p₁ * p₂ := dvd_prime_neq hq_pr
          (Nat.prime_of_mem_primeFactors hp1) (Nat.prime_of_mem_primeFactors hp2) hq1 hq2
        exact hs q hq_pr ((hq_pr.dvd_mul.mp (hm_eq ▸ hqm)).resolve_left hnd)
  have h_two_primes_gt : ∀ p₁ p₂ : ℕ, p₁ ∈ m.primeFactors → p₂ ∈ m.primeFactors → p₁ < p₂ →
      ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₁ : ℝ) →
      siftGtNat p₂ (m / (p₁ * p₂)) → siftGe ((N : ℝ) ^ (k1 : ℝ)) m := by
    intro p₁ p₂ hp1 hp2 h12 h1z hs q hq_pr hqm
    have h2z : ((N : ℝ) ^ (k1 : ℝ)) ≤ (p₂ : ℝ) := le_trans h1z (by exact_mod_cast h12.le)
    refine h_two_primes_ge p₁ p₂ hp1 hp2 h12.ne h1z h2z ?_ q hq_pr hqm
    intro r hr hrd
    exact le_trans h2z (by exact_mod_cast (hs r hr hrd).le)
  have h_four_primes_gt : ∀ q₁ q₂ q₃ q₄ : ℕ, q₁ ∈ m.primeFactors → q₂ ∈ m.primeFactors →
      q₃ ∈ m.primeFactors → q₄ ∈ m.primeFactors → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      ((N : ℝ) ^ (k1 : ℝ)) ≤ (q₁ : ℝ) → siftGtNat q₂ (m / (q₁ * q₂ * q₃ * q₄)) →
      siftGe ((N : ℝ) ^ (k1 : ℝ)) m := by
    intro q1 q2 q3 q4 h1 h2 h3 h4 h12 h23 h34 h1z hs q hq_pr hqm
    have h2z : ((N : ℝ) ^ (k1 : ℝ)) ≤ (q2 : ℝ) := le_trans h1z (by exact_mod_cast h12.le)
    have h3z : ((N : ℝ) ^ (k1 : ℝ)) ≤ (q3 : ℝ) := le_trans h2z (by exact_mod_cast h23.le)
    have h4z : ((N : ℝ) ^ (k1 : ℝ)) ≤ (q4 : ℝ) := le_trans h3z (by exact_mod_cast h34.le)
    by_cases hq1 : q = q1; · exact hq1 ▸ h1z
    by_cases hq2 : q = q2; · exact hq2 ▸ h2z
    by_cases hq3 : q = q3; · exact hq3 ▸ h3z
    by_cases hq4 : q = q4; · exact hq4 ▸ h4z
    have hdvd4 : q1 * q2 * q3 * q4 ∣ m :=
      mul4_dvd_of_mem_primeFactors hm0 h1 h2 h3 h4 h12 h23 h34
    have hm_eq : m = (q1 * q2 * q3 * q4) * (m / (q1 * q2 * q3 * q4)) := (Nat.mul_div_cancel' hdvd4).symm
    have hnd := dvd_prime_quad_neq hq_pr (Nat.prime_of_mem_primeFactors h1)
      (Nat.prime_of_mem_primeFactors h2) (Nat.prime_of_mem_primeFactors h3)
      (Nat.prime_of_mem_primeFactors h4) hq1 hq2 hq3 hq4
    have hqd : q ∣ m / (q1 * q2 * q3 * q4) := (hq_pr.dvd_mul.mp (hm_eq ▸ hqm)).resolve_left hnd
    exact le_trans h2z (by exact_mod_cast (hs q hq_pr hqd).le)
  fin_cases i
  · -- 0
    simp only [wuTerm3] at hi
    by_contra hns
    split_ifs at hi with h
    · exact absurd h hns
    · exact hi rfl
  · -- 1
    simp only [wuTerm3] at hi
    by_contra hns
    have hns2 : ¬ siftGe ((N : ℝ) ^ (k2 : ℝ)) m := fun h =>
      hns (siftGe_mono (rpow_mono_exp hN1 (qcast_lt hk12)).le h)
    rw [if_neg hns2] at hi; exact hi rfl
  · -- 2
    simp only [wuTerm3] at hi
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter'] at hp
    exact h_one_prime p hp.1 hp.2.1 hp.2.2.2
  · -- 3
    simp only [wuTerm3] at hi
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter'] at hp
    have hltq : (k1 : ℝ) < 25 / 128 := by simpa using qcast_lt (lt_trans hk12 hk2_25)
    exact h_one_prime p hp.1 (le_trans (rpow_mono_exp hN1 hltq).le hp.2.1) hp.2.2.2
  · -- 4
    simp only [wuTerm3] at hi
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter'] at hp
    have hltq : (k1 : ℝ) < 1 / 4 := by
      simpa using qcast_lt (lt_trans (lt_trans hk12 hk2_25) (by norm_num : (25 : ℚ) / 128 < 1 / 4))
    exact h_one_prime p hp.1 (le_trans (rpow_mono_exp hN1 hltq).le hp.2.1) hp.2.2.2
  · -- 5
    simp only [wuTerm3] at hi
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter'] at hp
    have hltq : (k1 : ℝ) < 57 / 224 := by
      simpa using qcast_lt (lt_trans (lt_trans hk12 hk2_25) (by norm_num : (25 : ℚ) / 128 < 57 / 224))
    exact h_one_prime p hp.1 (le_trans (rpow_mono_exp hN1 hltq).le hp.2.1) hp.2.2.2
  · -- 6
    simp only [wuTerm3] at hi
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter'] at hp
    have hltq : (k1 : ℝ) < 25 / 128 := by simpa using qcast_lt (lt_trans hk12 hk2_25)
    exact h_one_prime p hp.1 (le_trans (rpow_mono_exp hN1 hltq).le hp.2.1) hp.2.2.2
  · -- 7
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    exact h_two_primes_ge p1 p2 hp.1.1 hp.1.2 hp.2.2.1.ne hp.2.1
      (le_trans hp.2.1 (by exact_mod_cast hp.2.2.1.le)) hp.2.2.2.2
  · -- 8
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    have h12 := rpow_mono_exp hN1 (qcast_lt hk12)
    have hne : p1 ≠ p2 := fun h => by subst h; linarith
    exact h_two_primes_ge p1 p2 hp.1.1 hp.1.2 hne hp.2.1 (le_trans h12.le hp.2.2.2.1) hp.2.2.2.2.2
  · -- 9
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    have h12 := rpow_mono_exp hN1 (qcast_lt hk12)
    have h225 := rpow_mono_exp hN1 (by simpa using qcast_lt hk2_25)
    have hne : p1 ≠ p2 := fun h => by subst h; linarith
    exact h_two_primes_ge p1 p2 hp.1.1 hp.1.2 hne hp.2.1 (le_trans (lt_trans h12 h225).le hp.2.2.2.1) hp.2.2.2.2.2
  · -- 10
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    have h1s := (rpow_mono_exp hN1 (qcast_lt (lt_trans hk12 (lt_trans hk2_25 h25_s)))).le
    exact h_two_primes_gt p1 p2 hp.1.1 hp.1.2 hp.2.2.1 (le_trans h1s hp.2.1) hp.2.2.2.2
  · -- 11
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    have h12 : p1 < p2 := by exact_mod_cast lt_of_lt_of_le hp.2.2.1 hp.2.2.2.1
    exact h_two_primes_gt p1 p2 hp.1.1 hp.1.2 h12 hp.2.1 hp.2.2.2.2.2
  · -- 12: uses `(1 - σ) / 4 > 1 / 6 ≥ k1` so `sqrt(N / (p1 * p2)) ≥ N^k1`
    simp only [wuTerm3] at hi
    obtain ⟨⟨p1, p2⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1m, hp2m⟩, hp1_ge, hp1_lt, hp2_ge, h122_lt, hs_sqrt⟩
    have h12 := (rpow_mono_exp hN1 (qcast_lt hk12)).le
    have h2s := (rpow_mono_exp hN1 (qcast_lt (lt_trans hk2_25 h25_s))).le
    have hne : p1 ≠ p2 := fun h => by subst h; linarith
    have hp1_k1 : ((N : ℝ) ^ (k1 : ℝ)) ≤ (p1 : ℝ) := le_trans h12 hp1_ge
    have hp2_k1 : ((N : ℝ) ^ (k1 : ℝ)) ≤ (p2 : ℝ) := le_trans h12 (le_trans h2s hp2_ge)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp1m).pos
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp2m).pos
    have h122_R : ((p1 : ℝ) * (p2 : ℝ)) ^ 2 < (N : ℝ) ^ ((1 : ℝ) + (σ : ℝ)) := by
      have hmul : (p1 : ℝ) * (p2 : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast h122_lt
      have hsq : ((p1 : ℝ) * (p2 : ℝ)) ^ 2 = (p1 : ℝ) * ((p1 : ℝ) * (p2 : ℝ) ^ 2) := by ring
      rw [hsq, Real.rpow_add hNpos, Real.rpow_one, mul_comm (N : ℝ)]
      exact mul_lt_mul' hp1_lt.le hmul (by positivity) (by positivity)
    have h12_bound : ((N : ℝ) ^ (k1 : ℝ)) ^ 2 ≤ (N : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hexp : 4 * (k1 : ℝ) + (1 + (σ : ℝ)) ≤ 2 := by
        have : 4 * (k1 : ℝ) + (σ : ℝ) ≤ 4 * ((1 : ℝ) / 6) + (1 : ℝ) / 3 := by
          have hk1R : (k1 : ℝ) ≤ 1 / 6 := by simpa using qcast_le hk1_hi
          have hsR : (σ : ℝ) < 1 / 3 := by simpa using qcast_lt hs_13
          linarith
        linarith
      have hpow_le : ((N : ℝ) ^ (k1 : ℝ)) ^ 4 * ((N : ℝ) ^ (1 + (σ : ℝ))) ≤ (N : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        have hN2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by norm_cast
        rw [← hN2]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) (by push_cast; linarith)
      have hp_le : ((N : ℝ) ^ (k1 : ℝ)) ^ 4 * ((p1 : ℝ) * (p2 : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left h122_R.le (pow_nonneg (by positivity) 4)) hpow_le
      have hsq_le : (((N : ℝ) ^ (k1 : ℝ)) ^ 2 * ((p1 : ℝ) * (p2 : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
        calc (((N : ℝ) ^ (k1 : ℝ)) ^ 2 * ((p1 : ℝ) * (p2 : ℝ))) ^ 2
            = ((N : ℝ) ^ (k1 : ℝ)) ^ 4 * ((p1 : ℝ) * (p2 : ℝ)) ^ 2 := by ring
          _ ≤ (N : ℝ) ^ 2 := hp_le
      nlinarith
    have hzk1_sqrt : (N : ℝ) ^ (k1 : ℝ) ≤ Real.sqrt ((N : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) :=
      Real.le_sqrt_of_sq_le h12_bound
    exact h_two_primes_ge p1 p2 hp1m hp2m hne hp1_k1 hp2_k1 (siftGe_mono hzk1_sqrt hs_sqrt)
  · -- 13
    simp only [wuTerm3] at hi
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp
    rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩, h1z, h12, h23, h34, _, hs⟩
    exact h_four_primes_gt q1 q2 q3 q4 hq1 hq2 hq3 hq4 h12 h23 h34 h1z hs
  · -- 14
    simp only [wuTerm3] at hi
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [mem_cfilter', Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp
    rcases hp with ⟨⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩, h1z, h12, h23, h3lt, h4ge, _, hs⟩
    have h34 : q3 < q4 := by exact_mod_cast lt_of_lt_of_le h3lt h4ge
    exact h_four_primes_gt q1 q2 q3 q4 hq1 hq2 hq3 hq4 h12 h23 h34 h1z hs

private lemma wuTerm3_card_le_of_sifted {k1 k2 σ : ℚ} {N m : ℕ}
    (hN : 2 ^ 18 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) (hAdm : Wu3Admissible k1 k2 σ)
    (hsift : siftGe ((N : ℝ) ^ (k1 : ℝ)) m) (i : Fin 15) :
    wuTerm3 k1 k2 σ N i m ≤ 17 ^ 4 := by
  have hk1_lo : (1 : ℝ) / 18 ≤ (k1 : ℝ) := by simpa using qcast_le hAdm.1
  have hN18 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) := by
    have hpow : (2 : ℝ) ^ (18 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : ((2 : ℝ) ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) ≤ (N : ℝ) ^ ((1 : ℝ) / 18) :=
      Real.rpow_le_rpow (by positivity) hpow (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  set y : ℕ := Nat.ceil ((N : ℝ) ^ (k1 : ℝ))
  have hy_ge2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (k1 : ℝ) :=
      le_trans hN18 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hk1_lo)
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hy_prime : ∀ q : ℕ, q.Prime → q ∣ m → y ≤ q := fun q hq hqm =>
    Nat.ceil_le.mpr (hsift q hq hqm)
  have hpow_le := pow_omegaMult_le_of_prime_ge (by omega : 0 < m) hy_prime
  have hy18 : N ≤ y ^ 18 := by
    have h1 : (N : ℝ) ≤ ((N : ℝ) ^ (k1 : ℝ)) ^ 18 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 18 * 18) ≤ ((N : ℝ) ^ (k1 : ℝ)) ^ (18 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      norm_num at hpow; exact hpow
    have h2 : ((N : ℝ) ^ (k1 : ℝ)) ^ 18 ≤ (y : ℝ) ^ 18 :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 18
    exact_mod_cast le_trans h1 h2
  have hω_lt : omegaMult m < 18 := by
    by_contra hge
    have hge18 : 18 ≤ omegaMult m := by omega
    have hy_le : y ^ 18 ≤ y ^ omegaMult m := Nat.pow_le_pow_right (by omega) hge18
    omega
  have hP_le : m.primeFactors.card ≤ 17 := by
    have h1 : m.primeFactors.card ≤ m.primeFactorsList.length := by
      change m.primeFactorsList.toFinset.card ≤ m.primeFactorsList.length
      exact List.toFinset_card_le _
    change omegaMult m < 18 at hω_lt
    unfold omegaMult at hω_lt
    omega
  have hP2 : (m.primeFactors ×ˢ m.primeFactors).card ≤ 17 ^ 2 := by
    rw [Finset.card_product]
    exact le_trans (Nat.mul_le_mul hP_le hP_le) (by norm_num)
  have hP4 : ((m.primeFactors ×ˢ m.primeFactors) ×ˢ (m.primeFactors ×ˢ m.primeFactors)).card ≤ 17 ^ 4 := by
    rw [Finset.card_product]
    exact le_trans (Nat.mul_le_mul hP2 hP2) (by norm_num)
  have hP1 : m.primeFactors.card ≤ 17 ^ 4 := le_trans hP_le (by norm_num)
  have hP2' : (m.primeFactors ×ˢ m.primeFactors).card ≤ 17 ^ 4 := le_trans hP2 (by norm_num)
  fin_cases i
  · simp only [wuTerm3]; split_ifs <;> omega
  · simp only [wuTerm3]; split_ifs <;> omega
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP1
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP1
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP1
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP1
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP1
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP2'
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP4
  · simp only [wuTerm3]; exact le_trans (@Finset.card_filter_le _ _ _ (Classical.decPred _)) hP4

private lemma sum_inv_mul_pred_telescope (y n : ℕ) (hy : 2 ≤ y) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ)) ≤
      1 / ((y : ℝ) - 1) := by
  have hsum : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((1 : ℝ) / (((y + k : ℕ) : ℝ) - 1) - 1 / ((y + k : ℕ) : ℝ)) =
        1 / ((y : ℝ) - 1) - 1 / (((y + m : ℕ) : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hy_cast1 : (((y + m + 1 : ℕ) : ℝ) - 1) = ((y + m : ℕ) : ℝ) := by push_cast; ring
      rw [show y + (m + 1) = y + m + 1 by omega, hy_cast1]
      ring
  have hle : ∀ k : ℕ,
      (1 : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ)) ≤
        1 / (((y + k : ℕ) : ℝ) - 1) - 1 / ((y + k : ℕ) : ℝ) := by
    intro k
    have hq1 : (1 : ℝ) < ((y + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y + k)
    have hq0 : (0 : ℝ) < ((y + k : ℕ) : ℝ) := by linarith
    have hqm : (0 : ℝ) < ((y + k : ℕ) : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hqm.ne' hq0.ne', one_mul, mul_one]
    have hnum : ((y + k : ℕ) : ℝ) - (((y + k : ℕ) : ℝ) - 1) = 1 := by ring
    rw [hnum]
    have hden : ((((y + k : ℕ) : ℝ) - 1) * ((y + k : ℕ) : ℝ)) ≤
        ((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ) := by nlinarith
    rw [one_div, one_div]
    exact inv_anti₀ (mul_pos hqm hq0) hden
  calc ∑ k ∈ Finset.range n, (1 : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range n, (1 / (((y + k : ℕ) : ℝ) - 1) - 1 / ((y + k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ => hle k
    _ = 1 / ((y : ℝ) - 1) - 1 / (((y + n : ℕ) : ℝ) - 1) := hsum n
    _ ≤ 1 / ((y : ℝ) - 1) := by
        have hpos : (0 : ℝ) < ((y + n : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ ((y + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ y + n)
          linarith
        have : (0 : ℝ) ≤ 1 / (((y + n : ℕ) : ℝ) - 1) := by positivity
        linarith

private lemma badNonSq_card_le {k1 : ℚ} {N : ℕ} (hk1_lo : 1 / 18 ≤ k1) (hN : 2 ^ 36 ≤ N) :
    ((@Finset.filter ℕ
      (fun m => ¬ Squarefree m ∧ siftGe ((N : ℝ) ^ (k1 : ℝ)) m)
      (Classical.decPred _) (Finset.Ico 1 N)).card : ℝ) ≤
      2 * (N : ℝ) ^ ((17 : ℝ) / 18) := by
  set y : ℕ := Nat.ceil ((N : ℝ) ^ (k1 : ℝ))
  have hN1 : 1 ≤ N := by omega
  have hy4 : 4 ≤ y := by
    have hN36 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 18) := by
      have hpow : (4 : ℝ) ^ (18 : ℕ) ≤ (N : ℝ) := by
        have : 4 ^ 18 ≤ 2 ^ 36 := by norm_num
        exact_mod_cast le_trans this hN
      have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 18)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have h1 : (4 : ℝ) ≤ (N : ℝ) ^ (k1 : ℝ) :=
      le_trans hN36 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by simpa using qcast_le hk1_lo))
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  set S := @Finset.filter ℕ
    (fun m => ¬ Squarefree m ∧ siftGe ((N : ℝ) ^ (k1 : ℝ)) m)
    (Classical.decPred _) (Finset.Ico 1 N)
  set cover := (Finset.Icc y (Nat.sqrt N)).biUnion
    (fun q => (Finset.Icc 1 (N / (q * q))).image (fun k => q * q * k))
  have hsub : S ⊆ cover := by
    intro m hm
    rw [mem_cfilter', Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm1, hmN⟩, hnsq, hsift⟩
    have hex : ∃ q : ℕ, q.Prime ∧ q * q ∣ m := by
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      rcases hnsq with ⟨q, hq, hqq⟩
      exact ⟨q, hq, by simpa [sq] using hqq⟩
    rcases hex with ⟨q, hq_pr, hqq_dvd⟩
    have hq_dvd : q ∣ m := dvd_trans (dvd_mul_left q q) hqq_dvd
    have hq_ge : y ≤ q := Nat.ceil_le.mpr (hsift q hq_pr hq_dvd)
    have hqq_le : q * q ≤ N := le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hm1 hqq_dvd) hmN)
    have hq_sqrt : q ≤ Nat.sqrt N := Nat.le_sqrt.mpr hqq_le
    rcases hqq_dvd with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hm1
    have hk_le : k ≤ N / (q * q) := Nat.le_div_iff_mul_le (by nlinarith) |>.mpr (by nlinarith)
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq_ge, hq_sqrt⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩⟩
  have hcard_le : (S.card : ℝ) ≤ ∑ q ∈ Finset.Icc y (Nat.sqrt N), (N : ℝ) / ((q : ℝ) * (q : ℝ)) := by
    have h1 : S.card ≤ ∑ q ∈ Finset.Icc y (Nat.sqrt N), (N / (q * q)) := by
      refine le_trans (Finset.card_le_card hsub) ?_
      refine le_trans Finset.card_biUnion_le ?_
      refine Finset.sum_le_sum fun q _ => ?_
      exact le_trans Finset.card_image_le (by simp)
    have h2 : ((∑ q ∈ Finset.Icc y (Nat.sqrt N), N / (q * q) : ℕ) : ℝ) ≤
        ∑ q ∈ Finset.Icc y (Nat.sqrt N), (N : ℝ) / ((q : ℝ) * (q : ℝ)) := by
      push_cast
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_div_le
    exact le_trans (by exact_mod_cast h1) h2
  have htele : ∑ q ∈ Finset.Icc y (Nat.sqrt N), (N : ℝ) / ((q : ℝ) * (q : ℝ)) ≤
      (N : ℝ) / ((y : ℝ) - 1) := by
    have hrange : Finset.Icc y (Nat.sqrt N) =
        (Finset.range (Nat.sqrt N + 1 - y)).image (fun k => y + k) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨q - y, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hrange, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    have heq : ∑ k ∈ Finset.range (Nat.sqrt N + 1 - y),
        (N : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ)) =
        (N : ℝ) * ∑ k ∈ Finset.range (Nat.sqrt N + 1 - y),
          (1 : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    have ht := sum_inv_mul_pred_telescope y (Nat.sqrt N + 1 - y) (by omega)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    calc (N : ℝ) * ∑ k ∈ Finset.range (Nat.sqrt N + 1 - y), (1 : ℝ) / (((y + k : ℕ) : ℝ) * ((y + k : ℕ) : ℝ))
        ≤ (N : ℝ) * (1 / ((y : ℝ) - 1)) := mul_le_mul_of_nonneg_left ht hN0
      _ = (N : ℝ) / ((y : ℝ) - 1) := mul_one_div (N : ℝ) ((y : ℝ) - 1)
  have hy_bound : (N : ℝ) / ((y : ℝ) - 1) ≤ 2 * (N : ℝ) ^ ((17 : ℝ) / 18) := by
    have hy_real : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
    have hk1_loR : (1 : ℝ) / 18 ≤ (k1 : ℝ) := by simpa using qcast_le hk1_lo
    have hy_pow : (N : ℝ) ^ ((1 : ℝ) / 18) ≤ (y : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hk1_loR)
        (Nat.le_ceil _)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsub : (y : ℝ) / 2 ≤ (y : ℝ) - 1 := by linarith
    have hpow_sub : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 18) = (N : ℝ) ^ ((17 : ℝ) / 18) := by
      calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 18)
          = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 18) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) - 1 / 18) := by rw [← Real.rpow_sub hNpos]
        _ = (N : ℝ) ^ ((17 : ℝ) / 18) := by norm_num
    calc (N : ℝ) / ((y : ℝ) - 1)
        ≤ (N : ℝ) / ((y : ℝ) / 2) :=
          div_le_div_of_nonneg_left hNpos.le (by linarith) hsub
      _ = 2 * ((N : ℝ) / (y : ℝ)) := by ring
      _ ≤ 2 * ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 18)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hNpos.le (by positivity) hy_pow) (by norm_num)
      _ = 2 * (N : ℝ) ^ ((17 : ℝ) / 18) := by rw [hpow_sub]
  exact le_trans (le_trans hcard_le htele) hy_bound

/-- **Zero-premise repaired 15-term Wu weighted sieve decomposition** (`X34`):
holds for every triple `(k₁, k₂, σ)` satisfying `Wu3Admissible k₁ k₂ σ` with NO external axioms. -/
theorem wu_15term_decomposition_proved {C2_twin : ℝ} (hC : 0 < C2_twin)
    {k1 k2 σ : ℚ} (hAdm : Wu3Admissible k1 k2 σ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ i : Fin 15, (wuSign i : ℝ) * wuConcreteSum k1 k2 σ N i) -
        η * chenMainScale C2_twin N ≤ 4 * (D12Count N : ℝ) := by
  have h118 : Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((17 : ℝ) / 18) / ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_log_sq_div_rpow_atTop (show (0 : ℝ) < 1 / 18 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    have hpow_mul : (N : ℝ) ^ ((17 : ℝ) / 18) * (N : ℝ) ^ ((1 : ℝ) / 18) = (N : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    rw [div_div_eq_mul_div]
    calc (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 18)
        = (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((17 : ℝ) / 18) /
            ((N : ℝ) ^ ((17 : ℝ) / 18) * (N : ℝ) ^ ((1 : ℝ) / 18)) := by
          field_simp [(Real.rpow_pos_of_pos hN0 _).ne']
      _ = (N : ℝ) ^ ((17 : ℝ) / 18) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
          rw [hpow_mul]; ring
  have hc_pos : 0 < η * C2_twin / (2 * 5000000) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h118.eventually (gt_mem_nhds hc_pos))
  refine ⟨max N₁ (2 ^ 36), fun N hN _ => ?_⟩
  have hN36 : 2 ^ 36 ≤ N := le_trans (le_max_right _ _) hN
  have hN4 : 4 ≤ N := by omega
  have hN18 : 2 ^ 18 ≤ N := by omega
  have hscale_pos : 0 < (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  have herr_main : (5000000 : ℝ) * (2 * (N : ℝ) ^ ((17 : ℝ) / 18)) ≤ η * chenMainScale C2_twin N := by
    have b1 := le_of_lt ((div_lt_iff₀ hscale_pos).mp (hN₁ N (le_trans (le_max_left _ _) hN)))
    have b2 : (5000000 : ℝ) * (2 * (N : ℝ) ^ ((17 : ℝ) / 18)) ≤
        (η * C2_twin) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by linarith
    have hsing : (η * C2_twin) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ η * chenMainScale C2_twin N := by
      unfold chenMainScale
      rw [mul_div_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_goldbachSingularC hC.le N) hη.le) hscale_pos.le
    exact le_trans b2 hsing
  set badP := @Finset.filter ℕ
    (fun p => ¬ Squarefree (N - p) ∧ siftGe ((N : ℝ) ^ (k1 : ℝ)) (N - p))
    (Classical.decPred _) (coprimeShiftedPrimes N)
  set goodP := @Finset.filter ℕ
    (fun p => Squarefree (N - p) ∧ Ω (N - p) ≤ 2)
    (Classical.decPred _) (coprimeShiftedPrimes N)
  have hgood_sub : goodP ⊆ chenRepSet N := by
    intro p hp
    rw [mem_cfilter', coprimeShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp
    rw [chenRepSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hp.1.2.1.two_le, hp.1.1⟩, hp.1.2.1, hp.2.2⟩
  have hgood_card : (goodP.card : ℝ) ≤ (D12Count N : ℝ) := by
    unfold D12Count; exact_mod_cast Finset.card_le_card hgood_sub
  have hbad_card : (badP.card : ℝ) ≤ 2 * (N : ℝ) ^ ((17 : ℝ) / 18) := by
    set badM := @Finset.filter ℕ
      (fun m => ¬ Squarefree m ∧ siftGe ((N : ℝ) ^ (k1 : ℝ)) m)
      (Classical.decPred _) (Finset.Ico 1 N)
    have hinj : badP.card ≤ badM.card := by
      refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, mem_cfilter', coprimeShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp
        have hp_pos : 0 < p := hp.1.2.1.pos
        have hp_lt : p < N := hp.1.1
        rw [Finset.mem_coe, mem_cfilter', Finset.mem_Ico]
        dsimp only
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, mem_cfilter', coprimeShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp1 hp2
        have h1 : p1 < N := hp1.1.1
        have h2 : p2 < N := hp2.1.1
        dsimp only at heq
        omega
    exact le_trans (by exact_mod_cast hinj) (badNonSq_card_le hAdm.1 hN36)
  have hpt : ∀ p ∈ coprimeShiftedPrimes N,
      (∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ)) ≤
        (if p ∈ goodP then (4 : ℤ) else 0) + (if p ∈ badP then (5000000 : ℤ) else 0) := by
    intro p hp
    have hp_orig := hp
    rw [coprimeShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp
    have hp_pos : 0 < p := hp.2.1.pos
    have hm1 : 1 ≤ N - p := by omega
    have hmN : N - p < N := by omega
    by_cases hsq : Squarefree (N - p)
    · by_cases hm2 : 2 ≤ N - p
      · have hpw := wu_pointwise_squarefree hN4 hm2 hmN hsq hAdm
        by_cases hω : Ω (N - p) ≤ 2
        · have hmem : p ∈ goodP := mem_cfilter'.mpr ⟨hp_orig, hsq, hω⟩
          rw [if_pos hω] at hpw
          rw [if_pos hmem]
          split_ifs <;> omega
        · have hnmem : p ∉ goodP := fun h => hω (mem_cfilter'.mp h).2.2
          rw [if_neg hω] at hpw
          rw [if_neg hnmem]
          split_ifs <;> omega
      · have hm_eq1 : N - p = 1 := by omega
        have hω0 : Ω (N - p) = 0 := by rw [hm_eq1]; simp
        have hmem : p ∈ goodP := mem_cfilter'.mpr ⟨hp_orig, hsq, by omega⟩
        rw [if_pos hmem]
        have hsum1 : ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ) = 4 := by
          rw [hm_eq1, wu_sum15_eq]
          have hs0 : siftGe ((N : ℝ) ^ (k1 : ℝ)) 1 := fun q hq hq1 =>
            absurd (Nat.dvd_one.mp hq1) hq.ne_one
          have hs2 : siftGe ((N : ℝ) ^ (k2 : ℝ)) 1 := fun q hq hq1 =>
            absurd (Nat.dvd_one.mp hq1) hq.ne_one
          have e0 : wuTerm3 k1 k2 σ N 0 1 = 1 := by simp [wuTerm3, hs0]
          have e1 : wuTerm3 k1 k2 σ N 1 1 = 1 := by simp [wuTerm3, hs2]
          have e_ge2 : ∀ i : Fin 15, 2 ≤ i.val → wuTerm3 k1 k2 σ N i 1 = 0 := by
            intro i hi
            fin_cases i <;> simp at hi <;> simp [wuTerm3]
          rw [e0, e1, e_ge2 2 (by decide), e_ge2 3 (by decide), e_ge2 4 (by decide),
            e_ge2 5 (by decide), e_ge2 6 (by decide), e_ge2 7 (by decide),
            e_ge2 8 (by decide), e_ge2 9 (by decide), e_ge2 10 (by decide),
            e_ge2 11 (by decide), e_ge2 12 (by decide), e_ge2 13 (by decide),
            e_ge2 14 (by decide)]
          norm_num
        rw [hsum1]; split_ifs <;> omega
    · by_cases hsift : siftGe ((N : ℝ) ^ (k1 : ℝ)) (N - p)
      · have hmem : p ∈ badP := mem_cfilter'.mpr ⟨hp_orig, hsq, hsift⟩
        rw [if_pos hmem]
        have hpos_bnd : ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ) ≤ 5000000 := by
          have hb : ∀ i : Fin 15, (wuTerm3 k1 k2 σ N i (N - p) : ℤ) ≤ 17 ^ 4 := fun i => by
            exact_mod_cast wuTerm3_card_le_of_sifted hN18 hm1 hmN hAdm hsift i
          have b7 := hb 7; have b8 := hb 8; have b9 := hb 9
          have b0_1 : (wuTerm3 k1 k2 σ N 0 (N - p) : ℤ) ≤ 1 := by
            simp only [wuTerm3]; split_ifs <;> omega
          have b1_1 : (wuTerm3 k1 k2 σ N 1 (N - p) : ℤ) ≤ 1 := by
            simp only [wuTerm3]; split_ifs <;> omega
          rw [wu_sum15_eq]
          have hn2 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 2 (N - p) := Int.natCast_nonneg _
          have hn3 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 3 (N - p) := Int.natCast_nonneg _
          have hn4 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 4 (N - p) := Int.natCast_nonneg _
          have hn5 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 5 (N - p) := Int.natCast_nonneg _
          have hn6 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 6 (N - p) := Int.natCast_nonneg _
          have hn10 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 10 (N - p) := Int.natCast_nonneg _
          have hn11 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 11 (N - p) := Int.natCast_nonneg _
          have hn12 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 12 (N - p) := Int.natCast_nonneg _
          have hn13 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 13 (N - p) := Int.natCast_nonneg _
          have hn14 : (0 : ℤ) ≤ wuTerm3 k1 k2 σ N 14 (N - p) := Int.natCast_nonneg _
          omega
        split_ifs <;> omega
      · have hnmem : p ∉ badP := fun h => hsift (mem_cfilter'.mp h).2.2
        have hif_bad : (if p ∈ badP then (5000000 : ℤ) else 0) = 0 := if_neg hnmem
        have hz := wu_signed_sum_unsifted hN4 (by omega) hAdm hsift
        rw [hif_bad]
        split_ifs <;> omega
  have hsum_int :
      ∑ i : Fin 15, wuSign i * ((∑ p ∈ coprimeShiftedPrimes N, wuTerm3 k1 k2 σ N i (N - p) : ℕ) : ℤ) ≤
        4 * (goodP.card : ℤ) + 5000000 * (badP.card : ℤ) := by
    have hswap :
        ∑ i : Fin 15, wuSign i * ((∑ p ∈ coprimeShiftedPrimes N, wuTerm3 k1 k2 σ N i (N - p) : ℕ) : ℤ) =
          ∑ p ∈ coprimeShiftedPrimes N, ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ) := by
      calc ∑ i : Fin 15, wuSign i * ((∑ p ∈ coprimeShiftedPrimes N, wuTerm3 k1 k2 σ N i (N - p) : ℕ) : ℤ)
          = ∑ i : Fin 15, ∑ p ∈ coprimeShiftedPrimes N, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast [Finset.mul_sum]
            rfl
        _ = ∑ p ∈ coprimeShiftedPrimes N, ∑ i : Fin 15, wuSign i * (wuTerm3 k1 k2 σ N i (N - p) : ℤ) :=
            Finset.sum_comm
    rw [hswap]
    have hle := Finset.sum_le_sum fun p hp => hpt p hp
    rw [Finset.sum_add_distrib] at hle
    have hsg : ∑ p ∈ coprimeShiftedPrimes N, (if p ∈ goodP then (4 : ℤ) else 0) =
        4 * (goodP.card : ℤ) := by
      have hsub_g : goodP ⊆ coprimeShiftedPrimes N := fun p hp => (mem_cfilter'.mp hp).1
      simp only [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_g, Finset.sum_const]
      ring
    have hsb : ∑ p ∈ coprimeShiftedPrimes N, (if p ∈ badP then (5000000 : ℤ) else 0) =
        5000000 * (badP.card : ℤ) := by
      have hsub_b : badP ⊆ coprimeShiftedPrimes N := fun p hp => (mem_cfilter'.mp hp).1
      simp only [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_b, Finset.sum_const]
      ring
    rw [hsg, hsb] at hle
    exact hle
  have hsumR : ∑ i : Fin 15, (wuSign i : ℝ) * wuConcreteSum k1 k2 σ N i ≤
      4 * (goodP.card : ℝ) + 5000000 * (badP.card : ℝ) := by
    unfold wuConcreteSum
    exact_mod_cast hsum_int
  have hbad5 : (5000000 : ℝ) * (badP.card : ℝ) ≤ η * chenMainScale C2_twin N :=
    le_trans (mul_le_mul_of_nonneg_left hbad_card (by positivity)) herr_main
  linarith

end OnePlusA
