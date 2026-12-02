import OnePlusA.Audit.Defs

/-!
# Explicit Finite 5-Prime Counterexample to `Wu (2008) Lemma 2.2` (`eq. (2.2)`)

Proves zero-premise that Wu (2008)'s `ϒ₁₁` upper limit `p₄ < N^{1/2 - 2κ₁}/p₃`
makes the RHS evaluate to `+1 > 0` on 5-prime numbers (`Ω(m) = 5 > 2`), while
the repaired upper limit `p₄ < N^σ` evaluates to `0 ≤ 0`.
-/

namespace OnePlusA

private lemma eval_wuCexPairB :
    StrictlyIncreasingRat wuCexPairB = true ∧
    wuCexPairB.length = 5 ∧
    wuCexPairB.sum = 1 ∧
    wu2008WeightRHS (2 / 25) (5 / 32) wuCexPairB = 1 ∧
    wuRepairedWeightRHS (2 / 25) (5 / 32) (13 / 50) wuCexPairB = 0 := by
  simp only [StrictlyIncreasingRat, wuCexPairB, wu2008WeightRHS, wuRepairedWeightRHS,
    orderedPairs, orderedQuads, allOtherGe, allOtherGt,
    List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    List.filter_cons, List.filter_nil, List.all_cons, List.all_nil,
    List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq, Bool.true_and, Bool.and_true,
    Bool.true_or, decide_true]
  norm_num

private lemma eval_wuCexPairA :
    StrictlyIncreasingRat wuCexPairA = true ∧
    wuCexPairA.length = 5 ∧
    wuCexPairA.sum = 1 ∧
    wu2008WeightRHS (100 / 1149) (50 / 309) wuCexPairA = 1 ∧
    wuRepairedWeightRHS (100 / 1149) (50 / 309) (183 / 766) wuCexPairA = 0 := by
  simp only [StrictlyIncreasingRat, wuCexPairA, wu2008WeightRHS, wuRepairedWeightRHS,
    orderedPairs, orderedQuads, allOtherGe, allOtherGt,
    List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    List.filter_cons, List.filter_nil, List.all_cons, List.all_nil,
    List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq, Bool.true_and, Bool.and_true,
    Bool.true_or, decide_true]
  norm_num

/-- Explicit zero-premise refutation of Wu (2008) `Lemma 2.2` (`eq. (2.2)`) at
both Pair B `(2/25, 5/32)` and Pair A `(100/1149, 50/309)`. -/
theorem wu_2008_lemma_2_2_counterexample :
    StrictlyIncreasingRat wuCexPairB = true ∧
    wuCexPairB.length = 5 ∧
    wuCexPairB.sum = 1 ∧
    wu2008WeightRHS (2 / 25) (5 / 32) wuCexPairB = 1 ∧
    wuRepairedWeightRHS (2 / 25) (5 / 32) (13 / 50) wuCexPairB = 0 ∧
    StrictlyIncreasingRat wuCexPairA = true ∧
    wuCexPairA.length = 5 ∧
    wuCexPairA.sum = 1 ∧
    wu2008WeightRHS (100 / 1149) (50 / 309) wuCexPairA = 1 ∧
    wuRepairedWeightRHS (100 / 1149) (50 / 309) (183 / 766) wuCexPairA = 0 :=
  ⟨eval_wuCexPairB.1, eval_wuCexPairB.2.1, eval_wuCexPairB.2.2.1, eval_wuCexPairB.2.2.2.1,
    eval_wuCexPairB.2.2.2.2,
    eval_wuCexPairA.1, eval_wuCexPairA.2.1, eval_wuCexPairA.2.2.1, eval_wuCexPairA.2.2.2.1,
    eval_wuCexPairA.2.2.2.2⟩

end OnePlusA
