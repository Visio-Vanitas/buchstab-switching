import BuchstabSwitchingK2.AllEvenOnePlusFour

/-!
Axiom audit for the pure-GRH all-even `1 + 4` assembly. Expected output for each declaration:
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms GoldbachWeightedWheel.integerBounds
#print axioms BuchstabSwitchingK2.finite_one_plus_four
#print axioms BuchstabSwitchingK2.all_even_one_plus_four_pure_grh

/-- The assembled theorem has exactly the advertised type. -/
example (hGRH : BuchstabSwitchingK2.External.DirichletLNonvanishingRightOfHalf) :
    BuchstabSwitchingK2.AllEvenPrimePlusAlmostPrime 4 :=
  BuchstabSwitchingK2.all_even_one_plus_four_pure_grh hGRH
