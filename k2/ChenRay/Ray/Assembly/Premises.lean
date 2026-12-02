import ChenRay.Switched.Premises
import ChenRay.Support.RealMoments
import ChenRay.Labels.PrimeWindows

/-!
# The explicit numerical premises of the ChenRay ray

The ray takes four numerical facts about primes as explicit `Prop`s. They are hypotheses, not
axioms, and are bundled in `RayPremises` in the same style as k2's
`CitedPremises.ExternalCitedPremises`. Every ray theorem also takes GRH
(`CitedPremises.UpstreamGRHPremise`) separately, as k2 does.

* `psumUp`, `psumLow` (`ChenRay.Switched.PSumUp`, `PSumLow`): upper and lower bounds for the prime
  sum `P(e^t) = Σ_{p ≤ e^t} p` for all `t ≥ 60`, used on the switched side. They follow from
  Schoenfeld (1976), *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*, Math. Comp.
  30, Corollary 1: under RH (implied by GRH), `|θ(x) - x| < √x log² x / (8π)` for `x ≥ 599`. The
  bounds then follow by partial summation from `x₀ = 599`, using the exact value `P(599) = 29296`
  and the asymptotic expansion of `li`. The derivation is in the module doc of
  `ChenRay/Switched/Premises.lean`; `ChenRay/scripts/psum_check.py` checks the constants.
* `label` (`ChenRay.Support.LabelPremise`): the label inequality
  `(1 - 1/2000) log p ≤ log z · e_{i+1}` for the labelled primes `3000 < p < z`, for all
  `z ≥ e^20`.
  - On `3000 < p < e^54` it is a finite check against exact prime tables: the minimum of
    `J/log p` is `0.9999983`.
  - Beyond `e^54` it follows from Schoenfeld's bound under RH, with worst margin `3.79·10⁻⁴`
    (`ChenRay/scripts/premise_rh.py`).
* `t0` (`ChenRay.Labels.T0Premise`): `Σ_{3000 < p < z} -log(1 - 1/(p-1)) ≤ log(log z / log 3000) - 1/500`
  for all `z ≥ e^20`.
  - Up to `e^54` this is an exact prime-table computation.
  - Beyond `e^54`, Schoenfeld's bound under RH and partial summation give a margin of at least
    `1.376·10⁻⁴` against the `1/500` slack (`ChenRay/scripts/premise_rh.py`).
-/

namespace ChenRay.Ray

/-- The four explicit numerical premises of the ray (see the module doc for justifications). -/
structure RayPremises : Prop where
  /-- `P(e^t) ≤ e^{2t} Pup t` for `t ≥ 60` (Schoenfeld 1976 under RH + partial summation). -/
  psumUp : ChenRay.Switched.PSumUp
  /-- `e^{2t} Plow t ≤ P(e^t)` for `t ≥ 60` (Schoenfeld 1976 under RH + partial summation). -/
  psumLow : ChenRay.Switched.PSumLow
  /-- Label inequality with `η = 1/2000`, `z ≥ e^20` (exact prime tables below `e^54`,
  Schoenfeld under RH above). -/
  label : ChenRay.Support.LabelPremise
  /-- `t0` lower bound on the labelled-prime log-sum, `z ≥ e^20` (exact prime tables below `e^54`,
  Schoenfeld under RH above). -/
  t0 : ChenRay.Labels.T0Premise

end ChenRay.Ray
