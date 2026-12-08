import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Topology

/-- Inverse-rate power sums for a unidirectional cycle. -/
noncomputable def PtaszynskiSkewness.powerSum {N : ℕ} (k : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ i, (k i)⁻¹ ^ j

/-- Third scaled current cumulant divided by the first. -/
noncomputable def PtaszynskiSkewness.skewness {N : ℕ} (k : Fin N → ℝ) : ℝ :=
  3 * PtaszynskiSkewness.powerSum k 2 ^ 2 / PtaszynskiSkewness.powerSum k 1 ^ 4 -
    2 * PtaszynskiSkewness.powerSum k 3 / PtaszynskiSkewness.powerSum k 1 ^ 3

/-- Equation (76) of arXiv:2204.08421v4. -/
noncomputable def PtaszynskiSkewness.minimumValue (N : ℕ) : ℝ :=
  -(8 - 8 * (N : ℝ) + (N : ℝ) ^ 2) / (16 * ((N : ℝ) - 1) ^ 2)

/-- The proposed attaining rates, with the common rate normalized to one. -/
noncomputable def PtaszynskiSkewness.attainingRates (N : ℕ) (i : Fin N) : ℝ :=
  if i.val = 0 then ((N : ℝ) - 1)⁻¹ else 1

/-- Sharp finite-state skewness minimum, explicit attainment and limiting lower endpoint. -/
def wishpool_target_prop : Prop :=
  (∀ N : ℕ, 2 ≤ N →
    (∀ i, 0 < PtaszynskiSkewness.attainingRates N i) ∧
    PtaszynskiSkewness.skewness (PtaszynskiSkewness.attainingRates N) =
      PtaszynskiSkewness.minimumValue N ∧
    (∀ k : Fin N → ℝ, (∀ i, 0 < k i) →
      PtaszynskiSkewness.minimumValue N ≤ PtaszynskiSkewness.skewness k) ∧
    -(1 : ℝ) / 16 < PtaszynskiSkewness.minimumValue N) ∧
  Filter.Tendsto PtaszynskiSkewness.minimumValue Filter.atTop (𝓝 (-(1 : ℝ) / 16))
