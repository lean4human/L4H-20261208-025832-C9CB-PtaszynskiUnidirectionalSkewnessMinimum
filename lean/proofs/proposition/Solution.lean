-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.StatisticalMechanics.UnicyclicSkewnessMinimum
open scoped BigOperators Topology
open Filter

private theorem attainingFormula (N : ℕ) (hN : 2 ≤ N) :
    PtaszynskiSkewness.skewness (PtaszynskiSkewness.attainingRates N) =
      PtaszynskiSkewness.minimumValue N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs (j : ℕ) :
      PtaszynskiSkewness.powerSum (PtaszynskiSkewness.attainingRates (m + 1)) j =
        (m : ℝ) ^ j + m := by
    unfold PtaszynskiSkewness.powerSum PtaszynskiSkewness.attainingRates
    simp [Fin.sum_univ_succ]
  unfold PtaszynskiSkewness.skewness PtaszynskiSkewness.minimumValue
  simp only [hs, Nat.cast_succ, add_sub_cancel_right]
  field_simp (disch := positivity)
  ring

private theorem minimumStrict (N : ℕ) (hN : 2 ≤ N) :
    -(1 : ℝ) / 16 < PtaszynskiSkewness.minimumValue N := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < (N : ℝ) - 1 := by linarith
  unfold PtaszynskiSkewness.minimumValue
  apply (lt_div_iff₀ (show 0 < 16 * ((N : ℝ) - 1) ^ 2 by positivity)).mpr
  nlinarith

private theorem minimumLimit :
    Tendsto PtaszynskiSkewness.minimumValue atTop (𝓝 (-(1 : ℝ) / 16)) := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [tendsto_atTop.1 hnat (b + 1)] with n hn
      linarith
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  have hlim : Tendsto (fun N : ℕ =>
        (-(1 : ℝ) + 6 * ((N : ℝ) - 1)⁻¹ - (((N : ℝ) - 1)⁻¹)^2) / 16)
      atTop (𝓝 (-(1 : ℝ) / 16)) := by
    convert ((tendsto_const_nhds.add (hinv.const_mul 6)).sub (hinv.pow 2)).div_const 16 using 1
    norm_num
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr : (N : ℝ) - 1 ≠ 0 := by linarith
  unfold PtaszynskiSkewness.minimumValue
  field_simp
  ring


theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, minimumLimit⟩
  intro N hN
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < (N : ℝ) - 1 := by linarith
  refine ⟨?_, attainingFormula N hN, ?_, minimumStrict N hN⟩
  · intro i
    unfold PtaszynskiSkewness.attainingRates
    split_ifs <;> positivity
  · intro k hk
    have h :=
      D5.S3.StatisticalMechanics.UnicyclicSkewnessMinimum.result N hN
    exact h.2 ⟨k, hk, rfl⟩
