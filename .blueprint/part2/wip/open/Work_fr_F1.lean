module

public import P2.DefsComparisonCore
public import P2.NormalizedFrame
public import HarmonicMap.SixSphere.EightColumns

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `diag` is additive in the multiplier. -/
theorem sourceDiag_add (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (m n : Fin 7 → ℝ) :
    sourceDiag e (fun i => m i + n i) = sourceDiag e m + sourceDiag e n := by
  simp only [sourceDiag, ← Finset.sum_add_distrib, add_smul]

/-- `diag (c · m) = c · diag m`. -/
theorem sourceDiag_smul (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (c : ℝ) (m : Fin 7 → ℝ) :
    sourceDiag e (fun i => c * m i) = c • sourceDiag e m := by
  simp only [sourceDiag, Finset.smul_sum, smul_smul]

/-- `diag (fun _ => a) = a • id`. -/
theorem sourceDiag_const_eq (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (a : ℝ) :
    sourceDiag e (fun _ => a) = a • ContinuousLinearMap.id ℝ (𝔼 6) := by
  ext v
  rw [sourceDiag_const]
  simp

/-- **(F1)** `(aA + Z)/√s = a V + V_Z`. -/
theorem rotMap_eq (u : (𝔼 6) → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (T : TestCoeffs) :
    rotMap u e T = T.a • normalizedHarmonic u + corrMap u e T := by
  rw [rotMap, show (fun i => T.a + T.p i) = (fun i => (fun _ => T.a) i + T.p i) from rfl,
    sourceDiag_add, sourceDiag_const_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, corrMap]

/-- **(F1)** `(bA + k_Z Z)/√s = b V + k_Z V_Z`. -/
theorem testMatrix_eq (u : (𝔼 6) → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (T : TestCoeffs) :
    testMatrix u e T = T.b • normalizedHarmonic u + T.kZ • corrMap u e T := by
  rw [testMatrix, show (fun i => T.b + T.kZ * T.p i) = (fun i => (fun _ => T.b) i + (T.kZ * T.p i))
      from rfl, sourceDiag_add, sourceDiag_const_eq, sourceDiag_smul,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, corrMap]

/-- **(F1)** `V_Z e_i = p_i V e_i`. -/
theorem corrMap_apply_basis (u : (𝔼 6) → 𝔼 k) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (T : TestCoeffs)
    (i : Fin 7) : corrMap u e T (e i) = T.p i • normalizedHarmonic u (e i) := by
  rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]

/-- `V (diag m ξ) = ∑ m_i ⟨e_i, ξ⟩ V e_i`. -/
theorem normalizedHarmonic_sourceDiag (u : (𝔼 6) → 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (m : Fin 7 → ℝ) (ξ : 𝔼 6) :
    normalizedHarmonic u (sourceDiag e m ξ)
      = ∑ i, (m i * ⟪e i, ξ⟫) • normalizedHarmonic u (e i) := by
  rw [sourceDiag]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum, map_smul, smul_smul]

end HarmonicMap
