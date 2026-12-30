module

public import HarmonicMap.SixSphere.MatchedTest
public import HarmonicMap.SixSphere.TestLinear

/-!
# III.1.5 — diagonal variations on the self-map

Expand the actual seven columns in (DI). In target dimension six the ordinary
trace is nonnegative by stability, with no column omitted. The cancellation of
the mixed current is exact and accommodates singular axes.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α z : Fin 7 → ℝ}

/-- Stability of the columns of `Y_L + C_M - d P`, with the constant part evaluated. -/
theorem self_shift_trace (hu : IsStableLink 6 6 u) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (L M : 𝔼 →L[ℝ] 𝔼) (d : ℝ) :
    0 ≤ reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => L ξ) M
      + (13.5 - 4 * (linkEnergy u - 6)) * d ^ 2
      - 27 / 7 * d * ((∑ i, ⟪firstHarmonic u (e i), L (e i)⟫)
                       + ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫) := by
  have hL := contDiffOn_homExt_clm (d := 6) L
  have h := reducedTrace_nonneg (f := fun ξ => L ξ + (-d) • u ξ) hu
    (hL.add (hu.contDiffOn.const_smul (-d))) (M + (-d) • 0)
  rw [reducedTrace_add_smul hu.contDiffOn _ _ (-d) hL hu.contDiffOn M 0,
    reducedBilin_comm _ _ u (fun ξ => L ξ) u M 0,
    (arrayForms_six hu.toIsSmoothLink hu.harmonic _ L M e).1,
    reducedTrace_self hu.toIsSmoothLink hu.harmonic] at h
  norm_num only [Nat.cast_ofNat, hShift] at h ⊢
  linarith only [h]

/-- Integral of the diagonal adjoint in an arbitrary target basis. -/
theorem self_diag_adjoint (hu : IsSmoothLink 6 6 u)
    {L : 𝔼 →L[ℝ] 𝔼} (hL : ∀ i, L (e i) = z i • f i) :
    ∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂μ =
      ∑ i, z i ^ 2 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => integrable_sphere_of_continuous 6
    (fun ξ => z i ^ 2 * (⟪u ξ, f i⟫ : ℝ) ^ 2)
    (continuous_const.mul ((cu.inner continuous_const).pow 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← e.sum_sq_inner_right (L.adjoint _), ContinuousLinearMap.adjoint_inner_right, hL,
    real_inner_comm (u _), real_inner_smul_right, mul_pow]

private theorem self_diag_conformal {M : 𝔼 →L[ℝ] 𝔼} (hM : ∀ i, M (e i) = z i • f i) :
    (∑ i, ∑ j, ⟪M (e i), M (e j)⟫
      * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂μ)
      = ∑ i, z i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [real_inner_self_eq_norm_sq, hM, norm_smul, Real.norm_eq_abs, sq_abs,
      f.norm_eq_one, mul_one]
  · intro j _ hji
    rw [hM, hM, real_inner_smul_left, real_inner_smul_right, f.inner_eq_ite,
      ite_eq_right (Ne.symm hji), mul_zero, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem self_diag_trace (hu : IsStableLink 6 6 u)
    {L M : 𝔼 →L[ℝ] 𝔼} {l m : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hL : ∀ i, L (e i) = l i • f i) (hM : ∀ i, M (e i) = m i • f i) (d : ℝ) :
    0 ≤ (∑ i, (5.5 + 5 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ) * l i ^ 2)
      + 2.25 * (∑ i, m i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ)
      + (4.5 * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂μ)
          - 5 * ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ ∂μ)
      - 26.25 * (∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂μ)
      + (13.5 - 4 * (linkEnergy u - 6)) * d ^ 2
      - 27 / 7 * d * (∑ i, α i * (l i + m i)) := by
  have h := self_shift_trace hu e L M d
  rw [reducedTrace_clm_pair hu.toIsSmoothLink hu.harmonic _ L M e,
    self_diag_adjoint hu.toIsSmoothLink hL, self_diag_conformal hM] at h
  have he : (∑ i, (5.5 + 5 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ) * l i ^ 2) =
      5.5 * (∑ i, l i ^ 2) + 5 * ∑ i, l i ^ 2 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hL, hM, hA, norm_smul, Real.norm_eq_abs, sq_abs, f.norm_eq_one,
    one_pow, mul_one, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [he]
  simp_rw [mul_comm (α _), add_mul, Finset.sum_add_distrib]
  linarith only [h]

private theorem self_cancel_current (hu : IsStableLink 6 6 u) (Z : 𝔼 →L[ℝ] 𝔼)
    {a b c : ℝ} (hc : 2.25 * (a * c + b) = 5 * a) :
    let A := firstHarmonic u
    let L := a • A + Z
    let M := b • A + c • Z
    4.5 * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) M ξ ∂μ)
        - 5 * (∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ ∂μ)
      = (4.5 * a * b - 5 * a ^ 2) * (6 * firstHarmonicMass u - currentLoss u)
        + (4.5 * c - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂μ) := by
  intro A L M
  have hu' := hu.toIsSmoothLink
  have hA : currentLoss u = 6 * firstHarmonicMass u
      - ∫ ξ, currentPairing (d := 6) u (fun ζ => A ζ) A ξ ∂μ := by
    rw [currentLoss]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [inner_bivector]
    exact wedgePairing_clm hu.contDiffOn (fun ζ => A ζ) A ξ.2
  dsimp only [L, M]
  rw [integral_currentPairing_add hu' A Z A (c • Z) a b,
    integral_currentPairing_add hu' A Z A Z a a, integral_currentPairing_smul,
    integral_currentPairing_smul, integral_currentPairing_comm hu' hu.harmonic A Z, hA]
  linear_combination 2 * (∫ ξ, currentPairing (d := 6) u (fun ζ => A ζ) Z ξ ∂μ) * hc

/-- (DI) after cancelling the mixed current, before bounding the current of `Z`. -/
theorem self_diagonal_trace (hu : IsStableLink 6 6 u)
    {Z : 𝔼 →L[ℝ] 𝔼} (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hZ : ∀ i, Z (e i) = z i • f i) {a b c : ℝ} (hc : 2.25 * (a * c + b) = 5 * a)
    (d : ℝ) :
    let L := a • firstHarmonic u + Z
    0 ≤ (∑ i, (5.5 + 5 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ) * (a * α i + z i) ^ 2)
      + 2.25 * (∑ i, (b * α i + c * z i) ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ)
      + (4.5 * a * b - 5 * a ^ 2) * (6 * firstHarmonicMass u - currentLoss u)
      + (4.5 * c - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂μ)
      - 26.25 * (∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂μ)
      + (13.5 - 4 * (linkEnergy u - 6)) * d ^ 2
      - 27 / 7 * d * (∑ i, α i * ((a * α i + z i) + (b * α i + c * z i))) := by
  intro L
  have hL (i : Fin 7) : L (e i) = (a * α i + z i) • f i := by
    simp only [L, add_apply, smul_apply, hA, hZ,
      smul_smul, add_smul]
  have hM (i : Fin 7) : (b • firstHarmonic u + c • Z) (e i) = (b * α i + c * z i) • f i := by
    simp only [add_apply, smul_apply, hA, hZ,
      smul_smul, add_smul]
  have h := self_diag_trace hu hA hL hM d
  have hc' := self_cancel_current hu Z hc
  dsimp only at hc'
  rw [hc', ← add_assoc] at h
  exact h

end HarmonicMap
