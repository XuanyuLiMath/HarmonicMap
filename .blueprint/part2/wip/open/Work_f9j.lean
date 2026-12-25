module

public import P2.QuadraticPart
public import P2.Work_f8a

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- The four cubic/quartic couplings of the omitted height are small. -/
theorem seven_J_bounds (hs : QuadraticSplit y β T h) {G H : ℝ} (hGnn : 0 ≤ G) (hHnn : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) {a g₀ w₀ : EuclideanSpace ℝ (Fin 7)}
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hg0norm : ‖g₀‖ ^ 2 ≤ 0.6326 * ‖w₀‖ ^ 2) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) :
    |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))| ≤ 0.0375 * (G * H)
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.0815 * H ^ 2
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))| ≤ 0.0341 * (G * H)
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.074 * H ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le a
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, ha, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  · have hf8 := (hs.linear_integrals a).2.2.2
    rw [← hH2] at hf8
    have hanorm : ‖a‖ ≤ 0.0815 := by nlinarith [ha, norm_nonneg a]
    exact hf8.trans (mul_le_mul_of_nonneg_right hanorm (sq_nonneg H))
  · rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le g₀
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, hg0norm, hw, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  · have hf8 := (hs.linear_integrals g₀).2.2.2
    rw [← hH2] at hf8
    have hgnorm : ‖g₀‖ ≤ 0.074 := by nlinarith [hg0norm, hw, norm_nonneg g₀]
    exact hf8.trans (mul_le_mul_of_nonneg_right hgnorm (sq_nonneg H))

end HarmonicMap
