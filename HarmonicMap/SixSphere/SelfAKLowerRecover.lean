module

public import HarmonicMap.SixSphere.SelfAKLowerSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the lowering matrix

III.5A.1 of `main.tex`. The two orthogonality properties in (5A.2) identify the
matrices with the angular contraction at every height.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_lower_test (F : 𝔽 → 𝔽) (Y W : 𝕄) (hy : Yᵀ = Y) (ht : Y.trace = 0)
    (hw : Wᵀ = W) (hz : W.trace = 0)
    (hp : (∫ η : 𝕋, ⟪degreePart 5 3 F η - selfAKLower Y η, selfAKLower W η⟫ ∂σ) = 0) :
    (∫ η : 𝕋, ⟪degreePart 5 3 F η, selfAKLower W η⟫ ∂σ) = (Y * Wᵀ).trace := by
  have iW := self_ak_lower_mem W
  have iY := self_ak_lower_mem Y
  have iF := self_ak_degree_mem F 3
  simp only [inner_sub_left] at hp
  rw [integral_sub (self_ak_inner_integrable iF iW) (self_ak_inner_integrable iY iW),
    self_ak_lower_pair Y W hy ht hw hz] at hp
  exact sub_eq_zero.mp hp

/-- Recover the normalized angular contraction from the orthogonal splitting. -/
theorem self_ak_lower_recover (F : 𝔽 → 𝔽) (hF : Continuous (fun η : 𝕋 => F η))
    (Y : 𝕄) (hy : Yᵀ = Y) (ht : Y.trace = 0)
    (hp : ∀ W : 𝕄, Wᵀ = W → W.trace = 0 →
      (∫ η : 𝕋, ⟪degreePart 5 3 F η - selfAKLower Y η, selfAKLower W η⟫ ∂σ) = 0) :
    (Real.sqrt 3 / 2)⁻¹ • (∑ k, degreeStep 5 2 k (harmonicProj 5 3 (fun η : 𝕋 => F η k))) =
      harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta Y η) := by
  obtain ⟨Z, hz, hz₀, he, -, -, hq⟩ := self_ak_lower_slice F hF
  have hw : (Y - Z)ᵀ = Y - Z := by rw [transpose_sub, hy, hz]
  have hw₀ : (Y - Z).trace = 0 := by rw [trace_sub, ht, hz₀, sub_zero]
  have hi := (ak_lower_test F Y _ hy ht hw hw₀ (hp _ hw hw₀)).symm.trans
    (ak_lower_test F Z _ hz hz₀ hw hw₀ (hq _ hw hw₀))
  have h : ‖Y - Z‖ ^ 2 = 0 := by
    rw [← self_ak_trace, Matrix.sub_mul, trace_sub, hi, sub_self]
  have h' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  rw [h']
  exact he

end HarmonicMap
