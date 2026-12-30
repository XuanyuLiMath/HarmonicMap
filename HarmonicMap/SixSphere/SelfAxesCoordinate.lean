module

public import HarmonicMap.SixSphere.SelfAxesPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Degree-two contraction against a trace-free test matrix

III.2B.3, `main.tex` lines 11154–11178 and III.2C.1. The dual
coordinate of the cubic mode is its pairing with the explicit
lowering cubic H. Work with T directly, so no normalization is
needed in the zero-spread case.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Continuity of the polynomial tests for both angular coordinates. -/
theorem self_axes_tests_continuous (T : 𝕄) :
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    Continuous H ∧ Continuous θ := by
  intro L H θ
  have cL := L.continuous_of_finiteDimensional
  have cθ : Continuous θ := continuous_const.mul (continuous_id.inner (𝕜 := ℝ) cL)
  have cH : Continuous H := (continuous_const (y := (Real.sqrt 3)⁻¹)).smul
    ((((continuous_const (y := 2 * Real.sqrt 24)).mul
      (continuous_id.inner (𝕜 := ℝ) cL)).smul continuous_id).sub
      (((continuous_const (y := Real.sqrt 6)).mul (continuous_id.norm.pow 2)).smul cL))
  exact ⟨cH, cθ⟩

/-- The two contributions to the degree-two coordinate of the contraction. -/
theorem self_axes_coordinate {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    let Y := fun w => (⟪b w, H w⟫ : ℝ)
    let G := fun w => θ w * ⟪w, b w⟫
    Integrable (fun η : 𝕋 => Y η) σ ∧ Integrable (fun η : 𝕋 => G η) σ ∧
      2 * (∫ η : 𝕋, G η ∂σ) =
        (∑ i, ∑ j, T i j * S i j) + Real.sqrt 3 * (∫ η : 𝕋, Y η ∂σ) := by
  intro M t K S L H θ Y G
  obtain ⟨cH, cθ⟩ := self_axes_tests_continuous T
  have iY : Integrable (fun η : 𝕋 => Y η) σ :=
    integrable_sphere_of_continuous 5 _ (hb.inner (𝕜 := ℝ) (cH.comp continuous_subtype_val))
  have iG : Integrable (fun η : 𝕋 => G η) σ :=
    integrable_sphere_of_continuous 5 _ ((cθ.comp continuous_subtype_val).mul
      (continuous_subtype_val.inner (𝕜 := ℝ) hb))
  obtain ⟨iB, hB⟩ := self_axes_pairing hb T hs ht
  refine ⟨iY, iG, ?_⟩
  change (∫ η : 𝕋, ⟪b η, Real.sqrt 6 • L (η : 𝔽)⟫ ∂σ) =
    ∑ i, ∑ j, T i j * S i j at hB
  rw [← hB, ← integral_const_mul, ← integral_const_mul, ← integral_add iB (iY.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp only [G, Y, H, θ]
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, mem_sphere_zero_iff_norm.mp η.2,
    real_inner_comm (η : 𝔽) (b η)]
  have h₃ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp
  ring

end HarmonicMap
