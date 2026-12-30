module

public import HarmonicMap.SixSphere.SelfAxesIsometry
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfAngularMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The dual matrix of the lowering cubic

III.2C.1 and (AX5), `main.tex` lines 11249–11276 and 11154–11178.
Transfer the cubic test to a linear test against a modified field. Its
symmetric trace-free first moment represents the cubic pairing for every
test matrix. Testing with that moment gives the squared norm bound.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem axes_dual_norm {b H : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (hH : Continuous H) (Y : 𝕄) (hi : (∫ η : 𝕋, ‖H η‖ ^ 2 ∂σ) = ‖Y‖ ^ 2)
    (hp : (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, Y i j * Y i j) :
    ‖Y‖ ^ 2 ≤ ∫ η : 𝕋, ‖b η‖ ^ 2 ∂σ := by
  have hY : ‖Y‖ ^ 2 = ∑ i, ∑ j, Y i j * Y i j := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← sq]
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have cH : Continuous fun η : 𝕋 => H η := hH.comp continuous_subtype_val
  have ib : Integrable (fun η : 𝕋 => ‖b η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hb.norm.pow 2)
  have iH : Integrable (fun η : 𝕋 => ‖H η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (cH.norm.pow 2)
  have ip : Integrable (fun η : 𝕋 => ⟪b η, H η⟫) σ :=
    integrable_sphere_of_continuous 5 _ (hb.inner (𝕜 := ℝ) cH)
  have h : 0 ≤ ∫ η : 𝕋, ‖b η - H η‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  simp only [norm_sub_sq_real] at h
  rw [integral_add (ib.sub' (ip.const_mul 2)) iH, integral_sub ib (ip.const_mul 2),
    integral_const_mul, hp, ← hY, hi] at h
  linarith only [h]

/-- The dual cubic coordinate is represented by a symmetric trace-free matrix
whose squared Frobenius norm is at most the angular mass of the field. -/
theorem self_axes_dual {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    ∃ Y : 𝕄, Yᵀ = Y ∧ Y.trace = 0 ∧
      (∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
        let L := Matrix.toEuclideanLin T
        let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
          ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
        (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j) ∧
      ‖Y‖ ^ 2 ≤ ∫ η : 𝕋, ‖b η‖ ^ 2 ∂σ := by
  let c := fun w : 𝔽 => (Real.sqrt 3)⁻¹ • ((4 * ⟪b w, w⟫) • w - b w)
  have hc : Continuous fun η : 𝕋 => c η :=
    (continuous_const (y := (Real.sqrt 3)⁻¹)).smul
      ((((continuous_const (y := (4 : ℝ))).mul
        (hb.inner (𝕜 := ℝ) continuous_subtype_val)).smul continuous_subtype_val).sub hb)
  let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, c η i * (η : 𝔽) j ∂σ)
  let K := M - (M.trace / 6) • (1 : 𝕄)
  let Y := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
  obtain ⟨hs, ht, -⟩ := self_angular_matrix M
  have hp (T : 𝕄) (hT : Tᵀ = T) (htT : T.trace = 0) :
      let L := Matrix.toEuclideanLin T
      let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
        ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
      (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j := by
    intro L H
    refine Eq.trans ?_ (self_axes_pairing (b := c) hc T hT htT).2
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
      rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [H, L, c, real_inner_smul_right, real_inner_smul_left, inner_sub_right,
      inner_sub_left, mem_sphere_zero_iff_norm.mp η.2, hr]
    ring
  exact ⟨Y, hs, ht, hp, axes_dual_norm hb (self_axes_tests_continuous Y).1 Y
    (self_axes_isometry Y hs ht).2 (hp Y hs ht)⟩

end HarmonicMap
