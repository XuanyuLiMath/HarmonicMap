module

public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Link.Array
import Mathlib.Tactic.Ring

/-!
# Full and weak traces of a strong rotation

III.2A.4, `main.tex` lines 10753–10771. Orthogonality eliminates the
cross term in the weak column. The other contribution from the height
equation involves only the ordinary shifted Dirichlet density.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Evaluate both rotation forms using the same scalar Jacobi form. -/
theorem self_trial_rotation {u v : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (b : 𝔼)
    (hb : ‖b‖ = 1) (ho : ∀ ξ, ⟪v ξ, b⟫ = (0 : ℝ)) (h : ℝ) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let q := fun ξ => (⟪u ξ, v ξ⟫ : ℝ)
    let Q := scalarJacobiForm h u q
    let E := fun ξ => gradNormSq (homExt v) ξ + h * ‖v ξ‖ ^ 2
    reducedTrace (d := 6) 6 h u v 0 = (∫ ξ : 𝕊, E ξ ∂μ) + 5 * Q ∧
      shiftedJacobiForm h u (arrayColumn (d := 6) u v 0 b) =
        Q + (∫ ξ : 𝕊, y ξ ^ 2 * E ξ ∂μ) := by
  intro y q Q E
  constructor
  · rw [← reducedBilin_diag, reducedBilin_eq hu hharm 6 h hv hv 0 0,
      scalarJacobiBilin_self]
    simp only [gradInner_self, real_inner_self_eq_norm_sq, currentPairing, conformalField,
      zero_apply, map_zero, inner_zero_right, mul_zero, zero_mul, sub_zero,
      Finset.sum_const_zero, integral_zero, add_zero]
    change (∫ ξ : 𝕊, E ξ ∂μ) + (6 - 1) * Q = _
    ring
  · have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
    have hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := hu.contDiffOn.inner ℝ hv
    have hyV : ContDiffOn ℝ ∞ (homExt fun ξ => y ξ • v ξ) {0}ᶜ := hy.smul hv
    have hqb : ContDiffOn ℝ ∞ (homExt fun ξ => q ξ • b) {0}ᶜ := hq.smul contDiffOn_const
    have he : arrayColumn (d := 6) u v 0 b =
        fun ξ => q ξ • b + (-1 : ℝ) • (y ξ • v ξ) := by
      funext ξ
      simp only [arrayColumn, q, y, conformalField, zero_apply, map_zero, add_zero,
        neg_one_smul, sub_eq_add_neg]
    have hz : (fun ξ => (⟪y ξ • v ξ, b⟫ : ℝ)) = fun _ => 0 := by
      funext ξ
      rw [real_inner_smul_left, ho, mul_zero]
    have hzero : scalarJacobiBilin h u (fun _ => 0) q = 0 := by
      have hz₀ : homExt (fun _ : 𝔼 => (0 : ℝ)) = fun _ => 0 := rfl
      simp [scalarJacobiBilin, gradInner, hz₀]
    rw [he, shiftedJacobiForm_add_smul h (-1) hu.contDiffOn hyV hqb,
      shiftedJacobiForm_smul_const (d := 6) h hb hq,
      shiftedJacobiForm_height_smul hu hharm h b hv,
      shiftedJacobiBilin_smul_const (d := 6) h b hyV hq, hz, hzero]
    unfold Q y E
    ring

end HarmonicMap
