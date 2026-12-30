module

public import HarmonicMap.Defs.Link
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# Angular divergence and the rotation eigenvalue

III.2C.1, `main.tex` lines 11243–11285. Apply Green's identity to the identity
field and the product `y B` to transfer the directional derivative onto `B`.
-/

open MeasureTheory Metric Finset
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

variable {B : 𝔽 → 𝔽} {y : 𝔽 → ℝ}

/-- Integration by parts on the angular sphere for an arbitrary ambient field. -/
theorem self_mode_divergence (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let G := fun w => (⟪w, B w⟫ : ℝ)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun w => ∑ i, (⟪fderiv ℝ (homExt B) w (e i), e i⟫ : ℝ)
    (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) =
      ∫ η : 𝕋, (5 * G η - Tr η) * y η ∂σ := by
  intro G e Tr
  let T := ContinuousLinearMap.id ℝ 𝔽
  let V := fun w => y w • B w
  have hT := contDiffOn_homExt_clm (d := 5) T
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := hy.smul hB
  have hprod (η : 𝕋) : gradInner (homExt T) (homExt V) η =
      y η * Tr η + fderiv ℝ (homExt y) η (B η) := by
    have hg : gradInner (homExt T) (homExt V) η =
        ∑ i, ⟪fderiv ℝ (homExt V) η (e i), e i⟫ := by
      rw [gradInner_comm]
      change gradInner (homExt V) (homExt fun x : 𝔽 => x) η = _
      simpa only [e, T, EuclideanSpace.basisFun_apply, ContinuousLinearMap.id_apply,
        gradInner, conformalField] using sum_inner_conformalField_clm hV T η.2
    have hd : fderiv ℝ (homExt y) η (B η) =
        ∑ i, ⟪B η, e i⟫ * fderiv ℝ (homExt y) η (e i) := by
      conv_lhs => rw [← e.sum_repr' (B η)]
      simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm (B η)]
    unfold Tr
    rw [hg, hd, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold V
    rw [fderiv_homExt_smul_field hy hB (ne_of_mem_sphere η.2 one_ne_zero),
      homExt_apply_sphere _ η.2, homExt_apply_sphere _ η.2, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    ring
  have hΔ (η : 𝕋) : ⟪Δ (homExt T) η, V η⟫ = -(5 * ⟪T η, V η⟫) := by
    rw [laplacian_homExt_linear T η η.2, real_inner_smul_left]
    norm_num
  have hi := sphere_green_identity 5 T V hT hV
  simp only [hΔ, integral_neg, neg_neg, integral_const_mul] at hi
  have i₁ := integrable_sphere_of_continuousOn 5 _
    (continuousOn_gradInner hT hV isOpen_compl_singleton)
  have i₂ := (integrable_inner_field hT hV).const_mul 5
  have iD : Integrable (fun η : 𝕋 => fderiv ℝ (homExt y) η (B η)) σ := by
    refine (integrable_sphere_of_continuousOn 5 _
      ((hy.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply hB.continuousOn)).congr ?_
    exact Filter.Eventually.of_forall fun η => congrArg (fderiv ℝ (homExt y) η)
      (homExt_apply_sphere B η.2)
  have he (η : 𝕋) : (5 * G η - Tr η) * y η = fderiv ℝ (homExt y) η (B η) -
      (gradInner (homExt T) (homExt V) η - 5 * ⟪T η, V η⟫) := by
    rw [hprod]
    simp only [V, G, T, ContinuousLinearMap.id_apply, real_inner_smul_right]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_sub iD (i₁.sub' i₂),
    integral_sub i₁ i₂, integral_const_mul, hi, sub_self, sub_zero]

/-- Equation (2C.2) when the angular trace equals the rotation eigenvalue times the contraction. -/
theorem self_mode_divergence_eigen (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (ρ : ℝ)
    (ht : ∀ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt B) η (EuclideanSpace.basisFun (Fin 6) ℝ i),
      EuclideanSpace.basisFun (Fin 6) ℝ i⟫ : ℝ)) = ρ * ⟪(η : 𝔽), B η⟫) :
    (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) =
      (5 - ρ) * ∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * y η ∂σ := by
  rw [self_mode_divergence hB hy, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [ht η, sub_mul, mul_assoc]

end HarmonicMap
