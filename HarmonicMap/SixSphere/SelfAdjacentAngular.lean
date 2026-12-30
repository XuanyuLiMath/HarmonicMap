module

public import HarmonicMap.Defs.Link
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# Angular integration by parts for adjacent degrees

III.2B.3, `main.tex` lines 11124–11150. Pair the identity on the
angular sphere with the field `q (p - id)` in Green's identity.
The radial part of the direction disappears from the derivative
of the homogeneous extension.
-/

open MeasureTheory Metric Finset
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem adjacent_angular_product {a : 𝔽 → 𝔽} {q : 𝔽 → ℝ}
    (ha : ContDiffOn ℝ ∞ (homExt a) {0}ᶜ) (hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ)
    {w : 𝔽} (hw : w ∈ sphere 0 1) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    gradInner (homExt (ContinuousLinearMap.id ℝ 𝔽)) (homExt fun x => q x • a x) w =
      q w * (∑ i, ⟪fderiv ℝ (homExt a) w (e i), e i⟫) + fderiv ℝ (homExt q) w (a w) := by
  intro e
  let T := ContinuousLinearMap.id ℝ 𝔽
  let V := fun x => q x • a x
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := hq.smul ha
  have hg : gradInner (homExt T) (homExt V) w =
      ∑ i, ⟪fderiv ℝ (homExt V) w (e i), e i⟫ := by
    rw [gradInner_comm]
    change gradInner (homExt V) (homExt fun x : 𝔽 => x) w = _
    simpa only [e, T, EuclideanSpace.basisFun_apply, ContinuousLinearMap.id_apply,
      gradInner, conformalField] using sum_inner_conformalField_clm hV T hw
  have hd : fderiv ℝ (homExt q) w (a w) =
      ∑ i, ⟪a w, e i⟫ * fderiv ℝ (homExt q) w (e i) := by
    conv_lhs => rw [← e.sum_repr' (a w)]
    simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm (a w)]
  rw [hg, hd, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold V
  rw [fderiv_homExt_smul_field hq ha (ne_of_mem_sphere hw one_ne_zero),
    homExt_apply_sphere _ hw, homExt_apply_sphere _ hw, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

private theorem adjacent_angular_direction {p : 𝔽 → 𝔽}
    (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ) (c : 𝔽) {w : 𝔽} (hw : w ∈ sphere 0 1) :
    let g := (⟪w, p w⟫ : ℝ)
    let q := fun x => (⟪p x - x, c⟫ : ℝ)
    fderiv ℝ (homExt q) w (p w - w) =
      ⟪fderiv ℝ (homExt p) w (p w - g • w), c⟫ - (⟪p w, c⟫ - g * ⟪w, c⟫) := by
  intro g q
  let T := ContinuousLinearMap.id ℝ 𝔽
  have hT := contDiffOn_homExt_clm (d := 5) T
  have hq : fderiv ℝ (homExt q) w (p w) =
      ⟪fderiv ℝ (homExt p) w (p w) - (p w - g • w), c⟫ := by
    have h₁ := hasFDerivAt_homExt_sphere hp hw
    have h₂ := hasFDerivAt_homExt_sphere hT hw
    have h₃ : fderiv ℝ (homExt T) w (p w) = p w - g • w :=
      conformalField_clm T (p w) hw
    refine (congrArg (fun L => L (p w))
      ((h₁.sub h₂).inner ℝ (hasFDerivAt_const c w)).fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, sub_apply, zero_apply, inner_zero_right, zero_add, h₃]
  have hc : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := (hp.sub hT).inner ℝ contDiffOn_const
  have hn := ne_of_mem_sphere hw one_ne_zero
  rw [map_sub, fderiv_homExt_apply_self_eq_zero hc hn, sub_zero, hq, map_sub,
    map_smul, fderiv_homExt_apply_self_eq_zero hp hn, smul_zero, sub_zero,
    inner_sub_left, inner_sub_left, real_inner_smul_left]

/-- The transverse derivative and the angular divergence term cancel after integration. -/
theorem self_adjacent_angular {p : 𝔽 → 𝔽} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ) (c : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let g := fun w => (⟪w, p w⟫ : ℝ)
    let q := fun w => (⟪p w - w, c⟫ : ℝ)
    let Tr := fun w => ∑ i, (⟪fderiv ℝ (homExt fun x => p x - x) w (e i), e i⟫ : ℝ)
    let R := fun w => (⟪fderiv ℝ (homExt p) w (p w - g w • w), c⟫ : ℝ)
    let I := fun w => R w - (⟪p w, c⟫ - g w * ⟪w, c⟫) + q w * (Tr w - 5 * (g w - 1))
    Integrable (fun η : 𝕋 => I η) σ ∧ (∫ η : 𝕋, I η ∂σ) = 0 := by
  intro e g q Tr R I
  let T := ContinuousLinearMap.id ℝ 𝔽
  let a := fun w => p w - w
  let V := fun w => q w • a w
  have hT := contDiffOn_homExt_clm (d := 5) T
  have ha : ContDiffOn ℝ ∞ (homExt a) {0}ᶜ := hp.sub hT
  have hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := ha.inner ℝ contDiffOn_const
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := hq.smul ha
  have hΔ (η : 𝕋) : ⟪Δ (homExt T) η, V η⟫ = -(5 * ⟪T η, V η⟫) := by
    rw [laplacian_homExt_linear T η η.2, real_inner_smul_left]
    norm_num
  have hi := sphere_green_identity 5 T V hT hV
  simp only [hΔ, integral_neg, neg_neg, integral_const_mul] at hi
  have i₁ := integrable_sphere_of_continuousOn 5 _
    (continuousOn_gradInner hT hV isOpen_compl_singleton)
  have i₂ := (integrable_inner_field hT hV).const_mul 5
  have he (η : 𝕋) : I η = gradInner (homExt T) (homExt V) η - 5 * ⟪T η, V η⟫ := by
    have ht : ⟪T η, V η⟫ = q η * (g η - 1) := by
      simp only [V, T, a, g, ContinuousLinearMap.id_apply, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2, one_pow]
    have hd : fderiv ℝ (homExt q) η (a η) =
        R η - (⟪p η, c⟫ - g η * ⟪(η : 𝔽), c⟫) := adjacent_angular_direction hp c η.2
    have hg : gradInner (homExt T) (homExt V) η =
        q η * Tr η + fderiv ℝ (homExt q) η (a η) := adjacent_angular_product ha hq η.2
    rw [ht, hg, hd]
    unfold I
    ring
  refine ⟨(i₁.sub i₂).congr (Filter.Eventually.of_forall fun η => (he η).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_sub i₁ i₂,
    integral_const_mul, hi, sub_self]

end HarmonicMap
