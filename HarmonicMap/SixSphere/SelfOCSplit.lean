module

public import HarmonicMap.SixSphere.SelfOCDerivative
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Recombining the angular quadratic

III.5D.3 of `main.tex`. Apply the odd gaps to a single field
and its orthogonal splitting. The squared derivative costs add back
to the original squared norm.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem oc_diagonal (L : 𝔽 →ₗᵢ[ℝ] E) (w : E) :
    let R := L.toContinuousLinearMap.adjoint
    ‖w - L (R w)‖ ^ 2 = ‖w‖ ^ 2 - ‖R w‖ ^ 2 := by
  intro R
  have hi : ⟪w, L (R w)⟫ = ‖R w‖ ^ 2 :=
    (L.toContinuousLinearMap.adjoint_inner_left (R w) w).symm.trans
      (real_inner_self_eq_norm_sq (R w))
  rw [norm_sub_sq_real, hi, L.norm_map]
  ring

private theorem oc_subspace (a : 𝔼) (ha : ‖a‖ = 1) (L : 𝔽 →ₗᵢ[ℝ] E)
    {P : ℝ → E} (hp : ContinuousOn P (Icc (-1) 1))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := L.toContinuousLinearMap.adjoint
    let Q := ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp R
    (∫ t, c t * ‖Q (P t)‖ ^ 2 ∂ν) =
      (∫ t, c t * ‖P t‖ ^ 2 ∂ν) - (∫ t, c t * ‖R (P t)‖ ^ 2 ∂ν) := by
  intro ν R Q
  have cr : ContinuousOn (fun t => R (P t)) (Icc (-1) 1) :=
    R.continuous.comp_continuousOn hp
  have iP : Integrable (fun t => c t * ‖P t‖ ^ 2) ν :=
    self_pair_integrable a ha (hc.mul (hp.norm.pow 2))
  have iR : Integrable (fun t => c t * ‖R (P t)‖ ^ 2) ν :=
    self_pair_integrable a ha (hc.mul (cr.norm.pow 2))
  rw [← integral_sub iP iR]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← mul_sub]
  exact congrArg (c t * ·) (oc_diagonal L (P t))

omit [CompleteSpace E] in
private theorem oc_image {P X : ℝ → E} (hp : ContinuousOn P (Icc (-1) 1))
    (hx : ContinuousOn X (Icc (-1) 1)) (ep : ∀ t ∈ Icc (-1) 1, P (-t) = -P t)
    (dp : ∀ t ∈ Ioo (-1) 1, HasDerivAt P ((1 - t ^ 2)⁻¹ • X t) t)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (K : E →L[ℝ] G) :
    let Y := fun t => K (P t)
    let D := fun t => K (X t)
    ContinuousOn Y (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, Y (-t) = -Y t) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t) ∧
      (∀ t, D t - dslope Y 0 t = K (X t - dslope P 0 t)) := by
  intro Y D
  refine ⟨K.continuous.comp_continuousOn hp, K.continuous.comp_continuousOn hx, ?_, ?_, ?_⟩
  · intro t ht
    unfold Y
    rw [ep t ht, map_neg]
  · intro t ht
    exact (K.hasFDerivAt.comp_hasDerivAt t (dp t ht)).congr_deriv (map_smul K _ _)
  · intro t
    have h₀ := (dp 0 (by norm_num)).differentiableAt
    have he : dslope Y 0 t = K (dslope P 0 t) := K.dslope_comp P 0 t (fun _ => h₀)
    exact (congrArg (D t - ·) he).trans (map_sub K _ _).symm

/-- The projected coupling bound with the full degree-two derivative. -/
theorem self_oc_split (a : 𝔼) (ha : ‖a‖ = 1) [FiniteDimensional ℝ E]
    {F : ℝ → 𝔽} {P X : ℝ → E} (hf : ContinuousOn F (Icc (-1) 1))
    (hc : ContinuousOn P (Icc (-1) 1)) (hx : ContinuousOn X (Icc (-1) 1))
    (ep : ∀ t ∈ Icc (-1) 1, P (-t) = -P t)
    (dp : ∀ t ∈ Ioo (-1) 1, HasDerivAt P ((1 - t ^ 2)⁻¹ • X t) t)
    (L : 𝔽 →ₗᵢ[ℝ] E) (N : 𝔽 →L[ℝ] E) {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ w, ‖L.toContinuousLinearMap.adjoint (N w)‖ ≤ 3.56 * p * ‖w‖)
    (hn : ∀ w, ‖N w‖ ≤ 7.114 * p * ‖w‖) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    let Y := fun t => L.toContinuousLinearMap.adjoint (P t)
    let I := fun t => 2 * r t * (⟪N (F t), P t⟫ - T t * ⟪F t, Y t⟫)
    let B := fun t => 6.3536 + 1.14 * s t
    (∫ t, t • F t ∂ν) = 0 → Integrable I ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) -
        1.4 * (∫ t, ‖Y t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖P t‖ ^ 2 ∂ν) ≤
        (∫ t, I t ∂ν) + (∫ t, B t * ‖X t - dslope P 0 t‖ ^ 2 ∂ν) := by
  intro ν s r T Y I B h₀
  let R := L.toContinuousLinearMap.adjoint
  let Q := ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp R
  let Z := fun t => Q (P t)
  let D := fun t => R (X t)
  let U := fun t => Q (X t)
  let M := R.comp N
  obtain ⟨cy, cd, ey, dy, kd⟩ := oc_image hc hx ep dp R
  obtain ⟨cz, cu, ez, dz, ku⟩ := oc_image hc hx ep dp Q
  have he (t : ℝ) : ⟪M (F t), Y t⟫ + ⟪N (F t), Z t⟫ = ⟪N (F t), P t⟫ := by
    change ⟪R (N (F t)), Y t⟫ + ⟪N (F t), P t - L.toContinuousLinearMap (Y t)⟫ = _
    unfold R
    rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
    ring
  let J := fun t => 2 * r t * (⟪M (F t), Y t⟫ + ⟪N (F t), Z t⟫ - T t * ⟪F t, Y t⟫)
  have hj : J = I := by
    funext t
    unfold J I
    rw [he]
  have h : Integrable J ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) -
        7 * (∫ t, ‖Y t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖Z t‖ ^ 2 ∂ν) ≤
        (∫ t, J t ∂ν) + (∫ t, B t * ‖D t - dslope Y 0 t‖ ^ 2 ∂ν) +
          (∫ t, B t * ‖U t - dslope Z 0 t‖ ^ 2 ∂ν) :=
    self_oc_derivative a ha hf cy cz cd cu ey ez dy dz M N hp hm hn h₀
  rw [hj] at h
  refine ⟨h.1, ?_⟩
  have hZ : (∫ t, ‖Z t‖ ^ 2 ∂ν) =
      (∫ t, ‖P t‖ ^ 2 ∂ν) - (∫ t, ‖Y t‖ ^ 2 ∂ν) := by
    simpa only [one_mul] using oc_subspace a ha L hc (continuousOn_const (c := (1 : ℝ)))
  have cq : ContinuousOn (dslope P 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hc, (dp 0 (by norm_num)).differentiableAt⟩
  have cb : ContinuousOn B (Icc (-1) 1) := by unfold B s; fun_prop
  have hU : (∫ t, B t * ‖U t - dslope Z 0 t‖ ^ 2 ∂ν) =
      (∫ t, B t * ‖X t - dslope P 0 t‖ ^ 2 ∂ν) -
        (∫ t, B t * ‖D t - dslope Y 0 t‖ ^ 2 ∂ν) := by
    change (∫ t, B t * ‖Q (X t) - dslope (fun t => Q (P t)) 0 t‖ ^ 2 ∂ν) =
      _ - (∫ t, B t * ‖R (X t) - dslope (fun t => R (P t)) 0 t‖ ^ 2 ∂ν)
    simp_rw [ku, kd]
    exact oc_subspace a ha L (hx.sub cq) cb
  have hh := h.2
  rw [hZ, hU] at hh
  linarith only [hh]

end HarmonicMap
