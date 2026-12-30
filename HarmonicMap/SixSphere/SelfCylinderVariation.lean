module

public import HarmonicMap.Link.Stress

/-!
# The weighted conformal variation

III.2A.2, `main.tex` lines 10556–10574. Multiply the smooth variation
z Zₐ by 1 − z². The extra term in the product rule is the contraction
of the two height derivatives.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

private theorem cylinder_ne_zero {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) : ξ ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hξ).trans_ne one_ne_zero)

private theorem cylinder_contraction {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a v : 𝔼) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let e := stdOrthonormalBasis ℝ 𝔼
    let z := fun x => (⟪x, a⟫ : ℝ)
    ∑ i, fderiv ℝ (homExt z) ξ (e i) * ⟪fderiv ℝ (homExt u) ξ (e i), v⟫ =
      ⟪conformalField u a ξ, v⟫ := by
  intro e z
  let L := innerSL ℝ v
  have h := gradInner_homExt_inner_right (contDiffOn_homExt_CLM_comp L hu.contDiffOn) a hξ
  have hn := cylinder_ne_zero hξ
  have hd := (hu.contDiffOn.differentiableOn (by norm_num)).differentiableAt
    (isOpen_compl_singleton.mem_nhds (show ξ ∈ ({0} : Set 𝔼)ᶜ from hn))
  have he : homExt (fun x => L (u x)) = L ∘ homExt u := rfl
  rw [he, gradInner, fderiv_comp ξ L.differentiableAt hd, L.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, L, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, ← real_inner_comm v] at h
  exact h

private theorem weighted_gradient {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a : 𝔼) {V : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    gradInner (homExt u) (homExt fun x => (1 - z x ^ 2) • V x) ξ =
      (1 - z ξ ^ 2) * gradInner (homExt u) (homExt V) ξ -
        2 * z ξ * ⟪conformalField u a ξ, V ξ⟫ := by
  intro z
  let Z := homExt z
  let W := homExt V
  let φ := fun x => 1 - Z x * Z x
  have hn : ({0} : Set 𝔼)ᶜ ∈ nhds ξ :=
    isOpen_compl_singleton.mem_nhds (cylinder_ne_zero hξ)
  have hz : ContDiffOn ℝ ∞ Z {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hd := ((hz.differentiableOn (by simp)).differentiableAt hn).hasFDerivAt
  have dw : DifferentiableAt ℝ W ξ := (hv.differentiableOn (by simp)).differentiableAt hn
  have hf := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ξ).sub (hd.mul hd)
  have he : homExt (fun x => (1 - z x ^ 2) • V x) = fun x => φ x • W x := by
    simp only [sq]
    rfl
  have hφ : DifferentiableAt ℝ φ ξ := hf.differentiableAt
  have hx : Z ξ = z ξ := by simp [Z, homExt, mem_sphere_zero_iff_norm.mp hξ]
  have hw : W ξ = V ξ := by simp [W, homExt, mem_sphere_zero_iff_norm.mp hξ]
  have hdφ (v : 𝔼) : fderiv ℝ φ ξ v = -(2 * z ξ * fderiv ℝ Z ξ v) := by
    have hf' := congrArg (fun A : 𝔼 →L[ℝ] ℝ => A v) hf.fderiv
    refine hf'.trans ?_
    simp only [sub_apply, zero_apply,
      add_apply, smul_apply, smul_eq_mul, hx]
    ring
  have hφ' : φ ξ = 1 - z ξ ^ 2 := by rw [show φ ξ = 1 - Z ξ * Z ξ from rfl, hx, sq]
  rw [he, ← cylinder_contraction hu a (V ξ) hξ]
  simp only [gradInner, fderiv_fun_smul hφ dw, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, hw, hdφ,
    inner_add_right, real_inner_smul_right, hφ']
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold W Z z
  ring

/-- Pointwise contribution of the variation used for (2A.1). -/
theorem self_cylinder_variation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a : 𝔼) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let X := fun x => z x • conformalField u a x
    gradInner (homExt u) (homExt fun x => (1 - z x ^ 2) • X x) ξ =
      (1 - 3 * z ξ ^ 2) * ‖conformalField u a ξ‖ ^ 2 +
        (1 - z ξ ^ 2) / 2 * (z ξ * fderiv ℝ (gradNormSq (homExt u)) ξ a) := by
  intro z X
  have hs : ContDiffOn ℝ ∞ X {0}ᶜ :=
    (contDiff_id.inner ℝ contDiff_const).contDiffOn.smul (contDiffOn_conformalField hu.contDiffOn a)
  have he : Set.EqOn (homExt X) X ({0}ᶜ : Set 𝔼) :=
    homExt_eqOn_of_homogeneous fun c hc x => by
      unfold X z
      rw [conformalField_smul u a hc, real_inner_smul_left, smul_smul]
      congr 1
      field_simp
  have hf := he.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds
    (show ξ ∈ ({0} : Set 𝔼)ᶜ from cylinder_ne_zero hξ))
  have hg : gradInner (homExt u) (homExt X) ξ = gradInner (homExt u) X ξ := by
    simp only [gradInner, hf.fderiv_eq]
  rw [weighted_gradient hu a (contDiffOn_homExt_of_contDiffOn hs) hξ, hg]
  unfold X z
  rw [gradInner_inner_smul_conformalField hu.contDiffOn a (cylinder_ne_zero hξ),
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

end HarmonicMap
