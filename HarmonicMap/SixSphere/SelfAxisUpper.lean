module

public import HarmonicMap.SixSphere.CoreUses
public import HarmonicMap.Sphere.ParityParts
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.Sphere.ProjectionParity

/-!
# Upper bound for the conformal energy of an axis

III.1.12, `main.tex` lines 7337–7348. Retain the degree-three
contribution in the product estimate of III.1.8. Parity identifies
both odd projections with those of the axis times the even part.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 → 𝔽 k}

private theorem axis_product_degrees {g : 𝔼 → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    14 * (∫ ξ, g ξ ^ 2 ∂(sphereMeasure 𝔼)) - 14 * harmonicComponentSq 6 0 g
      - 8 * harmonicComponentSq 6 1 g + 10 * harmonicComponentSq 6 3 g ≤
        ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure 𝔼) := by
  have hm := sum_harmonicComponentSq_le hg 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm
  linarith only [hm, integral_gradNormSq_ge_degrees hg]

private theorem axis_product_gap (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    8 / 7 - 2 / 7 * ‖firstHarmonic u b‖ ^ 2 - 8 * degreeMass g 1 + 10 * degreeMass g 3
      ≤ ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼) := by
  intro g
  let f := fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), b⟫ : ℝ)
  let E := fun ξ : sphere (0 : 𝔼) 1 => gradNormSq (homExt u) ξ
  let W := fun ξ => 15 * f ξ ^ 2 - 1 - E ξ * f ξ ^ 2
  have cf : Continuous f := continuous_subtype_val.inner continuous_const
  have ce : Continuous E :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq hu.contDiffOn)
  have cw : Continuous W :=
    ((continuous_const.mul (cf.pow 2)).sub continuous_const).sub (ce.mul (cf.pow 2))
  have cy (i : Fin (k + 1)) : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ i :=
    continuous_sphere_restrict (contDiffOn_homExt_coord hu i).continuousOn
  have hi (i : Fin (k + 1)) :
      ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼)
        ≤ 2 / 7 * (firstHarmonic u b i) ^ 2 +
          8 * harmonicComponentSq 6 1 (fun ξ => g ξ i) -
          10 * harmonicComponentSq 6 3 (fun ξ => g ξ i) := by
    let c : 𝔽 k := EuclideanSpace.single i 1
    have hc (v : 𝔽 k) : ⟪v, c⟫ = v i := by simp [c, EuclideanSpace.inner_single_right]
    obtain ⟨hsm, hgrad⟩ := integral_gradNormSq_linear_mul_height hu hharm b 0 c
    simp only [hc, zero_add, hb, one_pow] at hsm hgrad
    have hgap := axis_product_degrees hsm
    have hmean := sphere_integral_inner_mul_inner hu.contDiffOn b c
    simp only [hc] at hmean
    push_cast at hmean
    rw [hgrad, harmonicComponentSq_zero hsm, hmean] at hgap
    have hodd (j : ℕ) (hj : ¬ Even j) : harmonicComponentSq 6 j (fun ξ => g ξ i) =
        harmonicComponentSq 6 j (fun ξ => ⟪ξ, b⟫ * u ξ i) := by
      have ho := harmonicComponentSq_oddPart hsm j
      rw [ite_eq_right hj] at ho
      refine Eq.trans ?_ ho
      congr 1
      funext ξ
      simp only [g, evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, inner_neg_left]
      ring
    rw [hodd 1 (by decide), hodd 3 (by decide)]
    have he : ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼) =
        14 * (∫ ξ, (f ξ * u ξ i) ^ 2 ∂(sphereMeasure 𝔼))
        - ∫ ξ, (u ξ i) ^ 2 * (f ξ ^ 2 * E ξ + (1 - f ξ ^ 2)) ∂(sphereMeasure 𝔼) := by
      have i₁ : Integrable (fun ξ => 14 * (f ξ * u ξ i) ^ 2) (sphereMeasure 𝔼) :=
        integrable_sphere_of_continuous 6 _ (continuous_const.mul ((cf.mul (cy i)).pow 2))
      have i₂ : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
          (u ξ i) ^ 2 * (f ξ ^ 2 * E ξ + (1 - f ξ ^ 2)))
          (sphereMeasure 𝔼) := integrable_sphere_of_continuous 6 _
        (((cy i).pow 2).mul (((cf.pow 2).mul ce).add (continuous_const.sub (cf.pow 2))))
      rw [← integral_const_mul, ← integral_sub i₁ i₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [W]
      ring
    rw [he]
    dsimp only [f, E]
    linarith only [hgap]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have hs : (∑ i, ∫ ξ, W ξ * (u ξ i) ^ 2 ∂(sphereMeasure 𝔼)) =
      ∫ ξ, W ξ ∂(sphereMeasure 𝔼) := by
    have iw (i : Fin (k + 1)) : Integrable (fun ξ => W ξ * (u ξ i) ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (cw.mul ((cy i).pow 2))
    rw [← integral_finsetSum _ (fun i _ => iw i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, mul_one]
  have hm : ∫ ξ, f ξ ^ 2 ∂(sphereMeasure 𝔼) = 1 / 7 := by
    have h' := sphere_inner_moment 6 b b
    simp only [← pow_two, real_inner_self_eq_norm_sq, hb] at h'
    exact h'.trans (by norm_num)
  have hw : ∫ ξ, W ξ ∂(sphereMeasure 𝔼) =
      8 / 7 - ∫ ξ, E ξ * f ξ ^ 2 ∂(sphereMeasure 𝔼) := by
    have i₁ : Integrable (fun ξ => 15 * f ξ ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cf.pow 2))
    have i₂ : Integrable (fun ξ => E ξ * f ξ ^ 2) (sphereMeasure 𝔼) :=
      integrable_sphere_of_continuous 6 _ (ce.mul (cf.pow 2))
    have i₃ : Integrable (fun ξ => 15 * f ξ ^ 2 - 1) (sphereMeasure 𝔼) :=
      i₁.sub (integrable_const _)
    unfold W
    rw [integral_sub i₃ i₂, integral_sub i₁ (integrable_const _),
      integral_const_mul, hm, integral_const, probReal_univ, one_smul]
    ring
  rw [hs, hw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum, ← Finset.mul_sum] at h
  dsimp only [E, f] at h
  unfold degreeMass
  linarith only [h]

/-- The product estimate (AX1) in a unit direction, as used in III.2B.1. -/
theorem self_axis_upper_unit (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {b : 𝔼} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    (∫ ξ, ‖conformalField u b ξ‖ ^ 2 ∂(sphereMeasure 𝔼)) ≤
      1 / 7 + (linkEnergy u - 6) / 2 + 5 * ‖firstHarmonic u b‖ ^ 2 / 7 +
        20 * degreeMass g 1 - 25 * degreeMass g 3 := by
  have hc := conformalField_stress hu hharm b
  rw [hb, one_pow, one_mul] at hc
  norm_num at hc
  have hg := axis_product_gap hu hharm hb
  dsimp only at hg ⊢
  unfold linkEnergy
  linarith only [hc, hg]

/-- The first inequality of (AX1) on any singular axis, with both projection masses. -/
theorem self_axis_upper (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (i : Fin 7) :
    let g := fun ξ : 𝔼 => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure 𝔼)) ≤
      1 / 7 + (linkEnergy u - 6) / 2 + 5 * (firstHarmonicMass u * x i) / 7 +
        20 * degreeMass g 1 - 25 * degreeMass g 3 := by
  have hl := hF.inner_firstHarmonic i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hl
  have h := self_axis_upper_unit hu hharm (e.norm_eq_one i)
  rw [hl] at h
  exact h

end HarmonicMap
