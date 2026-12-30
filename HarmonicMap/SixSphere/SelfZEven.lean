module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.StressFrame
import HarmonicMap.SixSphere.ExteriorSeries
import HarmonicMap.Sphere.OddTestFunction

/-!
# The even exterior-product gain of the diagonal correction

`main.tex` III.1.13, lines 7658–7677. The mixed term costs a multiple of
the even contraction mass. Projecting the remaining positive term onto
degrees one and three gives the two axis contributions.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- The first and third harmonic masses of the even part times one coordinate. -/
theorem z_even_bessel {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (b : 𝔼) :
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • evenPart u ξ
    degreeMass g 1 + degreeMass g 3 ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂μ := by
  intro g
  have hg (α : Fin 7) : ContDiffOn ℝ ∞ (homExt fun ξ => g ξ α) {0}ᶜ :=
    (contDiffOn_homExt_inner_left b).mul (contDiffOn_homExt_evenPart_coord hu α)
  have hi (α : Fin 7) : Integrable (fun ξ : 𝕊 => g ξ α ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((continuous_sphere_restrict (hg α).continuousOn).pow 2)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [degreeMass, degreeMass, ← Finset.sum_add_distrib, integral_finsetSum _ (fun α _ => hi α)]
  refine Finset.sum_le_sum fun α _ => ?_
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    harmonicComponentSq_eq_normSq] using sum_normSq_harmonicProj_odd_le (hg α) 2

private theorem z_even_pointwise (v w p : 𝔼) (hw : ‖w‖ ^ 2 ≤ 0.22 * ⟪v, w⟫) :
    4.50 * (⟪v, w⟫ * ‖p‖ ^ 2) - 1.065 * ⟪v, p⟫ ^ 2 ≤
      26.25 * 0.4 * ((‖(0.58 : ℝ) • v + w‖ ^ 2 * ‖p‖ ^ 2 -
        ⟪(0.58 : ℝ) • v + w, p⟫ ^ 2) -
        (‖(0.58 : ℝ) • v‖ ^ 2 * ‖p‖ ^ 2 - ⟪(0.58 : ℝ) • v, p⟫ ^ 2)) := by
  have hc : ⟪w, p⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w p) 2
  have hm := hc.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖p‖))
  rw [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [hc, hm, sq_nonneg (0.22 * ⟪v, p⟫ - 2 * 0.63 * ⟪w, p⟫ : ℝ),
    sq_nonneg (⟪v, p⟫ : ℝ), sq_nonneg (⟪w, p⟫ : ℝ)]

private theorem z_even_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (V W : 𝔼 →L[ℝ] 𝔼)
    (hw : ∀ ξ, ‖W ξ‖ ^ 2 ≤ 0.22 * ⟪V ξ, W ξ⟫) :
    let P := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    4.50 * (∫ ξ, ⟪V ξ, W ξ⟫ * ‖evenPart u ξ‖ ^ 2 ∂μ) -
        1.065 * (∫ ξ, ⟪V ξ, evenPart u ξ⟫ ^ 2 ∂μ) ≤
      26.25 * 0.4 * (P ((0.58 : ℝ) • V + W) - P ((0.58 : ℝ) • V)) := by
  intro P
  have cp := continuous_evenPart_sphere hu
  have ca (A : 𝔼 →L[ℝ] 𝔼) : Continuous fun ξ : 𝕊 => A ξ :=
    A.continuous.comp continuous_subtype_val
  have ia (A : 𝔼 →L[ℝ] 𝔼) : Integrable (fun ξ : 𝕊 =>
      ‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((((ca A).norm.pow 2).mul (cp.norm.pow 2)).sub (((ca A).inner cp).pow 2))
  have ib : Integrable (fun ξ : 𝕊 => ⟪V ξ, W ξ⟫ * ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ca V).inner (ca W)).mul (cp.norm.pow 2))
  have ic : Integrable (fun ξ : 𝕊 => ⟪V ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ca V).inner cp).pow 2)
  unfold P
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ib.const_mul _) (ic.const_mul _), ← integral_sub (ia _) (ia _),
    ← integral_const_mul]
  refine integral_mono ((ib.const_mul _).sub (ic.const_mul _))
    (((ia _).sub (ia _)).const_mul _) fun ξ => ?_
  exact z_even_pointwise (V ξ) (W ξ) (evenPart u ξ) (hw ξ)

private theorem z_even_axis_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (U : TestCoeffs) :
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    (∑ i, x i * U.p i * (∫ ξ, ‖g i ξ‖ ^ 2 ∂μ)) =
      ∫ ξ, ⟪normalizedHarmonic u ξ, corrMap u e U ξ⟫ * ‖evenPart u ξ‖ ^ 2 ∂μ := by
  intro g
  have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 => ‖g i ξ‖ ^ 2) μ := by
    have ch : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    exact integrable_sphere_of_continuous 6 _ ((ch.smul (continuous_evenPart_sphere hu)).norm.pow 2)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (x i * U.p i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [corrMap, ContinuousLinearMap.comp_apply,
    (normSq_normalizedHarmonic_sourceDiag hF hs U.p ξ).2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
  ring

/-- The increment of the even exterior product in III.1.13 after adding the
diagonal correction, including both projected masses in (AX1). -/
theorem self_z_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (U : TestCoeffs)
    (ha : U.a = 0.58) (hp : ∀ i, 0 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.22) :
    let V := normalizedHarmonic u
    let W := corrMap u e U
    let P := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    4.50 * (∑ i, x i * U.p i * (degreeMass (g i) 1 + degreeMass (g i) 3)) -
        1.065 * evenContractionMass u ≤
      26.25 * 0.4 * (P (U.a • V + W) - P (U.a • V)) := by
  intro V W P g
  have hx (i : Fin 7) : 0 ≤ x i := by
    rw [← normSq_normalizedHarmonic_basis hF hs]
    exact sq_nonneg _
  have hw (ξ : 𝔼) : ‖W ξ‖ ^ 2 ≤ 0.22 * ⟪V ξ, W ξ⟫ := by
    obtain ⟨h₁, h₂⟩ := normSq_normalizedHarmonic_sourceDiag hF hs U.p ξ
    unfold W V corrMap
    rw [ContinuousLinearMap.comp_apply, h₁, h₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc (0.22 : ℝ), sq (U.p i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp' i) (hp i))
      (mul_nonneg (hx i) (sq_nonneg _))
  rw [ha]
  refine le_trans (sub_le_sub ?_ le_rfl) (z_even_integral hu V W hw)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ ∑ i, x i * U.p i * (∫ ξ, ‖g i ξ‖ ^ 2 ∂μ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (z_even_bessel hu (e i))
        (mul_nonneg (hx i) (hp i))
    _ = _ := z_even_axis_integral hu hF hs U

end HarmonicMap
