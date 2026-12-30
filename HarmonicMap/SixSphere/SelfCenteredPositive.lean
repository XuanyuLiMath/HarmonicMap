module

public import HarmonicMap.SixSphere.SelfZEven
import HarmonicMap.SixSphere.TestLinear
import HarmonicMap.SixSphere.EvenOddPart

/-!
# The even exterior product in the centered variation

In `main.tex` III.1.14 the shift by `0.026 V` makes all multipliers
nonnegative. On restoring the original correction, project only the
positive terms onto degrees one and three and retain the integral
with the negative weights.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem centered_pointwise (v w p : 𝔼)
    (hw : ‖w + (0.026 : ℝ) • v‖ ^ 2 ≤ 0.126 * ⟪v, w + (0.026 : ℝ) • v⟫) :
    12.18 * ((0.69 * ⟪v, w⟫ - 0.31 * 0.026 * ‖v‖ ^ 2) * ‖p‖ ^ 2) -
        0.924 * ⟪v, p⟫ ^ 2 ≤
      26.25 * 0.4 * ((‖(0.58 : ℝ) • v + w‖ ^ 2 * ‖p‖ ^ 2 -
        ⟪(0.58 : ℝ) • v + w, p⟫ ^ 2) -
        (‖(0.58 : ℝ) • v‖ ^ 2 * ‖p‖ ^ 2 - ⟪(0.58 : ℝ) • v, p⟫ ^ 2)) := by
  have hc (y : 𝔼) : ⟪y, p⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y p) 2
  have hm := (hc _).trans (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖p‖))
  rw [inner_add_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hm
  have hmix : ⟪v, p⟫ * ⟪w, p⟫ ≤
      0.31 * (⟪v, w⟫ + 0.026 * ‖v‖ ^ 2) * ‖p‖ ^ 2 + (0.126 / 1.24 - 0.026) * ⟪v, p⟫ ^ 2 := by
    have h := sq_nonneg (0.126 * ⟪v, p⟫ - 0.62 * (⟪w, p⟫ + 0.026 * ⟪v, p⟫) : ℝ)
    ring_nf
    linarith only [h, hm]
  rw [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [hc w, hmix, sq_nonneg (⟪v, p⟫ : ℝ)]

private theorem centered_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (V W : 𝔼 →L[ℝ] 𝔼)
    (hw : ∀ ξ, ‖W ξ + (0.026 : ℝ) • V ξ‖ ^ 2 ≤
      0.126 * ⟪V ξ, W ξ + (0.026 : ℝ) • V ξ⟫) :
    let P := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    12.18 * (∫ ξ, (0.69 * ⟪V ξ, W ξ⟫ - 0.31 * 0.026 * ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
        0.924 * (∫ ξ, ⟪V ξ, evenPart u ξ⟫ ^ 2 ∂μ) ≤
      26.25 * 0.4 * (P ((0.58 : ℝ) • V + W) - P ((0.58 : ℝ) • V)) := by
  intro P
  have cp := continuous_evenPart_sphere hu
  have ca (A : 𝔼 →L[ℝ] 𝔼) : Continuous fun ξ : 𝕊 => A ξ :=
    A.continuous.comp continuous_subtype_val
  have ia (A : 𝔼 →L[ℝ] 𝔼) : Integrable (fun ξ : 𝕊 =>
      ‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((((ca A).norm.pow 2).mul (cp.norm.pow 2)).sub (((ca A).inner cp).pow 2))
  have ib : Integrable (fun ξ : 𝕊 =>
      (0.69 * ⟪V ξ, W ξ⟫ - 0.31 * 0.026 * ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (((continuous_const.mul ((ca V).inner (ca W))).sub
        (continuous_const.mul ((ca V).norm.pow 2))).mul (cp.norm.pow 2))
  have ic : Integrable (fun ξ : 𝕊 => ⟪V ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ca V).inner cp).pow 2)
  unfold P
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ib.const_mul _) (ic.const_mul _), ← integral_sub (ia _) (ia _),
    ← integral_const_mul]
  refine integral_mono ((ib.const_mul _).sub (ic.const_mul _))
    (((ia _).sub (ia _)).const_mul _) fun ξ => ?_
  exact centered_pointwise (V ξ) (W ξ) (evenPart u ξ) (hw ξ)

private theorem centered_axis_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (U : TestCoeffs) :
    let V := normalizedHarmonic u
    let W := corrMap u e U
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    let S := fun i => x i * U.p i
    let B := fun i => 0.31 * 0.026 * x i + 0.69 * max (-(S i)) 0
    let F := fun ξ : 𝔼 => ∑ i, B i * (⟪ξ, e i⟫ : ℝ) ^ 2
    0.69 * (∑ i, max (S i) 0 * (∫ ξ, ‖g i ξ‖ ^ 2 ∂μ)) -
        (∫ ξ, F ξ * ‖evenPart u ξ‖ ^ 2 ∂μ) =
      ∫ ξ, (0.69 * ⟪V ξ, W ξ⟫ - 0.31 * 0.026 * ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ := by
  intro V W g S B F
  have cp := continuous_evenPart_sphere hu
  have ch (i : Fin 7) : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 => ‖g i ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ch i).smul cp).norm.pow 2)
  have cF : Continuous fun ξ : 𝕊 => F ξ :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((ch i).pow 2)
  have iF : Integrable (fun ξ : 𝕊 => F ξ * ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cF.mul (cp.norm.pow 2))
  simp_rw [← integral_const_mul]
  have hi' := fun i (_ : i ∈ Finset.univ) => (hi i).const_mul (max (S i) 0)
  rw [← integral_finsetSum _ hi', ← integral_const_mul,
    ← integral_sub ((integrable_finsetSum _ hi').const_mul _) iF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only [F, V, W]
  rw [corrMap, ContinuousLinearMap.comp_apply,
    (normSq_normalizedHarmonic_sourceDiag hF hs U.p ξ).2,
    normSq_normalizedHarmonic_eq hF hs]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g B
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (e i)]
  rw [show max (S i) 0 = S i + max (-(S i)) 0 from
    sub_eq_iff_eq_add.mp (max_zero_sub_max_neg_zero_eq_self (S i))]
  unfold S
  ring

/-- The positive degree-one and degree-three contributions of the signed
diagonal correction, with the negative weights collected in `F`. -/
theorem self_centered_positive {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (U : TestCoeffs)
    (ha : U.a = 0.58) (hp : ∀ i, -0.026 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.10) :
    let V := normalizedHarmonic u
    let W := corrMap u e U
    let P := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    let S := fun i => x i * U.p i
    let B := fun i => 0.31 * 0.026 * x i + 0.69 * max (-(S i)) 0
    let F := fun ξ : 𝔼 => ∑ i, B i * (⟪ξ, e i⟫ : ℝ) ^ 2
    12.18 * (0.69 * (∑ i, max (S i) 0 * (degreeMass (g i) 1 + degreeMass (g i) 3)) -
        (∫ ξ, F ξ * ‖evenPart u ξ‖ ^ 2 ∂μ)) - 0.924 * evenContractionMass u ≤
      26.25 * 0.4 * (P (U.a • V + W) - P (U.a • V)) := by
  intro V W P g S B F
  have hx (i : Fin 7) : 0 ≤ x i := by
    rw [← normSq_normalizedHarmonic_basis hF hs]
    exact sq_nonneg _
  have hw (ξ : 𝔼) : ‖W ξ + (0.026 : ℝ) • V ξ‖ ^ 2 ≤
      0.126 * ⟪V ξ, W ξ + (0.026 : ℝ) • V ξ⟫ := by
    let t := fun i => U.p i + 0.026
    have he : sourceDiag e t ξ = sourceDiag e U.p ξ + (0.026 : ℝ) • ξ := by
      rw [← sourceDiag_const e 0.026 ξ]
      simp only [sourceDiag_apply, t, add_mul, add_smul, Finset.sum_add_distrib]
    have hW : W ξ + (0.026 : ℝ) • V ξ = V (sourceDiag e t ξ) := by
      rw [he, map_add, map_smul]
      rfl
    obtain ⟨h₁, h₂⟩ := normSq_normalizedHarmonic_sourceDiag hF hs t ξ
    rw [hW]
    unfold V
    rw [h₁, h₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc (0.126 : ℝ), sq (t i)]
    have ht : 0 ≤ t i := by unfold t; linarith only [hp i]
    have ht' : t i ≤ 0.126 := by unfold t; linarith only [hp' i]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' ht)
      (mul_nonneg (hx i) (sq_nonneg _))
  rw [ha]
  refine le_trans (sub_le_sub ?_ le_rfl) (centered_integral hu V W hw)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (sub_le_sub ?_ le_rfl) (centered_axis_integral hu hF hs U).le
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (z_even_bessel hu (e i)) (le_max_right _ _)

end HarmonicMap
