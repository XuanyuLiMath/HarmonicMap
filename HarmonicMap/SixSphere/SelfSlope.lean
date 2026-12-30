module

public import HarmonicMap.SixSphere.TestRotation
public import HarmonicMap.SixSphere.TestSlopes

/-!
# The mixed pairing with a linear harmonic

III.1.7, `main.tex` lines 5945–5966. After normalization, the mixed
pairing depends only on the slopes of the mean and the even contraction.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {u : (𝔼 6) → 𝔼 6}

/-- The odd part of the link makes no contribution to the slope. -/
private theorem self_contraction_slope (hu : IsSmoothLink 6 6 u) (g : 𝔼 6) :
    ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, normalizedHarmonic u ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ⟪g, (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)⟫ / 7 := by
  let V := normalizedHarmonic u
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => V ξ :=
    V.continuous.comp continuous_subtype_val
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hz : ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪V ξ, oddPart u ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0 :=
    sphere_integral_eq_zero_of_odd (d := 6)
      (f := fun ξ => (⟪ξ, g⟫ : ℝ) * ⟪V ξ, oddPart u ξ⟫) fun ξ => by
      rw [oddPart_neg, map_neg, inner_neg_left, inner_neg_left, inner_neg_right]
      ring
  have h : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪u ξ, V ξ⟫)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), g⟫ * ⟪V ξ, evenPart u ξ⟫
          + ⟪(ξ : 𝔼 6), g⟫ * ⟪V ξ, oddPart u ξ⟫ := by
    funext ξ
    rw [← mul_add, ← inner_add_right, evenPart_add_oddPart, real_inner_comm (u ξ)]
  have ip : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪V ξ, evenPart u ξ⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cg.mul (cV.inner (continuous_evenPart cu)))
  have iz : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), g⟫ : ℝ) * ⟪V ξ, oddPart u ξ⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cg.mul (cV.inner (continuous_oddPart cu)))
  rw [h, integral_add ip iz, hz, add_zero, ContinuousLinearMap.adjoint_inner_right,
    Real.inner_apply, firstHarmonic_evenContraction hu]
  dsimp only [V]
  ring

/-- The normalized slope of the constant array. -/
private theorem self_average_slope (hu : IsSmoothLink 6 6 u)
    (hs : 0 < firstHarmonicMass u) (g : 𝔼 6) :
    ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6))
      = √(firstHarmonicMass u) * ⟪g, (normalizedHarmonic u).adjoint (sphereAverage u)⟫ / 7 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hA : firstHarmonic u g = √(firstHarmonicMass u) • normalizedHarmonic u g := by
    rw [normalizedHarmonic, smul_apply, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne',
      one_smul]
  have i : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cg.smul cu)
  rw [ContinuousLinearMap.adjoint_inner_right, ← real_inner_smul_left, ← hA,
    firstHarmonic_apply _ cu, finrank_euclideanSpace_fin, real_inner_smul_left,
    real_inner_comm (sphereAverage u), ← integral_inner i]
  simp only [real_inner_smul_right, real_inner_comm (sphereAverage u)]
  push_cast
  ring

/-- **III.1.7**, the mixed term giving the vector in (FM), divided by `-√s`. -/
theorem self_mixed_slope (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (a b c : ℝ) (g : 𝔼 6) :
    let V := normalizedHarmonic u
    let A := fun ξ => (a • V) ξ
    let M := b • V
    let G := fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ
    let m := V.adjoint (sphereAverage u)
    let w := (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    reducedBilin (d := 6) 6 (hShift 6) u A M G 0
      + c / √(firstHarmonicMass u) *
        reducedBilin (d := 6) 6 (hShift 6) u (fun _ => sphereAverage u) 0 G 0
      = (⟪g, (70 * a - 15.75 * b + 37.5 * c) • m + (3.5 * a + 15.75 * b) • w⟫ : ℝ) / 7 := by
  intro V A M G m w
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => V ξ :=
    V.continuous.comp continuous_subtype_val
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hm : ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪sphereAverage u, V ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ⟪g, m⟫ / 7 := by
    have h := sphere_inner_moment 6 g m
    have he : ∀ ξ, ⟪sphereAverage u, V ξ⟫ = ⟪ξ, m⟫ := fun ξ => by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
    simp only [he]
    rw [h]
    norm_num
  have hw : ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure (𝔼 6)) = ⟪g, w⟫ / 7 :=
    self_contraction_slope hu g
  have hd : ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, V ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ⟪g, w⟫ / 7 - ⟪g, m⟫ / 7 := by
    simp only [inner_sub_left, mul_sub]
    rw [← hw, ← hm]
    exact integral_sub (integrable_sphere_of_continuous 6 _ (cg.mul (cu.inner cV)))
      (integrable_sphere_of_continuous 6 _ (cg.mul (continuous_const.inner cV)))
  have hscale (d : ℝ) (v : (𝔼 6) → 𝔼 6) :
      ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪v ξ, (d • V) ξ⟫ ∂(sphereMeasure (𝔼 6))
        = d * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪v ξ, V ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [smul_apply, real_inner_smul_right, mul_left_comm]
  dsimp only [A, M, G]
  rw [reducedBilin_clm_inner_smul hu hharm, (reducedBilin_inner_smul_self hu hharm 6 g).2,
    hscale a u, hscale a (fun ξ => u ξ - sphereAverage u),
    hscale b (fun ξ => u ξ - sphereAverage u), hw, hd, self_average_slope hu hs,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hq := (Real.sqrt_pos.mpr hs).ne'
  change _ + c / √(firstHarmonicMass u) * (6.25 * 6 *
    (√(firstHarmonicMass u) * ⟪g, m⟫ / 7)) = _
  field_simp
  ring

end HarmonicMap
