module

public import HarmonicMap.SixSphere.SelfFM

/-!
# Linear slope of a diagonal variation

III.1.13, `main.tex` lines 7710–7725. Keep the centered coefficient
of the correction separate from the slope of the mean. The calculation
works for any linear correction, including the signed one in III.1.14.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Real

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼}

/-- The linear coefficient of the centered product with an arbitrary linear map. -/
theorem self_z_centered (hu : IsSmoothLink 6 6 u) (W : 𝔼 →L[ℝ] 𝔼) (g : 𝔼) :
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ)).adjoint (1 : ℝ)
    (⟪g, Z⟫ : ℝ) = 7 * ∫ ξ, ⟪(ξ : 𝔼), g⟫ * ⟪W ξ, u ξ - sphereAverage u⟫ ∂μ := by
  intro Z
  have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cW : Continuous fun ξ : sphere (0 : 𝔼) 1 => W ξ :=
    W.continuous.comp continuous_subtype_val
  have h := firstHarmonic_apply (fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ))
    (cW.inner (cu.sub continuous_const)) g
  rw [finrank_euclideanSpace_fin] at h
  rw [ContinuousLinearMap.adjoint_inner_right, Real.inner_apply, h, smul_eq_mul]
  norm_num

private theorem z_direction (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (W : 𝔼 →L[ℝ] 𝔼) (k : ℝ) (g : 𝔼) :
    let G := fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ
    let v := sphereAverage u
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    reducedBilin (d := 6) 6 (hShift 6) u (fun ζ => W ζ) (k • W) G 0 =
      (⟪g, (73.5 : ℝ) • W.adjoint v + (3.5 + 15.75 * k) • Z⟫ : ℝ) / 7 := by
  intro G v Z
  have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cW : Continuous fun ξ : sphere (0 : 𝔼) 1 => W ξ :=
    W.continuous.comp continuous_subtype_val
  have cg : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hm : ∫ ξ, ⟪(ξ : 𝔼), g⟫ * ⟪v, W ξ⟫ ∂μ = ⟪g, W.adjoint v⟫ / 7 := by
    have he : ∀ ξ, (⟪v, W ξ⟫ : ℝ) = ⟪ξ, W.adjoint v⟫ := fun ξ => by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp only [he]
    rw [sphere_inner_moment]
    norm_num
  have hd : ∫ ξ, ⟪(ξ : 𝔼), g⟫ * ⟪u ξ - v, W ξ⟫ ∂μ = ⟪g, Z⟫ / 7 := by
    rw [self_z_centered hu W g]
    rw [mul_div_cancel_left₀ _ (by norm_num : (7 : ℝ) ≠ 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact congrArg (fun a : ℝ => (⟪(ξ : 𝔼), g⟫ : ℝ) * a) (real_inner_comm _ _)
  have hsum : (∫ ξ, ⟪(ξ : 𝔼), g⟫ * ⟪u ξ, W ξ⟫ ∂μ) - ⟪g, W.adjoint v⟫ / 7 =
      ⟪g, Z⟫ / 7 := by
    rw [← hd, ← hm]
    simp only [inner_sub_left, mul_sub]
    exact (integral_sub (integrable_sphere_of_continuous 6 _ (cg.mul (cu.inner cW)))
      (integrable_sphere_of_continuous 6 _ (cg.mul (continuous_const.inner cW)))).symm
  have hk : ∫ ξ, ⟪(ξ : 𝔼), g⟫ * ⟪u ξ - v, (k • W) ξ⟫ ∂μ = k * (⟪g, Z⟫ / 7) := by
    rw [← hd, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [smul_apply, real_inner_smul_right, mul_left_comm])
  unfold G
  rw [reducedBilin_clm_inner_smul hu hharm, hk, hd, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  linarith only [hsum]

/-- The mixed pairing (FM) with a correction of either sign. -/
theorem self_z_slope (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (a b c k : ℝ) (W : 𝔼 →L[ℝ] 𝔼) (g : 𝔼) :
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let G := fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ
    let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    reducedBilin (d := 6) 6 (hShift 6) u (fun ξ => (a • V + W) ξ) (b • V + k • W) G 0
      + c / √(firstHarmonicMass u) *
        reducedBilin (d := 6) 6 (hShift 6) u (fun _ => v) 0 G 0
      = (⟪g, w + ((73.5 : ℝ) • W.adjoint v + (3.5 + 15.75 * k) • Z)⟫ : ℝ) / 7 := by
  intro V v G w Z
  have h := reducedBilin_add_smul_left (e := G) hu.contDiffOn 6 (hShift 6) 1
    (contDiffOn_homExt_clm (d := 6) (a • V)) (contDiffOn_homExt_clm (d := 6) W)
    ((contDiffOn_homExt_inner_left g).smul hu.contDiffOn) (b • V) (k • W) 0
  simp only [one_smul, one_mul] at h
  rw [show (fun ξ => (a • V + W) ξ) = fun ξ => (a • V) ξ + W ξ by rfl,
    h, add_right_comm, self_mixed_slope hu hharm hs a b c g,
    z_direction hu hharm W k g, inner_add_right g w, add_div]

end HarmonicMap
