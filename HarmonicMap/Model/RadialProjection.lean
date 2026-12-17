module

public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Calculus.ConformalField
public import HarmonicMap.Calculus.Harmonic
public import HarmonicMap.Calculus.RaySplit
public import HarmonicMap.Link.AffineEnergy
public import HarmonicMap.Port.Polar
public import HarmonicMap.Port.RadialHardySharp
public import HarmonicMap.Sphere.TangentField

/-!
# The radial projection is a stable harmonic map

`main.tex` `lem:model` and the converse in `pr:link` (lines 273–284), for the map `N(x) = x / |x|`
on `ℝ^{d+1} \ {0}`: it is harmonic with `|∇N|² = d / |x|²`, and its second variation is nonnegative
for `d ≥ 3`. For an admissible `Ψ` the second variation is the sum of

* a radial part `∫ (|∂_r Ψ|² - h |Ψ|² / |x|²)`, nonnegative by the Hardy inequality on every ray,
  and
* an angular part `∫ (|∇Ψ|² - |∂_r Ψ|² + (h - d) |Ψ|² / |x|²)`, nonnegative by the link inequality
  `∫ |dW|² ≥ 2 ∫ |W|²` on every sphere, since `2 + h - d = (d - 3)² / 4`.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- A function that is continuous off `0` and vanishes outside a compact set avoiding `0` is
integrable. -/
private theorem integrable_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {f : E → ℝ} {K : Set E}
    (hK : IsCompact K) (h0 : (0 : E) ∉ K) (hf : ContinuousOn f {0}ᶜ) (hz : ∀ x ∉ K, f x = 0) :
    Integrable f (volume : Measure E) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have hev : f =ᶠ[nhds (0 : E)] fun _ => 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds h0) fun y hy => hz y hy
      exact continuousAt_const.congr hev.symm
    · exact hf.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

/-- The weighted Hardy inequality for a smooth compactly supported curve in a Euclidean space. -/
private theorem radialHardy_weighted_le_curve {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) (m : ℕ) :
    0 ≤ ∫ r in Ioi (0 : ℝ),
      (r ^ (m + 2) * ‖deriv γ r‖ ^ 2 - ((m + 1 : ℝ) / 2) ^ 2 * (r ^ m * ‖γ r‖ ^ 2)) := by
  set b := stdOrthonormalBasis ℝ F with hb
  have hgs : ∀ i, ContDiff ℝ ∞ fun r => (⟪b i, γ r⟫ : ℝ) := fun i => contDiff_const.inner ℝ hγ
  have hgc : ∀ i, HasCompactSupport fun r => (⟪b i, γ r⟫ : ℝ) := fun i =>
    hγc.comp_left (g := fun y => (⟪b i, y⟫ : ℝ)) (inner_zero_right _)
  have hgd : ∀ i r, deriv (fun r => (⟪b i, γ r⟫ : ℝ)) r = ⟪b i, deriv γ r⟫ := fun i r =>
    ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt r
      ((hγ.differentiable (by simp)) r).hasDerivAt).deriv
  have hI : ∀ (n : ℕ) (g : ℝ → ℝ), Continuous g → HasCompactSupport g →
      IntegrableOn (fun r : ℝ => r ^ n * g r ^ 2) (Ioi 0) := fun n g hg hgc => by
    have h1 : Continuous fun r : ℝ => r ^ n * g r ^ 2 := by fun_prop
    have h2 : HasCompactSupport fun r : ℝ => r ^ n * g r ^ 2 :=
      HasCompactSupport.intro hgc.isCompact fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx]; ring
    exact (h1.integrable_of_hasCompactSupport h2).integrableOn
  have hI1 : ∀ i, IntegrableOn
      (fun r : ℝ => r ^ (m + 2) * deriv (fun r => (⟪b i, γ r⟫ : ℝ)) r ^ 2) (Ioi 0) := fun i =>
    hI _ _ ((hgs i).continuous_deriv (by simp)) (hgc i).deriv
  have hI2 : ∀ i, IntegrableOn (fun r : ℝ => r ^ m * (⟪b i, γ r⟫ : ℝ) ^ 2) (Ioi 0) := fun i =>
    hI _ _ (hgs i).continuous (hgc i)
  have hEq : ∀ r : ℝ, r ^ (m + 2) * ‖deriv γ r‖ ^ 2 - ((m + 1 : ℝ) / 2) ^ 2 * (r ^ m * ‖γ r‖ ^ 2)
      = ∑ i, (r ^ (m + 2) * deriv (fun r => (⟪b i, γ r⟫ : ℝ)) r ^ 2
          - ((m + 1 : ℝ) / 2) ^ 2 * (r ^ m * (⟪b i, γ r⟫ : ℝ) ^ 2)) := fun r => by
    simp only [hgd]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      b.sum_sq_inner_right, b.sum_sq_inner_right]
  simp only [hEq]
  rw [integral_finsetSum]
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [integral_sub (hI1 i) ((hI2 i).const_mul _), integral_const_mul]
    exact sub_nonneg.mpr (radialHardy_weighted_le ((hgs i).of_le (by simp)) (hgc i) m)
  · exact fun i _ => (hI1 i).sub ((hI2 i).const_mul _)

/-- The radial part of the second variation is nonnegative: the Hardy inequality on every ray. -/
theorem integral_radialPart_nonneg {d : ℕ} (hd : 2 ≤ d) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin (d + 1)) → F} (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ)
    (hint : Integrable fun x => ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2
      - hShift d * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) :
    0 ≤ ∫ x, (‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2 - hShift d * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) := by
  rw [integral_polar (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) _ hint]
  refine integral_nonneg fun u => ?_
  obtain ⟨v, hv⟩ := u
  have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvn
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by
    rw [finrank_euclideanSpace_fin]; rfl
  have hray : ContDiff ℝ ∞ fun r : ℝ => Ψ (r • v) := hΨ.comp (contDiff_id.smul contDiff_const)
  have hrayc : HasCompactSupport fun r : ℝ => Ψ (r • v) :=
    hc.comp_isClosedEmbedding (isClosedEmbedding_smul_left hv0)
  have hder : ∀ r : ℝ, deriv (fun r : ℝ => Ψ (r • v)) r = fderiv ℝ Ψ (r • v) v := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => r • v) v r := by
      simpa using (hasDerivAt_id r).smul_const v
    exact (((hΨ.differentiable (by simp)) (r • v)).hasFDerivAt.comp_hasDerivAt r h1).deriv
  have hH := radialHardy_weighted_le_curve hray hrayc (d - 2)
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
  change 0 ≤ ∫ r : Ioi (0 : ℝ), (‖fderiv ℝ Ψ (r.1 • v) (‖r.1 • v‖⁻¹ • r.1 • v)‖ ^ 2
    - hShift d * (‖r.1 • v‖ ^ 2)⁻¹ * ‖Ψ (r.1 • v)‖ ^ 2)
      ∂Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1)
  rw [hfr, integral_ioiPow d (fun r : ℝ => ‖fderiv ℝ Ψ (r • v) (‖r • v‖⁻¹ • r • v)‖ ^ 2
    - hShift d * (‖r • v‖ ^ 2)⁻¹ * ‖Ψ (r • v)‖ ^ 2)]
  refine hH.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  have hr0 : (0 : ℝ) < r := hr
  have hn : ‖r • v‖ = r := by
    rw [norm_smul, hvn, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  have hpow : r ^ d = r ^ (d - 2) * r ^ 2 := by rw [← pow_add]; congr 1; omega
  simp only [hder, hn]
  rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, hcast, hShift, smul_eq_mul, pow_add, hpow]
  field_simp
  ring

/-- The angular part of the second variation is nonnegative for a field tangent to the spheres:
the link inequality on every sphere. -/
theorem integral_angularPart_nonneg {d : ℕ} (hd : 3 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))} (hΨ : ContDiff ℝ ∞ Ψ)
    (htan : ∀ x, ⟪x, Ψ x⟫ = 0)
    (hint : Integrable fun x => gradNormSq Ψ x - ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2
      + (hShift d - d) * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) :
    0 ≤ ∫ x, (gradNormSq Ψ x - ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2
      + (hShift d - d) * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) := by
  have hp := integrable_polar_prod (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) _ hint
  rw [integral_polar_prod (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
    integral_prod_symm _ hp]
  refine integral_nonneg fun r => ?_
  have hr : (0 : ℝ) < r.1 := r.2
  set W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun ζ => Ψ (r.1 • ζ) with hWdef
  have hWs : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn
      (show ContDiff ℝ ∞ W from hΨ.comp (contDiff_id.const_smul r.1)).contDiffOn
  have hWt : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ⟪ξ, W ξ⟫ = 0 := fun ξ _ => by
    have h := htan (r.1 • ξ)
    rw [real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left hr.ne'
  have hlink := two_mul_integral_normSq_le_of_tangent (by omega) hWs hWt
  have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq Ψ (r.1 • (u : EuclideanSpace ℝ (Fin (d + 1))))
        - ‖fderiv ℝ Ψ (r.1 • (u : EuclideanSpace ℝ (Fin (d + 1))))
            (‖r.1 • (u : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹
              • r.1 • (u : EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2
        + (hShift d - d) * (‖r.1 • (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)⁻¹
            * ‖Ψ (r.1 • (u : EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2
      = (r.1 ^ 2)⁻¹ * (gradNormSq (homExt W) u + (hShift d - d) * ‖W u‖ ^ 2) := fun u => by
    have hn : ‖r.1 • (u : EuclideanSpace ℝ (Fin (d + 1)))‖ = r.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
      gradNormSq_smul_sphere_eq (hΨ.differentiable (by simp)) hr u.2]
    ring
  change 0 ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, _ ∂_
  simp only [hpt]
  rw [integral_const_mul, integral_toSphere_eq_real_smul_sphereMeasure]
  have hcW : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => W ξ :=
    continuous_sphere_restrict hWs.continuousOn
  have hcG : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt W) ξ :=
    (contDiffOn_gradNormSq hWs isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have i1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt W) ξ) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hcG
  have i2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (hShift d - d) * ‖W ξ‖ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (hcW.norm.pow 2))
  have hN : 0 ≤ ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_nonneg fun _ => by positivity
  have hsh : 0 ≤ 2 + (hShift d - d) := by
    rw [hShift]; nlinarith [sq_nonneg ((d : ℝ) - 3)]
  have hfin : 0 ≤ ∫ ξ, (gradNormSq (homExt W) ξ + (hShift d - d) * ‖W ξ‖ ^ 2)
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [integral_add i1 i2, integral_const_mul]
    nlinarith [mul_nonneg hsh hN]
  exact mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg hfin)

/-- `|∇N|² = d / |x|²` for `N(x) = x / |x|`. -/
theorem gradNormSq_normalize {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    gradNormSq (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖⁻¹ • y) x
      = (d : ℝ) * (‖x‖ ^ 2)⁻¹ := by
  have hs : ContDiffOn ℝ ∞ (homExt fun y : EuclideanSpace ℝ (Fin (d + 1)) => y)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_of_contDiffOn contDiff_id.contDiffOn
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx
  have h1 := gradNormSq_homExt_smul hs hpos (x := ‖x‖⁻¹ • x) (by
    rw [Ne, smul_eq_zero]; simp [hx])
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h1
  have h2 := gradNormSq_homExt_affine (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) 0
    (ContinuousLinearMap.id ℝ _) 1 (fun ξ _ => by simp) (fun x y => by simp) _ hmem
  change gradNormSq (homExt fun y => y) x = _
  rw [h1, h2, finrank_euclideanSpace_fin]
  push_cast; ring

/-- `N(x) = x / |x|` satisfies the harmonic-map equation off the origin. -/
theorem isHarmonicMapOn_normalize {d : ℕ} :
    IsHarmonicMapOn (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖⁻¹ • y) {0}ᶜ := by
  have hs : ContDiffOn ℝ ∞ (homExt fun y : EuclideanSpace ℝ (Fin (d + 1)) => y)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_of_contDiffOn contDiff_id.contDiffOn
  refine isHarmonicMapOn_homExt_compl_zero (u := fun y => y) hs fun ξ hξ => ?_
  have h1 := laplacian_homExt_linear
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))) ξ hξ
  have h2 := gradNormSq_homExt_affine (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) 0
    (ContinuousLinearMap.id ℝ _) 1 (fun ξ _ => by simp) (fun x y => by simp) _ hξ
  have h3 : homExt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) ξ = ξ := by
    simp [homExt, mem_sphere_zero_iff_norm.mp hξ]
  simp only [ContinuousLinearMap.id_apply] at h1
  rw [h1, h2, h3]
  module

/-- The second variation of `N(x) = x / |x|` is nonnegative on admissible fields, for `d ≥ 3`. -/
theorem secondVariation_normalize_nonneg {d : ℕ} (hd : 3 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hΨ : IsAdmissibleVariation (fun y => ‖y‖⁻¹ • y) Ψ) :
    0 ≤ secondVariation (fun y => ‖y‖⁻¹ • y) Ψ := by
  obtain ⟨hs, hc, h0, hperp⟩ := hΨ
  have htan : ∀ x, ⟪x, Ψ x⟫ = 0 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h := hperp x
      rw [real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hd1 : Continuous (fderiv ℝ Ψ) := hs.continuous_fderiv (by simp)
  have hΨ0 : ∀ x ∉ tsupport Ψ, Ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdΨ0 : ∀ x ∉ tsupport Ψ, fderiv ℝ Ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  have hn : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹) {0}ᶜ :=
    continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr hx
  have hn2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (‖x‖ ^ 2)⁻¹) {0}ᶜ :=
    (continuous_norm.pow 2).continuousOn.inv₀ fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have cR : ContinuousOn (fun x => ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2) {0}ᶜ :=
    ((hd1.continuousOn.clm_apply (hn.smul continuousOn_id)).norm).pow 2
  have cΨ : ContinuousOn (fun x => ‖Ψ x‖ ^ 2) {0}ᶜ := (hs.continuous.norm.pow 2).continuousOn
  have cG : ContinuousOn (gradNormSq Ψ) {0}ᶜ :=
    (contDiffOn_gradNormSq (contDiffOn_univ.mpr hs) isOpen_univ).continuousOn.mono (subset_univ _)
  have i1 : Integrable (fun x => ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2
      - hShift d * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) :=
    integrable_of_continuousOn_compl_zero hc h0
      (cR.sub ((continuousOn_const.mul hn2).mul cΨ)) fun x hx => by simp [hΨ0 x hx, hdΨ0 x hx]
  have i2 : Integrable (fun x => gradNormSq Ψ x - ‖fderiv ℝ Ψ x (‖x‖⁻¹ • x)‖ ^ 2
      + (hShift d - d) * (‖x‖ ^ 2)⁻¹ * ‖Ψ x‖ ^ 2) :=
    integrable_of_continuousOn_compl_zero hc h0
      ((cG.sub cR).add ((continuousOn_const.mul hn2).mul cΨ)) fun x hx => by
        simp [hΨ0 x hx, hdΨ0 x hx, gradNormSq]
  have h1 := integral_radialPart_nonneg (by omega) hs hc i1
  have h2 := integral_angularPart_nonneg hd hs htan i2
  have h3 := add_nonneg h1 h2
  rw [← integral_add i1 i2] at h3
  unfold secondVariation
  refine h3.trans_eq (integral_congr_ae (.of_forall fun x => ?_))
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hΨ0 0 h0, hdΨ0 0 h0]
  · simp only [gradNormSq_normalize hx]; ring

/-- `x ↦ L (x / |x|)` is a smooth stable harmonic map `ℝ^{d+1} \ {0} → S^d`, homogeneous of degree
zero, for every linear isometry equivalence `L` and `d ≥ 3`. -/
theorem isStableTangentMap_linearIsometryEquiv_normalize {d : ℕ} (hd : 3 ≤ d)
    (L : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    IsStableTangentMap (d + 1) d fun x => L (‖x‖⁻¹ • x) := by
  have hN : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (g := fun y => y) contDiff_id.contDiffOn
  refine { contDiffOn := L.contDiff.comp_contDiffOn hN
           mapsTo_sphere := fun x hx => ?_
           homogeneous := fun c hc x => ?_
           harmonic := fun x hx => ?_
           stable := fun Ψ hΨ => ?_ }
  · rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  · -- `L` commutes with `Δ` and preserves `|∇·|²`.
    have hC : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x) x :=
      (hN.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by norm_cast)
    have h2 := hC.laplacian_CLM_comp_left (l := L.toContinuousLinearEquiv.toContinuousLinearMap)
    change Laplacian.laplacian (fun y => L (‖y‖⁻¹ • y)) x = _ at h2
    rw [h2, gradNormSq_linearIsometryEquiv_comp L]
    simpa [map_add, map_smul] using congrArg L (isHarmonicMapOn_normalize x hx)
  · -- Conjugate the test field by `L`.
    obtain ⟨hs, hc, h0, hp⟩ := hΨ
    have hts : tsupport (fun x => L.symm (Ψ x)) ⊆ tsupport Ψ := closure_mono fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      exact fun h => hx (by simp [h])
    have hadm : IsAdmissibleVariation (fun y => ‖y‖⁻¹ • y) (fun x => L.symm (Ψ x)) :=
      ⟨L.symm.contDiff.comp hs, hc.comp_left (map_zero _), fun h => h0 (hts h), fun x => by
        rw [← L.inner_map_map, L.apply_symm_apply]
        exact hp x⟩
    refine (secondVariation_normalize_nonneg hd hadm).trans_eq ?_
    unfold secondVariation
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gradNormSq_linearIsometryEquiv_comp, L.symm.norm_map]

end HarmonicMap
