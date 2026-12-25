module

public import HarmonicMap.SixSphere.AngularLength
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Analysis.IntegralCauchySchwarz

/-!
# The pairing of the length of a linear map with a quadratic form

`main.tex` lines 3430–3440. For a linear map `L` on `ℝ⁷` and a symmetric operator `T` with trace
zero, `8 |∫ |L ξ| ⟨ξ, T ξ⟩| ≤ ∫ |L T ξ|` over `S⁶`. The length is smoothed to `√(|L ξ|² + δ²)`, and
the integral of a tangential derivative is six times the first moment.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ}

/-- The smoothed length `√(|L ξ|² + c)`, extended by degree zero, is smooth off the origin. -/
theorem contDiffOn_homExt_sqrt_normSq_add (L : (𝔼 6) →L[ℝ] 𝔼 k) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ∞ (homExt fun η => √(‖L η‖ ^ 2 + c)) ({0}ᶜ : Set (𝔼 6)) := by
  refine contDiffOn_homExt_of_contDiffOn ?_
  refine ContDiffOn.sqrt ?_ fun y _ => ?_
  · exact ((L.contDiff.norm_sq ℝ).add contDiff_const).contDiffOn
  · positivity

/-- The derivative of `√(|L ζ|² + c) ⟨ζ, w⟩` in the direction `v`, on the sphere. -/
theorem fderiv_homExt_smoothLength_mul (L : (𝔼 6) →L[ℝ] 𝔼 k) {c : ℝ} (hc : 0 < c) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v w : 𝔼 6) :
    fderiv ℝ (homExt fun ζ => √(‖L ζ‖ ^ 2 + c) * ⟪ζ, w⟫) ξ v
      = √(‖L ξ‖ ^ 2 + c) * (⟪v, w⟫ - ⟪ξ, v⟫ * ⟪ξ, w⟫)
        + ⟪ξ, w⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ, v⟫ / √(‖L ξ‖ ^ 2 + c)) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ∈ ({0}ᶜ : Set (𝔼 6)) := fun h0 => by
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hξn
    exact zero_ne_one hξn
  have hfix : ‖ξ‖⁻¹ • ξ = ξ := by rw [hξn, inv_one, one_smul]
  have h1 : DifferentiableAt ℝ (homExt fun ζ : 𝔼 6 => √(‖L ζ‖ ^ 2 + c)) ξ :=
    ((contDiffOn_homExt_sqrt_normSq_add L hc).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, w⟫ : ℝ)) ξ :=
    ((contDiffOn_homExt_of_contDiffOn
      (contDiff_id.inner ℝ contDiff_const).contDiffOn).contDiffAt
        (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
  have e1 : (homExt fun ζ : 𝔼 6 => √(‖L ζ‖ ^ 2 + c) * ⟪ζ, w⟫)
      = fun y => (homExt fun ζ : 𝔼 6 => √(‖L ζ‖ ^ 2 + c)) y
          * (homExt fun ζ : 𝔼 6 => (⟪ζ, w⟫ : ℝ)) y := rfl
  have h3 : HasFDerivAt (fun ζ : 𝔼 6 => (⟪ζ, w⟫ : ℝ)) (innerSL ℝ w) ξ := by
    have h := (innerSL ℝ w).hasFDerivAt (x := ξ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => ?_)
    change (⟪ζ, w⟫ : ℝ) = ⟪w, ζ⟫
    exact real_inner_comm _ _
  have h4 : fderiv ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, w⟫ : ℝ)) ξ v = ⟪v, w⟫ - ⟪ξ, v⟫ * ⟪ξ, w⟫ := by
    rw [fderiv_homExt_of_differentiableAt hξ h3.differentiableAt v, h3.fderiv,
      innerSL_apply_apply, inner_sub_right, real_inner_smul_right, real_inner_comm v w,
      real_inner_comm ξ w]
  have h5 := fderiv_homExt_sqrt_normSq_add L hξ (c := c) (by positivity) v
  have h6 := (h1.hasFDerivAt.fun_mul h2.hasFDerivAt).fderiv
  rw [e1, h6]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [h4, h5]
  simp only [homExt, hfix]

/-- The integral identity `8 ∫ ψ ⟨ξ, T ξ⟩ = ∫ (⟨L ξ, L T ξ⟩ + c ⟨ξ, T ξ⟩) / ψ` for the smoothed
length `ψ = √(|L ξ|² + c)` and a symmetric operator `T` with trace zero. -/
theorem integral_smoothLength_mul_quadratic (L : (𝔼 6) →L[ℝ] 𝔼 k) {T : (𝔼 6) →L[ℝ] 𝔼 6}
    (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
    (htr : ∑ i, ⟪T (e i), e i⟫ = 0) {c : ℝ} (hc : 0 < c) :
    8 * ∫ ξ, √(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, (⟪L ξ, L (T ξ)⟫ + c * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + c)
          ∂(sphereMeasure (𝔼 6)) := by
  have hψ0 : ∀ ξ : 𝔼 6, 0 < √(‖L ξ‖ ^ 2 + c) := fun ξ => Real.sqrt_pos.mpr (by positivity)
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have cL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ := L.continuous.comp cid
  have cT : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => T ξ := T.continuous.comp cid
  have cψ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => √(‖L ξ‖ ^ 2 + c) :=
    Real.continuous_sqrt.comp ((cL.norm.pow 2).add continuous_const)
  have cP : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) := cid.inner cT
  have ci : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) :=
    fun i => cid.inner continuous_const
  have cTi : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T (e i)⟫ : ℝ) :=
    fun i => cid.inner continuous_const
  have cG : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6) :=
    (L.adjoint.continuous.comp cL).sub ((cL.norm.pow 2).smul cid)
  -- the first-moment identity on each axis
  have h1 : ∀ i, ∫ ξ, (√(‖L ξ‖ ^ 2 + c) * (⟪e i, T (e i)⟫ - ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫)
        + ⟪(ξ : 𝔼 6), T (e i)⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6), e i⟫
          / √(‖L ξ‖ ^ 2 + c))) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, 6 * (⟪(ξ : 𝔼 6), e i⟫ * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T (e i)⟫))
          ∂(sphereMeasure (𝔼 6)) := fun i => by
    have hs : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => √(‖L ζ‖ ^ 2 + c) * ⟪ζ, T (e i)⟫)
        ({0}ᶜ : Set (𝔼 6)) :=
      (contDiffOn_homExt_sqrt_normSq_add L hc).mul (contDiffOn_homExt_of_contDiffOn
        (contDiff_id.inner ℝ contDiff_const).contDiffOn)
    have h := sphere_integral_fderiv_homExt_apply hs (e i)
    rw [integral_const_mul]
    push_cast at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      (fderiv_homExt_smoothLength_mul L hc ξ.2 (e i) (T (e i))).symm)
  -- the sum over the axes
  have i1 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      √(‖L ξ‖ ^ 2 + c) * (⟪e i, T (e i)⟫ - ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫)
        + ⟪(ξ : 𝔼 6), T (e i)⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6), e i⟫
          / √(‖L ξ‖ ^ 2 + c))) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _
      ((cψ.mul (continuous_const.sub ((ci i).mul (cTi i)))).add
        ((cTi i).mul ((cG.inner continuous_const).div cψ fun ξ => (hψ0 ξ).ne')))
  have i2 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      6 * (⟪(ξ : 𝔼 6), e i⟫ * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T (e i)⟫)))
      (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _ (continuous_const.mul ((ci i).mul (cψ.mul (cTi i))))
  have hsum : ∀ ξ : 𝔼 6, ∑ i, ⟪ξ, e i⟫ * ⟪ξ, T (e i)⟫ = ⟪ξ, T ξ⟫ := fun ξ => by
    rw [← hT ξ ξ, ← e.sum_inner_mul_inner (T ξ) ξ]
    exact Finset.sum_congr rfl fun i _ => by rw [hT, real_inner_comm (e i) ξ, mul_comm]
  have h2 : (∫ ξ, ∑ i, (√(‖L ξ‖ ^ 2 + c)
          * (⟪e i, T (e i)⟫ - ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫)
        + ⟪(ξ : 𝔼 6), T (e i)⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6), e i⟫
          / √(‖L ξ‖ ^ 2 + c))) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ∑ i, 6 * (⟪(ξ : 𝔼 6), e i⟫ * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T (e i)⟫))
          ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have htr' : ∑ i, ⟪e i, T (e i)⟫ = 0 := by
    rw [← htr]; exact Finset.sum_congr rfl fun i _ => (hT _ _).symm
  have h3 : (∫ ξ, ((⟪L ξ, L (T ξ)⟫ + c * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + c)
        - 2 * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, 6 * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)) := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
      (h2.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)))
    · change (⟪L ξ, L (T ξ)⟫ + c * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + c)
          - 2 * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫) = ∑ i, (√(‖L ξ‖ ^ 2 + c)
          * (⟪e i, T (e i)⟫ - ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫)
        + ⟪(ξ : 𝔼 6), T (e i)⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6), e i⟫
          / √(‖L ξ‖ ^ 2 + c)))
      have g1 : ∑ i, ⟪(ξ : 𝔼 6), T (e i)⟫ * (⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6), e i⟫
            / √(‖L ξ‖ ^ 2 + c))
          = (⟪L ξ, L (T ξ)⟫ - ‖L ξ‖ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + c) := by
        have g2 := e.sum_inner_mul_inner (L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • (ξ : 𝔼 6)) (T ξ)
        rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at g2
        rw [← g2, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← hT, real_inner_comm (e i) (T ξ)]; ring
      have g3 : √(‖L ξ‖ ^ 2 + c) ^ 2 = ‖L ξ‖ ^ 2 + c := Real.sq_sqrt (by positivity)
      rw [Finset.sum_add_distrib, g1, ← Finset.mul_sum, Finset.sum_sub_distrib, htr', hsum]
      have g4 := (hψ0 ξ).ne'
      field_simp
      rw [g3]
      ring
    · change ∑ i, 6 * (⟪(ξ : 𝔼 6), e i⟫ * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T (e i)⟫))
        = 6 * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫)
      rw [← hsum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪L ξ, L (T ξ)⟫ + c * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + c)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cL.inner (L.continuous.comp cT)).add
      (continuous_const.mul cP)).div cψ fun ξ => (hψ0 ξ).ne')
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * (√(‖L ξ‖ ^ 2 + c) * ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (cψ.mul cP))
  rw [integral_sub i3 i4, integral_const_mul, integral_const_mul] at h3
  linarith

/-- `64 (∫ |L ξ| ⟨ξ, T ξ⟩)² ≤ ∫ |L T ξ|²` for a symmetric operator `T` with trace zero. -/
theorem sq_integral_norm_mul_quadratic_le (L : (𝔼 6) →L[ℝ] 𝔼 k) {T : (𝔼 6) →L[ℝ] 𝔼 6}
    (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
    (htr : ∑ i, ⟪T (e i), e i⟫ = 0) :
    64 * (∫ ξ, ‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ ∫ ξ, ‖L (T ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have cL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ := L.continuous.comp cid
  have cT : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => T ξ := T.continuous.comp cid
  have cP : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) := cid.inner cT
  have cLT : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L (T ξ) := L.continuous.comp cT
  have iA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (T ξ)‖) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ cLT.norm
  have iP : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => |(⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)|)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cP.abs
  have hM0 : 0 ≤ ∫ ξ, |(⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)| ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => abs_nonneg _
  -- the bound with the error `9 δ ∫ |⟨ξ, T ξ⟩|`
  have h1 : ∀ δ : ℝ, 0 < δ → |8 * ∫ ξ, ‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))|
      ≤ (∫ ξ, ‖L (T ξ)‖ ∂(sphereMeasure (𝔼 6)))
        + 9 * δ * ∫ ξ, |(⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)| ∂(sphereMeasure (𝔼 6)) := fun δ hδ => by
    have hc : (0 : ℝ) < δ ^ 2 := by positivity
    have hψ0 : ∀ ξ : 𝔼 6, 0 < √(‖L ξ‖ ^ 2 + δ ^ 2) := fun ξ => Real.sqrt_pos.mpr (by positivity)
    have cψ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => √(‖L ξ‖ ^ 2 + δ ^ 2) :=
      Real.continuous_sqrt.comp ((cL.norm.pow 2).add continuous_const)
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 8 * (‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cL.norm.mul cP))
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        8 * (√(‖L ξ‖ ^ 2 + δ ^ 2) * ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cψ.mul cP))
    have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪L ξ, L (T ξ)⟫ + δ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + δ ^ 2)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cL.inner cLT).add
        (continuous_const.mul cP)).div cψ fun ξ => (hψ0 ξ).ne')
    have h2 := integral_smoothLength_mul_quadratic L hT htr hc
    rw [← integral_const_mul] at h2
    have h3 : 8 * ∫ ξ, ‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ((8 * (‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫)
            - 8 * (√(‖L ξ‖ ^ 2 + δ ^ 2) * ⟪(ξ : 𝔼 6), T ξ⟫))
          + (⟪L ξ, L (T ξ)⟫ + δ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + δ ^ 2))
          ∂(sphereMeasure (𝔼 6)) := by
      have j12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 8 * (‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫)
          - 8 * (√(‖L ξ‖ ^ 2 + δ ^ 2) * ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) := j1.sub j2
      rw [integral_add j12 j3, integral_sub j1 j2, ← h2, sub_add_cancel, integral_const_mul]
    rw [h3]
    have j4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖L (T ξ)‖ + 9 * δ * |(⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)|) (sphereMeasure (𝔼 6)) :=
      iA.add (iP.const_mul _)
    have h4 := norm_integral_le_of_norm_le (f := fun ξ : sphere (0 : 𝔼 6) 1 =>
      ((8 * (‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫) - 8 * (√(‖L ξ‖ ^ 2 + δ ^ 2) * ⟪(ξ : 𝔼 6), T ξ⟫))
        + (⟪L ξ, L (T ξ)⟫ + δ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫) / √(‖L ξ‖ ^ 2 + δ ^ 2))) j4
      (Filter.Eventually.of_forall fun ξ => by
        set P : ℝ := ⟪(ξ : 𝔼 6), T ξ⟫ with hP
        set l : ℝ := ‖L ξ‖ with hl
        set ψ : ℝ := √(l ^ 2 + δ ^ 2) with hψ
        have hl0 : 0 ≤ l := norm_nonneg _
        have hψp : 0 < ψ := hψ0 ξ
        have hψ2 : ψ ^ 2 = l ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
        have k1 : l ≤ ψ := by nlinarith [sq_nonneg δ]
        have k2 : δ ≤ ψ := by nlinarith [sq_nonneg l]
        have k3 : ψ ≤ l + δ := by nlinarith [mul_nonneg hl0 hδ.le]
        have k4 : |8 * (l * P) - 8 * (ψ * P)| ≤ 8 * δ * |P| := by
          rw [show 8 * (l * P) - 8 * (ψ * P) = (8 * (l - ψ)) * P by ring, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith
        have k5 : |⟪L ξ, L (T ξ)⟫ + δ ^ 2 * P| / ψ ≤ ‖L (T ξ)‖ + δ * |P| := by
          rw [div_le_iff₀ hψp]
          have k6 := abs_real_inner_le_norm (L ξ) (L (T ξ))
          have k7 := abs_add_le (⟪L ξ, L (T ξ)⟫ : ℝ) (δ ^ 2 * P)
          rw [abs_mul, abs_of_nonneg hc.le] at k7
          have k8 : l * ‖L (T ξ)‖ ≤ ψ * ‖L (T ξ)‖ := mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
          have k9 : δ ^ 2 * |P| ≤ δ * |P| * ψ := by
            nlinarith [mul_nonneg (mul_nonneg hδ.le (abs_nonneg P)) (sub_nonneg.mpr k2)]
          linarith
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hψp]
        linarith)
    rw [Real.norm_eq_abs, integral_add iA (iP.const_mul _), integral_const_mul] at h4
    exact h4
  -- the error is arbitrarily small
  have h5 : |8 * ∫ ξ, ‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))|
      ≤ ∫ ξ, ‖L (T ξ)‖ ∂(sphereMeasure (𝔼 6)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set M := ∫ ξ, |(⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)| ∂(sphereMeasure (𝔼 6)) with hM
    have h6 := h1 (ε / (9 * (M + 1))) (by positivity)
    have h7 : 9 * (ε / (9 * (M + 1))) * M ≤ ε := by
      rw [show 9 * (ε / (9 * (M + 1))) * M = ε * (M / (M + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  -- Cauchy's inequality
  have h8 := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
    (h := fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (T ξ)‖)
    (f := fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (T ξ)‖ ^ 2)
    (g := fun _ => (1 : ℝ)) iA (integrable_sphere_of_continuous 6 _ (cLT.norm.pow 2))
    (integrable_const _) (fun ξ => sq_nonneg _) (fun _ => zero_le_one)
    (fun ξ => by rw [mul_one])
  rw [integral_const, probReal_univ, one_smul, mul_one] at h8
  have h9 : (8 * ∫ ξ, ‖L ξ‖ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∫ ξ, ‖L (T ξ)‖ ∂(sphereMeasure (𝔼 6))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  linarith [h9, h8]

end HarmonicMap
