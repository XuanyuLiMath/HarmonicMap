module

public import HarmonicMap.Sphere.ParityParts
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Link.HomExtHessian
public import HarmonicMap.Link.Conformal
public import HarmonicMap.Link.SingularValues
public import HarmonicMap.Sphere.Parseval
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Length function `φ = |V|` and the spectral gap

`main.tex` II.B.4.  The first harmonic of a merely continuous field, the derivative of the smoothed
length `√(|Lξ|² + c)` on the sphere, the pointwise formula for `|d|Lξ||²`, and the parity spectral
gap for a smooth map `p + z` on `S⁶`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ}

/-! ### The first harmonic of a continuous field -/

/-- `s = (d + 1) ∑ |∫ ⟨ξ, e i⟩ w|²` for an orthonormal basis `e` (`main.tex` line 343). -/
theorem firstHarmonicMass_eq_sum {w : 𝔼 d → 𝔼 k}
    (hw : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => w (ξ : 𝔼 d))
    (e : OrthonormalBasis (Fin (d + 1)) ℝ (𝔼 d)) :
    firstHarmonicMass w
      = ((d : ℝ) + 1)
        * ∑ i, ‖∫ ξ, ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))‖ ^ 2 := by
  have hmom : ∀ i, firstHarmonic w (e i)
      = ((d : ℝ) + 1) • ∫ ξ, ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := by
    intro i
    rw [firstHarmonic_apply w hw (e i), finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  have hfhm : firstHarmonicMass w
      = ∫ ξ, ‖firstHarmonic w (ξ : 𝔼 d)‖ ^ 2 ∂(sphereMeasure (𝔼 d)) := rfl
  rw [hfhm, integral_normSq_clm (firstHarmonic w) e]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ i, ‖firstHarmonic w (e i)‖ ^ 2
      = ((d : ℝ) + 1) ^ 2 * ‖∫ ξ, ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))‖ ^ 2 := by
    intro i
    rw [hmom i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  field_simp

/-- `∫ |w - v|² = ∫ |w|² - s` for `v = Π₁ w` and continuous `w` (`main.tex` line 344). -/
theorem integral_normSq_sub_firstHarmonic {w : 𝔼 d → 𝔼 k}
    (hw : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => w (ξ : 𝔼 d)) :
    ∫ ξ, ‖w (ξ : 𝔼 d) - firstHarmonic w (ξ : 𝔼 d)‖ ^ 2 ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, ‖w (ξ : 𝔼 d)‖ ^ 2 ∂(sphereMeasure (𝔼 d))) - firstHarmonicMass w := by
  set e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ with he
  have hv : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => firstHarmonic w (ξ : 𝔼 d) :=
    (firstHarmonic w).continuous.comp continuous_subtype_val
  have iww : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖w (ξ : 𝔼 d)‖ ^ 2)
      (sphereMeasure (𝔼 d)) := integrable_sphere_of_continuous d _ (hw.norm.pow 2)
  have iwv : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      (⟪w (ξ : 𝔼 d), firstHarmonic w (ξ : 𝔼 d)⟫ : ℝ)) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ (hw.inner hv)
  have ivv : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖firstHarmonic w (ξ : 𝔼 d)‖ ^ 2)
      (sphereMeasure (𝔼 d)) := integrable_sphere_of_continuous d _ (hv.norm.pow 2)
  -- the first harmonic as a sum over the basis.
  have hrepr : ∀ ξ : sphere (0 : 𝔼 d) 1,
      firstHarmonic w (ξ : 𝔼 d) = ∑ i, ⟪(ξ : 𝔼 d), e i⟫ • firstHarmonic w (e i) := by
    intro ξ
    conv_lhs => rw [← e.sum_repr' (ξ : 𝔼 d)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm]
  -- the first moment against each basis vector.
  have hmom : ∀ i, firstHarmonic w (e i)
      = ((d : ℝ) + 1) • ∫ ξ, ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := by
    intro i
    rw [firstHarmonic_apply w hw (e i), finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  -- orthogonality: ∫ ⟨w, v⟩ = s.
  have hortho : ∫ ξ, (⟪w (ξ : 𝔼 d), firstHarmonic w (ξ : 𝔼 d)⟫ : ℝ) ∂(sphereMeasure (𝔼 d))
      = firstHarmonicMass w := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1,
        (⟪w (ξ : 𝔼 d), firstHarmonic w (ξ : 𝔼 d)⟫ : ℝ)
          = ∑ i, (⟪firstHarmonic w (e i), ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d)⟫ : ℝ) := by
      intro ξ
      rw [hrepr ξ, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (w (ξ : 𝔼 d)) (firstHarmonic w (e i))]
    have hscal : ∀ i, Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), e i⟫ : ℝ)) :=
      fun i => continuous_subtype_val.inner (continuous_const : Continuous fun _ => e i)
    have iws : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d)) (sphereMeasure (𝔼 d)) :=
      fun i => integrable_sphere_of_continuous d _ ((hscal i).smul hw)
    have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        (⟪firstHarmonic w (e i), ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d)⟫ : ℝ)) (sphereMeasure (𝔼 d)) :=
      fun i => integrable_sphere_of_continuous d _
        ((continuous_const : Continuous fun _ : sphere (0 : 𝔼 d) 1 => firstHarmonic w (e i)).inner
          ((hscal i).smul hw))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ (fun i _ => hint i)]
    have hval : ∀ i, (∫ ξ, ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)))
        = ((d : ℝ) + 1)⁻¹ • firstHarmonic w (e i) := fun i => by
      rw [hmom i, smul_smul, inv_mul_cancel₀ (by positivity : ((d : ℝ) + 1) ≠ 0), one_smul]
    have hterm : ∀ i, ∫ ξ, (⟪firstHarmonic w (e i), ⟪(ξ : 𝔼 d), e i⟫ • w (ξ : 𝔼 d)⟫ : ℝ)
        ∂(sphereMeasure (𝔼 d))
        = ((d : ℝ) + 1)⁻¹ * ‖firstHarmonic w (e i)‖ ^ 2 := by
      intro i
      rw [integral_inner (iws i), hval i, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
    have hfhm2 : firstHarmonicMass w
        = (∑ i, ‖firstHarmonic w (e i)‖ ^ 2) / ((d : ℝ) + 1) :=
      integral_normSq_clm (firstHarmonic w) e
    rw [hfhm2, div_eq_inv_mul]
  -- expand and integrate.
  have hcombine : ∀ ξ : sphere (0 : 𝔼 d) 1,
      ‖w (ξ : 𝔼 d) - firstHarmonic w (ξ : 𝔼 d)‖ ^ 2
        = ‖w (ξ : 𝔼 d)‖ ^ 2 - 2 * ⟪w (ξ : 𝔼 d), firstHarmonic w (ξ : 𝔼 d)⟫
          + ‖firstHarmonic w (ξ : 𝔼 d)‖ ^ 2 := by
    intro ξ; rw [norm_sub_sq_real]
  have iAB : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ‖w (ξ : 𝔼 d)‖ ^ 2 - 2 * ⟪w (ξ : 𝔼 d), firstHarmonic w (ξ : 𝔼 d)⟫) (sphereMeasure (𝔼 d)) :=
    iww.sub (iwv.const_mul 2)
  have hivv : (∫ ξ, ‖firstHarmonic w (ξ : 𝔼 d)‖ ^ 2 ∂(sphereMeasure (𝔼 d))) = firstHarmonicMass w :=
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hcombine), integral_add iAB ivv,
    integral_sub iww (iwv.const_mul 2), integral_const_mul, hortho, hivv]
  ring

/-! ### Derivative of the smoothed length -/

/-- `d√(|Lξ|²+c)(ξ) v = ⟨LᵗLξ - |Lξ|²ξ, v⟩ / √(|Lξ|²+c)` on the sphere (`main.tex` line 3301). -/
theorem fderiv_homExt_sqrt_normSq_add (L : (𝔼 d) →L[ℝ] 𝔼 k) {c : ℝ} {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (h : 0 < ‖L ξ‖ ^ 2 + c) (v : 𝔼 d) :
    fderiv ℝ (homExt fun η => √(‖L η‖ ^ 2 + c)) ξ v
      = ⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ, v⟫ / √(‖L ξ‖ ^ 2 + c) := by
  have hg : HasFDerivAt (fun η => ‖L η‖ ^ 2 + c) (2 • (innerSL ℝ (L ξ)).comp L) ξ :=
    L.hasFDerivAt.norm_sq.add_const c
  have hf := hg.sqrt (ne_of_gt h)
  have hsqrt : √(‖L ξ‖ ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hw : (⟪L ξ, L (v - ⟪ξ, v⟫ • ξ)⟫ : ℝ) = ⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ, v⟫ := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    ring
  rw [fderiv_homExt_of_differentiableAt hξ hf.differentiableAt v, hf.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, one_div]
  rw [hw]
  field_simp
  ring

/-! ### The length gradient -/

/-- `|d√(|Lξ|²+c)|²(ξ) = |LᵗLξ - |Lξ|²ξ|² / (|Lξ|²+c)` on the sphere. -/
private theorem gradNormSq_homExt_sqrt_formula (L : (𝔼 d) →L[ℝ] 𝔼 k) {c : ℝ} {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (h : 0 < ‖L ξ‖ ^ 2 + c) :
    gradNormSq (homExt fun η => √(‖L η‖ ^ 2 + c)) ξ
      = ‖L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ‖ ^ 2 / (‖L ξ‖ ^ 2 + c) := by
  simp only [gradNormSq, fderiv_homExt_sqrt_normSq_add L hξ h, Real.norm_eq_abs, div_pow, sq_abs]
  rw [Real.sq_sqrt h.le, ← Finset.sum_div, (stdOrthonormalBasis ℝ (𝔼 d)).sum_sq_inner_left]

/-- At a point where `Lξ ≠ 0`, `|d|Lξ||²` from the smoothed formula with `c = 0`. -/
private theorem norm_sub_smul_sq (L : (𝔼 d) →L[ℝ] 𝔼 k) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ‖L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ‖ ^ 2 = ‖L.adjoint (L ξ)‖ ^ 2 - ‖L ξ‖ ^ 2 * ‖L ξ‖ ^ 2 := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  rw [norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hξn]
  ring

/-- `|d|Lξ||²(ξ) = |LᵗLξ|²/|Lξ|² - |Lξ|²` on the sphere (`main.tex` line 3301). -/
theorem gradNormSq_homExt_norm_clm (L : (𝔼 d) →L[ℝ] 𝔼 k) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradNormSq (homExt fun η => ‖L η‖) ξ = ‖L.adjoint (L ξ)‖ ^ 2 / ‖L ξ‖ ^ 2 - ‖L ξ‖ ^ 2 := by
  by_cases h0 : L ξ = 0
  · -- `homExt |L·|` has a (global) minimum at `ξ`, so its gradient vanishes.
    have hmin : IsLocalMin (homExt fun η => ‖L η‖) ξ := by
      refine Filter.Eventually.of_forall fun y => ?_
      have : (homExt fun η => ‖L η‖) ξ = 0 := by
        have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
        simp only [homExt, hξn, inv_one, one_smul, h0, norm_zero]
      rw [this]; simp only [homExt]; positivity
    simp only [gradNormSq, hmin.fderiv_eq_zero, zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    rw [h0]; simp
  · have hpos : (0 : ℝ) < ‖L ξ‖ ^ 2 := by positivity
    have heqf : (homExt fun η => ‖L η‖) = (homExt fun η => √(‖L η‖ ^ 2 + 0)) := by
      congr 1; funext η; rw [add_zero, Real.sqrt_sq (norm_nonneg _)]
    rw [heqf, gradNormSq_homExt_sqrt_formula L hξ (by rw [add_zero]; exact hpos), add_zero,
      norm_sub_smul_sq L hξ]
    field_simp

/-- The smoothed length gradient is dominated by the length gradient (`c > 0`). -/
theorem gradNormSq_homExt_sqrt_le (L : (𝔼 d) →L[ℝ] 𝔼 k) {c : ℝ} (hc : 0 < c) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradNormSq (homExt fun η => √(‖L η‖ ^ 2 + c)) ξ ≤ gradNormSq (homExt fun η => ‖L η‖) ξ := by
  have hc' : 0 < ‖L ξ‖ ^ 2 + c := by positivity
  rw [gradNormSq_homExt_sqrt_formula L hξ hc']
  by_cases h0 : L ξ = 0
  · have hy : L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ = 0 := by rw [h0, map_zero, norm_zero]; simp
    rw [hy, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact gradNormSq_nonneg _ _
  · have hpos : (0 : ℝ) < ‖L ξ‖ ^ 2 := by positivity
    have heqf : (homExt fun η => ‖L η‖) = (homExt fun η => √(‖L η‖ ^ 2 + 0)) := by
      congr 1; funext η; rw [add_zero, Real.sqrt_sq (norm_nonneg _)]
    rw [heqf, gradNormSq_homExt_sqrt_formula L hξ (by rw [add_zero]; exact hpos), add_zero]
    apply div_le_div_of_nonneg_left (sq_nonneg _) hpos
    linarith

/-- The length gradient is integrable on the sphere. -/
theorem integrable_gradNormSq_homExt_norm_clm (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt fun η => ‖L η‖) (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) := by
  have hfun : (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt fun η => ‖L η‖) (ξ : 𝔼 d))
      = fun ξ : sphere (0 : 𝔼 d) 1 =>
        ‖L.adjoint (L (ξ : 𝔼 d))‖ ^ 2 / ‖L (ξ : 𝔼 d)‖ ^ 2 - ‖L (ξ : 𝔼 d)‖ ^ 2 :=
    funext fun ξ => gradNormSq_homExt_norm_clm L ξ.2
  have hcn : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => ‖L.adjoint (L (ξ : 𝔼 d))‖ ^ 2 :=
    ((L.adjoint.continuous.comp (L.continuous.comp continuous_subtype_val)).norm.pow 2)
  have hcd : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => ‖L (ξ : 𝔼 d)‖ ^ 2 :=
    ((L.continuous.comp continuous_subtype_val).norm.pow 2)
  have hmeas : AEStronglyMeasurable
      (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt fun η => ‖L η‖) (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) := by
    rw [hfun]
    exact ((hcn.measurable.div hcd.measurable).sub hcd.measurable).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (‖L‖ ^ 2)) hmeas
      (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gradNormSq_nonneg _ _), gradNormSq_homExt_norm_clm L ξ.2]
  have hq : ‖L.adjoint (L (ξ : 𝔼 d))‖ ^ 2 / ‖L (ξ : 𝔼 d)‖ ^ 2 ≤ ‖L‖ ^ 2 := by
    by_cases h0 : L (ξ : 𝔼 d) = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < ‖L (ξ : 𝔼 d)‖ ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      have h1 : ‖L.adjoint (L (ξ : 𝔼 d))‖ ≤ ‖L‖ * ‖L (ξ : 𝔼 d)‖ := by
        calc ‖L.adjoint (L (ξ : 𝔼 d))‖ ≤ ‖L.adjoint‖ * ‖L (ξ : 𝔼 d)‖ := L.adjoint.le_opNorm _
          _ = ‖L‖ * ‖L (ξ : 𝔼 d)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      nlinarith [norm_nonneg (L.adjoint (L (ξ : 𝔼 d))), norm_nonneg (L (ξ : 𝔼 d)), norm_nonneg L]
  nlinarith [sq_nonneg ‖L (ξ : 𝔼 d)‖, hq]

/-! ### The parity spectral gap -/

/-- The degree-0 extension of the even part is smooth off the origin. -/
private theorem contDiffOn_homExt_evenPart {g : 𝔼 6 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ + g (-ξ))) {0}ᶜ := by
  have heq : (homExt fun ξ : 𝔼 6 => 1 / 2 * (g ξ + g (-ξ)))
      = fun x => 1 / 2 * (homExt g x + homExt (fun ξ => g (-ξ)) x) := rfl
  rw [heq]
  exact contDiffOn_const.mul (hg.add (contDiffOn_homExt_comp_neg hg))

/-- The degree-0 extension of the odd part is smooth off the origin. -/
private theorem contDiffOn_homExt_oddPart {g : 𝔼 6 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ - g (-ξ))) {0}ᶜ := by
  have heq : (homExt fun ξ : 𝔼 6 => 1 / 2 * (g ξ - g (-ξ)))
      = fun x => 1 / 2 * (homExt g x - homExt (fun ξ => g (-ξ)) x) := rfl
  rw [heq]
  exact contDiffOn_const.mul (hg.sub (contDiffOn_homExt_comp_neg hg))

/-- Scalar parity spectral gap on `S⁶`: the odd part has gap `18`, the even part `8`
(`main.tex` line 3303). -/
theorem spectral_gap_parity_scalar (g : 𝔼 6 → ℝ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    18 * ((∫ ξ, ‖1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - harmonicComponentSq 6 1 g)
        + 8 * (∫ ξ, ‖1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 14 * harmonicComponentSq 6 0 g
      ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)))
          - 6 * ∫ ξ, ‖g (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hC := sphere_l2_parseval 6 g hg
  have hD := sphere_dirichlet_parseval 6 g hg
  have hE := sphere_l2_parseval 6 (fun ξ => 1 / 2 * (g ξ + g (-ξ))) (contDiffOn_homExt_evenPart hg)
  have hO := sphere_l2_parseval 6 (fun ξ => 1 / 2 * (g ξ - g (-ξ))) (contDiffOn_homExt_oddPart hg)
  simp only [harmonicComponentSq_evenPart hg] at hE
  simp only [harmonicComponentSq_oddPart hg] at hO
  -- the right side: `∑ (λ_j - 6) N_j`
  have hF : HasSum (fun j => sphericalEigenvalue 6 j * harmonicComponentSq 6 j g
      - 6 * harmonicComponentSq 6 j g)
      ((∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, ‖g (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := hD.sub (hC.mul_left 6)
  -- the left side
  have s3 := (hasSum_ite_eq 1 (harmonicComponentSq 6 1 g)).mul_left 18
  have s4 := (hasSum_ite_eq 0 (harmonicComponentSq 6 0 g)).mul_left 14
  have hG : HasSum (fun j =>
        18 * (if Even j then 0 else harmonicComponentSq 6 j g)
          + 8 * (if Even j then harmonicComponentSq 6 j g else 0)
          - 18 * (if j = 1 then harmonicComponentSq 6 1 g else 0)
          - 14 * (if j = 0 then harmonicComponentSq 6 0 g else 0))
      (18 * (∫ ξ, ‖1 / 2 * (g (ξ : 𝔼 6) - g (-(ξ : 𝔼 6)))‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 8 * (∫ ξ, ‖1 / 2 * (g (ξ : 𝔼 6) + g (-(ξ : 𝔼 6)))‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 18 * harmonicComponentSq 6 1 g - 14 * harmonicComponentSq 6 0 g) :=
    (((hO.mul_left 18).add (hE.mul_left 8)).sub s3).sub s4
  have hterm : ∀ j,
      18 * (if Even j then 0 else harmonicComponentSq 6 j g)
          + 8 * (if Even j then harmonicComponentSq 6 j g else 0)
          - 18 * (if j = 1 then harmonicComponentSq 6 1 g else 0)
          - 14 * (if j = 0 then harmonicComponentSq 6 0 g else 0)
        ≤ sphericalEigenvalue 6 j * harmonicComponentSq 6 j g
          - 6 * harmonicComponentSq 6 j g := by
    intro j
    have hN : (0 : ℝ) ≤ harmonicComponentSq 6 j g := harmonicComponentSq_nonneg 6 j g
    rcases j with _ | _ | _ | _ | _ | _ | n
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hN]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hN]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hN]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hN]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hN]
    · have hlam : (24 : ℝ) ≤ sphericalEigenvalue 6 (n + 6) := by
        simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hne0 : ((n + 6 : ℕ) ≠ 0) := by omega
      have hne1 : ((n + 6 : ℕ) ≠ 1) := by omega
      simp only [hne0, hne1, ite_false, mul_zero, sub_zero]
      split_ifs with hev <;> nlinarith [hN, hlam]
  have hle := hasSum_le hterm hG hF
  linarith [hle]

/-! ### The length-weighted energy -/

/-- `|d(ψ u)|² = |dψ|² + ψ² |∇u|²` on the sphere for a unit-length map `u` (`main.tex` line 3301).
-/
theorem gradNormSq_homExt_smul_unit {ψ : 𝔼 d → ℝ} {u : 𝔼 d → 𝔼 k}
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (hu : IsSmoothLink d k u) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradNormSq (homExt fun ζ => ψ ζ • u ζ) ξ
      = gradNormSq (homExt ψ) ξ + ψ ξ ^ 2 * gradNormSq (homExt u) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hux : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have huξ : homExt u ξ = u ξ := by simp only [homExt, hξn, inv_one, one_smul]
  have hψξ : homExt ψ ξ = ψ ξ := by simp only [homExt, hξn, inv_one, one_smul]
  rw [gradNormSq_homExt_eq_sum_conformalField', gradNormSq_homExt_eq_sum_conformalField',
    gradNormSq_homExt_eq_sum_conformalField', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : conformalField (fun ζ => ψ ζ • u ζ) (EuclideanSpace.single i 1) ξ
      = (conformalField ψ (EuclideanSpace.single i 1) ξ) • u ξ
        + ψ ξ • conformalField u (EuclideanSpace.single i 1) ξ := by
    simp only [conformalField]
    rw [fderiv_homExt_smul_field hψ hu.contDiffOn hξ0, huξ, hψξ]
  rw [hfd, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right,
    inner_conformalField_eq_zero hu (EuclideanSpace.single i 1) hξ, hux]
  simp only [mul_zero, mul_one, add_zero, mul_pow, sq_abs]
  

end HarmonicMap
