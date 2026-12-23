module

public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.LinearHomExt
public import HarmonicMap.Calculus.ConformalField
public import P2.DefsLengthCertificate

/-!
# Integration by parts for the power forms on `S⁶`

The engine behind the variance bound (E.V) of `main.tex` (lines 3573–3726): an integration by
parts on the sphere applied to `g(y) = y_i F(∑ a_j y_j²)`. For `|ξ| = 1`,
`D(homExt g)(ξ) e_i = (1 - ξ_i²) F(s) + 2 ξ_i² (a_i - s) F'(s)` with `s = ∑ a_j ξ_j²`, and
`∫ D(homExt g)(ξ) e_i = 6 ∫ ξ_i g(ξ)` gives, after rearranging, that each coordinate contribution
`(1 - 7 ξ_i²) F(s) + 2 ξ_i² (a_i - s) F'(s)` has mean zero. Summing over `i` weighted by `a_i^k`
gives the mean-zero identity `(IBP)`, specialized to power functions and the five test functions of
the argument, and the comparison test field.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The chain rule for a degree-0 extension on the unit sphere: `D(homExt g)(ξ) v` is the
derivative of `g` along the tangential projection `v - ⟨ξ, v⟩ ξ`. -/
theorem fderiv_homExt_of_differentiableAt {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : (𝔼 d) → F} {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1)
    (hg : DifferentiableAt ℝ g ξ) (v : 𝔼 d) :
    fderiv ℝ (homExt g) ξ v = fderiv ℝ g ξ (v - ⟪ξ, v⟫ • ξ) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hNcd : ContDiffOn ℝ ∞ (homExt (fun ζ : 𝔼 d => ζ)) {0}ᶜ := by
    have h := contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ (𝔼 d))
    simpa only [ContinuousLinearMap.id_apply] using h
  have hNdiff : DifferentiableAt ℝ (homExt (fun ζ : 𝔼 d => ζ)) ξ :=
    (hNcd.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))
  have hNξ : homExt (fun ζ : 𝔼 d => ζ) ξ = ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  have hNfd : fderiv ℝ (homExt (fun ζ : 𝔼 d => ζ)) ξ v = v - ⟪ξ, v⟫ • ξ := by
    have h := conformalField_clm (ContinuousLinearMap.id ℝ (𝔼 d)) v hξ
    simpa only [conformalField, ContinuousLinearMap.id_apply] using h
  have hgN : HasFDerivAt g (fderiv ℝ g ξ) (homExt (fun ζ : 𝔼 d => ζ) ξ) := by
    rw [hNξ]; exact hg.hasFDerivAt
  have hcomp : HasFDerivAt (g ∘ homExt (fun ζ : 𝔼 d => ζ))
      ((fderiv ℝ g ξ).comp (fderiv ℝ (homExt (fun ζ : 𝔼 d => ζ)) ξ)) ξ :=
    hgN.comp ξ hNdiff.hasFDerivAt
  have hEq : homExt g = g ∘ homExt (fun ζ : 𝔼 d => ζ) := rfl
  rw [hEq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hNfd]

/-- The derivative of the power form `powerForm a k ξ = ∑ i, a i^k ξ_i²`. -/
theorem hasFDerivAt_powerForm (a : Fin 7 → ℝ) (k : ℕ) (y : 𝔼 6) :
    HasFDerivAt (powerForm a k)
      (∑ i, (2 * a i ^ k * y i) • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)) y := by
  have h : HasFDerivAt (fun x : 𝔼 6 => ∑ i, a i ^ k * x i ^ 2)
      (∑ i, (2 * a i ^ k * y i) • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)) y := by
    apply HasFDerivAt.fun_sum
    intro i _
    have hX : HasFDerivAt (fun x : 𝔼 6 => x i) (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).hasFDerivAt
    refine ((hX.pow 2).const_mul (a i ^ k)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  exact h

/-- The power form is smooth. -/
theorem contDiff_powerForm (a : Fin 7 → ℝ) (k : ℕ) : ContDiff ℝ ∞ (powerForm a k) := by
  show ContDiff ℝ ∞ (fun ξ : 𝔼 6 => ∑ i, a i ^ k * ξ i ^ 2)
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).contDiff.pow 2)

/-- `∑ i, ξ_i² = 1` on the unit sphere of `ℝ⁷`. -/
theorem sum_sq_sphere (ξ : sphere (0 : 𝔼 6) 1) : ∑ i, (ξ : 𝔼 6) i ^ 2 = 1 := by
  have hn : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have h := EuclideanSpace.norm_sq_eq (ξ : 𝔼 6)
  rw [hn] at h
  simpa using h.symm

/-- `powerForm a 0 = 1` on the unit sphere. -/
theorem powerForm_zero_sphere (a : Fin 7 → ℝ) (ξ : sphere (0 : 𝔼 6) 1) :
    powerForm a 0 (ξ : 𝔼 6) = 1 := by
  simp only [powerForm, pow_zero, one_mul]
  exact sum_sq_sphere ξ

/-- The set of integrable mean-zero functions is closed under real linear combinations. -/
theorem zeroMean_add_smul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν ∧ ∫ x, f x ∂ν = 0) (hg : Integrable g ν ∧ ∫ x, g x ∂ν = 0) (a b : ℝ) :
    Integrable (fun x => a * f x + b * g x) ν ∧ ∫ x, (a * f x + b * g x) ∂ν = 0 := by
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), ?_⟩
  rw [integral_add (hf.1.const_mul a) (hg.1.const_mul b), integral_const_mul, integral_const_mul,
    hf.2, hg.2]
  ring

/-- Bounding an integral by a constant using a mean-zero correction term. -/
theorem integral_le_of_zeroMean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f g : Ω → ℝ} (hf : Integrable f ν)
    (hg : Integrable g ν ∧ ∫ x, g x ∂ν = 0) (B : ℝ) (h : ∀ x, f x ≤ B + g x) :
    ∫ x, f x ∂ν ≤ B := by
  have hBg : Integrable (fun x => B + g x) ν := (integrable_const B).add hg.1
  have h2 : ∫ x, f x ∂ν ≤ ∫ x, (B + g x) ∂ν := integral_mono hf hBg h
  have h3 : ∫ x, (B + g x) ∂ν = B := by
    rw [integral_add (integrable_const B) hg.1, hg.2, integral_const, probReal_univ, one_smul,
      add_zero]
  linarith

end HarmonicMap
