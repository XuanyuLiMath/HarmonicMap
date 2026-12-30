module

public import HarmonicMap.SixSphere.SelfDEDiagonal
public import HarmonicMap.SixSphere.SelfDEOperator

/-!
# Diagonal quadratic bound for the weighted mean

III.3A.1, `main.tex` lines 11807–11875. Remove the zero-diagonal
remainder before applying the trace-free quadratic inequality.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- In (EM2) only the diagonal entries of the quadratic appear in the length pairing. -/
theorem self_de_weighted (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {y h : 𝔼 → ℝ} {β : ℝ} {T : 𝔼 →L[ℝ] 𝔼} (hT : QuadraticSplit y β T h) :
    64 * (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T ξ⟫ ∂μ) ^ 2 ≤
      1 / 7 * ∑ i, x i * ⟪T (e i), e i⟫ ^ 2 := by
  let d := fun i => (⟪T (e i), e i⟫ : ℝ)
  obtain ⟨P, hp, hP⟩ := self_de_operator hF hs d (hT.sum_inner_apply e)
  have h₀ (i : Fin 7) : ⟪e i, (T - P) (e i)⟫ = 0 := by
    rw [sub_apply, hp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      e.norm_eq_one, one_pow, mul_one, real_inner_comm (T (e i))]
    exact sub_self _
  have hi (A : 𝔼 →L[ℝ] 𝔼) :
      Integrable (fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), A ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _
      (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.mul
        (continuous_sphere_quadratic A))
  have hz := self_de_zero_diagonal hF hs (T - P) h₀
  simp only [sub_apply, inner_sub_right, mul_sub] at hz
  rw [integral_sub (hi T) (hi P), sub_eq_zero] at hz
  rw [hz]
  exact hP

end HarmonicMap
