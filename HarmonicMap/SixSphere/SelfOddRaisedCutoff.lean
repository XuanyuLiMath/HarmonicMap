module

public import HarmonicMap.SixSphere.SelfOddRaised
import HarmonicMap.SixSphere.SelfOddAngularCutoff
import HarmonicMap.Sphere.ParityParts

/-!
# Angular cutoff for the raised part of round degree five

III.3B.3 and III.5B, `main.tex` lines 12261–12370 and 16872–16878.
Raising in the last direction gives height times a quartic minus a cubic.
The height is constant on each slice, so neither term reaches angular degree five.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The complement of the lowering kernel in round degree five has a continuous
representative with vanishing angular projections in degrees five and above. -/
theorem self_odd_raised_cutoff (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (hB : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 5) :
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    ∃ g : 𝔼 → ℝ, Continuous g ∧ (⇑(φ - J.starProjection φ) =ᵐ[μ] fun ξ => g ξ) ∧
      ∀ r t : ℝ, ∀ k : ℕ, 5 ≤ k →
        harmonicProj 5 k (fun η => g (B (r • (η : 𝔽)) + t • a)) = 0 := by
  intro J
  obtain ⟨ψ, hψ, he⟩ := self_odd_raised a (j := 4) hφ
  have hr : φ - J.starProjection φ = sphereMul 6 a ψ - dirStep 6 3 a ψ :=
    he.trans (eq_sub_of_add_eq (sphereMul_eq_dirStep_add (l := 3) a hψ).1.symm)
  obtain ⟨P, hP, -, hp⟩ := exists_harmonicPoly_of_mem hψ
  obtain ⟨Q, hQ, -, hq⟩ := exists_harmonicPoly_of_mem (dirStep_mem 3 a ψ)
  let p := fun ξ : 𝔼 => MvPolynomial.eval (fun i => ξ i) P
  let q := fun ξ : 𝔼 => MvPolynomial.eval (fun i => ξ i) Q
  have cp : Continuous p := (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have cq : Continuous q := (MvPolynomial.continuous_eval Q).comp (by fun_prop)
  let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) * p ξ - q ξ
  refine ⟨g, ((continuous_id.inner continuous_const).mul cp).sub cq, ?_, ?_⟩
  · rw [hr]
    filter_upwards [Lp.coeFn_sub (sphereMul 6 a ψ) (dirStep 6 3 a ψ),
      coeFn_sphereMul 6 a ψ, hp, hq] with ξ hs hm h₁ h₂
    rw [hs, Pi.sub_apply, hm, h₁, h₂]
  · intro r t k hk
    let F := fun η : 𝕋 => B (r • (η : 𝔽)) + t • a
    have cF : Continuous F := by unfold F; fun_prop
    have h₁ := memLp_of_continuous_sphere (cp.comp cF)
    have h₂ := memLp_of_continuous_sphere (cq.comp cF)
    have hp₀ : harmonicProj 5 k (p ∘ F) = 0 :=
      self_odd_angular_cutoff B a r t hP (by omega)
    have hq₀ : harmonicProj 5 k (q ∘ F) = 0 :=
      self_odd_angular_cutoff B a r t hQ (by omega)
    have hs : (fun η : 𝕋 => g (F η)) = fun η => t * (p ∘ F) η + (-1) * (q ∘ F) η := by
      funext η
      simp only [g, F, inner_add_left, hB, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ha, one_pow, mul_one, zero_add, Function.comp_apply, neg_one_mul, sub_eq_add_neg]
    change harmonicProj 5 k (fun η => g (F η)) = 0
    rw [hs, harmonicProj_linear_combo t (-1) h₁.coeFn_toLp.symm h₂.coeFn_toLp.symm,
      hp₀, hq₀, smul_zero, smul_zero, add_zero]

end HarmonicMap
