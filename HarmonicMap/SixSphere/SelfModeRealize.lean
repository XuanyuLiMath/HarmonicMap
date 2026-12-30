module

public import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smooth representatives of angular modes

III.2C.1, `main.tex` lines 11214–11248. Homogeneous harmonic polynomials
represent the scalar entries of an arbitrary vector mode. Infinitesimal
rotations of their restrictions still have that same degree.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



private theorem realize_rotated {i : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : P.IsHomogeneous i) (hΔ : (∑ k, MvPolynomial.pderiv k (MvPolynomial.pderiv k P)) = 0)
    (a k : Fin 6) :
    let g := fun w : 𝔽 => MvPolynomial.eval (fun l => w l) P
    ∃ ψ ∈ sphericalHarmonic 5 i,
      ⇑ψ =ᵐ[σ] (fun η => angularDeriv a k g η) ∧
      Continuous (fun η : 𝕋 => angularDeriv a k g η) := by
  intro g
  obtain ⟨hQ, ht, he⟩ := angularDeriv_harmonicPoly (d := 5) a k hP hΔ
  obtain ⟨ψ, hp, hψ⟩ := exists_mem_of_harmonicPoly (d := 5) hQ ht
  refine ⟨ψ, hp, hψ.trans (Filter.Eventually.of_forall fun η => (he η η.2).symm), ?_⟩
  unfold g
  simp_rw [fun η : 𝕋 => he η η.2]
  exact (MvPolynomial.continuous_eval _).comp (by fun_prop)

/-- Represent a pure array by a smooth field and carry its rotation back from L². -/
theorem self_mode_realize {i : ℕ} {b : Fin 6 → 𝓛} (hb : ∀ a, b a ∈ sphericalHarmonic 5 i) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ a, harmonicProj 5 i (fun η => B η a) = b a) ∧
      (∀ a, ⇑(b a) =ᵐ[σ] fun η => B η a) ∧
      (∀ a, ⇑(harmonicProj 5 i (fun η => currentOperator B η a)) =ᵐ[σ]
        fun η => currentOperator B η a) ∧
      ∀ a, Continuous fun η : 𝕋 => currentOperator B η a := by
  choose P hP hΔ he using fun a => exists_harmonicPoly_of_mem (hb a)
  let B : 𝔽 → 𝔽 := fun w => WithLp.toLp 2 fun k => MvPolynomial.eval (fun l => w l) (P k)
  have hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ :=
    (contDiffOn_piLp 2).mpr fun k => contDiffOn_homExt_evalPoly 5 (P k)
  have hr (a k : Fin 6) : ∃ ψ ∈ sphericalHarmonic 5 i,
      ⇑ψ =ᵐ[σ] (fun η => angularDeriv a k (fun w => B w k) η) ∧
      Continuous (fun η : 𝕋 => angularDeriv a k (fun w => B w k) η) :=
    realize_rotated (hP k) (hΔ k) a k
  choose ψ hp hψ hc using hr
  refine ⟨B, hB, fun a => ?_, he, fun a => ?_, fun a => ?_⟩
  · have h : ⇑(b a) =ᵐ[σ] fun η => B η a := he a
    rw [harmonicProj_of_ae_eq h.symm, Submodule.starProjection_eq_self_iff.mpr (hb a)]
  · have h : ⇑(∑ k, ψ a k : 𝓛) =ᵐ[σ] fun η => currentOperator B η a := by
      filter_upwards [Lp.coeFn_fun_finsetSum univ (ψ a), ae_all_iff.mpr (hψ a)] with η h₁ h₂
      rw [h₁]
      change (∑ k, ψ a k η) = ∑ k, angularDeriv a k (fun w => B w k) η
      exact sum_congr rfl fun k _ => h₂ k
    have hm : (∑ k, ψ a k) ∈ sphericalHarmonic 5 i := Submodule.sum_mem _ fun k _ => hp a k
    rw [harmonicProj_of_ae_eq h.symm, Submodule.starProjection_eq_self_iff.mpr hm]
    exact h
  · change Continuous (fun η : 𝕋 => ∑ k, angularDeriv a k (fun w => B w k) η)
    exact continuous_finsetSum univ fun k _ => hc a k

end HarmonicMap
