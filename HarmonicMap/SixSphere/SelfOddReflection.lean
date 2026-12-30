module

public import HarmonicMap.SixSphere.SelfFrameReflection
import Mathlib.Tactic.Positivity

/-!
# Geometric action of the last reflection

III.3B.1 and III.3B.4, `main.tex` lines 12139–12422. The signed
commutation rule determines the action on every round degree. Compare
the directional lowerings with those of the geometric pullback.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The involution in the odd-degree estimates acts on every harmonic
as pullback by the sign change of the last source coordinate. -/
theorem self_odd_reflection (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    ∃ R : 𝔼 ≃ₗᵢ[ℝ] 𝔼, Function.Involutive R ∧
      (∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫) ∧
      ∀ j φ, φ ∈ sphericalHarmonic 6 j → ∀ g : 𝔼 → ℝ, (⇑φ =ᵐ[μ] fun ξ => g ξ) →
        ⇑(T φ) =ᵐ[μ] fun ξ => g (R ξ) := by
  obtain ⟨R, hr, he⟩ := self_axis_flip e (Fin.last 6)
  obtain ⟨S, hS, ha, hs⟩ := self_axis_pullback hr e
    (fun i => if Fin.last 6 = i then (-1 : ℝ) else 1) he
  have h₁ := self_reflection_constants ha
  have ht := self_flip_degree e hT h₀ hm
  have hu := self_flip_degree e hS h₁ hs
  have hagree (j : ℕ) : ∀ φ ∈ sphericalHarmonic 6 j, T φ = S φ := by
    induction j with
    | zero => exact fun φ hφ => (h₀ φ hφ).trans (h₁ φ hφ).symm
    | succ j ih =>
      intro φ hφ
      have hv : T φ - S φ ∈ sphericalHarmonic 6 (j + 1) :=
        Submodule.sub_mem _ ((ht _).1 φ hφ) ((hu _).1 φ hφ)
      have hd (i) : dirStep 6 j (e i) (T φ - S φ) = 0 := by
        rw [map_sub, sub_eq_zero]
        have h := ih _ (dirStep_mem (d := 6) j (e i) φ)
        rw [(ht j).2.2, (hu j).2.2] at h
        split_ifs at h <;> simpa using h
      have hn := (sum_normSq_dirStep e j hv).1
      simp only [hd, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        mul_zero] at hn
      apply sub_eq_zero.mp
      by_contra hne
      exact (ne_of_gt (by positivity : 0 < (↑j + 1) * ‖T φ - S φ‖ ^ 2)) hn.symm
  refine ⟨R, hr, he, ?_⟩
  intro j φ hφ g hg
  rw [hagree j φ hφ]
  exact ha φ g hg

end HarmonicMap
