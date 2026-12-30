module

public import HarmonicMap.Defs.SelfAKDiagonal
public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.Defs.SelfAKOdd
public import HarmonicMap.SixSphere.SelfAKDiagonal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The common diagonal and ratio at height z

III.5A.1 of `main.tex`. Both parities use the same three potentials and the same ratio.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The upper bound on the quotient in the two cubic completions. -/
theorem self_ak_ratio : Continuous selfAKRatio ∧
    ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ selfAKRatio z ∧ selfAKRatio z ≤ 26.775 := by
  refine ⟨by unfold selfAKRatio; fun_prop, ?_⟩
  intro z hz
  have h : 0 ≤ 1 - z ^ 2 := by nlinarith only [hz.1, hz.2]
  have hr : Real.sqrt (1 - z ^ 2) ≤ 1 := by
    nlinarith only [Real.sq_sqrt h, sq_nonneg z]
  obtain ⟨-, h₀, h₁, -⟩ := self_ak_lowering (Real.sqrt_nonneg _) hr
  rw [Real.sq_sqrt h, sub_sub_cancel] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- The two angular inputs split into the same diagonal and their respective net terms. -/
theorem self_ak_diagonal_split (v S N : 𝕄) (h p : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - z ^ 2)
    selfAKOddRaw v S N h z = selfAKDiagonal S N h z + r * selfAKNet v S N h (selfAKRatio z) ∧
    selfAKEvenRaw v S N h p r = selfAKDiagonal S N h z +
      r * selfAKEvenTerms v S N h p (selfAKRatio z) := by
  refine ⟨rfl, ?_⟩
  have h₀ : 0 ≤ 1 - z ^ 2 := by nlinarith only [hz.1, hz.2]
  dsimp only [selfAKEvenRaw, selfAKV]
  rw [show Real.sqrt (1 - z ^ 2) ^ 4 = (1 - z ^ 2) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h₀],
      show Real.sqrt (1 - z ^ 2) ^ 6 = (1 - z ^ 2) ^ 3 by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt h₀],
      Real.sq_sqrt h₀, sub_sub_cancel]
  rfl

/-- Continuity of the diagonal potential. -/
theorem self_ak_diagonal_continuous {S N : ℝ → 𝕄} {h : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1)) :
    ContinuousOn (fun z => selfAKDiagonal (S z) (N z) (h z) z) (Icc (-1) 1) := by
  dsimp only [selfAKDiagonal]
  fun_prop

end HarmonicMap
