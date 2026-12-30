module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.SixSphere.SelfNTJoin

/-!
# The four ordered matrix products

III.7B.7–8 of `main.tex`. Project the four terms before
rounding the shift, and multiply each remaining norm by its
angular price.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- All modes of an angular row with the same two signed triples. -/
theorem self_nt_block (a : 𝔼) (ha : ‖a‖ = 1) {P : 𝓟} (b v : 𝔽) (q : ℝ) (u w : 𝓡)
    {f : 𝕄 → 𝔽 → 𝔽 → ℝ} {c : ℝ}
    (hf : ∀ x y : 𝔽, ‖selfNTRead P (fun T => f T x y)‖ ≤ c * ‖x‖ * ‖y‖)
    {A B : ℝ → 𝓡} {x y z X Y Z : 𝓡} {l m n i j k : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNPRow ν A x y z l m n → selfNPRow ν B X Y Z i j k →
    selfNTBound ν P (fun t => selfNTBlock b v f (selfNRDots q (A t) (B t) u w))
      (selfNTBlock b v f (selfNRDots q x X u w))
      (selfNTBlock b v f (selfNRDots q y Y u w))
      (selfNTBlock b v f (selfNRDots q z Z u w))
      (selfNUCost q l m n i j k u w c ‖b‖ ‖v‖) := by
  intro ν hA hB
  have h₁ := self_nt_mul (self_nl_scale (hA u) q) (hf b b)
  have h₂ := self_nt_mul (self_nl_scale (hA w) q) (hf b v)
  have h₃ := self_nt_mul (self_nl_scale (hB u) q) (hf v b)
  have h₄ := self_nt_mul (self_nl_scale (hB w) q) (hf v v)
  exact self_nt_add a ha (self_nt_add a ha (self_nt_add a ha h₁ h₂) h₃) h₄

end HarmonicMap
