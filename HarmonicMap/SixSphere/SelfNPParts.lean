module

public import HarmonicMap.Defs.SelfNP
public import HarmonicMap.SixSphere.SelfNLJoin

/-!
# Combining the ordered inputs

III.7B.6 of `main.tex`. All three projections use the same order
of multiplication. The tail uses absolute coefficients.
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

/-- Add the projected data with no additional multiplier. -/
theorem self_np_add (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    {x y : 𝓡} {s t : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x s → selfNLBound ν G y t →
    selfNLBound ν (fun z => F z + G z) (x + y) (s + t) := by
  intro ν hf hg
  simpa only [one_smul, abs_one, one_mul] using self_nl_add a ha 1 hf hg

/-- The four products in one angular block. -/
theorem self_np_block (a : 𝔼) (ha : ‖a‖ = 1) (A B C D : ℝ) (u v : 𝓡)
    {P Q : ℝ → 𝓡} {x y z X Y Z : 𝓡} {l m n i j k : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNPRow ν P x y z l m n → selfNPRow ν Q X Y Z i j k →
    selfNLBound ν (fun t => selfNPBlock A B C D (P t) (Q t) u v)
      (selfNPBlock A B C D x X u v, selfNPBlock A B C D y Y u v, selfNPBlock A B C D z Z u v)
      (selfNPCost A B C D l m n i j k u v) := by
  intro ν hp hq
  have h₁ := self_nl_add a ha B (self_nl_scale (hp u) A) (hp v)
  have h₂ := self_nl_add a ha C h₁ (hq u)
  exact self_nl_add a ha D h₂ (hq v)

/-- The three terms in the scalar low projection. -/
theorem self_np_low (a : 𝔼) (ha : ‖a‖ = 1) (X V Y : ℝ)
    {F G H : ℝ → ℝ} {x y z : 𝓡} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x 0.41 → selfNLBound ν G y 0.79 → selfNLBound ν H z 0.27 →
    selfNLBound ν (fun t => selfNPLow X V Y (F t) (G t) (H t))
      (selfNPLow X V Y x.1 y.1 z.1, selfNPLow X V Y x.2.1 y.2.1 z.2.1,
        selfNPLow X V Y x.2.2 y.2.2 z.2.2)
      (|X ^ 2| * 0.41 + |Y| * 0.79 + |V ^ 2| * 0.27) := by
  intro ν hf hg hh
  exact self_nl_add a ha (V ^ 2) (self_nl_add a ha Y (self_nl_scale hf (X ^ 2)) hg) hh

end HarmonicMap
