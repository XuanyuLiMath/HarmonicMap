module

public import HarmonicMap.SixSphere.SelfNOFive
public import HarmonicMap.SixSphere.SelfNOTail
public import HarmonicMap.SixSphere.SelfNOPrice
public import HarmonicMap.SixSphere.SelfNNThree
public import HarmonicMap.SixSphere.SelfNNFive
public import HarmonicMap.SixSphere.SelfNNSeven
import Mathlib.Tactic.Positivity

/-!
# Summing the scalar projection bounds

III.7B.6 of `main.tex`. The seventh coefficient is signed until
the final summation of the two orthogonal squared norms.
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

/-- (FI14) through (7B.7) from the low and high trace data. -/
theorem self_no_close {ν : Measure ℝ} {F : ℝ → ℝ}
    {p X V Y B Z W : ℝ} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hr : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    {x y z r₃ s₃ r₅ s₅ r₇ s₇ : 𝓡}
    (h₁ : selfNFWithin x 36.5 37.5 (-0.04) 0.96 (-1.766) (-1.706))
    (h₂ : selfNFWithin y (-66.2) (-65.2) (-10.72) (-9.72) (-1.836) (-1.776))
    (h₃ : selfNFWithin z (-10.2) (-9.2) (-1.97) (-0.97) (-0.492) (-0.432))
    (hr₃ : selfNFWithin r₃ 107.41 107.81 101.8 102.2 31.29 31.69)
    (hs₃ : selfNFWithin s₃ 55 55.4 45.35 45.75 (-13.22) (-12.82))
    (hr₅ : selfNFWithin r₅ 13.84 14.24 163.72 164.12 105.86 106.26)
    (hs₅ : selfNFWithin s₅ 7.63 8.03 89.78 90.18 39.7 40.1)
    (hr₇ : selfNFWithin r₇ 6.046 6.058 35.339 35.389 191.82 192.1)
    (hs₇ : selfNFWithin s₇ 3.288 3.3 19.508 19.558 109.81 110.09)
    (hf : selfNLBound ν F
        (selfNNMode x.1 y.1 z.1 r₃ s₃ u₁ u₂ v₁ v₂ X V Y B Z W,
        selfNNMode x.2.1 y.2.1 z.2.1 r₅ s₅ u₁ u₂ v₁ v₂ X V Y B Z W,
        selfNNMode x.2.2 y.2.2 z.2.2 r₇ s₇ u₁ u₂ v₁ v₂ X V Y B Z W)
        (selfNOPrice u₁ u₂ v₁ v₂ X V Y B Z W)) :
    selfNOTrace ν F p X V Y := by
  have hpr := self_no_price hr hp' hx hv hy hb hz hw
  obtain ⟨hu₁, hu₂, hv₁, hv₂, -⟩ := hr
  have hA := self_nn_three (Y := Y) hp hx hv hb hz hw h₁.1 h₂.1 h₃.1 hr₃ hs₃ hu₁ hu₂ hv₁ hv₂
  have hB := self_nn_five (Y := Y) hp hx hv hb hz hw h₁.2.1 h₂.2.1 h₃.2.1
    hr₅ hs₅ hu₁ hu₂ hv₁ hv₂
  have hC := self_nn_seven hp hx hv hb hz hw hp' hy h₁.2.2 h₂.2.2 h₃.2.2
    hr₇ hs₇ hu₁ hu₂ hv₁ hv₂
  obtain ⟨-, hf, hs, hm⟩ := hf
  have ht := hm.trans (pow_le_pow_left₀ hs hpr 2)
  simp only [selfNOTrace, hf]
  refine ⟨hA, hB, hC, ht, ?_, ?_⟩
  · have h7 := congrArg (fun x : 𝓡 => x.2.2) hf
    dsimp only [selfNLProj] at h7
    rw [selfNHTail, h7] at ht
    obtain ⟨ha, hb⟩ := self_no_tail hx hv hC ht
    exact ha.trans (pow_le_pow_left₀ (by positivity) hb 2)
  · obtain ⟨a, b, E, ha, hb, he, he'⟩ := hB
    rw [he]
    exact self_no_five hp hp' hx hv hy ha hb he'

end HarmonicMap
