module

public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.SixSphere.SelfNUFirst
public import HarmonicMap.SixSphere.SelfNTBlock
public import HarmonicMap.SixSphere.SelfNUHigher

/-!
# The three skew projections

III.7B.7–8 of `main.tex`. Combine the low coefficients
and the signed rows before applying the Frobenius bound to
the remainder above degree seven.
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

/-- All matrix entries of the skew source after evaluation of the shift. -/
theorem self_nw_proj_n (a : 𝔼) (ha : ‖a‖ = 1) (S : 𝕄)
    (hs : Sᵀ = S) (ht : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    (b v : 𝔽) {y : 𝓡} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {n₁₃ n₁₅ n₁₇ : 𝓡} {n₂₃ n₂₅ n₂₇ : 𝓡}
    {d₁₃ d₁₅ d₁₇ : 𝓡} {d₂₃ d₂₅ d₂₇ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν (selfMYRadial selfNHNBV (Real.sqrt 6)⁻¹) y 0.44 →
    selfNPRow ν (fun t => selfNJWeights (selfNJNY 1 0 t) t)
      n₁₃ n₁₅ n₁₇ 9.75 55.5 179 →
    selfNPRow ν (fun t => selfNJWeights (selfNJNY 0 1 t) t)
      n₂₃ n₂₅ n₂₇ 6.95 39.5 125 →
    selfNPRow ν (fun t => selfNJWeights (selfNJNN 1 0 t) t)
      d₁₃ d₁₅ d₁₇ 2.3 12.7 34.8 →
    selfNPRow ν (fun t => selfNJWeights (selfNJNN 0 1 t) t)
      d₂₃ d₂₅ d₂₇ 0.84 4.6 12.8 →
    selfNTBound ν selfNTUnitN (fun t =>
      let P := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 1 0 t) t
      let Q := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 0 1 t) t
      let W := fun F => selfMYRadial F (Real.sqrt 6)⁻¹ t
      selfNTN S b v (W selfNHNBV)
        (selfNRDots (Real.sqrt 30)⁻¹ (P selfNJNY) (Q selfNJNY) u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ (P selfNJNY) (Q selfNJNY) v₁ v₂)
        (selfNRDots 1 (P selfNJNN) (Q selfNJNN) k₁ k₂))
      (selfNTN S b v y.1
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₃ n₂₃ u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₃ n₂₃ v₁ v₂)
        (selfNRDots 1 d₁₃ d₂₃ k₁ k₂))
      (selfNTN S b v y.2.1
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₅ n₂₅ u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₅ n₂₅ v₁ v₂)
        (selfNRDots 1 d₁₅ d₂₅ k₁ k₂))
      (selfNTN S b v y.2.2
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₇ n₂₇ u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ n₁₇ n₂₇ v₁ v₂)
        (selfNRDots 1 d₁₇ d₂₇ k₁ k₂))
      (selfNUQuad 2.35 3.12 0.80 ‖b‖ ‖v‖) := by
  intro ν hy hn₁ hn₂ hd₁ hd₂
  have h₀ := self_nt_mul hy (self_nu_inner_n b v)
  have h₁ := self_nt_block a ha b v (Real.sqrt 30)⁻¹ u₁ u₂ self_nu_direct_n hn₁ hn₂
  have h₂ := self_nt_block a ha b v (Real.sqrt 30)⁻¹ v₁ v₂
    (self_nu_shift_n S hs ht hp) hn₁ hn₂
  have h₃ := self_nt_block a ha b v 1 k₁ k₂ (self_nu_d S hs ht hp) hd₁ hd₂
  have h := self_nt_add a ha (self_nt_sub a ha (self_nt_sub a ha h₀ h₁) h₂) h₃
  exact self_nt_le h (self_nu_higher hg ‖b‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)).2

end HarmonicMap
