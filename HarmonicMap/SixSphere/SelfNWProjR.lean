module

public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.SixSphere.SelfNUFirst
public import HarmonicMap.SixSphere.SelfNTBlock
public import HarmonicMap.SixSphere.SelfNUHigher

/-!
# The three symmetric projections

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

/-- All matrix entries of the symmetric source after evaluation of the shift. -/
theorem self_nw_proj_r (a : 𝔼) (ha : ‖a‖ = 1) (S : 𝕄)
    (hs : Sᵀ = S) (ht : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    (b v : 𝔽) {x y z : 𝓡} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    {r₁₃ r₁₅ r₁₇ : 𝓡} {r₂₃ r₂₅ r₂₇ : 𝓡}
    {a₁₃ a₁₅ a₁₇ : 𝓡} {a₂₃ a₂₅ a₂₇ : 𝓡}
    {b₁₃ b₁₅ b₁₇ : 𝓡} {b₂₃ b₂₅ b₂₇ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν (selfMYRadial selfNHRBB (Real.sqrt 6)⁻¹) x 2.64 →
    selfNLBound ν (selfMYRadial selfNHRBV (Real.sqrt 6)⁻¹) y 2.4 →
    selfNLBound ν (selfMYRadial selfNHRVV (Real.sqrt 6)⁻¹) z 0.54 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRY 1 0 t) t)
      r₁₃ r₁₅ r₁₇ 12.7 72.5 233 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRY 0 1 t) t)
      r₂₃ r₂₅ r₂₇ 9.4 53.5 168 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRA 1 0 t) t)
      a₁₃ a₁₅ a₁₇ 0.83 4.15 7.2 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRA 0 1 t) t)
      a₂₃ a₂₅ a₂₇ 0.39 2.36 9.15 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRN 1 0 t) t)
      b₁₃ b₁₅ b₁₇ 5.3 30 94 →
    selfNPRow ν (fun t => selfNJWeights (selfNJRN 0 1 t) t)
      b₂₃ b₂₅ b₂₇ 3.3 18.5 57 →
    selfNTBound ν selfNTUnitR (fun t =>
      let P := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 1 0 t) t
      let Q := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 0 1 t) t
      let W := fun F => selfMYRadial F (Real.sqrt 6)⁻¹ t
      selfNTR S b v (W selfNHRBB, W selfNHRBV, W selfNHRVV)
        (selfNRDots (Real.sqrt 120)⁻¹ (P selfNJRY) (Q selfNJRY) u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ (P selfNJRY) (Q selfNJRY) v₁ v₂)
        (selfNRDots 1 (P selfNJRA) (Q selfNJRA) j₁ j₂)
        (selfNRDots 1 (P selfNJRN) (Q selfNJRN) k₁ k₂))
      (selfNTR S b v (x.1, y.1, z.1)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₃ r₂₃ u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₃ r₂₃ v₁ v₂)
        (selfNRDots 1 a₁₃ a₂₃ j₁ j₂)
        (selfNRDots 1 b₁₃ b₂₃ k₁ k₂))
      (selfNTR S b v (x.2.1, y.2.1, z.2.1)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₅ r₂₅ u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₅ r₂₅ v₁ v₂)
        (selfNRDots 1 a₁₅ a₂₅ j₁ j₂)
        (selfNRDots 1 b₁₅ b₂₅ k₁ k₂))
      (selfNTR S b v (x.2.2, y.2.2, z.2.2)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₇ r₂₇ u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ r₁₇ r₂₇ v₁ v₂)
        (selfNRDots 1 a₁₇ a₂₇ j₁ j₂)
        (selfNRDots 1 b₁₇ b₂₇ k₁ k₂))
      (selfNUQuad 4.65 4.99 1.34 ‖b‖ ‖v‖) := by
  intro ν hx hy hz hr₁ hr₂ ha₁ ha₂ hb₁ hb₂
  have h₀ := self_nu_low a ha b v hx hy hz
  have h₁ := self_nt_block a ha b v (Real.sqrt 120)⁻¹ u₁ u₂ self_nu_direct_r hr₁ hr₂
  have h₂ := self_nt_block a ha b v (Real.sqrt 120)⁻¹ v₁ v₂
    (self_nu_shift_r S hs ht hp) hr₁ hr₂
  have h₃ := self_nt_block a ha b v 1 j₁ j₂ (self_nu_raise S hs ht hp) ha₁ ha₂
  have h₄ := self_nt_block a ha b v 1 k₁ k₂ (self_nu_tangent S hs ht hp) hb₁ hb₂
  have h := self_nt_add a ha (self_nt_add a ha (self_nt_add a ha (self_nt_add a ha h₀ h₁)
    h₂) h₃) h₄
  exact self_nt_le h (self_nu_higher hg ‖b‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)).1

end HarmonicMap
