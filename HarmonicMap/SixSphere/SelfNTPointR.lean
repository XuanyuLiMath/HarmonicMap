module

public import HarmonicMap.Defs.SelfNT
public import HarmonicMap.SixSphere.SelfNILowMatrix
public import HarmonicMap.SixSphere.SelfNKHigh
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Restoring the symmetric matrix source

III.7B.7–8 of `main.tex`. At each height insert both
signed shifts into (FL2) and separate the four ordered products
in every angular row.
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

private theorem nt_high (S T : 𝕄) (b v : 𝔽)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ : 𝓡) :
    selfNKForm S b v 0 T 0 u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
        H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ =
      selfNTBlock b v selfNTDirect (selfNRDots (Real.sqrt 120)⁻¹ R₁ R₂ u₁ u₂) T +
      selfNTBlock b v (selfNTShift S) (selfNRDots (Real.sqrt 120)⁻¹ R₁ R₂ v₁ v₂) T +
      selfNTBlock b v (selfNIRaise S) (selfNRDots 1 A₁ A₂ j₁ j₂) T +
      selfNTBlock b v (selfNITangent S) (selfNRDots 1 B₁ B₂ k₁ k₂) T := by
  simp [selfNKForm, selfNKLine, selfNKBlock, selfNTBlock, selfNTDirect, selfNTShift,
    selfNRDots, selfNISkew]
  ring

/-- Pointwise evaluation of the shifted symmetric row of (FL2). -/
theorem self_nt_point_r (ν : Measure ℝ) (p g δ c h u : ℝ) (b v m : 𝔽)
    (hm : v = m + (0.2 : ℝ) • b) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (t : ℝ) (hr : 0 ≤ 1 - t ^ 2)
    (T : 𝕄) (hT : Tᵀ = T) (hz : T.trace = 0) :
    let Z := selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
    let P := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 1 0 t) t
    let Q := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 0 1 t) t
    let W := fun F => selfMYRadial F (Real.sqrt 6)⁻¹ t
    selfLTStar ν p g δ c (selfLSFixed b v h S) = Z selfNGValue →
    selfMQStar ν p g δ c (selfLSFixed b v h S) = Z selfNGDeriv →
    selfMSForm ν p g δ c h u b v m S t (0, T, 0) + 2 * u * (S * Tᵀ).trace =
      selfNTR S b v (W selfNHRBB, W selfNHRBV, W selfNHRVV)
        (selfNRDots (Real.sqrt 120)⁻¹ (P selfNJRY) (Q selfNJRY) u₁ u₂)
        (selfNRDots (Real.sqrt 120)⁻¹ (P selfNJRY) (Q selfNJRY) v₁ v₂)
        (selfNRDots 1 (P selfNJRA) (Q selfNJRA) j₁ j₂)
        (selfNRDots 1 (P selfNJRN) (Q selfNJRN) k₁ k₂) T := by
  intro Z P Q W h₁ h₂
  have hP : m + (21 / 8 * (t ^ 2 - 1 / 7)) • b = selfLCMean b v t := by
    rw [hm, selfLCMean]
    module
  have he := self_nk_high S 0 T 0 hs ht hT hz (by simp)
    b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ t
  have hl := (self_ni_low_matrix b v t hr T 0 hT (by simp)).1
  dsimp only [selfMSForm]
  rw [h₁, h₂, hP, hl, he, nt_high]
  rw [self_ak_pair]
  dsimp only [selfMJLinear, selfNTR, selfNTLow, W, selfMYRadial, P, Q]
  ring

end HarmonicMap
