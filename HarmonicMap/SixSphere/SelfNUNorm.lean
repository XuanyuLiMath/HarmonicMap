module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm bounds on the ordered products

III.7B.8 of `main.tex`. Apply the triangle inequality
after taking each signed projection. Combine the two mixed
terms under one absolute coefficient bound.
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

/-- Add two Frobenius norm estimates on the same family of tests. -/
theorem self_nu_add {P : 𝓟} {f g : 𝕄 → ℝ} {c d : ℝ}
    (hf : ‖selfNTRead P f‖ ≤ c) (hg : ‖selfNTRead P g‖ ≤ d) :
    ‖selfNTRead P (fun T => f T + g T)‖ ≤ c + d :=
  (norm_add_le (selfNTRead P f) (selfNTRead P g)).trans (add_le_add hf hg)

/-- Subtract two contributions before taking the norm. -/
theorem self_nu_sub {P : 𝓟} {f g : 𝕄 → ℝ} {c d : ℝ}
    (hf : ‖selfNTRead P f‖ ≤ c) (hg : ‖selfNTRead P g‖ ≤ d) :
    ‖selfNTRead P (fun T => f T - g T)‖ ≤ c + d :=
  (norm_sub_le (selfNTRead P f) (selfNTRead P g)).trans (add_le_add hf hg)

/-- Scale a contribution by its signed coefficient. -/
theorem self_nu_scale {P : 𝓟} {f : 𝕄 → ℝ} {c : ℝ} (r : ℝ)
    (hf : ‖selfNTRead P f‖ ≤ c) :
    ‖selfNTRead P (fun T => r * f T)‖ ≤ |r| * c := by
  change ‖r • selfNTRead P f‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

/-- A triple of bounds for the four ordered terms in one block. -/
theorem self_nu_block {P : 𝓟} {f : 𝕄 → 𝔽 → 𝔽 → ℝ} {w : 𝓒} {a d e c : ℝ}
    (b v : 𝔽) (hc : 0 ≤ c)
    (hf : ∀ x y : 𝔽, ‖selfNTRead P (fun T => f T x y)‖ ≤ c * ‖x‖ * ‖y‖)
    (hw : selfNSAbs w a d e) :
    ‖selfNTRead P (selfNTBlock b v f w)‖ ≤ c * selfNUQuad a d e ‖b‖ ‖v‖ := by
  have h₁ := self_nu_scale w.1 (hf b b)
  have h₂ := self_nu_scale w.2.1 (hf b v)
  have h₃ := self_nu_scale w.2.2.1 (hf v b)
  have h₄ := self_nu_scale w.2.2.2 (hf v v)
  refine (self_nu_add (self_nu_add (self_nu_add h₁ h₂) h₃) h₄).trans ?_
  unfold selfNUQuad
  linarith only [mul_le_mul_of_nonneg_right hw.1 (show 0 ≤ c * ‖b‖ ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hw.2.1 (show 0 ≤ c * ‖b‖ * ‖v‖ by positivity),
    mul_le_mul_of_nonneg_right hw.2.2 (show 0 ≤ c * ‖v‖ ^ 2 by positivity)]

end HarmonicMap
