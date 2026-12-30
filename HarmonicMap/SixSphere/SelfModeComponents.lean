module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeForm
import HarmonicMap.SixSphere.SelfModeFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized angular components in adjacent pairings

III.2C.1 and III.2C.3, `main.tex` lines 11214–11248 and 11336–11378.
Use the same normalization for the contraction, norm and eigenvalue.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- Raising image, valid also at vector degree zero. -/
theorem self_mode_raise_component (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    let b := selfModeEmbed i (selfModeU i) φ
    (∀ k, b k ∈ sphericalHarmonic 5 i) ∧
      selfModeContract b = selfModeU i • φ ∧
      (∑ k, ‖b k‖ ^ 2) = ‖φ‖ ^ 2 ∧
      ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
        (∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) ∧
        ∀ η : 𝕋, currentOperator B η = (-(i : ℝ)) • B η := by
  intro b
  obtain ⟨hm, hc, hn⟩ := self_mode_isometry i φ (by positivity) (self_mode_raising i hφ)
  refine ⟨hm, hc, hn, ?_⟩
  have hp := (sphericalHarmonic 5 (i + 1)).smul_mem (selfModeU i)⁻¹ hφ
  simpa only [b, selfModeEmbed, map_smul] using self_mode_raise_field i hp

/-- Lowering image at vector degree i + 1, with scalar input degree i. -/
theorem self_mode_lower_component (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) :
    let b := selfModeEmbed (i + 1) (selfModeV (i + 1)) φ
    (∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) ∧
      selfModeContract b = selfModeV (i + 1) • φ ∧
      (∑ k, ‖b k‖ ^ 2) = ‖φ‖ ^ 2 ∧
      ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
        (∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) ∧
        ∀ η : 𝕋, currentOperator B η = ((i : ℝ) + 5) • B η := by
  intro b
  have he : selfModeV (i + 1) = Real.sqrt (((i : ℝ) + 4) / (2 * i + 4)) := by
    unfold selfModeV
    push_cast
    congr 1
    ring
  have h := self_mode_isometry (i + 1) φ (by positivity) (self_mode_lowering i hφ)
  rw [← he] at h
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  have hp := (sphericalHarmonic 5 i).smul_mem (selfModeV (i + 1))⁻¹ hφ
  simpa only [b, selfModeEmbed, map_smul] using self_mode_lower_field i hp

end HarmonicMap
