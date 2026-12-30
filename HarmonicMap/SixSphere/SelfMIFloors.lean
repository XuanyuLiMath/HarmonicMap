module

public import HarmonicMap.Defs.SelfLQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds on the four denominators in (FI2)

III.7C.1 of `main.tex`. The interval for c gives two affine
bounds on each full coefficient and lower bounds for the means.
-/

public section

namespace HarmonicMap

/-- Bounds for the two full and two constant denominators. -/
theorem self_mi_floors {p g c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let δ := 0.05 + 0.19 * p ^ 2
    61 + 15 * g ≤ selfLQY p g δ c ∧ selfLQY p g δ c ≤ 63.2 + 18 * g ∧
    47 + 15 * g ≤ selfLQZ p g δ c ∧ selfLQZ p g δ c ≤ 49.2 + 18 * g ∧
    29.65 + 5.9 * g ≤ selfLQAY p g δ c ∧ 30.85 + 3.36 * g ≤ selfLQAZ p g δ c := by
  intro δ
  have h : 0 ≤ g + δ := by unfold δ; positivity
  have hd : c * (g + δ) ≤ 3 * (g + δ) := mul_le_mul_of_nonneg_right hc' h
  have hl : 61 + 15 * g ≤ selfLQY p g δ c := by
    unfold selfLQY
    unfold δ at *
    linarith only [hd, sq_nonneg (p - 29 / 57)]
  have hu : selfLQY p g δ c ≤ 63.2 + 18 * g := by
    have he := mul_nonneg hc h
    unfold selfLQY
    unfold δ at *
    linarith only [he, hp', mul_le_mul_of_nonneg_right hp' hp]
  refine ⟨hl, hu, ?_, ?_, ?_, ?_⟩
  · unfold selfLQZ
    linarith only [hl]
  · unfold selfLQZ
    linarith only [hu]
  · unfold selfLQAY selfLPA
    unfold δ at *
    linarith only [hd, hp', sq_nonneg (p - 1)]
  · unfold selfLQAZ selfLPA
    unfold δ at *
    linarith only [hd, hp', sq_nonneg (p - 1)]

end HarmonicMap
