module

public import HarmonicMap.SixSphere.SelfMLFI29
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for the trace correction

III.7C.3 of `main.tex`. The denominator 4C is
exactly the denominator in (FI29). The additional term has good sign.
-/

public section

namespace HarmonicMap

/-- A uniform lower bound for H at the actual weight of (FI18). -/
theorem self_ml_bound {p g R l ξ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hr : 0 ≤ R) (hr' : R ≤ 1) (hl : 0 ≤ l)
    (ht : 14.4 * p ^ 2 + 9.6 * (R + 10 * l) ≤ 25.2)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ g / (244 + 60 * g)) :
    let δ₁ := 0.08 * (R + 10 * l)
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 30 * δ₁
    let T := 14.4 * p ^ 2 + 9.6 * (R + 10 * l)
    ∀ x ∈ Set.Icc (0 : ℝ) 1, -5.65 + 1.80 * R + 0.098 * T - 5.30 * g ≤
      selfMIH (p ^ 2) R (g / (4 * C)) ξ x := by
  intro δ₁ C T x h
  have ht₀ : 0 ≤ T := by unfold T; linarith only [hr, hl, sq_nonneg p]
  have h₁ := self_ml_fi29 hg ht₀ ht hr hr' hx hx' h.1 h.2
  have h₂ : 0 ≤ (1 - p ^ 2) * (1 - x) :=
    mul_nonneg (by linarith only [hp', mul_le_mul_of_nonneg_right hp' hp]) (sub_nonneg.mpr h.2)
  have he : 4 * C = 112 * g + 4 + T := by unfold C T δ₁; ring
  rw [he]
  unfold selfMIH
  linarith only [h₁, h₂]

end HarmonicMap
