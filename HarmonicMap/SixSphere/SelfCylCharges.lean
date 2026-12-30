module

public import HarmonicMap.Defs.Harmonics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Summing the weak angular charges

III.2A.1 and III.4E.3 of `main.tex`. The mass terms carry
constant coefficients. The second mode instead uses a shifted
multiple of the round eigenvalue.
-/

public section

namespace HarmonicMap

/-- Summability and lower bound for a linear combination of angular costs. -/
theorem self_cyl_charges
    {x₀ x₁ x₂ x₃ x₄ L : ℕ → ℝ} {X₀ X₁ X₂ X₃ X₄ : ℝ}
    (h₀ : HasSum x₀ X₀) (h₁ : HasSum x₁ X₁) (h₂ : HasSum x₂ X₂)
    (h₃ : HasSum x₃ X₃) (h₄ : HasSum x₄ X₄) (hL : Summable (fun j => L j * x₂ j))
    (c₀ c₁ c₃ : ℝ) {b d s G : ℝ} (hs : 0 ≤ s)
    (hG : G ≤ ∑' j, (b * L j - d) * x₂ j) :
    let C := fun j => c₀ * x₀ j + c₁ * x₁ j + s * (b * L j - d) * x₂ j +
      c₃ * x₃ j + 34 * s * x₄ j
    Summable C ∧ c₀ * X₀ + c₁ * X₁ + s * G + c₃ * X₃ + 34 * s * X₄ ≤ ∑' j, C j := by
  intro C
  have he : Summable (fun j => (b * L j - d) * x₂ j) := by
    refine ((hL.mul_left b).sub (h₂.summable.mul_left d)).congr (fun j => ?_)
    ring
  have h : HasSum C (c₀ * X₀ + c₁ * X₁ + s * (∑' j, (b * L j - d) * x₂ j) +
      c₃ * X₃ + 34 * s * X₄) := by
    refine (((((h₀.mul_left c₀).add (h₁.mul_left c₁)).add
      (he.hasSum.mul_left s)).add (h₃.mul_left c₃)).add
      (h₄.mul_left (34 * s))).congr_fun fun j => ?_
    unfold C
    ring
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  linarith only [mul_le_mul_of_nonneg_left hG hs]

end HarmonicMap
