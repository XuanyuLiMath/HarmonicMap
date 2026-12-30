module

public import HarmonicMap.SixSphere.SelfNYCap
public import HarmonicMap.SixSphere.SelfMHVectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two Cauchy bounds on the mean correction

III.7D.1–2 of `main.tex`. Use the length of the
projected vector in the second cap. Only the sum of the two
weak parameters enters its bound.
-/

open Set

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform upper bound on the squared length of the vector in the second cap. -/
theorem self_ny_j (b v : E) :
    ‖(0.74 : ℝ) • b - (4.25 : ℝ) • v‖ ^ 2 ≤
      0.092 * (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) := by
  have h := (self_mh_vectors b (v - (0.2 : ℝ) • b)).2.2.2.2.2
  simpa only [sub_add_cancel] using h

/-- The product in the second cap using the weak length and mean. -/
theorem self_ny_product (b v : E) {l R : ℝ} (hl : 0 ≤ l) (hR : 0 ≤ R) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2 ≤
      10.62 * g * (R + 10 * l) := by
  intro g j
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have h : (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2 ≤ 0.236161 * (R + 10 * l) := by
    linarith only [sq_nonneg (3.69 * Real.sqrt l - Real.sqrt R),
      Real.sq_sqrt hl, Real.sq_sqrt hR]
  have he := mul_le_mul (self_ny_j b v) h (sq_nonneg _) (show 0 ≤ 0.092 * g by positivity)
  have h₀ : ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2 ≤
      0.092 * g * (0.236161 * (R + 10 * l)) := he
  linarith only [h₀, mul_nonneg hg hR, mul_nonneg hg hl]

/-- The bound on the scalar correction u used in all three costs. -/
theorem self_ny_u (b v : E) {p l R t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hR : 0 ≤ R) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let s := min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2)
    let u := min s (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l)) +
      0.494 * p ^ 2 * Real.sqrt g
    g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l) ≤ t → u ∈ Icc 0 (5 * t) := by
  intro g j s u ht
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have h₀ : 0 ≤ s := le_min (by positivity) (by positivity)
  have h₁ : 0 ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l) := by
    linarith only [hl, pow_le_pow_left₀ hp hp' 2]
  have hh : 0 ≤ R + 10 * l := by positivity
  have hc := self_ny_cap hg hh
  rw [show (0.6 : ℝ) = 0.60 by norm_num] at hc
  have hs : s ≤ 4.7 * (g + 0.05 + 0.08 * (R + 10 * l)) :=
    (min_le_min le_rfl (self_ny_product b v hl hR)).trans hc
  constructor
  · exact add_nonneg (le_min h₀ h₁) (by positivity)
  · unfold u
    linarith only [ht, hs, hh, sq_nonneg p, self_ny_root hp hp' hg,
      min_le_left s (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))]

end HarmonicMap
