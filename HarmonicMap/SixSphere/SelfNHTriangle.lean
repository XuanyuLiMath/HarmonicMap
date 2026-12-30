module

public import HarmonicMap.SixSphere.SelfNHTail
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# Triangle bound on the remainder after degree seven

III.7B.6–7 of `main.tex`. Nonnegativity under every real shift bounds
the mixed term even when one of the two norm bounds vanishes.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Combine two tail bounds for an arbitrary signed multiplier. -/
theorem self_nh_triangle (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTail ν F ≤ s ^ 2 → selfNHTail ν G ≤ t ^ 2 →
      selfNHTail ν (fun z => F z + c * G z) ≤ (s + |c| * t) ^ 2 := by
  intro ν hF hG
  let P := selfMPPair ν F G -
    (∫ z, selfNHSeven z * F z ∂ν) * (∫ z, selfNHSeven z * G z ∂ν)
  have hq (x : ℝ) : 0 ≤ t ^ 2 * (x * x) + (2 * P) * x + s ^ 2 := by
    have hx : ContinuousOn (fun z => F z + x * G z) (Icc (-1) 1) :=
      hf.add (continuousOn_const.mul hg)
    have h : 0 ≤ selfNHTail ν F + 2 * x * P + x ^ 2 * selfNHTail ν G :=
      (self_nh_tail a ha hx).trans_eq (self_nh_shift a ha hf hg x)
    linarith only [h, hF, mul_le_mul_of_nonneg_left hG (sq_nonneg x)]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hp : |P| ≤ s * t := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hs ht)).mp
    rw [sq_abs]
    linarith only [hd]
  have hc : c * P ≤ |c| * (s * t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  rw [self_nh_shift a ha hf hg c, add_sq, mul_pow, sq_abs]
  change selfNHTail ν F + 2 * c * P + c ^ 2 * selfNHTail ν G ≤ _
  linarith only [hF, hc, mul_le_mul_of_nonneg_left hG (sq_nonneg c)]

end HarmonicMap
