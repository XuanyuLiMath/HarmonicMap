module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.SelfModeProductAxial
import HarmonicMap.SixSphere.SelfMomentOneBand
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# Angular adjacent series for the strong field

III.2B.2 and III.5B.2 of `main.tex`. Sum the two diagonals of multiplication
by a coordinate, allowing different vector fields on the two sides.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hd_adj_scalar (a : 𝔽) (x y : 𝓛) :
    let p := fun i => (sphericalHarmonic 5 i).starProjection
    HasSum (fun i => ⟪sphereMul 5 a (p i x), p (i + 1) y⟫ +
      ⟪sphereMul 5 a (p (i + 1) x), p i y⟫) ⟪sphereMul 5 a x, y⟫ := by
  intro p
  obtain ⟨u, hu, ha⟩ : ∃ u : 𝔽, ‖u‖ = 1 ∧ ‖a‖ • u = a := by
    by_cases h : a = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · exact ⟨‖a‖⁻¹ • a, norm_smul_inv_norm h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) a⟩
  have hs := self_moment_one_band (sphere_harmonicLadder (d := 5) (e := u) hu)
    hasSum_inner_starProjection x y
  rw [← ha]
  simp only [sphereMul_smul, real_inner_smul_left, ← mul_add]
  exact hs.mul_left ‖a‖

/-- Each orientation of the position contraction occurs once. -/
theorem self_hd_adj_axis (d : 𝔽) (x y : 𝓑) :
    let p := fun (b : 𝓑) i k => (sphericalHarmonic 5 i).starProjection (b k)
    HasSum (fun i => selfPairI d (p x i) (p y (i + 1)) +
      selfPairI d (p x (i + 1)) (p y i)) (selfPairI d x y) := by
  intro p
  have hp (i : ℕ) : (sphericalHarmonic 5 i).starProjection (selfModeAxis d y) =
      selfModeAxis d (p y i) := by
    simp only [selfModeAxis, map_sum, map_smul, p]
  have h := hasSum_sum (s := univ) fun (k : Fin 6) _ => hd_adj_scalar
    (EuclideanSpace.single k 1) (x k) (selfModeAxis d y)
  simp only [selfPairI, selfModeContract, sum_inner, ← sum_add_distrib]
  simp only [hp] at h
  exact h

/-- Symmetry removes the factor two from the coordinate product. -/
theorem self_hd_adj_product (J : 𝔽) (x : 𝓑) :
    let q := fun i k => (sphericalHarmonic 5 i).starProjection (x k)
    HasSum (fun i => selfModeProduct J (q i) (q (i + 1))) (1 / 2 * selfModeProduct J x x) := by
  intro q
  have h := hasSum_sum (s := univ) fun (k : Fin 6) _ => hd_adj_scalar J (x k) (x k)
  refine (h.mul_left (1 / 2 : ℝ)).congr_fun fun i => ?_
  symm
  rw [sum_add_distrib]
  change 1 / 2 * (selfModeProduct J (q i) (q (i + 1)) +
    selfModeProduct J (q (i + 1)) (q i)) = _
  rw [self_mode_swap J (q (i + 1)) (q i)]
  ring

end HarmonicMap
