module

public import HarmonicMap.Defs.SelfWJ
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion of the adjacent angular multiplier

III.4E.1, `main.tex` lines 15154–15165. Combine the two coefficients
of the displacement j using the squared radius identity. The remaining
terms are polynomial in the squared height.
-/

open Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The profile in (2B.2) has the two moment coefficients used in (WJ). -/
theorem self_wj_expansion (m b : 𝔽) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    J t = selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v := by
  intro v j x s q Pq W E r M L d P J
  have hs : 0 ≤ 1 - t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  have hx : 1 - r t ^ 2 = t ^ 2 := by
    rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt hs, sub_sub_cancel]
  have hD : selfWJD (r t) = M t - L t := by
    unfold selfWJD M L
    rw [← hx]
    ring
  refine ext_inner_right ℝ fun u => ?_
  simp only [J, E, W, Pq, q, s, x, d, P, j, v, selfWJCoeffB, selfWJCoeffV, hD, hx,
    inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

end HarmonicMap
