module

public import HarmonicMap.Defs.SelfLW
public import HarmonicMap.Defs.SelfLV
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius formulas for the varying source

III.6A.5 and III.6C.3 of `main.tex`. The weighted height derivative
of the cubic multiplier is the radius derivative times minus the
product of height and radius. This identity includes both poles.
-/

public section

namespace HarmonicMap

private theorem lz_radius_derivative (t r : ℝ) (hr : Real.sqrt (1 - t ^ 2) = r)
    (hx : t ^ 2 = 1 - r ^ 2) :
    2 * t * selfLCNuT t = -2 * (1 - r ^ 2) * r * selfLWNuPrime r := by
  have hc : -3 * Real.sqrt 3 * (-Real.sqrt 3 / 600) = 0.015 := by
    rw [show -3 * Real.sqrt 3 * (-Real.sqrt 3 / 600) = (Real.sqrt 3) ^ 2 / 200 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hd : selfLCNuT t = -t * r * selfLWNuPrime r := by
    dsimp only [selfLCNuT, selfLBGammaT, selfLWNuPrime]
    rw [hr, ← mul_assoc, hc, hx]
    ring
  rw [hd, show 2 * t * (-t * r * selfLWNuPrime r) = -2 * t ^ 2 * r * selfLWNuPrime r by ring,
    hx]

/-- The three radius polynomials in III.6C.3 equal the coefficients used in (6A.3). -/
theorem self_lz_radius (B V t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    let r := Real.sqrt (1 - t ^ 2)
    selfLWNu r = selfLCNu t ∧ selfLWH B V r = selfLVH B V t ∧ selfLWA B V r = selfLVA B V t := by
  intro r
  have hx : t ^ 2 = 1 - r ^ 2 := by
    rw [show r ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht]
    ring
  have hc : selfLWNu r = selfLCNu t := by
    unfold selfLCNu selfAKRatio selfLWNu
    rw [show Real.sqrt (1 - t ^ 2) = r from rfl, hx]
    ring
  refine ⟨hc, ?_, ?_⟩
  · rw [selfLWH, selfLVH, hx]
    ring
  · rw [selfLVA, ← hc, lz_radius_derivative t r rfl hx, selfLFD, hx]
    unfold selfLWA selfLWNu selfLWNuPrime
    ring

end HarmonicMap
