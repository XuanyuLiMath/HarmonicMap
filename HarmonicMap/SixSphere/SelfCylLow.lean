module

public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Axial parity in the quadratic and cubic rows

III.2A.1 and III.4E.3 of `main.tex`. For round degree two
the axial-even terms have angular degrees zero and two. For round
degree three they have angular degrees one and three.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

variable {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {φ : 𝓛} {p : ℕ → 𝓛}

/-- The even and odd quadratic masses in the seventh direction. -/
theorem self_cyl_quadratic (hr : ∑ i ∈ Finset.range (2 + 1), p i = φ)
    (hs : ∀ i, T (p i) = ((-1 : ℝ) ^ (2 + i)) • p i)
    (ho : ∀ i k, i ≠ k → ⟪p i, p k⟫ = 0) :
    ‖(2 : ℝ)⁻¹ • (φ + T φ)‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 2‖ ^ 2 ∧
      (2 : ℝ)⁻¹ • (φ - T φ) = p 1 := by
  have hf : φ = p 0 + p 1 + p 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using hr.symm
  have ht : T φ = p 0 + -p 1 + p 2 := by
    rw [hf, map_add, map_add, hs 0, hs 1, hs 2]
    norm_num
  have he : (2 : ℝ)⁻¹ • (φ + T φ) = p 0 + p 2 := by
    rw [ht, hf]
    module
  constructor
  · rw [he, norm_add_sq_real, ho 0 2 (by decide), mul_zero, add_zero]
  · rw [ht, hf]
    module

/-- The even and odd cubic masses in the seventh direction. -/
theorem self_cyl_cubic (hr : ∑ i ∈ Finset.range (3 + 1), p i = φ)
    (hs : ∀ i, T (p i) = ((-1 : ℝ) ^ (3 + i)) • p i)
    (ho : ∀ i k, i ≠ k → ⟪p i, p k⟫ = 0) :
    ‖(2 : ℝ)⁻¹ • (φ + T φ)‖ ^ 2 = ‖p 1‖ ^ 2 + ‖p 3‖ ^ 2 ∧
      ‖(2 : ℝ)⁻¹ • (φ - T φ)‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 2‖ ^ 2 := by
  have hf : φ = p 0 + p 1 + p 2 + p 3 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using hr.symm
  have ht : T φ = -p 0 + p 1 + -p 2 + p 3 := by
    rw [hf, map_add, map_add, map_add, hs 0, hs 1, hs 2, hs 3]
    norm_num
  have he : (2 : ℝ)⁻¹ • (φ + T φ) = p 1 + p 3 := by
    rw [ht, hf]
    module
  have hd : (2 : ℝ)⁻¹ • (φ - T φ) = p 0 + p 2 := by
    rw [ht, hf]
    module
  rw [he, hd, norm_add_sq_real, norm_add_sq_real, ho 1 3 (by decide), ho 0 2 (by decide)]
  simp

end HarmonicMap
