module

public import HarmonicMap.SixSphere.SelfOCMatrix
public import HarmonicMap.SixSphere.SelfOCEvenB
public import HarmonicMap.SixSphere.SelfOCEvenV
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even matrix bound with both lowering weights

III.5G.2 of `main.tex`. Use σ ≤ 0.60g in the common two-direction
comparison. The resulting coefficient is below 400 times 3.1.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The undifferentiated term in (5G.1) on actual angular harmonics. -/
theorem self_ec_matrix (b v : 𝔽) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 2)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 3) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := (-28.5) + 167.5 * r ^ 2 - 54 * (r ^ 2) ^ 2
    let hV := (-24) + 112 * r ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
    let X := (∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2
    let Y := (∑ k, ‖D k‖ ^ 2) + 0.5 * ‖N‖ ^ 2
    |selfModeInteraction J (M - H) (M + H) B D| ≤
      Real.sqrt (400 * 3.1 * g * (1 / r - 0.42 * (1 - r ^ 2))) * Real.sqrt X * Real.sqrt Y := by
  intro g mB mV hB hV J M H L N X Y
  let t := 1 / r - 0.42 * (1 - r ^ 2)
  have ht : 0 ≤ t := by
    unfold t
    linarith only [(le_div_iff₀ hr).mpr (show 1 * r ≤ 1 by simpa using hr'), sq_nonneg r]
  have he : t * r = 1 - 0.42 * r * (1 - r ^ 2) := by
    unfold t
    field_simp
  have h₁ (p : ℕ) (hp : p ≤ 4) : selfOCBlockB true p r ≤ 20000 * t := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc, he, mul_comm _ r]
    exact self_oc_even_b hr.le hr' p hp
  have h₂ (p : ℕ) (hp : p ≤ 4) : selfOCBlockV true p r ≤ 60000 * t := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc, he, mul_comm _ r]
    exact self_oc_even_v hr.le hr' p hp
  have hc : (20000 * t / 12 + 60000 * t / 160) * (12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2) ≤
      400 * 3.1 * g * t := by
    unfold g
    linarith only [mul_nonneg ht (sq_nonneg ‖b‖), mul_nonneg ht (sq_nonneg ‖v‖)]
  exact self_oc_matrix b v true r hb hD (by positivity) (by positivity) h₁ h₂ hc

end HarmonicMap
