module

public import HarmonicMap.SixSphere.SelfWHAW
public import HarmonicMap.SixSphere.SelfWHModes
import Mathlib.Tactic.Ring

/-!
# The mixed term in the indexing of (4C.4)

III.4E.2 of `main.tex`. For the term with index n, the weak degree
is n + 1. Its neighbours have strong degrees n and n + 2.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem wh_shift_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (X Z V : E) :
    let r := Real.sqrt (1 - z ^ 2)
    let C := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := C (-(n : ℝ)) * ⟪X, V⟫ + C ((n : ℝ) + 6) * ⟪Z, V⟫
    |2 * r * T| ≤
      (if n = 2 then 4.42 * r else if n = 3 then 5.6 else 9) * ‖(selfModeU n)⁻¹ • X‖ ^ 2 +
      (if n = 2 then (12.1 : ℝ) else if n = 3 then 11.6 else 9) *
        ‖(selfModeV (n + 2))⁻¹ • Z‖ ^ 2 +
      (if n = 2 then 42 else if n = 3 then 46 else
        1.5 * ((n : ℝ) + 1) * (n + 5)) * ‖V‖ ^ 2 := by
  intro r C T
  have hu : Real.sqrt (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 4)) = selfModeU n := by
    simp only [selfModeU, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hv : Real.sqrt ((((n + 1 : ℕ) : ℝ) + 4) / (2 * ((n + 1 : ℕ) : ℝ) + 4)) =
      selfModeV (n + 2) := by
    simp only [selfModeV, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    congr 1
    ring
  have ha := self_wh_aw b Y α z hR hl hz (n + 1) (by omega) (X) (Z) V
  have h₁ : 1 - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : ((n + 1 : ℕ) : ℝ) + 5 = (n : ℝ) + 6 := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have h₃ : ((n + 1 : ℕ) : ℝ) + 4 = (n : ℝ) + 5 := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  dsimp only at ha
  rw [hu, hv, h₁, h₂, h₃, Nat.cast_add, Nat.cast_one] at ha
  simp only [show n + 1 = 3 ↔ n = 2 by omega, show n + 1 = 4 ↔ n = 3 by omega] at ha
  exact ha

/-- The exact term in the mixed series is covered by the three costs of (AW3). -/
theorem self_wh_shift (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (B : ℕ → Fin 6 → 𝓛) (V : 𝓛) :
    let r := Real.sqrt (1 - z ^ 2)
    let C := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let Q := fun j => ∑ k, degreeStep 5 (n + 1) k (B j k)
    let T := C (-(n : ℝ)) * ⟪Q n, V⟫ + C ((n : ℝ) + 6) * ⟪Q (n + 2), V⟫
    |2 * r * T| ≤
      (if n = 2 then 4.42 * r else if n = 3 then 5.6 else 9) * ‖(selfModeU n)⁻¹ • Q n‖ ^ 2 +
      (if n = 2 then (12.1 : ℝ) else if n = 3 then 11.6 else 9) *
        ‖(selfModeV (n + 2))⁻¹ • Q (n + 2)‖ ^ 2 +
      (if n = 2 then 42 else if n = 3 then 46 else
        1.5 * ((n : ℝ) + 1) * (n + 5)) * ‖V‖ ^ 2 := by
  intro r C Q T
  exact wh_shift_inner b Y α z hR hl hz n hn (Q n) (Q (n + 2)) V

end HarmonicMap
