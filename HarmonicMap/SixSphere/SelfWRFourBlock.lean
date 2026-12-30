module

public import HarmonicMap.Defs.SelfWRFour
public import Mathlib.Analysis.Real.Sqrt
public import HarmonicMap.SixSphere.SelfWRFourMatrix
public import HarmonicMap.SixSphere.SelfWRFourSchur
public import HarmonicMap.SixSphere.SelfWRFourDual
public import HarmonicMap.SixSphere.SelfWRFourD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The simultaneous pointwise bound (W4b)

III.4B.5 of `main.tex`. Both the height and the weak moment may
vanish. The only denominator depends on the last singular value.
-/

public section

namespace HarmonicMap

/-- The two averages and the trace remainder in the weak rotation. -/
theorem self_wr_four_block (b Y α z h e η : ℝ) (hz : z ^ 2 ≤ 1) (hl : α ^ 2 ≤ 0.10) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let ρ := 1 - 1.63 * α ^ 2
    let t := selfWRSixR b Y / ρ
    let D := selfWRSixD b Y x
    let U := selfWRU x
    let A := selfWRSixA b Y x
    let C := selfWRFourC b Y x
    0 ≤ 13.5 * h ^ 2 + (10 * t - D) * e ^ 2 + 8 * η ^ 2 +
      2 * h * (α * r * z * U * η - r * A * e) + 2 * α * z * C * e * η := by
  intro x r ρ t D U A C
  have hx : 0 ≤ x := sq_nonneg z
  have hr : r ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hz)
  have hu : 0 ≤ U := by unfold U selfWRU; positivity
  have hu' : U ≤ 29.062 := by
    change x ≤ 1 at hz
    unfold U selfWRU
    linarith only [hz]
  have hR : 0 ≤ selfWRSixR b Y := by unfold selfWRSixR; positivity
  obtain ⟨hc, ha⟩ := self_wr_four_dual b Y x hx hz
  obtain ⟨hp, hd⟩ := self_wr_four_schur x (α ^ 2) U (selfWRSixR b Y) A C D hx hz
    (sq_nonneg α) hl hu hu' hR hc ha (self_wr_four_d b Y x hx hz)
  have he : (α * r * z * U) ^ 2 = α ^ 2 * (1 - x) * x * U ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hr]
  have hh : 8 * (r * A) ^ 2 + 13.5 * (α * z * C) ^ 2 +
      2 * (α * r * z * U) * (r * A) * (α * z * C) ≤
      (10 * t - D) * (108 - (α * r * z * U) ^ 2) := by
    rw [he]
    refine le_trans (le_of_eq ?_) hd
    rw [← hr]
    unfold x
    ring
  have h' := self_wr_four_matrix h e η (α * r * z * U) (r * A) (α * z * C) (10 * t - D)
    (by rw [he]; exact hp) hh
  exact h'.trans_eq (by ring)

end HarmonicMap
