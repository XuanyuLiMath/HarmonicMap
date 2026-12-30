module

public import HarmonicMap.SixSphere.SelfOCEntries
public import HarmonicMap.SixSphere.SelfOCWeighted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two-to-three transverse block

III.5D.2 and III.5G.2 of `main.tex`. Use the three scalar arguments of (HT2) in the
degree-two form. Absent entries disappear before taking the norm.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared bound with one weight on each normalized lowering coordinate. -/
theorem self_oc_block (even first : Bool) (p : ℕ) (hp : p ≤ 3) (u m h : ℝ)
    (x y : Fin 3 → E) (hx : 2 < p → x 1 = 0) (hx₀ : p = 0 → x 1 = 0)
    (hl : 2 ≤ p → x 2 = 0) :
    let δ : ℝ := if even then 0.5 else 0
    selfBlockForm 2 p (u - m) (m - h) (m + h) x y ^ 2 ≤ selfOCBlock even first p u m h *
      ((selfBlockMass x - δ * ‖x 2‖ ^ 2) * (selfBlockMass y + δ * ‖y 2‖ ^ 2)) := by
  intro δ
  let a := selfModeU 2 * selfTransverseA 3 p * (u - m + (m - h))
  let b := -(selfModeU 2 * selfTransverseN 3 p) / 3 * (u - m - 3 * (m - h))
  let d := 2 * selfModeU 2 * selfTransverseL 3 p / (3 * 4) *
    (u - m + 3 * 4 / 2 * (m - h) + 5 * 6 / 2 * (m + h))
  let c := if p = 0 then 0 else
    selfChainWeight 2 p * Real.sqrt (4 * 5 / (3 * 6)) * (u - m)
  let e := if p = 3 then 0 else selfModeV 3 * selfTransverseN 2 p / 6 * (u - m + 6 * (m + h))
  let f := if p = 3 then 0 else selfModeV 3 * selfTransverseL 2 p * (u - m + (m + h))
  have h₁ : selfBlockForm 2 p (u - m) (m - h) (m + h) x y =
      a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
        c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫ := by
    by_cases h₃ : p = 3
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₃, hx (by omega), hl (by omega)]
    by_cases h₀ : p = 0
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, hx₀ h₀]
    · norm_num [selfBlockForm, a, b, d, c, e, f, h₀, h₃]
  obtain ⟨hz, he⟩ := self_oc_entries even first p hp u m h
  rw [h₁, ← he]
  exact self_oc_weighted even first p a b d c e f hz x y

end HarmonicMap
