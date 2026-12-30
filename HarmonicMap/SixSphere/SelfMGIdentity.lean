module

public import HarmonicMap.Defs.SelfMG
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Polynomial decomposition of the third row

III.6B.4 of `main.tex`. The remaining degree-one term is
a multiple of the radius and will vanish by orthogonality.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The coefficients of the two normalized modes and the exact remainder. -/
theorem self_mg_identity (t : ℝ) :
    let r := Real.sqrt (1 - t ^ 2)
    let σ := Real.sqrt (32 / 2079)
    6.3536 * (r * (-19 / 9 + 233 * t ^ 2 / 9 - 30 * (t ^ 2) ^ 2) / σ) -
        50.2 * selfMGThree t =
      selfMGD * selfMGThree t - selfMGC * selfMGFive t -
        (6.3536 * (128 / 891) / σ) * r := by
  intro r σ
  have h₅ : Real.sqrt (32 / 2079 * (216 / 5577)) = σ * Real.sqrt (72 / 1859) := by
    rw [Real.sqrt_mul (by norm_num)]
    norm_num [σ]
  have he : selfMGC * selfMGFive t =
      190.608 * (r * ((t ^ 2) ^ 2 - 6 * t ^ 2 / 13 + 3 / 143) / σ) := by
    unfold selfMGC selfMGFive
    rw [h₅]
    have hs : 0 < σ := by unfold σ; positivity
    have hp : 0 < Real.sqrt (72 / 1859) := by positivity
    unfold r
    field_simp
  rw [he]
  unfold selfMGD selfMGThree r σ
  ring

/-- The third diagonal is strictly positive. -/
theorem self_mg_positive : 0 < selfMGD := by
  norm_num [selfMGD]

end HarmonicMap
