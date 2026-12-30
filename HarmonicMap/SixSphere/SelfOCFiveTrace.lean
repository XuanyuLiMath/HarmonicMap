module

public import HarmonicMap.Defs.SelfOCFiveRows
public import HarmonicMap.Defs.SelfOH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace coefficients in numerator coordinates

III.5E.2 of `main.tex`. The unscaled row is evaluated before
application of the centering constants from III.5E.3.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two numerators that enter (OH1), including their derivative corrections. -/
theorem self_oc_five_trace (O E : 𝕄) {t r : ℝ} (ht : r ^ 2 = 1 - t ^ 2)
    {K : ℝ} (hk : t * K = t * selfAKTrace E - (1 - t ^ 2) * selfAKTrace O) :
    let H := selfOCFiveH t (selfWJCoeffB r + selfOCFiveMB r) (selfOCFiveMB r)
      (selfOCFiveGB t) (13 + 6 * t ^ 2) O E
    let H' := selfOCFiveH t (selfWJCoeffV r + selfOCFiveMV r) (selfOCFiveMV r)
      (selfOCFiveGV t) 16 O E
    H = selfOHB r * selfAKTrace O - 10 * t * (19 - 6 * r ^ 2) * K ∧
      H' = selfOHV r * selfAKTrace O - 160 * t * K := by
  intro H H'
  have he : t ^ 2 = 1 - r ^ 2 := by linarith only [ht]
  unfold H H' selfOCFiveH
  rw [← hk]
  unfold selfOCFiveGB selfOCFiveGV selfWJCoeffB selfWJCoeffV selfWJD
    selfOHB selfOHV selfOCFiveMB selfOCFiveMV
  rw [he]
  constructor <;> ring

end HarmonicMap
