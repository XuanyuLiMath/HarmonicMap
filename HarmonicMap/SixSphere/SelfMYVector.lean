module

public import HarmonicMap.Defs.SelfMYProfiles
public import HarmonicMap.Defs.SelfLC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two scalar directions of the lowering source

III.7B.2 of `main.tex`. Write the squared height as one minus the
squared radius and retain the signed trace correction in each column.
-/

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The scalar part of the lowering vector in (EV9) in terms of the radial polynomials. -/
theorem self_my_vector (b v : 𝔽) (h t : ℝ) (ht : t ∈ Set.Icc (-1) 1) :
    let k := Real.sqrt 5 / 6
    selfLCVector b v h t =
      (selfMYRadial selfMYYB k t - h * selfMYRadial selfMYHB k t) • b +
      (selfMYRadial selfMYYV k t - h * selfMYRadial selfMYHV k t) • v := by
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht.1, ht.2]
  have ht₂ : t ^ 2 = 1 - Real.sqrt (1 - t ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hs, sub_sub_cancel]
  have h₅ : 28 / Real.sqrt 5 = 28 / 5 * Real.sqrt 5 := by
    rw [div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  dsimp only [selfLCVector, selfLCMean, selfLAU, selfLAUB, selfLAUV, selfLAH,
    selfPairDOne, selfPairP, selfMYRadial, selfMYYB, selfMYYV, selfMYHB, selfMYHV]
  generalize Real.sqrt (1 - t ^ 2) = r at ht₂ ⊢
  rw [h₅, ht₂]
  module

end HarmonicMap
