module

public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.SixSphere.SelfEvenElevenSquare

/-!
# A single even target block in (RE11)

III.3C.5, `main.tex` lines 12826–12892. Apply the square completion
to the norms of the two moments and the angular degree-two mass.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The cost of (RE10) and the mean term cover the retained angular mass
and the penalty for either target block. -/
theorem self_even_eleven_block (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (ℓ v τ c : ℝ)
    (a b : Fin 7 → ℝ) (V : Fin 7 → 𝓛) (hv : 0 ≤ v)
    (hτ : 0 < 23.4 - 51.1 * Real.sqrt v - τ) :
    τ * selfEvenAngularMass e V + selfREPenalty ℓ v τ c a b ≤
      (3.38 + 32.5 * v + 6.72 * ℓ) * (∑ r, a r ^ 2) + selfRETenCost e ℓ v c a b V := by
  have ha : 0 ≤ ∑ r, a r ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ selfEvenAngularMass e V := by
    unfold selfEvenAngularMass selfEvenDiagSq selfEvenOffSq
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [← Real.sq_sqrt ha]
  simpa only [selfREPenalty, selfRETenCost, Real.sq_sqrt hv, Real.sq_sqrt hV] using
    self_even_eleven_square (ℓ := ℓ) (M := Real.sqrt (∑ r, a r ^ 2)) (c := c)
      (L := ∑ r, a r * b r) (Real.sqrt_nonneg v) (Real.sqrt_nonneg (∑ r, b r ^ 2))
      (Real.sqrt_nonneg (selfEvenAngularMass e V)) hτ

end HarmonicMap
