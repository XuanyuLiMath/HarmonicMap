module

public import HarmonicMap.SixSphere.SelfOddFlip
import Mathlib.Tactic.Linarith

/-!
# The mean and the reflection-odd quadratic

III.3C.3–4, `main.tex` lines 12534–12538 and 12601–12619.
The diagonal multiplier and the skew field preserve the reflection
parity of the mean. Its pairing with the angular-linear block vanishes
in each target row.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The mean term in (RE10) has no reflection-odd contribution. -/
theorem self_even_mean_flip (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (c : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) {V U : Fin 7 → 𝓛}
    (hV : ∀ i, V i ∈ sphericalHarmonic 6 0) (hU : ∀ i, T (U i) = -U i) :
    ∀ r, ⟪selfREField e (Matrix.diagonal c) (selfREArray δ) h V r, U r⟫ = 0 := by
  intro r
  have hv : (fun i => T (V i)) = V := funext fun i => h₀ _ (hV i)
  have hi := T.inner_map_map (selfREField e (Matrix.diagonal c) (selfREArray δ) h V r)
    (T (U r))
  rw [hT (U r), self_odd_flip e hm, hv, hU r, inner_neg_right] at hi
  linarith only [hi]

end HarmonicMap
