module

public import HarmonicMap.SixSphere.SelfMomentPairLow
import HarmonicMap.SixSphere.SelfMomentNineWeak
import Mathlib.Tactic.Linarith

/-!
# Absorption of the cubic with even angular degrees

III.3E.5, `main.tex` lines 13432–13442. Charge the two adjacent
pairings against the quadratic, cubic and fourth-degree terms.
The contraction factor multiplies both even fields.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The strong even angular block is nonnegative after both adjacent pairings. -/
theorem self_moment_pair_even (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m)
    {Q W N : Fin 7 → 𝓛} (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hW : ∀ r, W r ∈ sphericalHarmonic 6 3) (hN : ∀ r, N r ∈ sphericalHarmonic 6 4) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    0 ≤ β ^ 2 * (6.72 * selfOddMass Q) + 10 * selfOddMass W +
      (16.1 + 6 * m) * (β ^ 2 * selfOddMass N) -
      β * (selfMomentPair e (-10) 9 t d Q W + selfMomentPair e 12 20 t d N W) := by
  intro t d
  obtain ⟨hq, hn'⟩ := self_moment_pair_low e b v hn hQ hW hN
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
    (add_le_add (le_of_abs_le hq) (le_of_abs_le hn')) hβ).trans ?_)
  have hmass (U : Fin 7 → 𝓛) : 0 ≤ selfOddMass U := sum_nonneg fun _ _ => sq_nonneg _
  have h := self_moment_nine_even (β * Real.sqrt (selfOddMass Q))
    (Real.sqrt (selfOddMass W)) (β * Real.sqrt (selfOddMass N))
  simp only [mul_pow, Real.sq_sqrt (hmass _)] at h
  linarith only [h, mul_nonneg hm (mul_nonneg (sq_nonneg β) (hmass N))]

end HarmonicMap
