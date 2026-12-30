module

public import HarmonicMap.SixSphere.SelfMomentPairLow
import HarmonicMap.SixSphere.SelfMomentPairSplit
import Mathlib.Tactic.Linarith

/-!
# Separating the center terms in the strong moment pairing

III.3E.5–6, `main.tex` (M.9)–(M.10). Split the quadratic into
its angular and zonal parts and the cubic into its center and
remainder. Keep the pairings with the first harmonic signed.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The cubic remainder contributes the two mixed norm terms of (M.10). -/
theorem self_moment_ten_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    {Q W N : Fin 7 → 𝓛} (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hW : ∀ r, W r ∈ sphericalHarmonic 6 3) (hN : ∀ r, N r ∈ sphericalHarmonic 6 4)
    (Z C J : Fin 7 → 𝓛) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    β * (selfMomentPair e 8 0 t d (Q + Z) J +
        selfMomentPair e (-10) 9 t d (Q + Z) (C + W) + selfMomentPair e 12 20 t d N (C + W)) ≤
      β * (selfMomentPair e 8 0 t d Z J + selfMomentPair e (-10) 9 t d Z C) +
        β * (selfMomentPair e 8 0 t d Q J + selfMomentPair e (-10) 9 t d Q C) +
        |β * selfMomentPair e (-10) 9 t d Z W| + β * |selfMomentPair e 12 20 t d N C| +
        6.62 * (β * Real.sqrt (selfOddMass Q)) * Real.sqrt (selfOddMass W) +
        8.21 * Real.sqrt (selfOddMass W) * (β * Real.sqrt (selfOddMass N)) := by
  intro t d
  obtain ⟨hq, hn'⟩ := self_moment_pair_low e b v hn hQ hW hN
  have hmix : β * (selfMomentPair e (-10) 9 t d Q W + selfMomentPair e 12 20 t d N W) ≤
      β * (6.62 * Real.sqrt (selfOddMass Q) * Real.sqrt (selfOddMass W) +
        8.21 * Real.sqrt (selfOddMass N) * Real.sqrt (selfOddMass W)) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_of_abs_le hq) (le_of_abs_le hn')) hβ
  have hz := le_abs_self (β * selfMomentPair e (-10) 9 t d Z W)
  have hc := mul_le_mul_of_nonneg_left (le_abs_self (selfMomentPair e 12 20 t d N C)) hβ
  simp only [self_moment_pair_add_left, self_moment_pair_add_right]
  linarith only [hmix, hz, hc]

end HarmonicMap
