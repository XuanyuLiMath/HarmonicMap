module

public import HarmonicMap.SixSphere.SelfMomentElevenGram
public import HarmonicMap.SixSphere.SelfMomentElevenZonal
public import HarmonicMap.SixSphere.SelfMomentElevenTest
public import HarmonicMap.SixSphere.SelfMomentElevenFourthRate
import Mathlib.Tactic.NormNum

/-!
# Trace-center term in the fourth harmonic

III.3E.6, `main.tex` lines 13487–13507. The coordinate
recurrence and removal of the zonal degree-two mode give
0.268 for the trace part of F₄.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The trace center paired with an arbitrary degree-four field. -/
theorem self_moment_eleven_fourth_trace (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b v : Fin 6 → ℝ) (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    {o : ℝ} (ho : 0 ≤ o) (ho' : o ≤ 0.107)
    {U : Fin 6 → 𝓛} (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (hUU : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    {N : Fin 7 → 𝓛} (hN : ∀ r, N r ∈ sphericalHarmonic 6 4) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => (o / Real.sqrt 6) • U i
    |selfMomentPair e 12 20 t d N C| ≤ 0.268 * Real.sqrt (selfOddMass N) := by
  intro t d C
  obtain ⟨Z, hZ, hz, hD⟩ := self_moment_eleven_zonal e hU hu hUU
  have hNZ (r) : ⟪N r, Z⟫ = (0 : ℝ) :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 4 ≠ 2) ⟨_, hN r⟩ ⟨_, hZ⟩
  let D := fun i j : Fin 6 => sphereMul 6 (e i.castSucc) (U j)
  let c := 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6
  have hc : c ^ 2 = 7 / 396 := by
    simp only [c, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079)]
    norm_num
  have ht := self_moment_eleven_trace e 12 20 (o / Real.sqrt 6) t d N U hu
  dsimp only at ht
  rw [show (8 : ℝ) - 12 = -4 by norm_num] at ht
  rw [show selfMomentPair e 12 20 t d N C = _ from ht]
  exact (self_moment_eleven_test D Z N t d ho ho' hc hz hD hNZ
    (self_moment_eleven_gram e hU hu hUU)).trans
      (mul_le_mul_of_nonneg_right (self_moment_eleven_fourth_rate b v hn) (Real.sqrt_nonneg _))

end HarmonicMap
