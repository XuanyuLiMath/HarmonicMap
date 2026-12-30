module

public import HarmonicMap.SixSphere.SelfEvenMeanPrice
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Sphere.CurrentOperator

/-!
# Projected mean cost in the two target blocks

III.3C.4, `main.tex` lines 12600–12629. Retain the option to use
the sharper scalar coefficient when the mean has only a weak
target component.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The mass of a field represented by constant functions. -/
theorem self_even_constant_mass (U : Fin 7 → 𝓛) (μ : Fin 7 → ℝ)
    (hU : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r) :
    selfOddMass U = ∑ r, μ r ^ 2 := by
  refine sum_congr rfl fun r _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hU r) (hU r)]
  simp [sq]

private theorem even_mean_cs (A G : Fin 7 → 𝓛) (hg : ∀ r, G r ∈ sphericalHarmonic 6 2)
    {C : ℝ} (hc : 0 ≤ C)
    (ha : (∑ r, ‖(sphericalHarmonic 6 2).starProjection (A r)‖ ^ 2) ≤ C ^ 2) :
    (∑ r, ⟪A r, G r⟫) ≤ C * Real.sqrt (selfOddMass G) := by
  let P := (sphericalHarmonic 6 2).starProjection
  have he (r) : ⟪A r, G r⟫ ≤ ‖P (A r)‖ * ‖G r‖ := by
    rw [real_inner_comm, ← inner_starProjection_of_mem (hg r), real_inner_comm]
    exact real_inner_le_norm _ _
  refine (sum_le_sum fun r _ => he r).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => ‖P (A r)‖)
    (fun r => ‖G r‖)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hc, ha⟩) (Real.sqrt_nonneg _)

/-- The nonzonal mean price, with the smaller coefficient for a weak target. -/
theorem self_even_mean_cs (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U G : Fin 7 → 𝓛) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hg : ∀ r, G r ∈ sphericalHarmonic 6 2) {c : ℝ}
    (hc : c = 13.25 ∨ c = 8.5 ∧ ∀ i : Fin 6, U i.castSucc = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let A := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
    (∑ r, ⟪A r, G r⟫) ≤
      Real.sqrt v * c * Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass G) := by
  intro ℓ v δ cW A
  have hp : 0 ≤ c := by rcases hc with h | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hu : 0 ≤ selfOddMass U := sum_nonneg fun _ _ => sq_nonneg _
  refine even_mean_cs A G hg (by positivity) ?_
  have hv₀ : 0 ≤ v := hv
  rw [mul_pow, mul_pow, Real.sq_sqrt hv₀, Real.sq_sqrt hu, mul_comm v]
  obtain ⟨he, ho⟩ := self_even_mean_price e hs hl hv hv' U hU
  rcases hc with h | ⟨h, hw⟩
  · rw [h]
    exact he
  · rw [h]
    exact ho hw

end HarmonicMap
