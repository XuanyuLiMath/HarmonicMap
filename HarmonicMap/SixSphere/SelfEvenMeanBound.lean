module

public import HarmonicMap.SixSphere.SelfEvenMeanCS
public import HarmonicMap.SixSphere.SelfEvenMeanPair
public import HarmonicMap.SixSphere.SelfEvenCoreSplit
import HarmonicMap.SixSphere.SelfRESpread

/-!
# The mean contribution of (RE10)

III.3C.4, `main.tex` lines 12600–12629. The normalized moment
recovers the zonal mass exactly. Only the trace-free strong
matrix participates in the remaining mean cost.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The zonal norm in the moment coordinates. -/
theorem self_even_axis_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (b : Fin 7 → ℝ)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2) =
      Real.sqrt (3 / 16) * Real.sqrt (∑ r, b r ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 16), mul_sum]
  refine congrArg Real.sqrt (sum_congr rfl fun r _ => ?_)
  rw [selfEvenAxis, hb, div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private theorem even_mean_root (x y : ℝ) :
    11.5 * x * (Real.sqrt (63 / 2) / 14 * y) / Real.sqrt (63 / 2) = 23 / 28 * (x * y) := by
  rw [div_eq_iff (by positivity)]
  ring

/-- Cost of both mean pairings at the mean-mode multiplier. -/
theorem self_even_mean_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r)
    {c : ℝ} (hc : c = 13.25 ∨ c = 8.5 ∧ ∀ i : Fin 6, U i.castSucc = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let F := selfEvenCore e V
    let Q := Real.sqrt (selfEvenDiagSq F + selfEvenOffSq F)
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
    (∑ r, ⟪A r, V r⟫) ≤ 23 / 28 * (∑ r, μ r * b r) +
      Real.sqrt v * c * Real.sqrt (∑ r, μ r ^ 2) * Q := by
  intro ℓ v δ F Q A
  obtain ⟨G, hg, -, hG, -, hN⟩ := self_even_core_split e V hV hz
  have hδ : ∑ i, δ i = 0 := (self_re_spread hs hl hv').1
  let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
  let B := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
  have he (r) : ⟪A r, V r⟫ = 23 / 28 * (μ r * b r) + ⟪B r, G r⟫ := by
    refine (self_even_mean_pair e δ hδ (112 / 9) U μ V G hμ hV hG r).trans ?_
    rw [hb, even_mean_root]
  have ht := self_even_mean_cs e hs hl hv hv' U G hU hg hc
  have ht' : (∑ r, ⟪B r, G r⟫) ≤
      Real.sqrt v * c * Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass G) := ht
  rw [self_even_constant_mass U μ hμ, hN] at ht'
  rw [sum_congr rfl (fun r _ => he r), sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl ht'

end HarmonicMap
