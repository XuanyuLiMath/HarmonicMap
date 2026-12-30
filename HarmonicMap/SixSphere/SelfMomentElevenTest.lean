module

public import HarmonicMap.SixSphere.SelfMomentElevenRemove
public import HarmonicMap.SixSphere.SelfMomentElevenAngular
public import HarmonicMap.SixSphere.SelfMomentNineSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the transverse products on a fourth harmonic

III.3E.6, `main.tex` lines 13487–13507. The zonal quadratic
dropped from the trace pairs to zero in every row. The two
remaining terms are orthogonal.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_eleven_test_rows (N : Fin 7 → 𝓛) (V : Fin 6 → 𝓛)
    {o s : ℝ} (ho : 0 ≤ o) (ho' : o ≤ 0.107)
    (hv : ∑ r, ‖V r‖ ^ 2 ≤ 6 * s) :
    |o / Real.sqrt 6 * ∑ r : Fin 6, ⟪N r.castSucc, V r⟫| ≤
      0.107 * Real.sqrt s * Real.sqrt (selfOddMass N) := by
  let F : Fin 7 → 𝓛 := Fin.lastCases 0 V
  have hf : selfOddMass F ≤ 6 * s := by
    simpa only [selfOddMass, Fin.sum_univ_castSucc (n := 6), F,
      Fin.lastCases_castSucc, Fin.lastCases_last, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] using (show (∑ r, ‖V r‖ ^ 2) ≤ 6 * s from hv)
  have hn := self_moment_nine_inner N F
  rw [Fin.sum_univ_castSucc (n := 6)] at hn
  simp only [F, Fin.lastCases_castSucc, Fin.lastCases_last, inner_zero_right, add_zero] at hn
  have hn' := hn.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _))
  have ho₀ : 0 ≤ o / Real.sqrt 6 := by positivity
  rw [abs_mul, abs_of_nonneg ho₀]
  refine (mul_le_mul_of_nonneg_left hn' ho₀).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ho' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have h₆ : Real.sqrt 6 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff h₆]
  ring

/-- Trace bound on a fourth harmonic, before the normalization of the directions. -/
theorem self_moment_eleven_test (D : Fin 6 → Fin 6 → 𝓛) (Z : 𝓛) (N : Fin 7 → 𝓛)
    (t d : Fin 6 → ℝ) {o c : ℝ} (ho : 0 ≤ o) (ho' : o ≤ 0.107)
    (hc : c ^ 2 = 7 / 396) (hz : ‖Z‖ ^ 2 = 3 / 16)
    (hZ : ∀ i j, ⟪Z, D i j⟫ = if i = j then c else 0)
    (hn : ∀ r, ⟪N r, Z⟫ = 0) :
    let K : ℝ := 1 - 16 / 99 - 27 / 143
    let A := ∑ i, D i i
    let q := fun i => -4 * t i + 20 * d i
    let h := fun i => (68 * t i + 20 * d i) / 6
    (∀ i j, (∑ r, ⟪D i r, D j r⟫) = (if i = j then K else 0) ∧
      ⟪A, D i j⟫ = if i = j then K else 0) →
    |o / Real.sqrt 6 * ∑ r : Fin 6, ⟪N r.castSucc, (12 * t r) • A + ∑ i, q i • D i r⟫| ≤
      0.107 * Real.sqrt (0.087 * (∑ r, h r ^ 2) + 0.091 * (∑ i, q i ^ 2)) *
        Real.sqrt (selfOddMass N) := by
  intro K A q h hD
  let X := A - (32 * c) • Z
  let B := fun r => (∑ i, q i • D i r) - (q r / 6) • A
  obtain ⟨ha, hza, h₀, hb⟩ := self_moment_eleven_angular D Z K c hD hZ q
  have hv := self_moment_eleven_remove A Z B q h hc hz ha hza h₀ hb
  have he (r : Fin 6) :
      ⟪N r.castSucc, (12 * t r) • A + ∑ i, q i • D i r⟫ =
        ⟪N r.castSucc, h r • X + B r⟫ := by
    simp only [X, B, inner_add_right, real_inner_smul_right, inner_sub_right, hn]
    unfold q h
    ring
  simp_rw [he]
  exact moment_eleven_test_rows N (fun r => h r • X + B r) ho ho' hv

end HarmonicMap
