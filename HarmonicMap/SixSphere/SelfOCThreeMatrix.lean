module

public import HarmonicMap.SixSphere.SelfOCThreeDirections
public import HarmonicMap.SixSphere.SelfOCThreeArguments
public import HarmonicMap.SixSphere.SelfOCThreeScalar
public import HarmonicMap.SixSphere.SelfOCWeights
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two odd quadratic matrix estimates

III.5E.1 of `main.tex`. Use the full trace ratio for the
first column. The derivative column uses equal input weights.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The two columns with their separate weights, including the tangential surplus. -/
theorem self_oc_three_matrix (b v : 𝔽) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {P Q R : Fin 6 → 𝓛} (hp : ∀ k, P k ∈ sphericalHarmonic 5 1)
    (hq : ∀ k, Q k ∈ sphericalHarmonic 5 2) (hd : ∀ k, R k ∈ sphericalHarmonic 5 1) :
    let s := r ^ 2
    let x := 1 - s
    let WY := selfOCY r
    let WA := selfOCZ r
    let WN := WA + 6.12 + 12.67 * s
    let L₁ := 5.35 + 2.2 * x / s
    let Lh := 3.5 + 2.4 * x / s
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (P k))
    let A := (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (Q k))
    let Y := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (Q k))
    let X := L₁ * ((∑ k, ‖P k‖ ^ 2) - ‖L‖ ^ 2) + Lh * ‖L‖ ^ 2
    let Z := WA * ‖A‖ ^ 2 + WN * ((∑ k, ‖Q k‖ ^ 2) - ‖A‖ ^ 2 - ‖Y‖ ^ 2) + WY * ‖Y‖ ^ 2
    let C := 20 * selfOCThreeCapB r / s
    let D := 280 * selfOCThreeCapV r / s
    let U := (C / 20 + D / 280) / (WY * L₁)
    let V := ((13 + 6 * x) ^ 2 * 0.885 / 20 + 16 ^ 2 * 0.885 / 280) / WY
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let H := (-76 + 246 * s - 75 * s ^ 2) • b + (-64 + 168 * s) • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    0 ≤ L₁ ∧ 0 ≤ Lh ∧ 0 ≤ WA ∧ 0 ≤ WN ∧ 0 ≤ WY ∧
      0 ≤ U ∧ 0 ≤ V ∧ U + 4 * x * s / 0.4 * V ≤ 4 ∧
      |selfModeInteraction J (M - H) (M + H) P Q| ≤ Real.sqrt (U * g) * Real.sqrt X * Real.sqrt Z ∧
      |selfModeInteraction 0 (-Dd) Dd R Q| ≤
        Real.sqrt (V * g) * Real.sqrt (∑ k, ‖R k‖ ^ 2) * Real.sqrt Z := by
  intro s x WY WA WN L₁ Lh g L A Y X Z C D U V J M H Dd
  have hs : 0 < s := pow_pos hr 2
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr.le hr')
  have hl : 0 < L₁ := by unfold L₁; positivity
  have hh : 0 < Lh := by unfold Lh; positivity
  obtain ⟨hy, ha, ha', hn', hh'⟩ := self_oc_weights hr hr'
  have hw : 0 < WA := ha
  have hw' : 0 < WY := hy
  have hn : 0 < WN := by unfold WN; positivity
  have hA : WY ≤ (1.29 - 0.35 * r ^ 2) * WA := (div_le_iff₀ hw).mp ha'
  have hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN := (div_le_iff₀ hn).mp hn'
  have hL : L₁ ≤ (1 + 0.60 * r ^ 2) * Lh := (div_le_iff₀ hh).mp hh'
  obtain ⟨hC, hD, hc, hD', hu⟩ := self_oc_three_scalar hr hr' hw'
  have hc₀ : 0 ≤ C := hC
  have hd₀ : 0 ≤ D := hD
  refine ⟨hl.le, hh.le, hw.le, hn.le, hw'.le, by unfold U; positivity,
    by unfold V; positivity, hu, ?_, ?_⟩
  · let m := 51.8925 * r - 4.7175 * r ^ 3
    let n := -298.03125 * r + 27.09375 * r ^ 3
    let h := -76 + 246 * s - 75 * s ^ 2
    let k := -64 + 168 * s
    have he : M - H = (m - h) • b + (n - k) • v := by
      change m • b + n • v - (h • b + k • v) = _
      rw [sub_smul m h, sub_smul n k, add_sub_add_comm]
    have he' : M + H = (m + h) • b + (n + k) • v := by
      change m • b + n • v + (h • b + k • v) = _
      rw [add_smul m h, add_smul n k, add_add_add_comm]
    rw [he, he']
    refine self_oc_three_directions b v r (selfWJCoeffB r) m h (selfWJCoeffV r) n k
      hc₀ hd₀ ?_ ?_ hl hh hw hn hw' hA hN hL hp hq
    · intro i hi
      exact (self_oc_three_arguments i r).1.symm.trans_le (hc i hi)
    · intro i hi
      exact (self_oc_three_arguments i r).2.symm.trans_le (hD' i hi)
  · have he : (1 : ℝ) ≤ (1 + 0.60 * r ^ 2) * 1 := by
      rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have h := self_oc_three_directions b v r 0 0 (13 + 6 * x) 0 0 16
      (by positivity : 0 ≤ (13 + 6 * x) ^ 2 * 0.885) (by norm_num : 0 ≤ (16 : ℝ) ^ 2 * 0.885)
      (fun i hi => by rw [zero_add]; exact self_oc_three_column i hi hr.le hr' _)
      (fun i hi => by rw [zero_add]; exact self_oc_three_column i hi hr.le hr' _)
      zero_lt_one zero_lt_one hw hn hw' hA hN he hd hq
    simp only [zero_smul, zero_add, zero_sub, neg_smul, ← neg_add,
      mul_one, one_mul, sub_add_cancel] at h
    exact h

end HarmonicMap
