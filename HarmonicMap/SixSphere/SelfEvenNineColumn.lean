module

public import HarmonicMap.SixSphere.SelfEvenWeight
public import HarmonicMap.SixSphere.SelfRESpread
public import HarmonicMap.SixSphere.SelfREWeight
import HarmonicMap.SixSphere.SelfEvenNineScalar

/-!
# The diagonal multiplier on the mixed quadratic block

III.3C.3, `main.tex` lines 12578–12599. Estimate the actual
weights without rescaling the deviations to an artificial endpoint.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The fourth-projection weights sum to zero. -/
theorem self_even_weight_sum (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) {δ : Fin 6 → ℝ} (hδ : ∑ i, δ i = 0) (J : ℝ) :
    (∑ i, (J * (1 - x i) + selfREWeight δ i)) = 0 := by
  rw [sum_add_distrib, (self_re_weight e hδ).1, ← mul_sum, sum_sub_distrib, hs]
  norm_num

/-- Stated once for its uses here and in `SelfEvenPriceOff`. -/
theorem self_even_weight_diagonal (c : Fin 7 → ℝ) :
    (∑ i, ∑ j, Matrix.diagonal c i j ^ 2) = ∑ i, c i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm, zero_pow (by decide)]
  · simp

/-- Each column of the input has the lower coefficient in (RE9). -/
theorem self_even_nine_column {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) (i : Fin 6) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let h := (16 : ℝ) * (2 * 2 + 7) / 9
    let N := 2 / 143 * (∑ j, W j ^ 2) +
      (16 / 143 - 8 / 121) * (W i.castSucc ^ 2 + W (Fin.last 6) ^ 2) / 2 +
      (8 / 143 - 8 / 121) * W i.castSucc * W (Fin.last 6)
    8.88 * (1 - m) ≤ 9.8563 + 14.295 * ((7 - ℓ) / 6 + ℓ + δ i) / 2 -
      276 / 77 * (5 / 12) + 36 / 11 * δ i -
      (N + (430 + 84 * h ^ 2 / 143) * v) / (27.636 + 20.5 * m) := by
  intro ℓ v δ J W m h N
  let d := J * (1 - ℓ) + 69 / 7
  let q := J + 18
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = v := Real.sq_sqrt hv
  have hm' : m ≤ 0.243 := by
    change v < 0.059 at hv'
    nlinarith only [hm₂, hv']
  have hr : |δ i| ≤ 2.416 * m := by
    have hi : δ i ^ 2 ≤ 35 * v / 6 := (self_re_spread hs hl hv').2.2.1 i
    nlinarith only [hi, hm₂, sq_abs (δ i), sq_nonneg m, hm]
  obtain ⟨h₀, h₁, hd, hd', hq, hq', hw, -⟩ := self_even_weight hs hl₀ hl hv'
  have hw' : (∑ j, W j ^ 2) = 7 * d ^ 2 / 6 + 7 * v * q ^ 2 :=
    (self_even_weight_diagonal W).symm.trans hw
  have hd₁ : d ≤ 41.34 := by
    change d < 41.34 - 31.47 * ℓ at hd'
    change 0 ≤ ℓ at hl₀
    linarith only [hd', hl₀]
  change W (Fin.last 6) = d at h₀
  change ∀ j : Fin 6, W j.castSucc = -d / 6 - q * δ j at h₁
  unfold N
  rw [hw', h₀, h₁, ← hm₂]
  exact self_even_nine_scalar hm hm' hd.le hd₁ hq.le hq'.le hr hl₀

end HarmonicMap
