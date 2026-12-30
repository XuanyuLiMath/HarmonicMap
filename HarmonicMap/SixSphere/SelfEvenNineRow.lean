module

public import HarmonicMap.SixSphere.SelfEvenNineColumn
public import HarmonicMap.SixSphere.SelfEvenMixedRows
public import HarmonicMap.SixSphere.SelfEvenMixedScalar

/-!
# The scalar estimate with both skew costs distributed across columns

III.3C.3, `main.tex` lines 12578–12599. The column masses include
both orders of the mixed entries. The estimate is homogeneous and
covers a vanishing row.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_nine_average {r K z B C H : ℝ} (b c p : Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, r ≤ b i - (c i + z) / K)
    (hB : B = ∑ i, b i * p i) (hC : C = ∑ i, c i * p i) (hH : H = ∑ i, p i) :
    r * H ≤ B - (C + z * H) / K := by
  rw [hB, hC, hH, mul_sum, mul_sum, ← sum_add_distrib, sum_div, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h i) (hp i)).trans_eq (by ring)

/-- A single target row with the two skew costs already charged. -/
theorem self_even_nine_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e φ i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let h := (16 : ℝ) * (2 * 2 + 7) / 9
    let T := selfEvenEntry e φ
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
    let P := (sphericalHarmonic 6 4).starProjection
    8.88 * (1 - m) * ‖φ‖ ^ 2 ≤
      9.8563 * ‖φ‖ ^ 2 + 14.295 * (∑ i, x i * ∑ j, T i j ^ 2) -
        4 / 11 * (∑ i, selfREWeight δ i * ∑ j, T i j ^ 2) -
        (‖P (Q φ)‖ ^ 2 + (430 + 84 * h ^ 2 / 143) * v * ‖φ‖ ^ 2) / (27.636 + 20.5 * m) := by
  intro ℓ v δ J W m h T Q P
  have hw : ∑ i, W i = 0 := self_even_weight_sum e hs (self_re_spread hs hl hv').1 J
  let p := fun i : Fin 6 => 2 * T i.castSucc (Fin.last 6) ^ 2
  let b := fun i => 9.8563 + 14.295 * ((7 - ℓ) / 6 + ℓ + δ i) / 2 -
    276 / 77 * (5 / 12) + 36 / 11 * δ i
  let c := fun i : Fin 6 => 2 / 143 * (∑ j, W j ^ 2) +
    (16 / 143 - 8 / 121) * (W i.castSucc ^ 2 + W (Fin.last 6) ^ 2) / 2 +
    (8 / 143 - 8 / 121) * W i.castSucc * W (Fin.last 6)
  have hn : ‖φ‖ ^ 2 = ∑ i, p i := by
    simp only [p, ← mul_sum]
    exact (self_even_mixed_mass e hφ).2 hm
  exact even_nine_average b c p (fun i => by unfold p; positivity)
    (self_even_nine_column hs hl₀ hl hv hv') (self_even_mixed_base e hφ hm x)
    (self_even_mixed_scalar e hw hφ hm) hn

end HarmonicMap
