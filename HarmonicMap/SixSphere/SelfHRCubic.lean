module

public import HarmonicMap.SixSphere.SelfHTPairLeft
public import HarmonicMap.SixSphere.SelfOCAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic payment from the full even round coefficient

III.5B.4 and III.5D.2 of `main.tex`. Use 36 times the spherical
multiplier once. Its surplus over the amount in (HT3) gives the
coefficient 19 + 41σ required in (OC1).
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem hr_cubic_price {L M σ g a T A X : ℝ}
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hs : 0 ≤ σ) (ha : g ≤ a)
    (h : 19 + 41 * σ ≤ 19 + 17 * σ + 36 * (g - σ))
    (hb : T + ((41 + 24 * σ) * L + (19 + 17 * σ) * (M - L)) + A ≤
      X + 36 * σ * M) :
    T + (19 + 41 * σ) * M + A ≤ X + 36 * a * M := by
  linarith only [hb, mul_le_mul_of_nonneg_right h hm, mul_le_mul_of_nonneg_right ha hm,
    mul_nonneg hs hl, hl]

/-- The radial odd cubic has enough mass for (OC1) after the quartic comparison. -/
theorem self_hr_cubic (b v : 𝔽) {a : ℝ} {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) (X : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    σ ≤ 1 → g ≤ a →
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let δ : ℝ := 1
    let R := X - (δ / z) • B
    let L := ‖(selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))‖ ^ 2
    let Z := (∑ k, ‖B k‖ ^ 2) - L
    let T := ∑ k, ‖R k‖ ^ 2
    let s := r ^ 2
    let κ := 1 + 0.10 * x
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D₀ := r * (39.6812 - 9.8865 * x)
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let B₀ := selfWRBc + 1.14 * s
    let K := 114.3 - 171.5 * r + 143 * s
    let P := 16 * A + 2 * lam - D₀ + V₀ / 4 - (12.75 * r + 15.13)
    let Q := 16 * A - 8 * lam - D₀ - (12.75 * r + 9.73)
    let V := (31.76 + 7.98 * s) * (L + Z)
    let C := 155 * (L + Z)
    let F := (19 + 41 * σ) * (L + Z)
    let E := selfPairLeft 3 z δ J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D X
    3.85 * T + F + r * C ≤ B₀ * T + P * L + Q * Z + V +
      (K + 7.68 * σ / r ^ 2) * (∑ l, ‖D l‖ ^ 2) + E + 36 * a * (L + Z) := by
  intro σ g hσ ha x k mB mV J M δ R L Z T s κ lam V₀ D₀ A B₀ K P Q V C F E
  let N := ∑ l, ‖B l‖ ^ 2
  have hN : L + Z = N := by unfold Z N; ring
  have hpos : 0 ≤ σ := by
    unfold σ
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  unfold F
  rw [hN]
  refine hr_cubic_price (L := L) (M := N) (g := g) (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hpos ha (self_oc_allocation_cubic b v) ?_
  have h := self_ht_pair_left b v false hr hr' hz hb hD X hσ
  change 3.85 * T + ((41 + 24 * σ) * L + (19 + 17 * σ) * Z) + r * C ≤
    B₀ * T + P * L + Q * Z + (31.76 + 7.98 * s + 36 * σ) * (L + Z) +
      (K + 7.68 * σ / r ^ 2) * (∑ l, ‖D l‖ ^ 2) + E at h
  change 3.85 * T + ((41 + 24 * σ) * L + (19 + 17 * σ) * Z) + r * C ≤ _
  unfold V
  rw [← hN]
  linarith only [h]

end HarmonicMap
