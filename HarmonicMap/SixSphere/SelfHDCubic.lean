module

public import HarmonicMap.SixSphere.SelfHRCubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic and quartic terms in both latitude parities

III.5B.4 of `main.tex`. Use the adjusted kinetic term only for the
height-odd field and keep its contribution to (OC1).
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem hd_cubic_pay {T f C W P Q V A I R G : ℝ} (ht : 0 ≤ T) (hv : V ≤ G)
    (h : 3.85 * T + f + C ≤ W + P + Q + V + A + I + R) :
    C + f ≤ (G + W) + (P + Q) + A + I + R := by
  linarith only [ht, hv, h]

/-- The flag records the parity of the round field. A round odd cubic is even in height. -/
theorem self_hd_cubic (b v : 𝔽) (odd : Bool) {a : ℝ} {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) (X : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    σ ≤ 1 → g ≤ a →
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (63.75 * k * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let δ : ℝ := if odd then 0 else 1
    let R := X - (δ / z) • B
    let L := ‖(selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))‖ ^ 2
    let N := ∑ k, ‖B k‖ ^ 2
    let Z := N - L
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
    let V := δ * ((5 * selfWRBc + 7 * 1.14 * s) * N)
    let C := if odd then 150 * L + 100 * Z else 155 * N
    let F := δ * (19 + 41 * σ) * N
    let E := selfPairLeft 3 z δ J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D X
    r * C + F ≤ (V + B₀ * T) + (P * L + Q * Z) +
      (K + 7.68 * σ / s) * (∑ l, ‖D l‖ ^ 2) + E + δ * (36 * a) * N := by
  intro σ g hσ ha x k J M δ R L N Z T s κ lam V₀ D₀ A B₀ K P Q V C F E
  have hm : (63.75 * r * k * 0.74) • b + (63.75 * r * k * (-4.25)) • v = M := by
    unfold M
    module
  have hn : L + Z = N := by unfold Z; ring
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  cases odd with
  | false =>
    have h := self_hr_cubic b v hr hr' hz hb hD X hσ ha
    change 3.85 * T + (19 + 41 * σ) * (L + Z) + r * (155 * (L + Z)) ≤
      B₀ * T + P * L + Q * Z + (31.76 + 7.98 * s) * (L + Z) +
      (K + 7.68 * σ / s) * (∑ l, ‖D l‖ ^ 2) +
      selfPairLeft 3 z δ J ((63.75 * r * k * 0.74) • b + (63.75 * r * k * (-4.25)) • v)
        (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) B D X +
      36 * a * (L + Z) at h
    rw [hm, hn] at h
    have hv : (31.76 + 7.98 * s) * N ≤ (5 * selfWRBc + 7 * 1.14 * s) * N := by
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      unfold selfWRBc
      linarith
    simp only [V, C, F, δ, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hd_cubic_pay ht hv h
  | true =>
    have h := self_ht_pair_left b v true hr hr' hz hb hD X hσ
    change 3.85 * T + 0 + r * (150 * L + 100 * Z) ≤
      B₀ * T + P * L + Q * Z + 0 + (K + 7.68 * σ / s) * (∑ l, ‖D l‖ ^ 2) +
      selfPairLeft 3 z δ J ((63.75 * r * k * 0.74) • b + (63.75 * r * k * (-4.25)) • v)
        (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) B D X at h
    rw [hm] at h
    simp only [V, C, F, δ, ↓reduceIte, zero_mul, add_zero, zero_add]
    simpa only [add_zero, zero_add] using
      hd_cubic_pay ht (le_refl 0) (le_trans h (le_of_eq (add_zero _).symm))

end HarmonicMap
