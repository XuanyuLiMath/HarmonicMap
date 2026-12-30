module

public import HarmonicMap.SixSphere.SelfMomentEightScaled
public import HarmonicMap.SixSphere.SelfMomentThirteenLeading

/-!
# The final moment bound for contracted directions

III.3E.4–7, `main.tex` (M.8) and (M.13). The even polynomial uses
the original strong moments while the signed pairing uses their
contracted coordinates.
-/

open Finset

public section

namespace HarmonicMap

/-- The scaled cost and signed pairing cover the losses with a strict margin. -/
theorem self_moment_thirteen_scaled (a b : Fin 7 → ℝ) (β : ℝ) (M B : Fin 6 → ℝ)
    {m k ρ o ℓ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hρ : 1.052 < ρ) (hρ' : ρ < 1.074) (ho : 0.0965 < o) (ho' : o < 0.107)
    (hk : 0.430 < k) (hk' : k < 0.455) (hM : ∀ i, |M i| ≤ 1.30 * m)
    (hB : ∑ i, (B i - k * M i) ^ 2 ≤ (0.80 * m ^ 2) ^ 2) :
    let X₀ := Real.sqrt (∑ r, selfStrongMoment b r ^ 2)
    let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X₀ ^ 2 +
      (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, selfStrongMoment a r ^ 2) -
      23 / 14 * (∑ r, selfStrongMoment a r * selfStrongMoment b r)
    let w := fun i : Fin 6 => β * b i.castSucc
    let u := fun i : Fin 6 => β * a i.castSucc
    let v := fun i => u i + 0.2 * w i
    let X := Real.sqrt (∑ i, w i ^ 2)
    let t := fun i => 0.6 * w i + 8 * v i
    let d := fun i => -0.5 * w i
    let c := 7 * Real.sqrt (32 / 2079) / 16
    12 * (∑ i, w i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 →
    X = β * X₀ ∧
      0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * m ^ 2 - 1.01 * ℓ) * m ^ 2 + 0.023 * ℓ <
        β ^ 2 * P + (∑ i, (ρ * t i * (22 * u i / 7 + 4 * w i / 7) -
          2 * t i * M i * u i + d i * (ρ + M i) * u i +
          c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * w i)) -
          (0.008 + 0.112 * m + m ^ 2) := by
  intro X₀ P w u v X t d c hn
  constructor
  · simp only [X, X₀, w, Fin.sum_univ_castSucc (n := 6), selfStrongMoment,
      Fin.castSucc_ne_last, ite_false, ite_true, zero_pow (by decide : 2 ≠ 0),
      add_zero, mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
  · have he : 12 * X ^ 2 + 168 * Real.sqrt (∑ i, v i ^ 2) ^ 2 = 1 := by
      simpa only [X, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] using hn
    have h := self_moment_eight_scaled a b β M B hm hl hρ hρ' ho ho' hk hk' hM hB
    exact (self_moment_thirteen_leading hm hm' hl hl' he).trans_le (sub_le_sub h le_rfl)

end HarmonicMap
