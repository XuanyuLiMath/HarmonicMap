module

public import HarmonicMap.SixSphere.SelfMomentEight
public import HarmonicMap.SixSphere.SelfMomentEightScale

/-!
# Lower bound with the original cost and contracted directions

III.3E.4, `main.tex` lines 13309–13371. The mean and the zonal
coefficient are the original moments of the link, in all seven
target coordinates. The shift witnesses refer to the strong block.
-/

open Finset

public section

namespace HarmonicMap

/-- Add the scaled even polynomial to (M.7), retaining the final square of (M.8). -/
theorem self_moment_eight_scaled (a b : Fin 7 → ℝ) (β : ℝ) (M B : Fin 6 → ℝ)
    {m k ρ o ℓ : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ ℓ)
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
    let V := Real.sqrt (∑ i, v i ^ 2)
    let t := fun i => 0.6 * w i + 8 * v i
    let d := fun i => -0.5 * w i
    let c := 7 * Real.sqrt (32 / 2079) / 16
    (1.896 - 0.894 * m - 0.275 * m ^ 2 + 2.45 * ℓ) * X ^ 2 +
        (29.82 - 20.8 * m) * V ^ 2 - (0.27 + 2.70 * m + 6.27 * m ^ 2) * X * V +
        (32.5 * m ^ 2 + 6.72 * ℓ) * (V - 0.2 * X) ^ 2 ≤
      β ^ 2 * P + ∑ i, (ρ * t i * (22 * u i / 7 + 4 * w i / 7) -
        2 * t i * M i * u i + d i * (ρ + M i) * u i +
        c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * w i) := by
  intro X₀ P w u v X V t d c
  have he (i) : v i - 0.2 * w i = u i := add_sub_cancel_right _ _
  have h := self_moment_eight w v M B hm hl hρ hρ' ho ho' hk hk' hM hB
  rw [show β ^ 2 * P = _ from self_moment_eight_scale a b m ℓ β]
  simpa only [he] using h

end HarmonicMap
