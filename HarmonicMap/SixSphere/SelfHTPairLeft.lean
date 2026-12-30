module

public import HarmonicMap.SixSphere.SelfHTPair
public import HarmonicMap.SixSphere.SelfHTLeft

/-!
# The cubic reserve with its actual derivative in (HT2)

III.5B.3–4 of `main.tex`. Use the left placement of the radial
derivative on the cubic, subtracting the quotient in the radially
odd case. The equality of the integrals is in `self_pair_ht_two`.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The signed cubic and quartic estimate for the left radial integrand. -/
theorem self_ht_pair_left (b v : 𝔽) (odd : Bool) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) (X : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    σ ≤ 1 →
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let δ : ℝ := if odd then 0 else 1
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
    let V := if odd then 0 else (31.76 + 7.98 * s + 36 * σ) * (L + Z)
    let C := if odd then 150 * L + 100 * Z else 155 * (L + Z)
    let F := if odd then 0 else (41 + 24 * σ) * L + (19 + 17 * σ) * Z
    let E := selfPairLeft 3 z δ J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D X
    3.85 * T + F + r * C ≤ B₀ * T + P * L + Q * Z + V +
      (K + 7.68 * σ / r ^ 2) * (∑ l, ‖D l‖ ^ 2) + E := by
  intro σ hσ x k mB mV J M δ R L Z T s κ lam V₀ D₀ A B₀ K P Q V C F E
  have he := self_ht_left b v odd hz B D X
  dsimp only at he
  unfold E J M δ mB mV k x
  rw [he]
  exact self_ht_pair b v odd hr hr' hz hb hD R hσ

end HarmonicMap
