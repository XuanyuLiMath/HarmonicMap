module

public import HarmonicMap.SixSphere.SelfHTFour
public import HarmonicMap.SixSphere.SelfHTThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed degree-three to degree-four pair

III.5B.3–4 of `main.tex`. Keep the exact (HT2) sign for the interaction.
The input coefficients already include the higher-degree costs.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_pair_cost {R C H U A D T : ℝ}
    (h : R + H + C ≤ U) (hp : |A| + |D| ≤ H + T) :
    R + C ≤ U + T + (A + D) := by
  linarith only [h, hp, neg_le_abs A, neg_le_abs D]

/-- The net comparison with (HT4) paid from the cubic and quartic entries.
The flag is true on the antipodally odd component. -/
theorem self_ht_pair (b v : 𝔽) (odd : Bool) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) (R : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    σ ≤ 1 →
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let hB := 14 * (8 + 1.5 * x) - (11 + 77.5 * x + 54 * x ^ 2) +
      (if odd then 0 else 2 * (13 + 6 * x))
    let hV : ℝ := 14 * 8 - (8 + 112 * x) + (if odd then 0 else 2 * 16)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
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
    let E := selfModeInteraction J (M - H) (M + H) B D +
      2 * z * selfModeInteraction 0 (-Dd) Dd R D
    3.85 * T + F + r * C ≤ B₀ * T + P * L + Q * Z + V +
      (K + 7.68 * σ / r ^ 2) * (∑ l, ‖D l‖ ^ 2) + E := by
  intro σ hσ' x k mB mV h₁ h₂ J M H Dd L Z T s κ lam V₀ D₀ A B₀ K P Q V C F E
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hl : 0 ≤ L := sq_nonneg _
  have hz' : 0 ≤ Z := sub_nonneg.mpr (self_ht_lower_mass hb).1
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h := self_ht_three odd hr hr' hσ hσ' hl hz' ht
  have he : L + Z = ∑ l, ‖B l‖ ^ 2 := by unfold Z; ring
  have hp := self_ht_four b v odd hr hr' hz hb hD R
  dsimp only at hp
  rw [← he] at hp
  exact ht_pair_cost h hp

end HarmonicMap
