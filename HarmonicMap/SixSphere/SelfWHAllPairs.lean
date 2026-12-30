module

public import HarmonicMap.SixSphere.SelfWHLowPairs
public import HarmonicMap.SixSphere.SelfWHNeighborSeries
import Mathlib.Tactic.Linarith

/-!
# Adjacent angular interactions above the mean

III.4E.2–4 of `main.tex`. Average the two reflected series
before charging the low terms. The pairing from zero to one
remains available in (4C.3).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wh_pairs_cont {f : 𝔽 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) :
    Continuous (fun η : 𝕋 => f η) := by
  have hc : Continuous (fun η : 𝕋 => homExt f η) :=
    hf.continuousOn.comp_continuous continuous_subtype_val fun η => ne_zero_of_mem_unit_sphere η
  refine hc.congr fun η => ?_
  change f (‖(η : 𝔽)‖⁻¹ • (η : 𝔽)) = f η
  rw [mem_sphere_zero_iff_norm.mp η.property, inv_one, one_smul]

private theorem wh_pairs_scalar {a b c d u v U V e o X Y τ M : ℝ}
    (h : |(a + b) / 2 + (c + d) / 2| ≤ M + (12.35 + 29.5 * τ) * e + (12.35 + 7.5 * τ) * o)
    (hu : |u - a - c| ≤ (4.5 + 6.5 * τ) * U + X)
    (hv : |v - b - d| ≤ (4.5 + 6.5 * τ) * V + Y)
    (h₃ : (U + V) / 2 = e + o) :
    |(u + v) / 2| ≤ M + (16.85 + 36 * τ) * e + (16.85 + 14 * τ) * o + (X + Y) / 2 := by
  have h₄ := congrArg (fun t => (4.5 + 6.5 * τ) * t) h₃
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [hu₁, hv₁, h₁, h₄], by linarith only [hu₂, hv₂, h₂, h₄]⟩

/-- All pairs starting at one or higher at a reflected pair of heights. -/
theorem self_wh_all_pairs {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (J : 𝔽) {r τ D F hO hE : ℝ} (hs : 0 ≤ τ) (ho : 0 < hO) (he : 0 < hE)
    (hj : ‖J‖ ^ 2 ≤ 84.2 ^ 2 * τ) (hp : selfWDPair r (‖J‖ ^ 2) τ D F hO hE) :
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2)
    let V := fun n (w : 𝔽 → ℝ) => harmonicProj 5 n (fun η : 𝕋 => w η)
    let T := fun (w : 𝔽 → ℝ) => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * w η ^ 2 ∂σ) -
      ⟪sphereMul 5 J (V 0 w), V 1 w⟫
    let H := fun w => (27.5 + 34 * τ) * ‖V 4 w‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) w‖ ^ 2)
    |(T f + T g) / 2| ≤
      hO * ‖E 1‖ ^ 2 + hE * ‖O 1‖ ^ 2 +
      (D + 2.35 + (12 / r ^ 2 - 11.26) * τ) * ‖E 2‖ ^ 2 +
      (F + 2.35 + (8 / r ^ 2 - 2) * τ) * ‖O 2‖ ^ 2 +
      (16.85 + 36 * τ) * ‖E 3‖ ^ 2 + (16.85 + 14 * τ) * ‖O 3‖ ^ 2 + (H f + H g) / 2 := by
  intro E O V T H
  have h (w : 𝔽 → ℝ) (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) :
      |T w - ⟪sphereMul 5 J (V 1 w), V 2 w⟫ - ⟪sphereMul 5 J (V 2 w), V 3 w⟫| ≤
        (4.5 + 6.5 * τ) * ‖V 3 w‖ ^ 2 + H w := by
    exact (self_wh_neighbor_series (wh_pairs_cont hw) J hs hj).trans_eq (add_assoc _ _ _)
  exact wh_pairs_scalar (self_wh_low_pairs hf hg J hs ho he hp) (h f hf) (h g hg)
    (self_wh_reflect hf hg 3).2.2

end HarmonicMap
