module

public import HarmonicMap.SixSphere.SelfWGStrong
public import HarmonicMap.SixSphere.SelfWGLinear
public import HarmonicMap.SixSphere.SelfWGPoint
public import HarmonicMap.SixSphere.SelfWJDual
public import HarmonicMap.SixSphere.SelfWHTenCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first-mode estimate at a fixed height

III.4G.1–3 of `main.tex`. Use the unshifted mean m to compute the three
strong quantities and the axial budget at the same frame.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The signed mean and strong pairings, after removing the angular model. -/
theorem self_wg_slice (m b : 𝔽) (β Y α p t z e f : ℝ)
    (B D : Fin 6 → 𝓗) (E O : 𝓗) (hz : z ^ 2 < 1) (hl : α ^ 2 ≤ 0.1) (hp : p ^ 2 ≤ 1) :
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let h := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt (α ^ 2) + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let w := fun z : ℝ => 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let U := (62.5 * (α * z - w z) * ⟪E + O, ∑ i, (j i : ℝ) • B i⟫ +
      62.5 * (-(α * z) - w z) * ⟪O - E, ∑ i, (j i : ℝ) • D i⟫) / 2
    let F := (22.875 + (selfWHOnePhi (1 - z ^ 2) - 28.65) + 3.65 * s - selfWDHO (z ^ 2) s +
      5.23 * s + 8.88 * (A - s)) * ‖E‖ ^ 2 +
      (40.225 + 6 * s - selfWDHE (z ^ 2) + 12 * t - 14 * s) * ‖O‖ ^ 2
    P + R + 1.63 * α ^ 2 ≤ 1 - 0.429 * p ^ 2 → A ≤ t →
    8.62 * r z * p * (‖E‖ ^ 2 + ‖O‖ ^ 2) +
      (selfWHTenD false (z ^ 2) R (α ^ 2) * ‖E‖ ^ 2 +
        selfWHTenD true (z ^ 2) R (α ^ 2) * ‖O‖ ^ 2 +
        2 * selfWHTenK (z ^ 2) R (α ^ 2) * ‖E‖ * ‖O‖) +
      (e * ⟪E, X (J z)⟫ + f * ⟪O, X (J z)⟫) + U ≤
    F + ((W + 6 * s) * e ^ 2 + 36 * s * f ^ 2) +
      h * (((∑ i, ‖B i‖ ^ 2) + ∑ i, ‖D i‖ ^ 2) / 2) := by
  intro v g s j P R L W A h r w J X U F hb ht
  have hr : 0 < r z := Real.sqrt_pos.mpr (sub_pos.mpr hz)
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hsg : s ≤ 0.60 * g := by
    unfold s g
    linarith only [sq_nonneg ‖v‖]
  obtain ⟨hsp, hj⟩ := self_wg_strong b m
  have hJ := self_wj_dual m b (r z)
  have hw := self_wh_ten_rho β Y (z ^ 2) (sq_nonneg _)
  have hk := self_wg_point B D E O j (z ^ 2) (r z) R (α ^ 2) p P s ‖J z‖ g t
    (α * z) (w z) |e| |f| (sq_nonneg _) hr (Real.sq_sqrt (sub_nonneg.mpr hz.le))
    hR (sq_nonneg _) hl hp hb hs hsp hsg hj hJ (mul_pow _ _ _) hw ht
  rw [sq_abs, sq_abs] at hk
  refine le_trans (add_le_add_left (add_le_add_right ?_ _) _) hk
  exact add_le_add (self_wg_linear (J z) E e) (self_wg_linear (J z) O f)

end HarmonicMap
