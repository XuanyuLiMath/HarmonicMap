module

public import HarmonicMap.SixSphere.SelfXOOdd
public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last-axis budget in the matched frame

III.4D.1 and III.4D.4 of `main.tex`. The split of the target norm
translates (MB3) to the two average budgets. The positive
gap also controls the coefficient used in (4D.3).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The denominator in (XO) and the odd comparison in the matched frame. -/
theorem self_xo_matched_gap (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (B m : 𝔼)
    {l p : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (h₃ : (1.049 + 1.30 * l) * ((0.15 * ‖B‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1) :
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B, f (Fin.last 6)⟫ : ℝ)
    let μy := (⟪m, f (Fin.last 6)⟫ : ℝ)
    let R := selfWRSixR β (10 * (μy + 0.2 * β))
    let v := P m + (0.2 : ℝ) • P B
    let j := (0.74 : ℝ) • P B - (4.25 : ℝ) • v
    let g := 20 * ‖P B‖ ^ 2 + 280 * ‖v‖ ^ 2
    let ρ := 1 - 1.63 * l
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    R < ρ ∧ 0 ≤ χ ∧ χ ≤ 1 ∧ 2.6 * χ ≤ selfXOQ g + 0.27 ∧
      (0.08 ≤ g → 2.6 * χ ≤ selfXOQ g) := by
  intro P β μy R v j g ρ χ
  obtain ⟨_, Q, _, _, hQ, _, _, _, hn⟩ := self_angular_coordinates f
  have h (ξ : 𝔼) : ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, f (Fin.last 6)⟫ ^ 2 := by
    have he : Q ξ = P ξ := PiLp.ext (hQ ξ)
    exact he ▸ hn ξ
  have hR : R = (0.15 * β ^ 2 + 6.5 * μy ^ 2) / 0.03857 := by
    unfold R selfWRSixR
    ring
  have ht : (0.15 * ‖B‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 =
      (0.15 * ‖P B‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857 + R := by
    rw [hR, h B, h m]
    unfold β μy
    ring
  rw [ht] at h₃
  obtain ⟨-, hd, hc, hc', hχ⟩ := self_xo_chi (P B) (P m) hl hl' h₃
  have hg : 0 ≤ g := by unfold g; positivity
  exact ⟨sub_pos.mp hd, hc, hc', self_xo_odd hg hc' hχ⟩

end HarmonicMap
