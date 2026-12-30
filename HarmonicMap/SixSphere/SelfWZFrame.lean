module

public import HarmonicMap.SixSphere.SelfWDFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# One frame for the two weak estimates

III.4G.4 of `main.tex`. Use a single strong budget and the same shifted mean in
the angular energy and in the spherical penalty.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
/-- Parameters of the first-mode estimate and the two parts of (RE11). -/
theorem self_wz_frame (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (B M : 𝔼)
    (α p δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hb : (0.15 * ‖B‖ ^ 2 + 6.5 * ‖M‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2) :
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪M, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ M
    let b := π₀ B
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * α ^ 2)
    let t := A / (1 - δ)
    P + R + 1.63 * α ^ 2 ≤ 1 - 0.429 * p ^ 2 ∧ 0 ≤ A ∧ A ≤ t ∧
    0 ≤ s ∧ s ≤ 0.60 * A ∧ s ≤ 0.60 * (1 - δ) * t := by
  intro π₀ β Y m b v g s P R A t
  have h₁ : P + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 :=
    self_wd_frame f B M hb
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have ha : 0 ≤ A := by unfold A g; positivity
  have ht : 0 < 1 - δ := sub_pos.mpr hδ'
  have hs : s ≤ 0.60 * A := by
    unfold s A g
    linarith only [hR, sq_nonneg p, sq_nonneg α, sq_nonneg ‖v‖]
  refine ⟨?_, ha, ?_, by unfold s; positivity, hs, ?_⟩
  · exact (le_sub_iff_add_le.mp h₁).trans (min_le_left _ _)
  · exact (le_div_iff₀ ht).mpr (mul_le_of_le_one_right ha (sub_le_self _ hδ))
  · unfold t
    rwa [mul_assoc, mul_div_cancel₀ _ ht.ne']

end HarmonicMap
