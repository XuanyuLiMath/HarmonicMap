module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Ring

/-!
# Splitting the moment budget at degree two

III.4E.4 of `main.tex`. Resolve (FR4) in the target frame. The first
six coordinates contribute the strong budget, while the last coordinate
gives the weak budget after undoing the shift in Y.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The strong and weak components together satisfy the original moment bound. -/
theorem self_wd_frame (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔼) {p α : ℝ}
    (h₄ : (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2) :
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := ⟪b, f (Fin.last 6)⟫
    let Y := 10 * (⟪m, f (Fin.last 6)⟫ + 0.2 * β)
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857
    S + selfWRSixR β Y ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 := by
  intro P β Y S
  obtain ⟨_, Q, _, _, hQ, _, _, _, hn⟩ := self_angular_coordinates f
  have h (ξ : 𝔼) : ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, f (Fin.last 6)⟫ ^ 2 := by
    have he : Q ξ = P ξ := PiLp.ext (hQ ξ)
    exact he ▸ hn ξ
  refine le_trans (le_of_eq ?_) h₄
  rw [h b, h m]
  unfold S selfWRSixR Y β
  ring

end HarmonicMap
