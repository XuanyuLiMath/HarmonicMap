module

public import HarmonicMap.SixSphere.SelfWDFrame
public import HarmonicMap.SixSphere.SelfHTSpread
import HarmonicMap.SixSphere.SelfWRFourSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mixed coefficient on the matched frame

III.5B.1 and III.5F.2 of `main.tex`. The last coordinate of
(FR4) bounds the square of the signed multiplier in (4G.1).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem os_frame_square (β m : ℝ) :
    (β + 95 * m) ^ 2 ≤ 54 * selfWRSixR β (10 * (m + 0.2 * β)) := by
  unfold selfWRSixR
  rw [show 10 * (m + 0.2 * β) / 10 - 0.2 * β = m by ring]
  exact self_wr_four_moment β m

/-- Both bounds for the mixed charges in (FI25), with the original last coordinate. -/
theorem self_os_frame (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔼) {p α : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hα : α ^ 2 ≤ 0.10)
    (h₄ : (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2) :
    let β := (⟪b, f (Fin.last 6)⟫ : ℝ)
    let y := (⟪m, f (Fin.last 6)⟫ : ℝ)
    let R := selfWRSixR β (10 * (y + 0.2 * β))
    let L := 10 * α ^ 2
    let δ := α * (β + 95 * y)
    0 ≤ R ∧ 0 ≤ L ∧ δ ^ 2 ≤ 5.4 * R * L ∧ δ ^ 2 ≤ 4.52 - 2.23 * p ^ 2 ∧ |δ| < 2.13 := by
  intro β y R L δ
  let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  have h₀ : 0 ≤ (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857 := by positivity
  have hR : R ≤ 1 - 0.414 * p ^ 2 - 1.63 * α ^ 2 := by
    refine (le_add_of_nonneg_left h₀).trans ((self_wd_frame f b m h₄).trans ?_)
    apply sub_le_sub (le_trans (min_le_left _ _) _) le_rfl
    linarith only [sq_nonneg p]
  have hw : (β + 95 * y) ^ 2 ≤ 54 * R := os_frame_square β y
  obtain ⟨hw₁, hw₂, hd⟩ := self_ht_spread p (α ^ 2) R (β + 95 * y) α hp hp'
    (sq_nonneg _) hα le_rfl hw hR
  refine ⟨by linarith only [hw, sq_nonneg (β + 95 * y)], by unfold L; positivity, ?_, ?_, hd⟩
  · unfold δ L
    rw [mul_pow]
    linarith only [hw₁]
  · unfold δ
    rw [mul_pow]
    exact hw₁.trans hw₂

end HarmonicMap
