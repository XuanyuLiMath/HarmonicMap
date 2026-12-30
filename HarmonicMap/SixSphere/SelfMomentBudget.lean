module

public import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Linarith

/-!
# The strong moment budget

III.3E.2, `main.tex` lines 13202–13222. Drop the weak coordinates
from (G19) using orthogonality. The spread is unchanged when the
even degrees are rescaled.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem moment_budget_scalar {s v ℓ B A Q X Y : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 ≤ ℓ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hb : X ≤ B) (ha : Y ≤ A) (hq : 0 ≤ Q)
    (h : 0.545 * s * v + 0.024 * (s * ℓ) + 6.45 * A +
      (0.09375 + 0.406875 * ℓ) * B + 0.80 * Q < 0.03394 * s) :
    0.545 * v + 0.09375 * X + 6.45 * Y < 0.03394 := by
  apply (mul_lt_mul_iff_left₀ hs).mp
  have hb' := mul_le_of_le_one_right hx hs'
  have ha' := mul_le_of_le_one_right hy hs'
  linarith only [hb', ha', h, ha, hb, hq, mul_nonneg hl (hx.trans hb), mul_nonneg hs.le hl]

/-- The strong terms of (G19) in the original six target coordinates. -/
theorem self_moment_budget (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (a b : 𝔼)
    {s v ℓ Q : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 ≤ ℓ)
    (hq : 0 ≤ Q)
    (h : 0.545 * s * v + 0.024 * (s * ℓ) + 6.45 * ‖a‖ ^ 2 +
      (0.09375 + 0.406875 * ℓ) * ‖b‖ ^ 2 + 0.80 * Q < 0.03394 * s) :
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    0.545 * v + 0.09375 * ‖P b‖ ^ 2 + 6.45 * ‖P a‖ ^ 2 < 0.03394 := by
  intro P
  obtain ⟨_, T, _, _, hT, _, _, _, hn⟩ := self_angular_coordinates f
  have he (ξ : 𝔼) : ‖P ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have ht : T ξ = P ξ := PiLp.ext (hT ξ)
    rw [hn ξ, ht]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact moment_budget_scalar hs hs' hl (sq_nonneg _) (sq_nonneg _) (he b) (he a) hq h

end HarmonicMap
