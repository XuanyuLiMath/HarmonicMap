module

public import HarmonicMap.SixSphere.SelfNNError
import Mathlib.Tactic.Ring

/-!
# Joining the signed part to the error

III.7B.6 of `main.tex`. Keep the scalar cross term signed in
both retained projections.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The coefficient tests sufficient for (FI14). -/
theorem self_nn_close
    {x y z X V Y B Z W p : ℝ} {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    {l u m n c d e f : ℝ}
    (ha : 0.84 * x + selfNNProduct r u₁ ∈ Icc l u)
    (hy : 0.84 * y + selfNNProduct r u₂ + selfNNProduct s u₁ ∈ Icc m n)
    (he : |0.84 * z + selfNNProduct s u₂| ≤ e)
    (hc : 0.1203 * |selfNNProduct r v₁| ≤ c)
    (hd : 0.1203 * |selfNNProduct r v₂ + selfNNProduct s v₁| ≤ d)
    (hf : 0.1203 * |selfNNProduct s v₂| ≤ f) :
    selfNNEstimate p X V Y (selfNNMode x y z r s u₁ u₂ v₁ v₂ X V Y B Z W)
      l u m n c d e f := by
  refine ⟨_, _, _, ha, hy, ?_, self_nn_error hp hx hv hb hz hw he hc hd hf⟩
  unfold selfNNMode
  ring

end HarmonicMap
