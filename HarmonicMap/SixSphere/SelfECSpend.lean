module

public import HarmonicMap.SixSphere.SelfECPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Paying for the translated cubic test

III.5G.1 of `main.tex`. Combine the operator estimate with the
translation of the two squares. The argument includes zero angular
mass and uses only positive radius and positive free parameter.
-/

public section

namespace HarmonicMap

/-- The scalar deduction in (EC2), with the unshifted signed pairing on the right. -/
theorem self_ec_spend {r η A Q U P I J : ℝ} (hr : 0 < r) (he : 0 < η)
    (ha : 0 ≤ A) (hq : 0 ≤ Q) (hp : 0 ≤ P)
    (hc : 100 * U ≤ (1 + η) * Q + (1 + 1 / η) * (P / 100))
    (hi : (I + J) ^ 2 ≤ 400 * r * A * U) :
    -J - (r * (P / 100) / η + (1 + η) * A) ≤ r * Q + I := by
  let M := (1 + η) * A
  let N := r * Q + r * (P / 100) / η
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  have hx : 400 * r * A * U ≤ 4 * M * N := by
    have h : 4 * M * N = 4 * r * A * ((1 + η) * Q + (1 + 1 / η) * (P / 100)) := by
      unfold M N
      field_simp
      ring
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * r * A)]
  have hw : -(I + J) ≤ M + N := by
    apply le_of_sq_le_sq _ (add_nonneg hm hn)
    rw [neg_sq]
    linarith only [hi, hx, sq_nonneg (M - N)]
  unfold M N at hw
  linarith only [hw]

end HarmonicMap
