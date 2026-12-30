module

public import HarmonicMap.Defs.SelfMI
public import HarmonicMap.SixSphere.SelfMITrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The trace potential in (FI7)

III.7C.1 of `main.tex`. Separate the weak term by an exact
identity. This pointwise form allows any subsequent lower bound on H.
-/

public section

namespace HarmonicMap

/-- The pointwise trace estimate, with the unreduced function H of (FI7). -/
theorem self_mi_fi7 {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (l R u g ν ξ Y : ℝ) :
    19.3158 - 8.216 * p ^ 2 - 28.08 * l - 14 * R - u - (37 - 10 * p) * l -
        44.5 * g * Y + selfMIH (p ^ 2) R ν ξ (1 - r ^ 2) ≤
      selfMITrace p l R u g ν ξ Y r := by
  let x := 1 - r ^ 2
  have hw : 0 < 1 - 0.75 * x := by unfold x; linarith only [sq_nonneg r]
  have he : 14 * R * r ^ 2 / selfWRSixW x = 14 * R - 3.5 * x / (1 - 0.75 * x) * R := by
    rw [show selfWRSixW x = 1 - 0.75 * x by unfold selfWRSixW; ring]
    field_simp
    unfold x
    ring
  have hq : 0 ≤ 1 - p ^ 2 := by linarith only [hp', mul_le_mul_of_nonneg_left hp' hp]
  have hs : r ^ 2 ≤ r := by linarith only [mul_le_mul_of_nonneg_left hr' hr]
  unfold x at he
  unfold selfMIH selfMITrace selfETTrace selfLGTrace
  linarith only [he, self_mi_trace hr hr', mul_le_mul_of_nonneg_left hs hq]

end HarmonicMap
