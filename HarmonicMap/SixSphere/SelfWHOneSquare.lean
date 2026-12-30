module

public import HarmonicMap.Defs.SelfWHLower
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative square for angular degree one

III.4F.1, (WH4) of `main.tex` lines 15580–15620. The singularity
at height zero cancels between the derivative of the multiplier
and its square. The remaining expression depends on squared radius.
-/

public section

namespace HarmonicMap

private theorem wh_one_product (z : ℝ) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    HasDerivAt (fun t => selfWHOneD t * selfWHOneL t)
      (z * (-2.28 + 1.5578 / s ^ 2) * selfWHOneL z +
        selfWHOneD z * (-1.5 - s / z ^ 2 + 0.35 * (s - 2 * z ^ 2))) z := by
  intro s
  have h : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hd : HasDerivAt selfWHOneD (z * (-2.28 + 1.5578 / s ^ 2)) z := by
    refine (((h.const_mul 1.14).const_add 6.3536).add
      ((hasDerivAt_const z (0.7789 : ℝ)).div h hs.ne')).congr_deriv ?_
    unfold s
    ring
  have hl : HasDerivAt selfWHOneL (-1.5 - s / z ^ 2 + 0.35 * (s - 2 * z ^ 2)) z := by
    have hi := hasDerivAt_id' z
    refine (((h.div hi hz).add (hi.div_const 2)).add
      ((h.const_mul 0.35).mul hi)).congr_deriv ?_
    unfold s
    field_simp
    ring
  exact hd.mul hl

/-- The product of the derivative weight and the multiplier is smooth enough off zero. -/
theorem self_wh_one_derivative (z : ℝ) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) :
    DifferentiableAt ℝ (fun t => selfWHOneD t * selfWHOneL t) z :=
  (wh_one_product z hz hs).differentiableAt

private theorem wh_one_cancel (z : ℝ) (hz : z ≠ 0) :
    let s := 1 - z ^ 2
    z * selfWHOneL z = 0.5 + 0.85 * s - 0.35 * s ^ 2 ∧
      -s * (-1.5 - s / z ^ 2 + 0.35 * (s - 2 * z ^ 2)) + 6 * z * selfWHOneL z -
        selfWHOneL z ^ 2 = 2.75 + 6.2 * s - 3.6225 * s ^ 2 + 0.1225 * s ^ 3 := by
  intro s
  unfold selfWHOneL s
  constructor <;> field_simp <;> ring

private theorem wh_one_lower (s : ℝ) (hs : 0 < s) :
    selfWHOnePhi s ≤ -s * (-2.28 + 1.5578 / s ^ 2) * (0.5 + 0.85 * s - 0.35 * s ^ 2) +
      (6.3536 + 1.14 * s + 0.7789 / s) * (2.75 + 6.2 * s - 3.6225 * s ^ 2 + 0.1225 * s ^ 3) +
      5 * 0.7789 / s - 18.22 - 2.55 * s := by
  unfold selfWHOnePhi
  field_simp
  linarith only [hs, sq_nonneg s, pow_pos hs 3, pow_pos hs 4, pow_pos hs 5, pow_pos hs 6]

/-- The completed square gives the stated lower potential at every regular height. -/
theorem self_wh_one_square (z : ℝ) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let W := fun t => selfWHOneD t * selfWHOneL t
    selfWHOnePhi s ≤ -(s * deriv W z) + 6 * z * W z - selfWHOneD z * selfWHOneL z ^ 2 +
      5 * 0.7789 / s - 18.22 - 2.55 * s := by
  intro s W
  have h := wh_one_lower s hs
  obtain ⟨hk, hg⟩ := wh_one_cancel z hz
  change z * selfWHOneL z = 0.5 + 0.85 * s - 0.35 * s ^ 2 at hk
  change -s * (-1.5 - s / z ^ 2 + 0.35 * (s - 2 * z ^ 2)) + 6 * z * selfWHOneL z -
    selfWHOneL z ^ 2 = 2.75 + 6.2 * s - 3.6225 * s ^ 2 + 0.1225 * s ^ 3 at hg
  rw [← hk, ← hg, show 6.3536 + 1.14 * s + 0.7789 / s = selfWHOneD z from rfl] at h
  unfold W
  rw [(wh_one_product z hz hs).deriv]
  refine h.trans_eq ?_
  unfold s
  ring

end HarmonicMap
