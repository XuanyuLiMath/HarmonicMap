module

public import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharing the direction between the trace and skew rows

III.5E.2 of `main.tex`. In the trace and skew inequalities, the
components of the direction parallel and perpendicular to the odd
average have total squared length equal to that of the direction.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_five_young {q w a H X : ℝ} (hq : 0 < q) (hw : 0 < w)
    (ha : 0 ≤ a) (hh : 0 ≤ H) (hx : X ^ 2 ≤ a * H) :
    |X| ≤ q * H / w + w / 4 * (1 / q) * a := by
  let A := q * H / w
  let B := w / 4 * (1 / q) * a
  have he : a * H = 4 * A * B := by
    unfold A B
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hx.trans (he.trans_le ?_)
  change 4 * A * B ≤ (A + B) ^ 2
  linarith only [sq_nonneg (A - B)]

private theorem oc_five_sum {q h n w P x S H N u v y : ℝ}
    (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) (hw : 0 < w)
    (hp : 0 ≤ x) (hx : x ≤ P) (hs : 0 ≤ S) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hu : u ^ 2 ≤ P * S) (hv : v ^ 2 ≤ x * H) (hy : y ^ 2 ≤ (P - x) * N) :
    |u + v + y| ≤ (q * S + h * H + n * N) / w +
      w / 4 * (1 / q + max (1 / h) (1 / n)) * P := by
  have h₁ := oc_five_young hq hw (hp.trans hx) hs hu
  have h₂ := oc_five_young hh hw hp hH hv
  have h₃ := oc_five_young hn hw (sub_nonneg.mpr hx) hN hy
  have ha := mul_le_mul_of_nonneg_left (le_max_left (1 / h) (1 / n))
    (show 0 ≤ w / 4 * x by positivity)
  have hb := mul_le_mul_of_nonneg_left (le_max_right (1 / h) (1 / n))
    (mul_nonneg (show 0 ≤ w / 4 by positivity) (sub_nonneg.mpr hx))
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linear_combination h₁ + h₂ + h₃ + ha + hb

/-- One direction in (5E.2). The matrix arguments are the numerators
before the factors √5/6 and 1/√12. The scalar numerator has factor 1/6. -/
theorem self_oc_five_pay (a F : 𝔽) (S N : 𝕄) (H : ℝ) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : Nᵀ = -N) {q h n w : ℝ} (hq : 0 < q) (hh : 0 < h) (hN : 0 < n) (hw : 0 < w) :
    |Real.sqrt 6 / 6 * ⟪a, Matrix.toEuclideanLin S F⟫ +
      (-H / 6 * ⟪a, F⟫) + Real.sqrt 6 / 6 * ⟪a, Matrix.toEuclideanLin N F⟫| ≤
      (q * (5 / 36 * ‖S‖ ^ 2) + h * (H ^ 2 / 36) + n * (‖N‖ ^ 2 / 12)) / w +
        w / 4 * (1 / q + max (1 / h) (1 / n)) * (‖a‖ ^ 2 * ‖F‖ ^ 2) := by
  have hp := self_oc_five_inner a F
  refine oc_five_sum hq hh hN hw (sq_nonneg _) hp (by positivity)
    (by positivity) (by positivity) ?_ ?_ ?_
  · rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linarith only [self_oc_five_symm a F S hs ht,
      mul_le_mul_of_nonneg_right hp (sq_nonneg ‖S‖)]
  · exact le_of_eq (by ring)
  · rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linarith only [self_oc_five_skew a F N hn]

end HarmonicMap
