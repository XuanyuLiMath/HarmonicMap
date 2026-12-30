module

public import HarmonicMap.SixSphere.SelfOSExtra
public import HarmonicMap.SixSphere.SelfOSRows
public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.Defs.SelfOSMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The additional symmetric price in (5E.2)

III.5F.1–2 of `main.tex`. The variable part of the symmetric
price is paid from (OC4). The remaining correction is the
difference of two equal integrals.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_payment {t : ℝ} (ht : 0 < 1 - t ^ 2) (f F : ℝ) :
    let s := 1 - t ^ 2
    let K := F - s / t * f
    1.73 * f ^ 2 + 2.4 * (t * (K + 0.5 * t * f)) ^ 2 ≤
      (0.83 + 1.375 * t ^ 2 / s) * f ^ 2 + 0.60 / s * K ^ 2 +
        0.60 * (selfOSForm 0.5 t f F - selfOSForm 0 t f F) := by
  intro s K
  have hs : 0 < s := ht
  have h : 2.4 * t ^ 2 ≤ 0.60 / s := by
    apply (le_div_iff₀ hs).mpr
    unfold s
    linarith only [sq_nonneg (2 * t ^ 2 - 1)]
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (K + 0.5 * t * f))
  have h₀ : 0 ≤ t ^ 2 / s * f ^ 2 := by positivity
  unfold selfOSForm
  unfold K at h' ⊢
  unfold s at h' h₀ ⊢
  simp only [div_eq_mul_inv] at h' h₀ ⊢
  linarith only [h', h₀]

/-- The part of (OC4) on S pays the extra 0.009 in the coefficient of g. -/
theorem self_os_extra_matrix (O E : 𝕄) {t : ℝ} (ht : t ≠ 0) (hs : 0 < 1 - t ^ 2) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let f := selfAKSym O
    let F := selfAKSym E
    let b := selfOCFiveSB t r O E
    let v := selfOCFiveSV t r O E
    0.009 / 144 * (‖b‖ ^ 2 + ‖v‖ ^ 2 / 14) ≤
      (0.83 + 1.375 * t ^ 2 / s) * ‖f‖ ^ 2 + 0.60 / s * ‖F - (s / t) • f‖ ^ 2 +
        selfOSMove t f F := by
  intro s r f F b v
  have hr : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs.le
  have hr' : r ≤ 1 := by nlinarith only [hr, sq_nonneg t]
  simp only [selfOSMove, self_ak_frobenius, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let K := F i j - s / t * f i j
  have hk : t * K = t * F i j - (1 - t ^ 2) * f i j := by
    unfold K s
    field_simp
  obtain ⟨hb, hv⟩ := self_os_rows O E i j hr hk
  unfold b v
  rw [hb, hv]
  exact (self_os_extra (Real.sqrt_nonneg _) hr' hr (f i j) K).trans (os_payment hs _ _)

end HarmonicMap
