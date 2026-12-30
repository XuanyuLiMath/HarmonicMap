module

public import HarmonicMap.Defs.SelfNE
import HarmonicMap.SixSphere.SelfNEFrame
import HarmonicMap.SixSphere.SelfNEJoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The joint completion in the diagonal frame

III.7B.3 and III.7D.3 of `main.tex`. Sum the scalar completion of
(7B.2) with the extra coefficients of (FI24) on all six axes.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The reserve absorbs the three shifted contractions from (FI24). -/
theorem self_ne_combined (b v : 𝔽) (S : 𝕄) (ht : S.trace = 0)
    (hd : ∀ i j, i ≠ j → S i j = 0) (w k α β γ : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 0.025) (hk : 6.77 ≤ k) (hk' : k ≤ 10.13)
    (ha : -15.66 ≤ α) (hb : 14 ≤ β) (hb' : β ≤ 87) (hc : -0.45 ≤ γ) :
    let p := 52 * ‖S‖ / 6.85
    let s := 0.1203 * p
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    0 ≤ selfNEReserve p X V Y B Z W +
      (2 * w * k) * (α * (B + s * X ^ 2) + β * (Z + s * Y) + γ * (W + s * V ^ 2)) := by
  intro p s X V Y B Z W
  obtain ⟨hm, hs⟩ := self_ne_frame S ht hd
  let J := fun i => s + S i i
  have hj (i : Fin 6) : 0 ≤ J i := neg_le_iff_add_nonneg'.mp (abs_le.mp (hs i)).1
  have hsum (u z : 𝔽) :
      (∑ i, J i * u i * z i) = ⟪u, toEuclideanLin S z⟫ + s * ⟪u, z⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hm, J, RCLike.inner_apply, conj_trivial]
    ring
  have h₁ : (∑ i, J i * b i * b i) = B + s * X ^ 2 := by
    rw [hsum, real_inner_self_eq_norm_sq]
  have h₂ : (∑ i, J i * b i * v i) = Z + s * Y := hsum b v
  have h₃ : (∑ i, J i * v i * v i) = W + s * V ^ 2 := by
    rw [hsum, real_inner_self_eq_norm_sq]
  let r := 2 * w * k
  have h (i : Fin 6) : 0 ≤ (21.64 + r * α) * (J i * b i * b i) +
      (-33.05 + r * β) * (J i * b i * v i) +
      (33.05 ^ 2 / (4 * 21.64) + r * γ) * (J i * v i * v i) := by
    refine (self_ne_joint_range (b i) (v i) (J i) w k α β γ (hj i)
      hw hw' hk hk' ha hb hb' hc).trans_eq ?_
    unfold r
    ring
  have H := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, h₃] at H
  refine H.trans_eq ?_
  unfold selfNEReserve r s
  ring

/-- The original completion (7B.2) with zero additional weight. -/
theorem self_ne_reserve (b v : 𝔽) (S : 𝕄) (ht : S.trace = 0)
    (hd : ∀ i j, i ≠ j → S i j = 0) :
    let p := 52 * ‖S‖ / 6.85
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    0 ≤ selfNEReserve p X V Y B Z W := by
  simpa only [mul_zero, zero_mul, add_zero] using
    self_ne_combined b v S ht hd 0 7 0 14 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end HarmonicMap
