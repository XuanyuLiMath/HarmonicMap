module

public import HarmonicMap.SixSphere.SelfOddInsert
public import HarmonicMap.SixSphere.SelfOddContract
import Mathlib.Tactic.Ring

/-!
# The squared norm of the trace-free cubic insertion

III.3B.1, `main.tex` lines 12163–12193. In the angular-one and
angular-three block, the contraction of the first insertion with
the trace correction reduces to the trace of the first insertion.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The exact mixed contribution from removing the trace in the cubic insertion. -/
theorem self_odd_insert_cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Fin 6 → E) (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) :
    let K := fun (d : Fin 6 → ℝ) (u : Fin 6 → E) (i j k : Fin 6) =>
      (if i = j then d i • u k else 0) + (if i = k then d i • u j else 0) +
        (if j = k then d j • u i else 0)
    let U := fun i j k => (3 : ℝ)⁻¹ • K δ z i j k -
      (12 : ℝ)⁻¹ • K (fun _ => 1) (fun i => δ i • z i) i j k
    (∑ i, ∑ j, ∑ k, ‖U i j k‖ ^ 2) = (∑ i, δ i ^ 2) / 3 * (∑ i, ‖z i‖ ^ 2) +
      (∑ i, δ i ^ 2 * ‖z i‖ ^ 2) / 2 := by
  intro K U
  have hnorm (d : Fin 6 → ℝ) (u : Fin 6 → E) :
      (∑ i, ∑ j, ∑ k, ‖K d u i j k‖ ^ 2) =
        3 * (∑ i, d i ^ 2) * (∑ i, ‖u i‖ ^ 2) + 6 * ∑ i, d i ^ 2 * ‖u i‖ ^ 2 := by
    have hr (i) : (∑ j, ∑ k, ‖K d u i j k‖ ^ 2) =
        2 * d i ^ 2 * (∑ j, ‖u j‖ ^ 2) +
          ((∑ j, d j ^ 2) + 6 * d i ^ 2) * ‖u i‖ ^ 2 := (self_odd_insert u d).2 i
    simp only [hr, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul]
    ring
  let A := K δ z
  let y := fun i => δ i • z i
  have hs (i j k) : A i j k = A j i k := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [A, K, ite_eq_right h, ite_eq_right (Ne.symm h), zero_add, add_comm]
  have ht (i j k) : A i j k = A i k j := by
    by_cases h : j = k
    · subst k
      rfl
    · simp only [A, K, ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]
  have htr (k) : ∑ i, A i i k = (2 : ℝ) • y k := by
    have h : ∑ i, A k i i = (2 * δ k + ∑ j, δ j) • z k := (self_odd_insert z δ).1 k
    rw [hd, add_zero, mul_smul] at h
    refine (sum_congr rfl fun i _ => ?_).trans h
    rw [ht i i k, hs i k i]
  have hcross : (∑ i, ∑ j, ∑ k, ⟪K δ z i j k, K (fun _ => 1) y i j k⟫) =
      6 * ∑ k, ‖y k‖ ^ 2 := by
    refine (self_odd_contract A hs ht y (fun _ => 1)).1.trans ?_
    rw [sum_comm]
    simp only [one_mul, ← sum_inner, htr, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← mul_sum]
    ring
  have hu (i j k) : ‖U i j k‖ ^ 2 =
      (1 / 9) * ‖K δ z i j k‖ ^ 2 - (1 / 18) * ⟪K δ z i j k, K (fun _ => 1) y i j k⟫ +
        (1 / 144) * ‖K (fun _ => 1) y i j k‖ ^ 2 := by
    unfold U y
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  simp only [hu, sum_sub_distrib, sum_add_distrib, ← mul_sum, hcross, hnorm]
  simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end HarmonicMap
