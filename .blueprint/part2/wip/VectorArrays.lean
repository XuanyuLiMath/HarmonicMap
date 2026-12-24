module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt

/-!
# Frame and tensor-array inequalities (Group A)

`main.tex` II.B.3. Abstract real-Hilbert-space inequalities for the normalized singular frame of a
link: the frame identity, Bessel's inequality, the trace bounds, the wedge pairing, and the two
sharp real inequalities (A7, A8) behind the degree-two Cauchy-Schwarz estimate (I3).
-/

open scoped RealInnerProductSpace
open Finset

@[expose] public section

namespace HarmonicMap

/-- Reordering of four finite sums of reals: `∑_a ∑_b ∑_c ∑_d = ∑_c ∑_d ∑_a ∑_b`. -/
private theorem reorder4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (G : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ dd, G a b c dd) = ∑ c, ∑ dd, ∑ a, ∑ b, G a b c dd :=
  calc (∑ a, ∑ b, ∑ c, ∑ dd, G a b c dd)
      = ∑ a, ∑ c, ∑ b, ∑ dd, G a b c dd :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ dd, G a b c dd := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ dd, ∑ b, G a b c dd :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ dd, ∑ a, ∑ b, G a b c dd :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

section Rows

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι] {F : ι → κ → ℝ} {x : ι → ℝ}

/-- If `x j = 0` then the row `F j` vanishes. -/
theorem row_eq_zero (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    {j : ι} (hj : x j = 0) (β : κ) : F j β = 0 := by
  have hsum : ∑ γ, F j γ * F j γ = 0 := by rw [hF j j]; simp [hj]
  have hnn : ∀ γ ∈ (Finset.univ : Finset κ), 0 ≤ F j γ * F j γ := fun γ _ => mul_self_nonneg _
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum β (Finset.mem_univ β))

/-- `√(x i) · ((√(x i))⁻¹ · F i β) = F i β`, even when `x i = 0` (then both are `0`). -/
theorem sqrt_mul_row (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (i : ι) (β : κ) :
    √(x i) * ((√(x i))⁻¹ * F i β) = F i β := by
  by_cases h0 : x i = 0
  · rw [row_eq_zero hF h0 β, h0]; simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hx i) (Ne.symm h0))),
      one_mul]

end Rows

section A4A6

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- **A4.** `‖∑ √(x i) • t i‖² ≤ |ι| ∑ x i ‖t i‖²`. -/
theorem normSq_sum_sqrt_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ι → 𝓗) :
    ‖∑ i, √(x i) • t i‖ ^ 2 ≤ Fintype.card ι * ∑ i, x i * ‖t i‖ ^ 2 := by
  have h1 : ‖∑ i, √(x i) • t i‖ ≤ ∑ i, √(x i) * ‖t i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : (∑ i, √(x i) * ‖t i‖) ^ 2 ≤ Fintype.card ι * ∑ i, (√(x i) * ‖t i‖) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i => √(x i) * ‖t i‖)
    rwa [Finset.card_univ] at h
  have h3 : ∑ i, (√(x i) * ‖t i‖) ^ 2 = ∑ i, x i * ‖t i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hx i)]
  have hnn : 0 ≤ ∑ i, √(x i) * ‖t i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  calc ‖∑ i, √(x i) • t i‖ ^ 2
      ≤ (∑ i, √(x i) * ‖t i‖) ^ 2 := by nlinarith [norm_nonneg (∑ i, √(x i) • t i), h1]
    _ ≤ Fintype.card ι * ∑ i, (√(x i) * ‖t i‖) ^ 2 := h2
    _ = Fintype.card ι * ∑ i, x i * ‖t i‖ ^ 2 := by rw [h3]

/-- **A6.** The inner product of two wedge arrays in terms of the tensor arrays. -/
theorem sum_inner_wedge {κ : Type*} [Fintype κ] (t t' : κ → κ → 𝓗) :
    ∑ p : κ × κ, ⟪(√2)⁻¹ • (t p.2 p.1 - t p.1 p.2), (√2)⁻¹ • (t' p.2 p.1 - t' p.1 p.2)⟫
      = ∑ β, ∑ α, ⟪t β α, t' β α⟫ - ∑ β, ∑ α, ⟪t β α, t' α β⟫ := by
  have hhalf : (√2)⁻¹ * (√2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← mul_inv_rev, Real.mul_self_sqrt (by norm_num)]; norm_num
  have key : ∀ β α, (⟪(√2)⁻¹ • (t α β - t β α), (√2)⁻¹ • (t' α β - t' β α)⟫ : ℝ)
      = 1 / 2 * (⟪t α β, t' α β⟫ - ⟪t α β, t' β α⟫ - ⟪t β α, t' α β⟫ + ⟪t β α, t' β α⟫) := by
    intro β α
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, ← mul_assoc, hhalf]
    ring
  have hP1 : ∑ β, ∑ α, (⟪t α β, t' α β⟫ : ℝ) = ∑ β, ∑ α, ⟪t β α, t' β α⟫ := Finset.sum_comm
  have hP2 : ∑ β, ∑ α, (⟪t α β, t' β α⟫ : ℝ) = ∑ β, ∑ α, ⟪t β α, t' α β⟫ := Finset.sum_comm
  rw [Fintype.sum_prod_type]
  simp only [key, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hP1, hP2]
  ring

end A4A6

section Frame

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {F : ι → κ → ℝ} {x : ι → ℝ}

/-- **A1.** The frame identity `∑_β ⟨∑_i F_iβ z_i, ∑_i F_iβ w_i⟩ = ∑_i x_i ⟨z_i, w_i⟩`. -/
theorem sum_inner_sum_smul (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (z w : ι → 𝓗) :
    ∑ β, ⟪∑ i, F i β • z i, ∑ i, F i β • w i⟫ = ∑ i, x i * ⟪z i, w i⟫ := by
  have h : ∀ β, (⟪∑ i, F i β • z i, ∑ i, F i β • w i⟫ : ℝ)
      = ∑ i, ∑ j, F i β * F j β * ⟪z i, w j⟫ := fun β => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl (fun β _ => h β), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ j, (∑ β, F i β * F j β * ⟪z i, w j⟫ : ℝ)
      = if i = j then x i * ⟪z i, w j⟫ else 0 := fun j => by
    rw [← Finset.sum_mul, hF]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_eq]
  simp

/-- **A2.** Bessel's inequality for the normalized frame rows. -/
theorem bessel_rows (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (z : κ → 𝓗) :
    ∑ j, ‖∑ β, ((√(x j))⁻¹ * F j β) • z β‖ ^ 2 ≤ ∑ β, ‖z β‖ ^ 2 := by
  classical
  set x' : ι → ℝ := fun j => if x j = 0 then 0 else 1 with hx'_def
  have hff : ∀ i j, ∑ β, ((√(x i))⁻¹ * F i β) * ((√(x j))⁻¹ * F j β)
      = if i = j then x' i else 0 := by
    intro i j
    have h1 : ∑ β, ((√(x i))⁻¹ * F i β) * ((√(x j))⁻¹ * F j β)
        = (√(x i))⁻¹ * (√(x j))⁻¹ * ∑ β, F i β * F j β := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
    rw [h1, hF]
    split_ifs with hij
    · subst hij
      simp only [hx'_def]
      split_ifs with h0
      · rw [h0]; simp
      · rw [← mul_inv_rev, Real.mul_self_sqrt (hx i)]
        exact inv_mul_cancel₀ h0
    · rw [mul_zero]
  set g : ι → 𝓗 := fun j => ∑ β, ((√(x j))⁻¹ * F j β) • z β with hg_def
  have hbessel := sum_inner_sum_smul (F := fun j β => (√(x j))⁻¹ * F j β) (x := x') hff g g
  have hcross : ∑ β, ⟪z β, ∑ i, ((√(x i))⁻¹ * F i β) • g i⟫ = ∑ i, ‖g i‖ ^ 2 := by
    have hβ : ∀ β, (⟪z β, ∑ i, ((√(x i))⁻¹ * F i β) • g i⟫ : ℝ)
        = ∑ i, ((√(x i))⁻¹ * F i β) * ⟪z β, g i⟫ := fun β => by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
    rw [Finset.sum_congr rfl (fun β _ => hβ β), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∀ β, ((√(x i))⁻¹ * F i β) * (⟪z β, g i⟫ : ℝ) = ⟪((√(x i))⁻¹ * F i β) • z β, g i⟫ :=
      fun β => (real_inner_smul_left _ _ _).symm
    rw [Finset.sum_congr rfl (fun β _ => hi β), ← sum_inner]
    show (⟪g i, g i⟫ : ℝ) = ‖g i‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  have hkey : 0 ≤ ∑ β, ‖z β‖ ^ 2 - 2 * (∑ i, ‖g i‖ ^ 2) + ∑ i, x' i * ‖g i‖ ^ 2 := by
    have hnn : 0 ≤ ∑ β, ‖z β - ∑ i, ((√(x i))⁻¹ * F i β) • g i‖ ^ 2 :=
      Finset.sum_nonneg fun β _ => sq_nonneg _
    have hexp : ∑ β, ‖z β - ∑ i, ((√(x i))⁻¹ * F i β) • g i‖ ^ 2
        = ∑ β, ‖z β‖ ^ 2 - 2 * (∑ i, ‖g i‖ ^ 2) + ∑ i, x' i * ‖g i‖ ^ 2 := by
      have hpt : ∀ β, ‖z β - ∑ i, ((√(x i))⁻¹ * F i β) • g i‖ ^ 2
          = ‖z β‖ ^ 2 - 2 * ⟪z β, ∑ i, ((√(x i))⁻¹ * F i β) • g i⟫
            + ‖∑ i, ((√(x i))⁻¹ * F i β) • g i‖ ^ 2 := fun β => norm_sub_sq_real _ _
      rw [Finset.sum_congr rfl (fun β _ => hpt β), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hcross]
      congr 1
      have hw : ∀ β, ‖∑ i, ((√(x i))⁻¹ * F i β) • g i‖ ^ 2
          = ⟪∑ i, ((√(x i))⁻¹ * F i β) • g i, ∑ i, ((√(x i))⁻¹ * F i β) • g i⟫ :=
        fun β => (real_inner_self_eq_norm_sq _).symm
      rw [Finset.sum_congr rfl (fun β _ => hw β), hbessel]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq]
    rwa [hexp] at hnn
  have hx'le : ∑ i, x' i * ‖g i‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : x' i ≤ 1 := by simp only [hx'_def]; split_ifs <;> norm_num
    nlinarith [h1, sq_nonneg ‖g i‖]
  have hgoal : ∑ j, ‖∑ β, ((√(x j))⁻¹ * F j β) • z β‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := rfl
  rw [hgoal]
  linarith

/-- **A3(a).** The trace of the frame array is `∑ i √(x i) • g i i`. -/
theorem frame_sum_diag (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (z : ι → κ → 𝓗) :
    ∑ α, (∑ i, F i α • z i α)
      = ∑ i, √(x i) • (∑ α, ((√(x i))⁻¹ * F i α) • z i α) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul, sqrt_mul_row hF hx i α]

/-- **A3(b).** The squared norm of the frame array. -/
theorem frame_sum_normSq (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (z : ι → κ → 𝓗) :
    ∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2 = ∑ i, x i * ∑ α, ‖z i α‖ ^ 2 := by
  rw [Finset.sum_comm]
  have hper : ∀ α, ∑ β, ‖∑ i, F i β • z i α‖ ^ 2 = ∑ i, x i * ‖z i α‖ ^ 2 := fun α => by
    have h := sum_inner_sum_smul hF (fun i => z i α) (fun i => z i α)
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  rw [Finset.sum_congr rfl (fun α _ => hper α), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- **A3(c).** The transpose pairing of the frame array in terms of the `g` array. -/
theorem frame_sum_inner (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (z : ι → κ → 𝓗) :
    ∑ β, ∑ α, ⟪∑ i, F i β • z i α, ∑ i, F i α • z i β⟫
      = ∑ i, ∑ j, √(x i) * √(x j)
          * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫ := by
  have hL : ∑ β, ∑ α, (⟪∑ i, F i β • z i α, ∑ i, F i α • z i β⟫ : ℝ)
      = ∑ β, ∑ α, ∑ i, ∑ j, F i β * F j α * ⟪z i α, z j β⟫ :=
    Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hR : ∀ i j, (√(x i) * √(x j)
        * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫ : ℝ)
      = ∑ α, ∑ β, F i β * F j α * ⟪z i α, z j β⟫ := fun i j => by
    have hinner : (⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫ : ℝ)
        = ∑ α, ∑ β, ((√(x j))⁻¹ * F j α) * ((√(x i))⁻¹ * F i β) * ⟪z i α, z j β⟫ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [real_inner_smul_right]; ring
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    linear_combination
      (⟪z i α, z j β⟫ * (√(x i) * ((√(x i))⁻¹ * F i β))) * sqrt_mul_row hF hx j α
        + (⟪z i α, z j β⟫ * F j α) * sqrt_mul_row hF hx i β
  rw [hL, Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => hR i j)]
  refine (reorder4 (fun β α i j => F i β * F j α * ⟪z i α, z j β⟫)).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- **A3(d).** Bessel for each row of the `g` array. -/
theorem frame_sum_le (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (z : ι → κ → 𝓗) :
    ∑ i, ∑ j, x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2
      ≤ ∑ i, x i * ∑ α, ‖z i α‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bessel_rows hF hx (fun α => z i α)) (hx i)

/-- **A5.** The trace bound and the symmetrized trace bound for the frame array. -/
theorem trace_frame_le (hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0)
    (hx : ∀ i, 0 ≤ x i) (z : ι → κ → 𝓗) :
    ‖∑ α, (∑ i, F i α • z i α)‖ ^ 2
        ≤ Fintype.card ι * ∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2 ∧
      2 * ‖∑ α, (∑ i, F i α • z i α)‖ ^ 2
        ≤ Fintype.card ι
          * (∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2
            + ∑ β, ∑ α, ⟪∑ i, F i β • z i α, ∑ i, F i α • z i β⟫) := by
  have ha := frame_sum_diag hF hx z
  have hb := frame_sum_normSq hF z
  have hd := frame_sum_le hF hx z
  have hc := frame_sum_inner hF hx z
  -- ‖D‖² ≤ card * Q (Q = diagonal)
  have hfirst0 : ‖∑ α, (∑ i, F i α • z i α)‖ ^ 2
      ≤ Fintype.card ι * ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2 := by
    rw [ha]
    exact normSq_sum_sqrt_le hx (fun i => ∑ α, ((√(x i))⁻¹ * F i α) • z i α)
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- Q ≤ R
  have hQR : ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2
      ≤ ∑ i, ∑ j, x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2)
      (fun j _ => mul_nonneg (hx i) (sq_nonneg _)) (Finset.mem_univ i)
  -- R ≤ T
  have hRT : ∑ i, ∑ j, x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2
      ≤ ∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2 := by rw [hb]; exact hd
  refine ⟨hfirst0.trans (mul_le_mul_of_nonneg_left (hQR.trans hRT) hcard), ?_⟩
  -- second part: 2 Q ≤ T + X via the S identity
  -- pointwise expansion of ‖√(x i) • g i j + √(x j) • g j i‖²
  have hpt : ∀ i j, ‖√(x i) • (∑ α, ((√(x j))⁻¹ * F j α) • z i α)
        + √(x j) • (∑ α, ((√(x i))⁻¹ * F i α) • z j α)‖ ^ 2
      = x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2
        + 2 * (√(x i) * √(x j)
            * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫)
        + x j * ‖∑ α, ((√(x i))⁻¹ * F i α) • z j α‖ ^ 2 := fun i j => by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (hx i), Real.sq_sqrt (hx j),
      real_inner_smul_left, real_inner_smul_right]
    ring
  -- S = 2 R + 2 X'
  have hS1 : ∑ i, ∑ j, ‖√(x i) • (∑ α, ((√(x j))⁻¹ * F j α) • z i α)
        + √(x j) • (∑ α, ((√(x i))⁻¹ * F i α) • z j α)‖ ^ 2
      = 2 * (∑ i, ∑ j, x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2)
        + 2 * (∑ i, ∑ j, √(x i) * √(x j)
            * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => hpt i j)]
    simp only [Finset.sum_add_distrib]
    have hswap : ∑ i, ∑ j, x j * ‖∑ α, ((√(x i))⁻¹ * F i α) • z j α‖ ^ 2
        = ∑ i, ∑ j, x i * ‖∑ α, ((√(x j))⁻¹ * F j α) • z i α‖ ^ 2 := Finset.sum_comm
    have h2B : ∑ i, ∑ j, 2 * (√(x i) * √(x j)
          * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫)
        = 2 * ∑ i, ∑ j, √(x i) * √(x j)
          * ⟪∑ α, ((√(x j))⁻¹ * F j α) • z i α, ∑ β, ((√(x i))⁻¹ * F i β) • z j β⟫ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, h2B]
    ring
  -- Claim2: 4 Q ≤ S
  have hS2 : 4 * (∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2)
      ≤ ∑ i, ∑ j, ‖√(x i) • (∑ α, ((√(x j))⁻¹ * F j α) • z i α)
          + √(x j) • (∑ α, ((√(x i))⁻¹ * F i α) • z j α)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => ‖√(x i) • (∑ α, ((√(x j))⁻¹ * F j α) • z i α)
        + √(x j) • (∑ α, ((√(x i))⁻¹ * F i α) • z j α)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [hpt i i, real_inner_self_eq_norm_sq, Real.mul_self_sqrt (hx i)]
    ring
  -- combine
  have h2Q : 2 * (∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2)
      ≤ ∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2
        + ∑ β, ∑ α, ⟪∑ i, F i β • z i α, ∑ i, F i α • z i β⟫ := by
    have hcomb := hS2.trans (le_of_eq hS1)
    rw [hc]
    linarith [hcomb, hRT]
  calc 2 * ‖∑ α, (∑ i, F i α • z i α)‖ ^ 2
      ≤ 2 * (Fintype.card ι * ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2) := by
        linarith [hfirst0]
    _ = Fintype.card ι * (2 * ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * F i α) • z i α‖ ^ 2) := by ring
    _ ≤ Fintype.card ι
          * (∑ β, ∑ α, ‖∑ i, F i β • z i α‖ ^ 2
            + ∑ β, ∑ α, ⟪∑ i, F i β • z i α, ∑ i, F i α • z i β⟫) :=
        mul_le_mul_of_nonneg_left h2Q hcard

end Frame

/-- **A7.** The sharp real inequality behind the degree-two Cauchy–Schwarz bound (I3). -/
theorem sq_add_sum_le {ι : Type*} (s : Finset ι) {q T : ℝ} {a t τ : ι → ℝ} (hT0 : 0 ≤ T)
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hT : T ≤ ∑ i ∈ s, τ i) :
    (q * T + ∑ i ∈ s, a i * t i) ^ 2
      ≤ s.card * (∑ i ∈ s, (a i ^ 2 + q ^ 2) * t i ^ 2 + q ^ 2 * T ^ 2
        + ∑ i ∈ s, a i ^ 2 * τ i ^ 2) := by
  have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  by_cases hq : q = 0
  · -- q = 0 : plain Cauchy–Schwarz on the diagonal
    subst hq
    have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i * t i)
    have h2 : ∑ i ∈ s, (a i * t i) ^ 2 ≤ ∑ i ∈ s, (a i ^ 2 + 0 ^ 2) * t i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]; nlinarith [sq_nonneg (t i), sq_nonneg (a i)]
    have hS2nn : 0 ≤ ∑ i ∈ s, a i ^ 2 * τ i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (0 * T + ∑ i ∈ s, a i * t i) ^ 2
        = (∑ i ∈ s, a i * t i) ^ 2 := by ring
      _ ≤ s.card * ∑ i ∈ s, (a i * t i) ^ 2 := h1
      _ ≤ s.card * (∑ i ∈ s, (a i ^ 2 + 0 ^ 2) * t i ^ 2 + 0 ^ 2 * T ^ 2
          + ∑ i ∈ s, a i ^ 2 * τ i ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hcard
        nlinarith [h2, hS2nn]
  · -- q ≠ 0
    set L := ∑ i ∈ s, (a i ^ 2 + q ^ 2) * t i ^ 2 with hL_def
    set S2 := ∑ i ∈ s, a i ^ 2 * τ i ^ 2 with hS2_def
    set K := q ^ 2 * T ^ 2 + S2 with hK_def
    set ρ := ∑ i ∈ s, q ^ 2 / (a i ^ 2 + q ^ 2) with hρ_def
    have hq2 : (0 : ℝ) < q ^ 2 := by positivity
    have hq2' : q ^ 2 ≠ 0 := ne_of_gt hq2
    have hbpos : ∀ i, 0 < a i ^ 2 + q ^ 2 := fun i => by positivity
    have hLnn : 0 ≤ L := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hS2nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hKnn : 0 ≤ K := by rw [hK_def]; positivity
    have hρnn : 0 ≤ ρ := Finset.sum_nonneg fun i _ => by positivity
    have hρcard : ρ ≤ s.card := by
      rw [hρ_def]
      calc ∑ i ∈ s, q ^ 2 / (a i ^ 2 + q ^ 2)
          ≤ ∑ i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [div_le_one (hbpos i)]; nlinarith [sq_nonneg (a i)]
        _ = s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hf : ∑ i ∈ s, a i ^ 2 / (a i ^ 2 + q ^ 2) = (s.card : ℝ) - ρ := by
      rw [hρ_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ => by
          rw [← add_div, div_self (ne_of_gt (hbpos i))],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    -- step2
    have step2 : (∑ i ∈ s, a i * t i) ^ 2 ≤ ((s.card : ℝ) - ρ) * L := by
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (r := fun i => a i * t i) (f := fun i => a i ^ 2 / (a i ^ 2 + q ^ 2))
        (g := fun i => (a i ^ 2 + q ^ 2) * t i ^ 2)
        (fun i _ => by positivity) (fun i _ => by positivity) (fun i _ => by
          have hbi : a i ^ 2 + q ^ 2 ≠ 0 := ne_of_gt (hbpos i)
          have heq : a i ^ 2 / (a i ^ 2 + q ^ 2) * ((a i ^ 2 + q ^ 2) * t i ^ 2)
              = (a i * t i) ^ 2 := by rw [mul_pow]; field_simp
          exact le_of_eq heq.symm)
      rwa [hf] at hcs
    -- step1 : (q T)² ≤ ρ K
    have step1 : (q * T) ^ 2 ≤ ρ * K := by
      rw [mul_pow]
      by_cases hρ1 : 1 ≤ ρ
      · have hle : q ^ 2 * T ^ 2 ≤ K := by rw [hK_def]; nlinarith [hS2nn]
        nlinarith [hle, hKnn, hρ1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) hKnn]
      · have hρ1' : ρ < 1 := not_le.mp hρ1
        have h1mρ : (0 : ℝ) < 1 - ρ := by linarith
        have hri_le : ∀ i ∈ s, q ^ 2 / (a i ^ 2 + q ^ 2) ≤ ρ := fun i hi =>
          Finset.single_le_sum (f := fun k => q ^ 2 / (a k ^ 2 + q ^ 2))
            (fun k _ => by positivity) hi
        have ha_ne : ∀ i ∈ s, a i ≠ 0 := fun i hi => by
          have h1 : q ^ 2 / (a i ^ 2 + q ^ 2) < 1 := lt_of_le_of_lt (hri_le i hi) hρ1'
          rw [div_lt_one (hbpos i)] at h1
          intro h; rw [h] at h1; simp at h1
        have hcs : (∑ i ∈ s, τ i) ^ 2
            ≤ (∑ i ∈ s, q ^ 2 / (a i) ^ 2) * (∑ i ∈ s, a i ^ 2 * τ i ^ 2 / q ^ 2) := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => by positivity)
            (fun i _ => by positivity) (fun i hi => ?_)
          have ha2 : (a i) ^ 2 ≠ 0 := pow_ne_zero 2 (ha_ne i hi)
          have heq : q ^ 2 / (a i) ^ 2 * (a i ^ 2 * τ i ^ 2 / q ^ 2) = τ i ^ 2 := by
            rw [div_mul_div_comm,
              show q ^ 2 * (a i ^ 2 * τ i ^ 2) = τ i ^ 2 * ((a i) ^ 2 * q ^ 2) from by ring,
              mul_div_assoc, div_self (mul_ne_zero ha2 hq2'), mul_one]
          exact le_of_eq heq.symm
        have hqa : ∑ i ∈ s, q ^ 2 / (a i) ^ 2 ≤ ρ / (1 - ρ) := by
          rw [hρ_def, Finset.sum_div]
          refine Finset.sum_le_sum fun i hi => ?_
          have ha2pos : (0 : ℝ) < (a i) ^ 2 := by
            have := ha_ne i hi; positivity
          have hQρB : q ^ 2 ≤ ρ * (a i ^ 2 + q ^ 2) :=
            (div_le_iff₀ (hbpos i)).mp (hri_le i hi)
          rw [div_div, div_le_div_iff₀ ha2pos (mul_pos (hbpos i) h1mρ)]
          nlinarith [hQρB, hq2]
        have hS2q : ∑ i ∈ s, a i ^ 2 * τ i ^ 2 / q ^ 2 = S2 / q ^ 2 := by
          rw [hS2_def, Finset.sum_div]
        rw [hS2q] at hcs
        have hcomb : (∑ i ∈ s, τ i) ^ 2 ≤ (ρ / (1 - ρ)) * (S2 / q ^ 2) :=
          hcs.trans (mul_le_mul hqa (le_refl _) (div_nonneg hS2nn hq2.le)
            (div_nonneg hρnn h1mρ.le))
        have hTsum_nn : 0 ≤ ∑ i ∈ s, τ i := Finset.sum_nonneg hτ
        have hTsq : T ^ 2 ≤ (∑ i ∈ s, τ i) ^ 2 := by nlinarith [hT, hT0, hTsum_nn]
        have hne1 : (1 : ℝ) - ρ ≠ 0 := ne_of_gt h1mρ
        have hneq2 : q ^ 2 ≠ 0 := ne_of_gt hq2
        have hfinal2 : q ^ 2 * T ^ 2 * (1 - ρ) ≤ ρ * S2 := by
          have hmul := mul_le_mul_of_nonneg_left (hTsq.trans hcomb)
            (mul_nonneg hq2.le h1mρ.le)
          have heq : q ^ 2 * (1 - ρ) * ((ρ / (1 - ρ)) * (S2 / q ^ 2)) = ρ * S2 := by
            field_simp
          rw [heq] at hmul
          nlinarith [hmul]
        rw [hK_def]
        nlinarith [hfinal2]
    -- step3 : combine step1 and step2 by the two-term Cauchy–Schwarz
    have step3sub : ∀ p r P C L1 K1 : ℝ, 0 ≤ P → 0 ≤ C → 0 ≤ L1 → 0 ≤ K1 →
        p ^ 2 ≤ P * L1 → r ^ 2 ≤ C * K1 → (p + r) ^ 2 ≤ (P + C) * (L1 + K1) := by
      intro p r P C L1 K1 hP hC hL1 hK1 hp hr
      have h4 : (p * r) ^ 2 ≤ (P * L1) * (C * K1) := by
        rw [mul_pow]; exact mul_le_mul hp hr (sq_nonneg r) (mul_nonneg hP hL1)
      have h2pr : 2 * (p * r) ≤ P * K1 + C * L1 :=
        two_mul_le_add_of_sq_le_mul (mul_nonneg hP hK1) (mul_nonneg hC hL1) (by nlinarith [h4])
      nlinarith [hp, hr, h2pr]
    have step3 := step3sub (q * T) (∑ i ∈ s, a i * t i) ρ ((s.card : ℝ) - ρ) K L
      hρnn (by linarith [hρcard]) hKnn hLnn step1 step2
    calc (q * T + ∑ i ∈ s, a i * t i) ^ 2
        ≤ (ρ + ((s.card : ℝ) - ρ)) * (K + L) := step3
      _ = (s.card : ℝ) * (L + K) := by ring
      _ = s.card * (∑ i ∈ s, (a i ^ 2 + q ^ 2) * t i ^ 2 + q ^ 2 * T ^ 2
          + ∑ i ∈ s, a i ^ 2 * τ i ^ 2) := by rw [hL_def, hK_def, hS2_def]; ring

/-- Erase sum as an indicator sum. -/
private theorem sum_erase_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℝ) (k : α) :
    ∑ i ∈ univ.erase k, g i = ∑ i, if i ≠ k then g i else 0 := by
  rw [← Finset.filter_ne' univ k, Finset.sum_filter]

/-- Index bound: the three "near-diagonal" sums do not overcount. -/
private theorem sum_three_diagonals_le {F : Fin 7 → Fin 7 → Fin 7 → ℝ}
    (hF : ∀ i j k, 0 ≤ F i j k) :
    ∑ k, (∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i + ∑ i, F i k i)
      ≤ ∑ i, ∑ j, ∑ k, F i j k := by
  -- G i j k is the sum of the three disjoint indicators
  set G : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k =>
    (if i = j ∧ i ≠ k then F i j k else 0) + (if j = k ∧ i ≠ j then F i j k else 0)
      + (if i = k then F i j k else 0) with hG_def
  -- Claim B : G i j k ≤ F i j k
  have hGle : ∀ i j k, G i j k ≤ F i j k := fun i j k => by
    have hnn := hF i j k
    simp only [hG_def]
    by_cases h3 : i = k
    · have e1 : (i = j ∧ i ≠ k) = False := eq_false fun h => h.2 h3
      have e2 : (j = k ∧ i ≠ j) = False := eq_false fun h => h.2 (h3.trans h.1.symm)
      simp only [e1, e2, eq_true h3, ite_true, ite_false]; linarith
    · by_cases h1 : i = j
      · have e1 : (i = j ∧ i ≠ k) = True := eq_true ⟨h1, h3⟩
        have e2 : (j = k ∧ i ≠ j) = False := eq_false fun h => h.2 h1
        simp only [e1, e2, eq_false h3, ite_true, ite_false]; linarith
      · by_cases h2 : j = k
        · have e1 : (i = j ∧ i ≠ k) = False := eq_false fun h => h1 h.1
          have e2 : (j = k ∧ i ≠ j) = True := eq_true ⟨h2, h1⟩
          simp only [e1, e2, eq_false h3, ite_true, ite_false]; linarith
        · have e1 : (i = j ∧ i ≠ k) = False := eq_false fun h => h1 h.1
          have e2 : (j = k ∧ i ≠ j) = False := eq_false fun h => h2 h.1
          simp only [e1, e2, eq_false h3, ite_false]; linarith
  -- Claim A : LHS = ∑ G
  have hP3 : ∑ k, ∑ i, F i k i = ∑ i, ∑ j, ∑ k, (if i = k then F i j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ j, ∑ k, (if i = k then F i j k else 0)) = ∑ j, F i j i from
      Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq]; simp]
  have hP1 : ∑ k, ∑ i ∈ univ.erase k, F i i k
      = ∑ i, ∑ j, ∑ k, (if i = j ∧ i ≠ k then F i j k else 0) := by
    have factor : ∀ i k, (∑ j, if i = j ∧ i ≠ k then F i j k else 0)
        = if i ≠ k then F i i k else 0 := fun i k => by
      by_cases h : i = k
      · simp [h]
      · simp [h, Finset.sum_ite_eq]
    calc ∑ k, ∑ i ∈ univ.erase k, F i i k
        = ∑ k, ∑ i, (if i ≠ k then F i i k else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sum_erase_eq_ite]
      _ = ∑ i, ∑ k, (if i ≠ k then F i i k else 0) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, (if i = j ∧ i ≠ k then F i j k else 0) := by
          rw [show (∑ i, ∑ j, ∑ k, (if i = j ∧ i ≠ k then F i j k else 0))
              = ∑ i, ∑ k, (if i ≠ k then F i i k else 0) from
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => factor i k]
  have hP2 : ∑ k, ∑ i ∈ univ.erase k, F k i i
      = ∑ i, ∑ j, ∑ k, (if j = k ∧ i ≠ j then F i j k else 0) := by
    calc ∑ k, ∑ i ∈ univ.erase k, F k i i
        = ∑ k, ∑ i, (if i ≠ k then F k i i else 0) := by
          refine Finset.sum_congr rfl fun k _ => by rw [sum_erase_eq_ite]
      _ = ∑ i, ∑ j, ∑ k, (if j = k ∧ i ≠ j then F i j k else 0) := by
          rw [show (∑ i, ∑ j, ∑ k, (if j = k ∧ i ≠ j then F i j k else 0))
              = ∑ i, ∑ j, (if i ≠ j then F i j j else 0) from
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              by_cases h : i = j
              · simp [h]
              · simp [h, Finset.sum_ite_eq]]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            if_congr ne_comm rfl rfl
  -- combine
  have hGeq : ∑ k, (∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i + ∑ i, F i k i)
      = ∑ i, ∑ j, ∑ k, G i j k := by
    simp only [hG_def, Finset.sum_add_distrib]
    rw [hP1, hP2, hP3]
  rw [hGeq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  exact hGle i j k

/-- **A8.** The trace-free degree-two bound `∑_k ‖∑_i √(x_i) C_{iik}‖² ≤ 6 ∑ x_i ‖C_{ijk}‖²`. -/
theorem normSq_trace_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {C : Fin 7 → Fin 7 → Fin 7 → 𝓗}
    (hsymm : ∀ i j k, C i j k = C k j i) (htr : ∀ j, ∑ i, C i j i = 0) :
    ∑ k, ‖∑ i, √(x i) • C i i k‖ ^ 2 ≤ 6 * ∑ i, ∑ j, ∑ k, x i * ‖C i j k‖ ^ 2 := by
  set F : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k => x i * ‖C i j k‖ ^ 2 with hF_def
  have hFnn : ∀ i j k, 0 ≤ F i j k := fun i j k => mul_nonneg (hx i) (sq_nonneg _)
  have hperk : ∀ k, ‖∑ i, √(x i) • C i i k‖ ^ 2
      ≤ 6 * (∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i + ∑ i, F i k i) := by
    intro k
    have hsum : ∑ i ∈ univ.erase k, C i k i + C k k k = 0 := by
      rw [Finset.sum_erase_add univ _ (Finset.mem_univ k)]; exact htr k
    have hT : ‖C k k k‖ ≤ ∑ i ∈ univ.erase k, ‖C i k i‖ := by
      have hneg : ∑ i ∈ univ.erase k, C i k i = -C k k k := eq_neg_of_add_eq_zero_left hsum
      rw [← norm_neg (C k k k), ← hneg]; exact norm_sum_le _ _
    have hA7 := sq_add_sum_le (univ.erase k) (q := √(x k)) (T := ‖C k k k‖)
      (a := fun i => √(x i)) (t := fun i => ‖C i i k‖) (τ := fun i => ‖C i k i‖)
      (norm_nonneg _) (fun i _ => norm_nonneg _) hT
    have htri : ‖∑ i, √(x i) • C i i k‖
        ≤ √(x k) * ‖C k k k‖ + ∑ i ∈ univ.erase k, √(x i) * ‖C i i k‖ := by
      rw [← Finset.sum_erase_add univ _ (Finset.mem_univ k)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), add_comm]
      gcongr
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : ‖∑ i, √(x i) • C i i k‖ ^ 2
        ≤ (√(x k) * ‖C k k k‖ + ∑ i ∈ univ.erase k, √(x i) * ‖C i i k‖) ^ 2 := by
      have hnn : 0 ≤ √(x k) * ‖C k k k‖ + ∑ i ∈ univ.erase k, √(x i) * ‖C i i k‖ :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      nlinarith [htri, norm_nonneg (∑ i, √(x i) • C i i k), hnn]
    have hcard : ((univ.erase k).card : ℝ) = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      norm_num
    have e1 : ∑ i ∈ univ.erase k, (√(x i) ^ 2 + √(x k) ^ 2) * ‖C i i k‖ ^ 2
        = ∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hF_def]
      rw [Real.sq_sqrt (hx i), Real.sq_sqrt (hx k), hsymm i i k]; ring
    have e2 : √(x k) ^ 2 * ‖C k k k‖ ^ 2 + ∑ i ∈ univ.erase k, √(x i) ^ 2 * ‖C i k i‖ ^ 2
        = ∑ i, F i k i := by
      rw [← Finset.sum_erase_add univ (fun i => F i k i) (Finset.mem_univ k), add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp only [hF_def]; rw [Real.sq_sqrt (hx i)]
      · simp only [hF_def]; rw [Real.sq_sqrt (hx k)]
    refine hsq.trans (hA7.trans (le_of_eq ?_))
    rw [hcard]
    congr 1
    rw [e1]; linarith [e2]
  calc ∑ k, ‖∑ i, √(x i) • C i i k‖ ^ 2
      ≤ ∑ k, 6 * (∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i + ∑ i, F i k i) :=
        Finset.sum_le_sum fun k _ => hperk k
    _ = 6 * ∑ k, (∑ i ∈ univ.erase k, F i i k + ∑ i ∈ univ.erase k, F k i i + ∑ i, F i k i) := by
        rw [Finset.mul_sum]
    _ ≤ 6 * ∑ i, ∑ j, ∑ k, F i j k :=
        mul_le_mul_of_nonneg_left (sum_three_diagonals_le hFnn) (by norm_num)
    _ = 6 * ∑ i, ∑ j, ∑ k, x i * ‖C i j k‖ ^ 2 := by simp only [hF_def]

end HarmonicMap
