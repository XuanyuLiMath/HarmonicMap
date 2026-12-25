module

public import P2.Work_L0d
public import HarmonicMap.Defs.SixSphere
public import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `spread x ≥ 0`. -/
theorem spread_nonneg' (x : Fin 7 → ℝ) : 0 ≤ spread x := by
  rw [spread]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

/-- `∑ x_k² = 7 (1 + spread x)` when `∑ x_k = 7`. -/
theorem sumSq_eq (hsum : ∑ k, x k = 7) : ∑ k, x k ^ 2 = 7 * (1 + spread x) := by
  have e : ∀ k : Fin 7, (x k - 1) ^ 2 = x k ^ 2 - 2 * x k + 1 := fun k => by ring
  have h : ∑ k, (x k - 1) ^ 2 = (∑ k, x k ^ 2) - 2 * (∑ k, x k) + 7 := by
    calc ∑ k, (x k - 1) ^ 2 = ∑ k, (x k ^ 2 - 2 * x k + 1) := by simp_rw [e]
      _ = (∑ k, x k ^ 2) - 2 * (∑ k, x k) + 7 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.card_univ]
  rw [spread, h, hsum]
  ring

/-- At least three coordinates are positive when `spread x ≤ 1.35` and `∑ x_k = 7`. -/
theorem three_le_card_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    3 ≤ (Finset.univ.filter (fun k => 0 < x k)).card := by
  set P := Finset.univ.filter (fun k => 0 < x k) with hP
  have hsumP : ∑ k ∈ P, x k = 7 := by
    rw [hP, ← hsum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rcases (hx k).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  have hsqP : ∑ k ∈ P, x k ^ 2 ≤ 7 * (1 + spread x) := by
    rw [← sumSq_eq hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k _ _; positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := x)
  rw [hsumP] at hcs
  have hbound : (49:ℝ) ≤ (P.card : ℝ) * (7 * (1 + spread x)) := by
    calc (49:ℝ) = (7:ℝ)^2 := by norm_num
      _ ≤ (P.card : ℝ) * ∑ k ∈ P, x k ^ 2 := hcs
      _ ≤ (P.card : ℝ) * (7 * (1 + spread x)) :=
          mul_le_mul_of_nonneg_left hsqP (Nat.cast_nonneg _)
  have hsp : (0:ℝ) ≤ spread x := spread_nonneg' x
  have : (49:ℝ) ≤ (P.card : ℝ) * (7 * (1 + 1.35)) := by
    refine le_trans hbound (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    nlinarith [hd]
  have hcard : (49:ℝ) ≤ (P.card : ℝ) * 16.45 := by linarith [this]
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (P.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
  nlinarith [hcard, h2]

/-- A positive lower bound on the product `∏ (1 + x_k t)`: there is `δ > 0` with
`(1 + δ t)^3 ≤ ∏_k (1 + x_k t)` for all `t ≥ 0`. -/
theorem exists_prodKernel_ge (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → (1 + δ * t) ^ 3 ≤ prodKernel x t := by
  have hcard := three_le_card_pos hx hsum hd
  set P := Finset.univ.filter (fun k => 0 < x k) with hP
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨P.inf' hPne x, ?_, fun t ht => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  · set δ := P.inf' hPne x with hδ
    have hδpos : 0 < δ := by
      rw [hδ, Finset.lt_inf'_iff]; intro k hk; exact (Finset.mem_filter.mp hk).2
    have hδt : 0 ≤ δ * t := mul_nonneg hδpos.le ht
    have h1 : ∀ k ∈ P, 1 + δ * t ≤ 1 + x k * t := by
      intro k hk
      have : δ ≤ x k := Finset.inf'_le _ hk
      nlinarith [this, ht]
    calc (1 + δ * t) ^ 3 ≤ (1 + δ * t) ^ P.card :=
          pow_le_pow_right₀ (by linarith) hcard
      _ = ∏ _k ∈ P, (1 + δ * t) := by rw [Finset.prod_const]
      _ ≤ ∏ k ∈ P, (1 + x k * t) :=
          Finset.prod_le_prod₀ (fun k _ => by linarith) h1
      _ ≤ ∏ k, (1 + x k * t) := by
          rw [← Finset.prod_mul_prod_compl P (fun k => 1 + x k * t)]
          refine le_mul_of_one_le_right (Finset.prod_nonneg fun k _ => ?_)
            (Finset.one_le_prod₀ fun k _ => ?_)
          · nlinarith [mul_nonneg (hx k) ht]
          · nlinarith [mul_nonneg (hx k) ht]
      _ = prodKernel x t := by rw [prodKernel]

/-- The decay bound `J(t) ≤ (1 + δ t)^{-3/2}` for a suitable `δ > 0`. -/
theorem exists_jKer_decay (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → jKer x t ≤ (1 + δ * t) ^ (-(3:ℝ)/2) := by
  obtain ⟨δ, hδpos, hge⟩ := exists_prodKernel_ge hx hsum hd
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have hδt1 : (0:ℝ) < 1 + δ * t := by nlinarith [mul_nonneg hδpos.le ht]
  have hPge := hge t ht
  have hPpos : (0:ℝ) < prodKernel x t := prodKernel_pos hx ht
  rw [jKer, show (-(3:ℝ)/2) = -((3:ℝ)/2) by ring, Real.rpow_neg hδt1.le]
  rw [inv_le_inv₀ (Real.sqrt_pos.mpr hPpos) (Real.rpow_pos_of_pos hδt1 _)]
  -- (1+δt)^{3/2} ≤ √(prodKernel)
  rw [Real.sqrt_eq_rpow,
    show ((3:ℝ)/2) = (3:ℕ) * (1/2) by norm_num, Real.rpow_mul hδt1.le, Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) hPge (by norm_num)

end HarmonicMap
