module

public import HarmonicMap.FiveSphere.Gram

/-!
# The regime near equality

`main.tex` lines 521–538: no data with `0 < r ≤ 1 / 80`.
-/

@[expose] public section

namespace HarmonicMap

/-- `√(1 + y) ≥ 1 + y / 2 - y² / 6` for `|y| ≤ 15 / 160` (`main.tex` line 530). -/
theorem sqrt_ge_quadratic {x : ℝ} (h1 : -(15 / 160) ≤ x - 1) (h2 : x - 1 ≤ 15 / 160) :
    1 + (x - 1) / 2 - (x - 1) ^ 2 / 6 ≤ √x := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x - 1), mul_nonneg (sq_nonneg (x - 1)) (sq_nonneg (x - 1)),
    mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x - 1 + 15 / 160 by linarith),
    mul_nonneg (mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x - 1 + 15 / 160 by linarith))
      (show 0 ≤ 15 / 160 - (x - 1) by linarith)]

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ}

/-- `A_2(5 + r) ≤ 1 + r / 2` (`main.tex` line 524). -/
theorem gramCoeff_two_le {r : ℝ} (hr : 0 ≤ r) : gramCoeff 2 (5 + r) ≤ 1 + r / 2 := by
  unfold gramCoeff
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith

/-- The expense in `eq:subset` at `τ = 2` is at most `56 ρ + 5 f ≤ 8 r` (`main.tex` line 523). -/
theorem expense_two_le (h : FiveSphereData r ρ η ω y σ a t p g) (J : Finset (Fin 6)) :
    ∑ i ∈ J, ((32 + 6 * (2 : ℝ) ^ 2) * p i + (3 + (2 : ℝ) ^ 2 / 2) * g i) ≤ 8 * r := by
  have h1 : ∑ i ∈ J, ((32 + 6 * (2 : ℝ) ^ 2) * p i + (3 + (2 : ℝ) ^ 2 / 2) * g i)
      ≤ ∑ i, ((32 + 6 * (2 : ℝ) ^ 2) * p i + (3 + (2 : ℝ) ^ 2 / 2) * g i) :=
    Finset.sum_le_univ_sum_of_nonneg fun i => by
      have := h.p_nonneg i
      have := h.g_nonneg i
      positivity
  refine h1.trans (le_of_eq_of_le (b := 56 * ρ + 5 * (r - 7 * ρ)) ?_ ?_)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_p, h.sum_g]
    norm_num
  · linarith [h.seven_rho_le]

/-- The smallest singular value near equality: `σ_1 ≥ 1 - 15 r / 2` (`main.tex` line 527). -/
theorem sigma_zero_ge (h : FiveSphereData r ρ η ω y σ a t p g) : 1 - 15 / 2 * r ≤ σ 0 := by
  have hr := h.r_nonneg
  have h1 := h.gramCoeff_mul_sigma_ge 2 0
  have h2 := mul_le_mul_of_nonneg_right (gramCoeff_two_le hr) (h.sigma_nonneg 0)
  have h3 := h.expense_two_le {0}
  rw [Finset.sum_singleton] at h3
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

/-- The largest singular value near equality: `σ_6 ≤ 1 + 11 r / 2` (`main.tex` line 528). -/
theorem sigma_five_le (h : FiveSphereData r ρ η ω y σ a t p g) : σ 5 ≤ 1 + 11 / 2 * r := by
  have hr := h.r_nonneg
  have h1 := h.gramCoeff_mul_sum_ge 2 (Finset.univ.erase 5)
  have h2 := mul_le_mul_of_nonneg_right (gramCoeff_two_le hr)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase (5 : Fin 6)) => h.sigma_nonneg i)
  have h3 := h.expense_two_le (Finset.univ.erase 5)
  have h4 := Finset.sum_erase_add Finset.univ σ (Finset.mem_univ 5)
  rw [h.sum_sigma] at h4
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have h5 := h.rho_nonneg
  push_cast at h1
  set S := ∑ i ∈ Finset.univ.erase (5 : Fin 6), σ i
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

/-- **The regime near equality** (`main.tex` lines 521–538): `r ≤ 1 / 80` forces `r = 0`. -/
theorem r_nonpos_of_le (h : FiveSphereData r ρ η ω y σ a t p g) (hr : r ≤ 1 / 80) : r ≤ 0 := by
  have hr0 := h.r_nonneg
  have h0 := h.sigma_zero_ge
  have h5 := h.sigma_five_le
  have hρ := h.seven_rho_le
  -- every `σ_i` lies in `[1 - 15 r / 2, 1 + 11 r / 2]`
  have hlo : ∀ i, 1 - 15 / 2 * r ≤ σ i := fun i => h0.trans (h.sigma_mono (Fin.zero_le i))
  have hhi : ∀ i, σ i ≤ 1 + 11 / 2 * r := fun i => (h.sigma_mono (Fin.le_last i)).trans h5
  have hterm : ∀ i ∈ Finset.univ, 1 + (σ i - 1) / 2 - (15 / 2 * r) ^ 2 / 6 ≤ √(σ i) := by
    intro i _
    refine le_trans ?_ (sqrt_ge_quadratic (by linarith [hlo i]) (by linarith [hhi i]))
    nlinarith [hlo i, hhi i]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, h.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hroot := h.sq_sum_sqrt_le Finset.univ
  rw [h.sum_a, h.sum_t] at hroot
  have hη := h.eta_nonneg
  have hω := h.omega_nonneg
  set s := ∑ i, √(σ i)
  have hup : s ^ 2 ≤ 36 / 25 * ((5 + r) * (5 - 3 * r)) := by
    nlinarith [mul_nonneg hη (sq_nonneg s), mul_nonneg (show 0 ≤ 5 + r by linarith) hω]
  have hs : s ≤ 6 - 6 / 5 * r := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith
  norm_num at hsum
  by_contra hpos
  rw [not_le] at hpos
  nlinarith

end FiveSphereData

end HarmonicMap
