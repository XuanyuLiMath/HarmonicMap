module

public import HarmonicMap.Defs.FiveSphereData
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# The two Gram matrices: `lem:gram` and `eq:reserve`

`main.tex` lines 475–519 and 543–551, as statements about the real numbers of `FiveSphereData`.
-/

@[expose] public section

namespace HarmonicMap

/-- The determinant step of `lem:gram` (`main.tex` lines 505–510): if `β² ≤ a t`, `β² ≤ K T` and
`a + 2 K = N / 2`, then `2 (1 + z)² β² ≤ N (t + (z² / 2) T)`, where `τ = z² / 2`. -/
theorem two_gram_le {z β a t K T N : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (h1 : β ^ 2 ≤ a * t) (h2 : β ^ 2 ≤ K * T) (hN : a + 2 * K = N / 2) :
    2 * (1 + z) ^ 2 * β ^ 2 ≤ N * (t + z ^ 2 / 2 * T) := by
  have h3 : 0 ≤ z ^ 2 * (a * T) / 2 := by positivity
  have h4 : 0 ≤ 2 * (K * t) := by positivity
  have h5 : z ^ 2 * (β ^ 2 * β ^ 2) ≤ z ^ 2 * ((a * t) * (K * T)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
  have h6 : 2 * z * β ^ 2 ≤ z ^ 2 * (a * T) / 2 + 2 * (K * t) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (z ^ 2 * (a * T) / 2 - 2 * (K * t))]
  have h7 : N = 2 * (a + 2 * K) := by linarith
  rw [h7]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg z)]

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ}

theorem rho_nonneg (h : FiveSphereData r ρ η ω y σ a t p g) : 0 ≤ ρ := by
  rw [← h.sum_p]
  exact Finset.sum_nonneg fun i _ => h.p_nonneg i

theorem seven_rho_le (h : FiveSphereData r ρ η ω y σ a t p g) : 7 * ρ ≤ r := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.g_nonneg i
  rw [h.sum_g] at this
  linarith

theorem r_nonneg (h : FiveSphereData r ρ η ω y σ a t p g) : 0 ≤ r := by
  linarith [h.rho_nonneg, h.seven_rho_le]

theorem rho_le_one (h : FiveSphereData r ρ η ω y σ a t p g) : ρ ≤ 1 := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.sigma_nonneg i
  rw [h.sum_sigma] at this
  linarith

theorem omega_nonneg (h : FiveSphereData r ρ η ω y σ a t p g) : 0 ≤ ω := by
  have h1 : 0 ≤ η * ∑ i : Fin 5, σ i.castSucc :=
    mul_nonneg h.eta_nonneg (Finset.sum_nonneg fun i _ => h.sigma_nonneg _)
  have h2 := h.omega_ge
  have h3 := h.eta_nonneg
  by_contra hneg
  rw [not_le] at hneg
  nlinarith [mul_pos (show 0 < 6 * (1 + η) by linarith) (neg_pos.mpr hneg)]

theorem three_r_le (h : FiveSphereData r ρ η ω y σ a t p g) : 3 * r ≤ 5 := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.t_nonneg i
  rw [h.sum_t] at this
  linarith [h.omega_nonneg]

/-- `eq:rootfive` (`main.tex` lines 483–485): the sum of the first Gram matrices over `J`. -/
theorem sq_sum_sqrt_le (h : FiveSphereData r ρ η ω y σ a t p g) (J : Finset (Fin 6)) :
    25 / 36 * (1 + η) * (∑ i ∈ J, √(σ i)) ^ 2 ≤ (∑ i ∈ J, a i) * ∑ i ∈ J, t i := by
  have hη := h.eta_nonneg
  have hC : (0 : ℝ) ≤ 25 / 36 * (1 + η) := by positivity
  have h1 : ∀ i ∈ J, √(25 / 36 * (1 + η)) * √(σ i) ≤ √(a i) * √(t i) := fun i _ => by
    rw [← Real.sqrt_mul hC, ← Real.sqrt_mul (h.a_nonneg i)]
    exact Real.sqrt_le_sqrt (h.gram_jacobi i)
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at h2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq J (fun i => √(a i)) fun i => √(t i)
  simp only [Real.sq_sqrt (h.a_nonneg _), Real.sq_sqrt (h.t_nonneg _)] at h3
  refine le_trans ?_ h3
  have h4 : 0 ≤ √(25 / 36 * (1 + η)) * ∑ i ∈ J, √(σ i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h5 := pow_le_pow_left₀ h4 h2 2
  rwa [mul_pow, Real.sq_sqrt hC] at h5

/-- The lower bound of `lem:gram` for `t_i + τ T_i`, combined with `eq:diagfive`
(`main.tex` lines 505–517), for one index and `τ = z² / 2`. -/
theorem gramCoeff_mul_sigma_ge (h : FiveSphereData r ρ η ω y σ a t p g) (z : ℝ)
    (i : Fin 6) :
    (1 + r) - ((32 + 6 * z ^ 2) * p i + (3 + z ^ 2 / 2) * g i) ≤ gramCoeff z (5 + r) * σ i := by
  have hr := h.r_nonneg
  have hσ := h.sigma_nonneg i
  have hη := h.eta_nonneg
  have ha := h.a_nonneg i
  have ht := h.t_nonneg i
  have hp := h.p_nonneg i
  have hg := h.g_nonneg i
  have hN : (0 : ℝ) < 5 + r := by linarith
  have hT : 0 ≤ 5 / 6 * σ i + 12 * p i + g i := by positivity
  have hβ : 0 ≤ 25 / 36 * (1 + η) * σ i := by positivity
  -- `K_i = N₀ / 4 - a_i / 2 ≥ 0`
  have hK : 0 ≤ (5 + r) / 4 - a i / 2 := by
    have h3 := h.t_le i
    have h4 := h.gram_energy i
    have hTpos : 0 < 5 / 6 * σ i + 12 * p i + g i := by linarith
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos (neg_pos.mpr hneg) hTpos]
  have key := two_gram_le (z := z) (β := √(25 / 36 * (1 + η) * σ i)) (N := 5 + r) ha ht hK hT
    (by rw [Real.sq_sqrt hβ]; exact h.gram_jacobi i)
    (by rw [Real.sq_sqrt hβ]; exact h.gram_energy i) (by ring)
  rw [Real.sq_sqrt hβ] at key
  have h3 := h.t_le i
  have hmono : 2 * (1 + z) ^ 2 * (25 / 36 * σ i)
      ≤ (5 + r) * (t i + z ^ 2 / 2 * (5 / 6 * σ i + 12 * p i + g i)) := by
    refine le_trans ?_ key
    have : 0 ≤ 2 * (1 + z) ^ 2 * (25 / 36 * (η * σ i)) := by positivity
    nlinarith
  have hdiv : 2 * (1 + z) ^ 2 * (25 / 36 * σ i) / (5 + r)
      ≤ t i + z ^ 2 / 2 * (5 / 6 * σ i + 12 * p i + g i) := by
    rw [div_le_iff₀ hN]
    linarith
  have hexp : gramCoeff z (5 + r) * σ i
      = (11 + 5 * (z ^ 2 / 2)) / 6 * σ i - 2 * (1 + z) ^ 2 * (25 / 36 * σ i) / (5 + r) := by
    rw [gramCoeff]
    field_simp
    ring
  rw [hexp]
  nlinarith

/-- `eq:subset` (`main.tex` lines 486–488) with `τ = z² / 2`. -/
theorem gramCoeff_mul_sum_ge (h : FiveSphereData r ρ η ω y σ a t p g) (z : ℝ)
    (J : Finset (Fin 6)) :
    (J.card : ℝ) * (1 + r) - ∑ i ∈ J, ((32 + 6 * z ^ 2) * p i + (3 + z ^ 2 / 2) * g i)
      ≤ gramCoeff z (5 + r) * ∑ i ∈ J, σ i := by
  have := Finset.sum_le_sum fun i (_ : i ∈ J) => h.gramCoeff_mul_sigma_ge z i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
  exact this

/-- `eq:reserve` (`main.tex` lines 543–546): the expense of the last five coordinates. -/
theorem reserve_le (h : FiveSphereData r ρ η ω y σ a t p g) :
    ∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)
      ≤ 2 * r - 1 + 11 * ρ + 11 / 6 * σ 0 - t 0 := by
  have h1 := h.sum_p
  have h2 := h.sum_g
  have h3 := h.t_le 0
  rw [Fin.sum_univ_succ] at h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end FiveSphereData

/-- `A_τ(N)` increases with `N` (`main.tex` line 517). -/
theorem gramCoeff_mono {z N N' : ℝ} (hN : 0 < N) (hNN' : N ≤ N') :
    gramCoeff z N ≤ gramCoeff z N' := by
  unfold gramCoeff
  have : 25 * (1 + z) ^ 2 / (18 * N') ≤ 25 * (1 + z) ^ 2 / (18 * N) := by gcongr
  linarith

/-- `A_τ(N) ≥ 1` for `N ≥ 5` (`main.tex` lines 490 and 516–518). -/
theorem one_le_gramCoeff {z N : ℝ} (hN : 5 ≤ N) : 1 ≤ gramCoeff z N := by
  refine le_trans ?_ (gramCoeff_mono (by norm_num) hN)
  unfold gramCoeff
  nlinarith [sq_nonneg (z - 2)]

end HarmonicMap
