module

public import HarmonicMap.FiveSphere.BoxBounds

/-!
# Soundness of the five-sphere box test

`main.tex` lines 733–777 and 799–828: a pass of the test never rejects a box that contains the
parameters of some data, and it returns a valid lower bound for `t₁`. Hence the subdivision cannot
reject every box of a cover of the parameters.
-/

@[expose] public section

namespace HarmonicMap

/-- The last test (`main.tex` lines 761–770), with the actual `K` in place of `K ≥ 8`: if
`36 y + K η ≤ Y` and `W ≤ 24 (89 y / 50 + √(2 η y / 3))`, then `K W (75 W - 89 Y) ≤ 200 Y²` as
soon as `89 Y < 75 W`. -/
theorem le_of_moment_bound {y η K Y W : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hY : 36 * y + K * η ≤ Y) (hW : W ≤ 24 * (89 / 50 * y + √(2 * η * y / 3)))
    (h1 : 89 * Y < 75 * W) : K * W * (75 * W - 89 * Y) ≤ 200 * Y ^ 2 := by
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  by_contra hcon
  rw [not_le] at hcon
  have hW0 : 0 < W := by linarith
  -- `P = (75 W - 89 Y) / 50 > 0`
  have hP : 0 < 75 * W - 89 * Y := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = √(2 * η * y / 3) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
  have hSS : S ^ 2 = 2 * η * y / 3 := by rw [hS, Real.sq_sqrt (by positivity)]
  rw [← hS] at hW
  have hKW : 0 < K * W := by
    by_contra hneg
    have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) hP.le
    nlinarith [sq_nonneg Y]
  obtain ⟨A, hA⟩ : ∃ A, A = (75 * W - 89 * Y) / 50 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = K * W / 24 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  -- `A y + B η ≤ S Y`, while `4 A B > 2 Y² / 3`
  have h2 : A * y + B * η ≤ S * Y := by
    have h3 := mul_le_mul_of_nonneg_right hW hY0
    have h4 := mul_le_mul_of_nonneg_left hY hW0.le
    rw [hA, hB]
    nlinarith
  have h3 : (A * y + B * η) ^ 2 ≤ 2 * η * y / 3 * Y ^ 2 := by
    rw [← hSS, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 0 < 4 * (A * B) - 2 / 3 * Y ^ 2 := by
    have : A * B = K * W * (75 * W - 89 * Y) / 1200 := by
      rw [hA, hB]
      ring
    rw [this]
    linarith
  have h5 : η * y * (4 * (A * B) - 2 / 3 * Y ^ 2) + (A * y - B * η) ^ 2 ≤ 0 := by linarith
  have hηy : 0 ≤ η * y := mul_nonneg hη hy
  have h6 : η * y = 0 := by
    by_contra hne
    have := mul_pos (lt_of_le_of_ne hηy (Ne.symm hne)) h4
    linarith [sq_nonneg (A * y - B * η)]
  have h7 : A * y = B * η := by
    have : (A * y - B * η) ^ 2 ≤ 0 := by rw [h6, zero_mul, zero_add] at h5; exact h5
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    linarith
  have h8 : y = 0 := by
    have : A ^ 2 * y ^ 2 = 0 := by
      calc A ^ 2 * y ^ 2 = (A * y) * (A * y) := by ring
        _ = (A * y) * (B * η) := by rw [← h7]
        _ = A * B * (η * y) := by ring
        _ = 0 := by rw [h6, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact pow_eq_zero_iff two_ne_zero |>.mp h
  have h9 : S = 0 := by
    rw [h8, mul_zero, zero_div] at hSS
    exact pow_eq_zero_iff two_ne_zero |>.mp hSS
  rw [h8, h9] at hW
  linarith

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ} {X : FiveBox} {s : ℕ}

/-- `c ≥ B_* / (N₀ H₀)`, in the form `(1 + η) B_* ≤ N₀ H₀` (`main.tex` lines 733–734). -/
theorem one_add_eta_mul_mass_le (h : FiveSphereData r ρ η ω y σ a t p g) :
    (1 + η) * (25 / 36 * (∑ i, √(σ i)) ^ 2) ≤ (5 + r) * (5 - 3 * r) := by
  have h1 := h.sq_sum_sqrt_le Finset.univ
  rw [h.sum_a, h.sum_t] at h1
  have h2 := h.omega_nonneg
  have h3 := h.r_nonneg
  nlinarith [mul_nonneg (show 0 ≤ 5 + r by linarith) h2]

/-- The last five singular values do not all vanish (`main.tex` lines 709–711). -/
theorem sum_rest_pos (h : FiveSphereData r ρ η ω y σ a t p g) :
    0 < ∑ i : Fin 5, √(σ i.succ) := by
  by_contra hneg
  have h0 : ∑ i : Fin 5, √(σ i.succ) = 0 :=
    le_antisymm (not_lt.mp hneg) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Real.sqrt_nonneg _] at h0
  have h1 : ∀ i : Fin 5, σ i.succ = 0 := fun i => by
    have := h0 i (Finset.mem_univ _)
    rwa [Real.sqrt_eq_zero (h.sigma_nonneg _)] at this
  have h2 : σ 0 ≤ 0 := (h.sigma_mono (Fin.zero_le (Fin.succ 0))).trans (h1 0).le
  have h3 := h.sum_sigma
  rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const_zero] at h3
  linarith [h.seven_rho_le, h.three_r_le]

/-- `eq:rootfive` for the last five coordinates with `eq:totals` (`main.tex` lines 747–752). -/
theorem sum_rest (h : FiveSphereData r ρ η ω y σ a t p g) :
    (1 + η) * (25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2)
      ≤ (5 + r - a 0) * (5 - 3 * r - 16 * ω - t 0) := by
  have h1 := h.sq_sum_sqrt_le (Finset.univ.map (Fin.succEmb 5))
  simp only [Finset.sum_map, Fin.coe_succEmb] at h1
  have h2 := h.sum_a
  have h3 := h.sum_t
  rw [Fin.sum_univ_succ] at h2 h3
  have h4 : ∑ i : Fin 5, a i.succ = 5 + r - a 0 := by linarith
  have h5 : ∑ i : Fin 5, t i.succ = 5 - 3 * r - 16 * ω - t 0 := by linarith
  rw [h4, h5] at h1
  linarith

/-- The two factors in `sum_rest` (`main.tex` line 753). -/
theorem rest_factors_pos (h : FiveSphereData r ρ η ω y σ a t p g) :
    0 ≤ 5 + r - a 0 ∧ 0 < 5 - 3 * r - 16 * ω - t 0 := by
  have h1 := h.sum_rest
  have h2 := h.sum_rest_pos
  have h3 := h.eta_nonneg
  have h4 : 0 ≤ 5 + r - a 0 := by
    have h5 := h.sum_a
    rw [Fin.sum_univ_succ] at h5
    have := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => h.a_nonneg i.succ
    linarith
  refine ⟨h4, ?_⟩
  by_contra hneg
  have h5 : 0 < (1 + η) * (25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2) := by positivity
  have h6 := mul_nonneg h4 (neg_nonneg.mpr (not_lt.mp hneg))
  linarith

/-- **`eq:etaaxis`** (`main.tex` lines 736–754) with arbitrary lower bounds `v ≤ 𝓑(σ_2, …, σ_6)`,
`b ≤ 𝓑(σ_1, …, σ_6)`, `q ≤ σ_1 + ⋯ + σ_5` and upper bounds `D ≥ H₀ - t₁`, `M ≥ N₀ H₀`. -/
theorem eta_axis (h : FiveSphereData r ρ η ω y σ a t p g) {v b q D M : ℝ} (hv0 : 0 ≤ v)
    (hb0 : 0 ≤ b) (hq0 : 0 ≤ q) (hD0 : 0 < D) (hM0 : 0 < M)
    (hv : v ≤ 25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2)
    (hb : b ≤ 25 / 36 * (∑ i, √(σ i)) ^ 2) (hq : q ≤ ∑ i : Fin 5, σ i.castSucc)
    (hD : 5 - 3 * r - t 0 ≤ D) (hM : (5 + r) * (5 - 3 * r) ≤ M) :
    a 0 + v / D * (1 + 16 * b * q / (6 * M * D)) * η ≤ 5 + r - v / D := by
  have hη := h.eta_nonneg
  obtain ⟨hN, hT⟩ := h.rest_factors_pos
  have h1 := h.sum_rest
  -- `(1 + η) b ≤ M`, hence `16 ω ≥ x η D` with `x = 16 b q / (6 M D)`
  have h2 : (1 + η) * b ≤ M :=
    (mul_le_mul_of_nonneg_left hb (by linarith)).trans (h.one_add_eta_mul_mass_le.trans hM)
  have h3 : η * q ≤ 6 * (1 + η) * ω := (mul_le_mul_of_nonneg_left hq hη).trans h.omega_ge
  obtain ⟨x, hx⟩ : ∃ x, x = 16 * b * q / (6 * M * D) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h4 : x * η * D ≤ 16 * ω := by
    have h5 : x * η * D = 16 * b * (η * q) / (6 * M) := by
      rw [hx]
      field_simp
    rw [h5, div_le_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 * b by positivity)
    have h7 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 96 * ω by linarith [h.omega_nonneg])
    nlinarith
  rw [← hx]
  -- `(1 + η) v ≤ (N - a₁) D (1 - x η)`
  have h8 : (1 + η) * v ≤ (5 + r - a 0) * (D * (1 - x * η)) := by
    refine ((mul_le_mul_of_nonneg_left hv (by linarith)).trans h1).trans
      (mul_le_mul_of_nonneg_left ?_ hN)
    nlinarith
  have h9 : 0 < 1 - x * η := by
    have : 0 < D * (1 - x * η) := by nlinarith
    exact (mul_pos_iff_of_pos_left hD0).mp this
  have h10 : v / D * (1 + (1 + x) * η) ≤ 5 + r - a 0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
    have h11 : (1 + (1 + x) * η) * (1 - x * η) ≤ 1 + η := by
      nlinarith [mul_nonneg hx0 hη, mul_nonneg (mul_nonneg hx0 hη) hη,
        mul_nonneg (mul_nonneg hx0 hη) (mul_nonneg hx0 hη)]
    have h12 : v * (1 + (1 + x) * η) * (1 - x * η) ≤ (5 + r - a 0) * D * (1 - x * η) := by
      have := mul_le_mul_of_nonneg_left h11 hv0
      linarith
    exact le_of_mul_le_mul_right h12 h9
  linarith

/-- The improved lower bound for `t₁` (`main.tex` lines 773–777). -/
theorem t_zero_ge (h : FiveSphereData r ρ η ω y σ a t p g) {Y : ℝ} (hY0 : 0 < Y) (hY : a 0 ≤ Y) :
    25 * σ 0 / (36 * Y) ≤ t 0 := by
  have h1 := h.gram_jacobi 0
  have h2 := h.eta_nonneg
  have h3 := mul_le_mul_of_nonneg_right hY (h.t_nonneg 0)
  have h4 := mul_nonneg h2 (h.sigma_nonneg 0)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `H₀ - t₁ > 0` (`main.tex` lines 709–711). -/
theorem t_zero_lt (h : FiveSphereData r ρ η ω y σ a t p g) : t 0 < 5 - 3 * r := by
  linarith [h.rest_factors_pos.2, h.omega_nonneg]

/-- `eq:etaaxis` for the numbers of the test: with `L = V boxUnit / D` and `K` as in
`FiveBox.pass`, `L ≤ N` and `a_1 + K η ≤ Y = N - L`, in units `1 / boxUnit`. -/
theorem eta_axis_box (h : FiveSphereData r ρ η ω y σ a t p g) {V B q D M N : ℕ} (hD0 : 0 < D)
    (hM0 : 0 < M) (hV : (V : ℝ) ≤ boxUnit * (25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2))
    (hB : (B : ℝ) ≤ boxUnit * (25 / 36 * (∑ i, √(σ i)) ^ 2))
    (hq : (q : ℝ) ≤ boxUnit * ∑ i : Fin 5, σ i.castSucc)
    (hD : boxUnit * (5 - 3 * r - t 0) ≤ D)
    (hM : boxUnit ^ 2 * ((5 + r) * (5 - 3 * r)) ≤ M) (hN : boxUnit * (5 + r) ≤ N) :
    V * boxUnit / D ≤ N ∧
      boxUnit * a 0 + ((V * boxUnit / D
          + V * boxUnit / D * (16 * B * q) / (6 * M) * boxUnit / D : ℕ) : ℝ) * η
        ≤ ((N - V * boxUnit / D : ℕ) : ℝ) := by
  have hu := boxUnit_pos
  have hη := h.eta_nonneg
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have haxis := h.eta_axis (v := V / boxUnit) (b := B / boxUnit) (q := q / boxUnit)
    (D := D / boxUnit) (M := M / boxUnit ^ 2) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by rw [div_le_iff₀ hu]; linarith)
    (by rw [div_le_iff₀ hu]; linarith) (by rw [div_le_iff₀ hu]; linarith)
    (by rw [le_div_iff₀ hu]; linarith) (by rw [le_div_iff₀ (by positivity)]; linarith)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = V * boxUnit / D := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 16 * B * q * boxUnit / (6 * M * D) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have haxis' : boxUnit * a 0 + ℓ * (1 + x) * η ≤ boxUnit * (5 + r) - ℓ := by
    have h1 : (V / boxUnit : ℝ) / (D / boxUnit) = ℓ / boxUnit := by
      rw [hℓ]
      field_simp
    have h2 : 16 * (B / boxUnit : ℝ) * (q / boxUnit) / (6 * (M / boxUnit ^ 2) * (D / boxUnit))
        = x := by
      rw [hx]
      field_simp
    rw [h1, h2] at haxis
    have h3 := mul_le_mul_of_nonneg_left haxis hu.le
    have h4 : boxUnit * (a 0 + ℓ / boxUnit * (1 + x) * η) = boxUnit * a 0 + ℓ * (1 + x) * η := by
      field_simp
    have h5 : boxUnit * (5 + r - ℓ / boxUnit) = boxUnit * (5 + r) - ℓ := by
      field_simp
    rwa [h4, h5] at h3
  obtain ⟨L, hL⟩ : ∃ L, L = V * boxUnit / D := ⟨_, rfl⟩
  rw [← hL]
  have hLle : (L : ℝ) ≤ ℓ := by
    rw [hL, hℓ]
    refine (natDiv_le_div _ _).trans (le_of_eq ?_)
    push_cast
    rfl
  have hLN : L ≤ N := by
    have h1 : 0 ≤ boxUnit * a 0 := mul_nonneg hu.le (h.a_nonneg 0)
    have h2 : 0 ≤ ℓ * (1 + x) * η := by positivity
    have : (L : ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨hLN, ?_⟩
  have hKle : ((L + L * (16 * B * q) / (6 * M) * boxUnit / D : ℕ) : ℝ) ≤ ℓ * (1 + x) := by
    have h1 : ((L * (16 * B * q) / (6 * M) * boxUnit / D : ℕ) : ℝ) ≤ ℓ * x := by
      refine (natDiv_le_div _ _).trans ?_
      rw [div_le_iff₀ hD0', Nat.cast_mul]
      have h2 : ((L * (16 * B * q) / (6 * M) : ℕ) : ℝ) ≤ ℓ * (16 * B * q) / (6 * M) := by
        refine (natDiv_le_div _ _).trans ?_
        push_cast
        gcongr
      calc ((L * (16 * B * q) / (6 * M) : ℕ) : ℝ) * boxUnit
          ≤ ℓ * (16 * B * q) / (6 * M) * boxUnit := mul_le_mul_of_nonneg_right h2 hu.le
        _ = ℓ * x * D := by
          rw [hx]
          field_simp
    rw [Nat.cast_add]
    linarith
  have := mul_le_mul_of_nonneg_right hKle hη
  rw [Nat.cast_sub hLN]
  linarith

/-- The last test never succeeds on a box that contains the parameters of some data. -/
theorem last_test_box (h : FiveSphereData r ρ η ω y σ a t p g) {K Y W : ℕ}
    (hY : boxUnit * a 0 + K * η ≤ Y)
    (hW : (W : ℝ) ≤ boxUnit * (24 * (89 / 50 * y + √(2 * η * y / 3))))
    (h1 : 89 * Y < 75 * W) : K * W * (75 * W - 89 * Y) ≤ 200 * Y * Y * boxUnit := by
  have hu := boxUnit_pos
  have h1' : (89 : ℝ) * Y < 75 * W := by exact_mod_cast h1
  have h2 := le_of_moment_bound (y := y) (η := η) (K := K / boxUnit) (Y := Y / boxUnit)
    (W := W / boxUnit) h.y_nonneg h.eta_nonneg (by positivity)
    (by
      rw [le_div_iff₀ hu]
      have h3 := mul_le_mul_of_nonneg_left h.y_le hu.le
      have h4 : (36 * y + K / boxUnit * η) * boxUnit = boxUnit * (36 * y) + K * η := by
        field_simp
      rw [h4]
      linarith)
    (by rw [div_le_iff₀ hu]; linarith)
    (by
      have := div_lt_div_of_pos_right h1' hu
      calc (89 : ℝ) * (Y / boxUnit) = 89 * Y / boxUnit := by ring
        _ < 75 * W / boxUnit := this
        _ = 75 * (W / boxUnit) := by ring)
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ boxUnit ^ 3 by positivity)
  have h4 : (K / boxUnit * (W / boxUnit) * (75 * (W / boxUnit) - 89 * (Y / boxUnit)) : ℝ)
      * boxUnit ^ 3 = K * W * (75 * W - 89 * Y) := by
    field_simp
  have h5 : (200 * (Y / boxUnit) ^ 2 : ℝ) * boxUnit ^ 3 = 200 * Y * Y * boxUnit := by
    field_simp
  rw [h4, h5] at h3
  have h6 : ((K * W * (75 * W - 89 * Y) : ℕ) : ℝ) ≤ ((200 * Y * Y * boxUnit : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h1.le]
    push_cast
    linarith
  exact_mod_cast h6

/-- The left side of `eq:momentfive` is at least `W` (`main.tex` lines 756–770). -/
theorem moment_box (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    ((boxUnit + 6 * X.rhoLo / 25 - X.loss s : ℕ) : ℝ)
      ≤ boxUnit * (24 * (89 / 50 * y + √(2 * η * y / 3))) := by
  have hu := boxUnit_pos
  have hy0 := h.y_nonneg
  have hη := h.eta_nonneg
  have hloss := h.le_loss hr hX hs
  have hRlo := h.rhoLo_le hX
  have hmom := mul_le_mul_of_nonneg_left h.moment hu.le
  refine natSub_le (by positivity) ?_
  have h1 : ((boxUnit + 6 * X.rhoLo / 25 : ℕ) : ℝ) ≤ boxUnit * (1 + 6 / 25 * ρ) := by
    rw [Nat.cast_add]
    have h2 := natDiv_le_div (6 * X.rhoLo) 25
    push_cast at h2 ⊢
    linarith
  linarith

/-- The numbers `H₀`, `N₀ H₀` and `H₀ - t₁` of the test (`main.tex` lines 691–697), in units
`1 / boxUnit`. -/
theorem range_box (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    s < 5 * boxUnit - 3 * X.a ∧
      boxUnit * (5 - 3 * r - t 0) ≤ ((5 * boxUnit - 3 * X.a - s : ℕ) : ℝ) ∧
      boxUnit ^ 2 * ((5 + r) * (5 - 3 * r))
        ≤ (((5 * boxUnit + X.a) * (5 * boxUnit - 3 * X.a) : ℕ) : ℝ) := by
  have hu := boxUnit_pos
  have ha := hX.a_le
  have h1 := mul_le_mul_of_nonneg_left h.three_r_le hu.le
  have h2 := mul_lt_mul_of_pos_left h.t_zero_lt hu
  have h3a : 3 * X.a ≤ 5 * boxUnit := by
    have : (3 : ℝ) * X.a ≤ 5 * boxUnit := by linarith
    exact_mod_cast this
  have hHr : ((5 * boxUnit - 3 * X.a : ℕ) : ℝ) = 5 * boxUnit - 3 * X.a := by
    rw [Nat.cast_sub h3a]
    push_cast
    ring
  have hsH : s < 5 * boxUnit - 3 * X.a := by
    have : (s : ℝ) < ((5 * boxUnit - 3 * X.a : ℕ) : ℝ) := by
      rw [hHr]
      linarith
    exact_mod_cast this
  refine ⟨hsH, ?_, ?_⟩
  · rw [Nat.cast_sub hsH.le, hHr]
    linarith
  · rw [Nat.cast_mul, hHr]
    push_cast
    have ha0 : (0 : ℝ) ≤ X.a := Nat.cast_nonneg _
    have h3 : 0 ≤ (boxUnit * r - X.a) * (10 * boxUnit + 3 * (boxUnit * r) + 3 * X.a) :=
      mul_nonneg (by linarith) (by positivity)
    have h4 : (5 * (boxUnit : ℝ) + X.a) * (5 * boxUnit - 3 * X.a)
        - boxUnit ^ 2 * ((5 + r) * (5 - 3 * r))
        = (boxUnit * r - X.a) * (10 * boxUnit + 3 * (boxUnit * r) + 3 * X.a) := by ring
    linarith

/-- **Soundness of one pass** (`main.tex` lines 703–777). If the parameters of some data lie in the
box `X` and `s` is a lower bound for `t₁`, the pass does not reject `X`, and it returns a lower
bound for `t₁`. -/
theorem pass_sound (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    ∃ s' : ℕ, X.pass s = some s' ∧ (s' : ℝ) ≤ boxUnit * t 0 := by
  have hu := boxUnit_pos
  have hη := h.eta_nonneg
  have hP := h.sums_below hr hX hs
  have hB := h.massAll_le hP
  have hV := h.massRest_le hP
  have hG := h.one_add_eta_mul_mass_le
  have hres := h.reserve_le_box hr hX hs
  have hres0 : 0 ≤ ∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ) :=
    Finset.sum_nonneg fun i _ => by
      have := h.p_nonneg i.succ
      have := h.g_nonneg i.succ
      positivity
  have hb := hX.le_b
  have hW := h.moment_box hr hX hs
  rw [FiveBox.pass]
  generalize X.sums s = P at hP hB hV ⊢
  have hp5 : (P.p5 : ℝ) ≤ boxUnit * ∑ i : Fin 5, σ i.castSucc := by
    refine hP.p5.trans (le_of_eq ?_)
    rw [Fin.sum_univ_five]
    rfl
  have hp1 := hP.p1
  have htl := h.tooLarge_eq_false hX hP
  generalize P.massAll = B at hB ⊢
  generalize P.massRest = V at hV ⊢
  generalize boxUnit + 6 * X.rhoLo / 25 - X.loss s = W at hW ⊢
  obtain ⟨hsH, hD, hM⟩ := h.range_box hr hX hs
  have hNr : boxUnit * (5 + r) ≤ ((5 * boxUnit + X.b : ℕ) : ℝ) := by push_cast; linarith
  generalize 5 * boxUnit + X.b = N at hNr ⊢
  have hM0 : 0 < (5 * boxUnit + X.a) * (5 * boxUnit - 3 * X.a) :=
    Nat.mul_pos (by unfold boxUnit; omega) (by omega)
  have hD0 : 0 < 5 * boxUnit - 3 * X.a - s := by omega
  generalize 5 * boxUnit - 3 * X.a - s = D at hD hD0 ⊢
  generalize 5 * boxUnit - 3 * X.a = H at hM hM0 hsH ⊢
  generalize (5 * boxUnit + X.a) * H = M at hM hM0 ⊢
  obtain ⟨hLN, hY⟩ := h.eta_axis_box hD0 hM0 hV hB hp5 hD hM hNr
  have hlast := h.last_test_box hY hW
  have hBM : B * boxUnit ≤ M := by
    have h1 : 25 / 36 * (∑ i, √(σ i)) ^ 2 ≤ (5 + r) * (5 - 3 * r) := by
      refine le_trans ?_ hG
      nlinarith [sq_nonneg (∑ i, √(σ i))]
    have h2 : (B : ℝ) * boxUnit ≤ M := by
      refine le_trans ?_ hM
      nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
    exact_mod_cast h2
  have hresN : boxUnit + s ≤ X.reserve X.b := by
    have h1 := mul_nonneg hu.le hres0
    have : ((boxUnit + s : ℕ) : ℝ) ≤ X.reserve X.b := by
      push_cast
      linarith
    exact_mod_cast this
  generalize V * boxUnit / D = L at hLN hY hlast ⊢
  generalize L + L * (16 * B * P.p5) / (6 * M) * boxUnit / D = K at hY hlast ⊢
  generalize N - L = Y at hY hlast ⊢
  have e1 : Nat.ble H s = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
    omega
  have e2 : ∀ {m n : ℕ}, n ≤ m → Nat.blt m n = false := by
    intro m n hmn
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq]
    omega
  have e3 : (Nat.blt (89 * Y) (75 * W) &&
      Nat.blt (200 * Y * Y * boxUnit) (K * W * (75 * W - 89 * Y))) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases h1 : 89 * Y < 75 * W
    · exact Or.inr (e2 (hlast h1))
    · exact Or.inl (e2 (not_lt.mp h1))
  rw [e1, e2 hresN, htl, e2 hBM, e2 hLN, e3]
  refine ⟨_, rfl, ?_⟩
  rw [Nat.cast_max]
  refine max_le hs ?_
  rcases Nat.eq_zero_or_pos Y with hY0 | hY0
  · rw [hY0, Nat.mul_zero, Nat.div_zero, Nat.cast_zero]
    exact mul_nonneg hu.le (h.t_nonneg 0)
  · have hY0' : (0 : ℝ) < Y := by exact_mod_cast hY0
    have h1 := h.t_zero_ge (Y := Y / boxUnit) (by positivity) (by
      rw [le_div_iff₀ hu]
      have : 0 ≤ (K : ℝ) * η := by positivity
      linarith)
    refine (natDiv_le_div _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hu.le)
    have h2 : boxUnit * (25 * σ 0 / (36 * (Y / boxUnit))) = 25 * (boxUnit * σ 0) * boxUnit
        / (36 * (Y : ℝ)) := by
      field_simp
    rw [h2]
    push_cast
    gcongr

/-- A box that contains the parameters of some data is not rejected. -/
theorem reject_eq_false (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (n : ℕ) :
    ∀ s : ℕ, (s : ℝ) ≤ boxUnit * t 0 → X.reject n s = false := by
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    obtain ⟨s', hs', hle⟩ := h.pass_sound hr hX hs
    rw [FiveBox.reject, hs']
    exact ih s' hle

end FiveSphereData

/-- The two halves of a box cover it (`main.tex` lines 811–813 and 827). -/
theorem FiveBox.Mem.halves {X : FiveBox} {r σ f : ℝ} (hX : X.Mem r σ f) :
    X.halves.1.Mem r σ f ∨ X.halves.2.Mem r σ f := by
  have key : ∀ (q : Bool) (A B : FiveBox × FiveBox),
      (A.1.Mem r σ f ∨ A.2.Mem r σ f) → (B.1.Mem r σ f ∨ B.2.Mem r σ f) →
      ((bif q then A else B).1.Mem r σ f ∨ (bif q then A else B).2.Mem r σ f) := by
    intro q A B hA hB
    cases q <;> simp [hA, hB]
  unfold FiveBox.halves
  refine key _ _ _ ?_ (key _ _ _ ?_ ?_)
  · rcases le_total (boxUnit * r) (((X.a + X.b) / 2 : ℕ) : ℝ) with hm | hm
    · exact Or.inl { hX with le_b := hm }
    · exact Or.inr { hX with a_le := hm }
  · rcases le_total (boxUnit * σ) (((X.l + X.u) / 2 : ℕ) : ℝ) with hm | hm
    · exact Or.inl { hX with le_u := hm }
    · exact Or.inr { hX with l_le := hm }
  · rcases le_total (boxUnit * f) ((((X.j + X.k) / 2 : ℕ) : ℝ) * r) with hm | hm
    · exact Or.inl { hX with le_k := hm }
    · exact Or.inr { hX with j_le := hm }

/-- **Soundness of the subdivision** (`main.tex` lines 823–828). -/
theorem FiveSphereData.clear_eq_false {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ}
    (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r) (n : ℕ) :
    ∀ X : FiveBox, X.Mem r (σ 0) (r - 7 * ρ) → FiveBox.clear n X = false := by
  induction n with
  | zero => intro X _; rfl
  | succ n ih =>
    intro X hX
    have h0 := h.reject_eq_false hr hX 4 0 (by
      rw [Nat.cast_zero]
      exact mul_nonneg boxUnit_pos.le (h.t_nonneg 0))
    rw [FiveBox.clear, h0, Bool.false_or, Bool.and_eq_false_iff]
    exact hX.halves.imp (ih _) (ih _)

end HarmonicMap
