module

public import HarmonicMap.FiveSphere.Gram
public import HarmonicMap.FiveSphere.RootSum
public import HarmonicMap.FiveSphere.Rounding
public import Mathlib.Tactic.IntervalCases

/-!
# The bounds computed by the box test

`main.tex` lines 689–777: for data whose parameters `(r, σ, f / r)` lie in the box, the numbers
computed by `FiveBox.sums`, `FiveSums.massAll`, `FiveSums.massRest` and `FiveBox.loss` bound the
corresponding real quantities.
-/

@[expose] public section

namespace HarmonicMap

/-- The lists `p`, `v` are increasing and bound the partial sums of `σ` from below. -/
structure FiveSums.Below (P : FiveSums) (σ : Fin 6 → ℝ) : Prop where
  /-- bound for the first entry -/
  p1 : (P.p1 : ℝ) ≤ boxUnit * σ 0
  /-- bound for the first two entries -/
  p2 : (P.p2 : ℝ) ≤ boxUnit * (σ 0 + σ 1)
  /-- bound for the first three entries -/
  p3 : (P.p3 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2)
  /-- bound for the first four entries -/
  p4 : (P.p4 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3)
  /-- bound for the first five entries -/
  p5 : (P.p5 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4)
  /-- bound for all entries -/
  p6 : (P.p6 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5)
  /-- the list `p` increases -/
  p_mono : P.p1 ≤ P.p2 ∧ P.p2 ≤ P.p3 ∧ P.p3 ≤ P.p4 ∧ P.p4 ≤ P.p5 ∧ P.p5 ≤ P.p6
  /-- bound for the second entry -/
  v1 : (P.v1 : ℝ) ≤ boxUnit * σ 1
  /-- bound for entries two and three -/
  v2 : (P.v2 : ℝ) ≤ boxUnit * (σ 1 + σ 2)
  /-- bound for entries two to four -/
  v3 : (P.v3 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3)
  /-- bound for entries two to five -/
  v4 : (P.v4 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4)
  /-- bound for entries two to six -/
  v5 : (P.v5 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4 + σ 5)
  /-- the list `v` increases -/
  v_mono : P.v1 ≤ P.v2 ∧ P.v2 ≤ P.v3 ∧ P.v3 ≤ P.v4 ∧ P.v4 ≤ P.v5

/-- One step of a list of the test: `rootLo (n' - n)` is at most the root of the increment. -/
theorem rootLo_sub_le {n n' : ℕ} (hn : n ≤ n') :
    (rootLo (n' - n) : ℝ) ≤ boxUnit * √((n' : ℝ) / boxUnit - n / boxUnit) := by
  have hu := boxUnit_pos
  refine (rootLo_le _).trans (le_of_eq ?_)
  rw [Nat.cast_sub hn, ← sub_div]
  have : ((n' : ℝ) - n) * boxUnit = boxUnit ^ 2 * ((n' - n) / boxUnit) := by
    field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]

/-- `massOf` is at most `(25 / 36) S²` in units `1 / boxUnit`. -/
theorem massOf_le {n : ℕ} {S : ℝ} (hn : (n : ℝ) ≤ boxUnit * S) :
    (massOf n : ℝ) ≤ boxUnit * (25 / 36 * S ^ 2) := by
  have hu := boxUnit_pos
  refine (natDiv_le_div _ _).trans ?_
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_self_le_mul_self (Nat.cast_nonneg n) hn
  nlinarith

/-- `rootHi` bounds a square root from above, in units `1 / boxUnit`. -/
theorem sqrt_le_rootHi {n : ℕ} {z : ℝ} (hn : boxUnit * z ≤ n) : boxUnit * √z ≤ rootHi n := by
  have hu := boxUnit_pos
  refine le_trans ?_ (le_rootHi n)
  have h1 : (boxUnit : ℝ) * √z = √(boxUnit ^ 2 * z) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]
  rw [h1]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ} {X : FiveBox} {s : ℕ}

/-- `R ≤ ρ` (`main.tex` line 696). -/
theorem rhoLo_le (h : FiveSphereData r ρ η ω y σ a t p g) (hX : X.Mem r (σ 0) (r - 7 * ρ)) :
    (X.rhoLo : ℝ) ≤ boxUnit * ρ := by
  have hu := boxUnit_pos
  have hr := h.r_nonneg
  refine (natDiv_le_div _ _).trans ?_
  push_cast
  rw [div_le_iff₀ (by positivity)]
  rcases le_total X.k boxUnit with hk | hk
  · rw [Nat.cast_sub hk]
    have h1 : (0 : ℝ) ≤ boxUnit - X.k := by
      rw [sub_nonneg]
      exact_mod_cast hk
    have h2 := mul_le_mul_of_nonneg_right hX.a_le h1
    have h3 := mul_le_mul_of_nonneg_left hX.le_k hu.le
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hk, Nat.cast_zero, mul_zero]
    have := h.rho_nonneg
    positivity

/-- `f ≤ F_*` (`main.tex` line 696). -/
theorem le_fHi (h : FiveSphereData r ρ η ω y σ a t p g) (hX : X.Mem r (σ 0) (r - 7 * ρ)) :
    boxUnit * (r - 7 * ρ) ≤ X.fHi := by
  have hu := boxUnit_pos
  have hr := h.r_nonneg
  refine le_trans ?_ (div_le_ceilDiv _ (by unfold boxUnit; norm_num))
  rw [le_div_iff₀ hu]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hX.le_k hu.le
  have h2 := mul_le_mul_of_nonneg_right hX.le_b (Nat.cast_nonneg (α := ℝ) X.k)
  nlinarith

/-- `ρ ≤ r (1 - j) / 7 ≤ S` at the right end of the `r`-interval. -/
theorem rho_le_rhoHi (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) : boxUnit * ρ ≤ X.rhoHi X.b := by
  have hu := boxUnit_pos
  have hjr := hX.j_le
  have hρ0 := h.rho_nonneg
  have hj : X.j ≤ boxUnit := by
    have : (X.j : ℝ) ≤ boxUnit := by nlinarith
    exact_mod_cast this
  refine le_trans ?_ (div_le_ceilDiv _ (by unfold boxUnit; norm_num))
  rw [Nat.cast_mul, Nat.cast_sub hj]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have h1 : (0 : ℝ) ≤ boxUnit - X.j := by
    rw [sub_nonneg]
    exact_mod_cast hj
  have h2 := mul_le_mul_of_nonneg_right hX.le_b h1
  have h3 := mul_le_mul_of_nonneg_left hjr hu.le
  nlinarith

/-- `M₀` is at most its bound at the right end of the `r`-interval (`main.tex` lines 707–709). -/
theorem reserve_le_box (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    boxUnit * (∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ))
      ≤ (X.reserve X.b : ℝ) - (boxUnit + s) := by
  have hu := boxUnit_pos
  have h1 := mul_le_mul_of_nonneg_left h.reserve_le hu.le
  have h2 := h.rho_le_rhoHi hr hX
  have h3 := div_le_ceilDiv (11 * X.u) (y := 6) (by norm_num)
  have h4 := hX.le_u
  have h5 := hX.le_b
  unfold FiveBox.reserve
  push_cast at h3 ⊢
  linarith

/-- The rows with the total expense bound `σ_1 + ⋯ + σ_i` (`main.tex` lines 713–728). -/
theorem totalRow_le (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) {i : ℕ} (hi : i ≤ 6) :
    (X.totalRow i : ℝ) ≤ boxUnit * ∑ j : Fin 6 with j.val < i, σ j := by
  have hu := boxUnit_pos
  have hN : boxUnit * (5 + r) ≤ ((5 * boxUnit + X.b : ℕ) : ℝ) := by
    push_cast
    linarith [hX.le_b]
  obtain ⟨c0, c1, c2, c3⟩ := gramCoeff_le_boxCoeff (by linarith : (0 : ℝ) < 5 + r) hN
  have hS : 0 ≤ ∑ j : Fin 6 with j.val < i, σ j := Finset.sum_nonneg fun j _ => h.sigma_nonneg j
  have hcard : (Finset.univ.filter fun j : Fin 6 => j.val < i).card = i := by
    interval_cases i <;> rfl
  -- `j ≤ boxUnit`
  have hjr := hX.j_le
  have hρ0 := h.rho_nonneg
  have hj : X.j ≤ boxUnit := by
    have : (X.j : ℝ) ≤ boxUnit := by nlinarith
    exact_mod_cast this
  -- `κ₀ = (1 - j) / 7`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (boxUnit - X.j) / (7 * boxUnit) := ⟨_, rfl⟩
  have hκρ : ρ ≤ κ * r := by
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hhi : ∀ x : ℕ, κ * x ≤ (X.rhoHi x : ℝ) := by
    intro x
    refine le_trans (le_of_eq ?_) (div_le_ceilDiv (x * (boxUnit - X.j)) (y := 7 * boxUnit)
      (by unfold boxUnit; omega))
    rw [hκ]
    push_cast [Nat.cast_sub hj]
    ring
  have key : ∀ (z : ℝ) (R : FiveRow), boxUnit * gramCoeff z (5 + r) ≤ R.c →
      ((3 + z ^ 2 / 2) + (11 + 5 * (z ^ 2 / 2)) * κ) * X.a + 0 ≤ R.da →
      ((3 + z ^ 2 / 2) + (11 + 5 * (z ^ 2 / 2)) * κ) * X.b + 0 ≤ R.db →
      (R.bound X i : ℝ) ≤ boxUnit * ∑ j : Fin 6 with j.val < i, σ j := by
    intro z R hc hda hdb
    refine FiveRow.bound_le hX.a_le hX.le_b
      (lt_of_lt_of_le one_pos (one_le_gramCoeff (z := z) (by linarith))) hS hc hda hdb ?_
    have h1 := h.gramCoeff_mul_sum_ge z (Finset.univ.filter fun j : Fin 6 => j.val < i)
    rw [hcard] at h1
    have h2 : ∑ j : Fin 6 with j.val < i, ((32 + 6 * z ^ 2) * p j + (3 + z ^ 2 / 2) * g j)
        ≤ (3 + z ^ 2 / 2) * r + (11 + 5 * (z ^ 2 / 2)) * ρ := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun j => ?_).trans (le_of_eq ?_)
      · have := h.p_nonneg j
        have := h.g_nonneg j
        positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_p, h.sum_g]
        ring
    have h3 : (11 + 5 * (z ^ 2 / 2)) * ρ ≤ (11 + 5 * (z ^ 2 / 2)) * (κ * r) :=
      mul_le_mul_of_nonneg_left hκρ (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (show (i : ℝ) * (1 + r)
      - ((3 + z ^ 2 / 2) * r + (11 + 5 * (z ^ 2 / 2)) * (κ * r))
        ≤ gramCoeff z (5 + r) * ∑ j : Fin 6 with j.val < i, σ j by linarith) hu.le
    linarith
  have hA := hhi X.a
  have hB := hhi X.b
  unfold FiveBox.totalRow rowMax
  simp only [Nat.cast_max]
  refine max_le (max_le (key 0 _ c0 ?_ ?_) (key 1 _ c1 ?_ ?_))
    (max_le (key (3 / 2) _ c2 ?_ ?_) (key 2 _ c3 ?_ ?_))
  · push_cast; linarith
  · push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ two_pos); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ two_pos); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

/-- The rows with the expense `M₀` bound `σ_2 + ⋯ + σ_{i+1}` (`main.tex` lines 718–728). -/
theorem restRow_le (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) {i : ℕ} (hi : i ≤ 5) :
    (X.restRow s i : ℝ) ≤ boxUnit * ∑ j : Fin 5 with j.val < i, σ j.succ := by
  have hu := boxUnit_pos
  have hN : boxUnit * (5 + r) ≤ ((5 * boxUnit + X.b : ℕ) : ℝ) := by
    push_cast
    linarith [hX.le_b]
  obtain ⟨c0, c1, c2, c3⟩ := gramCoeff_le_boxCoeff (by linarith : (0 : ℝ) < 5 + r) hN
  have hS : 0 ≤ ∑ j : Fin 5 with j.val < i, σ j.succ :=
    Finset.sum_nonneg fun j _ => h.sigma_nonneg j.succ
  have hcard : (Finset.univ.filter fun j : Fin 5 => j.val < i).card = i := by
    interval_cases i <;> rfl
  have hjr := hX.j_le
  have hρ0 := h.rho_nonneg
  have hj : X.j ≤ boxUnit := by
    have : (X.j : ℝ) ≤ boxUnit := by nlinarith
    exact_mod_cast this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (boxUnit - X.j) / (7 * boxUnit) := ⟨_, rfl⟩
  have hκρ : ρ ≤ κ * r := by
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hhi : ∀ x : ℕ, κ * x ≤ (X.rhoHi x : ℝ) := by
    intro x
    refine le_trans (le_of_eq ?_) (div_le_ceilDiv (x * (boxUnit - X.j)) (y := 7 * boxUnit)
      (by unfold boxUnit; omega))
    rw [hκ]
    push_cast [Nat.cast_sub hj]
    ring
  -- `M₀(r) = (2 + 11 κ) r + μ` with `μ = 11 u / 6 - 1 - t₁`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 11 / 6 * X.u - boxUnit - s := ⟨_, rfl⟩
  have hM : ∀ x : ℕ, (2 + 11 * κ) * x + μ ≤ ((X.reserve x - (boxUnit + s) : ℕ) : ℝ) := by
    intro x
    refine le_trans ?_ (sub_le_natSub _ _)
    have h3 := div_le_ceilDiv (11 * X.u) (y := 6) (by norm_num)
    have h4 := hhi x
    unfold FiveBox.reserve
    rw [hμ]
    push_cast at h3 ⊢
    linarith
  have hres : boxUnit * (∑ j : Fin 5, (32 * p j.succ + 3 * g j.succ))
      ≤ (2 + 11 * κ) * (boxUnit * r) + μ := by
    have h1 := mul_le_mul_of_nonneg_left h.reserve_le hu.le
    have h2 := mul_le_mul_of_nonneg_left hκρ hu.le
    have h4 := hX.le_u
    rw [hμ]
    linarith
  have key : ∀ (z : ℝ) (R : FiveRow), boxUnit * gramCoeff z (5 + r) ≤ R.c →
      ((1 + 3 * z ^ 2 / 16) * (2 + 11 * κ)) * X.a + (1 + 3 * z ^ 2 / 16) * μ ≤ R.da →
      ((1 + 3 * z ^ 2 / 16) * (2 + 11 * κ)) * X.b + (1 + 3 * z ^ 2 / 16) * μ ≤ R.db →
      (R.bound X i : ℝ) ≤ boxUnit * ∑ j : Fin 5 with j.val < i, σ j.succ := by
    intro z R hc hda hdb
    refine FiveRow.bound_le hX.a_le hX.le_b
      (lt_of_lt_of_le one_pos (one_le_gramCoeff (z := z) (by linarith))) hS hc hda hdb ?_
    have h1 := h.gramCoeff_mul_sum_ge z
      ((Finset.univ.filter fun j : Fin 5 => j.val < i).map (Fin.succEmb 5))
    rw [Finset.card_map, hcard, Finset.sum_map, Finset.sum_map] at h1
    simp only [Fin.coe_succEmb] at h1
    have h2 : ∑ j : Fin 5 with j.val < i, ((32 + 6 * z ^ 2) * p j.succ + (3 + z ^ 2 / 2) * g j.succ)
        ≤ (1 + 3 * z ^ 2 / 16) * ∑ j : Fin 5, (32 * p j.succ + 3 * g j.succ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_univ_sum_of_nonneg fun j => ?_).trans
        (Finset.sum_le_sum fun j _ => ?_)
      · have := h.p_nonneg j.succ
        have := h.g_nonneg j.succ
        positivity
      · have := mul_nonneg (sq_nonneg z) (h.g_nonneg j.succ)
        nlinarith
    have h3 := mul_le_mul_of_nonneg_left hres (show (0 : ℝ) ≤ 1 + 3 * z ^ 2 / 16 by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 hu.le
    have h5 := mul_le_mul_of_nonneg_left h2 hu.le
    linarith
  have hA := hM X.a
  have hB := hM X.b
  unfold FiveBox.restRow rowMax
  simp only [Nat.cast_max]
  refine max_le (max_le (key 0 _ c0 ?_ ?_) (key 1 _ c1 ?_ ?_))
    (max_le (key (3 / 2) _ c2 ?_ ?_) (key 2 _ c3 ?_ ?_))
  · linarith
  · linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith
  · refine le_trans ?_ (div_le_ceilDiv _ (by norm_num)); push_cast; linarith

/-- The two lists of the test bound the partial sums (`main.tex` lines 724–728). -/
theorem sums_below (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    (X.sums s).Below σ := by
  have hu := boxUnit_pos
  have m1 : σ 0 ≤ σ 1 := h.sigma_mono (by decide)
  have m2 : σ 1 ≤ σ 2 := h.sigma_mono (by decide)
  have m3 : σ 2 ≤ σ 3 := h.sigma_mono (by decide)
  have m4 : σ 3 ≤ σ 4 := h.sigma_mono (by decide)
  have m5 : σ 4 ≤ σ 5 := h.sigma_mono (by decide)
  have hσ := h.sigma_nonneg
  have hl := hX.l_le
  have huu := hX.le_u
  have hsum := h.sum_sigma
  rw [Fin.sum_univ_six] at hsum
  have hρ := h.rho_le_rhoHi hr hX
  -- `boxUnit σ_i` as real numbers
  have k1 := mul_le_mul_of_nonneg_left m1 hu.le
  have k2 := mul_le_mul_of_nonneg_left m2 hu.le
  have k3 := mul_le_mul_of_nonneg_left m3 hu.le
  have k4 := mul_le_mul_of_nonneg_left m4 hu.le
  have k5 := mul_le_mul_of_nonneg_left m5 hu.le
  have n0 := mul_nonneg hu.le (hσ 0)
  -- the rows
  have T1 := h.totalRow_le hr hX (i := 1) (by norm_num)
  have T2 := h.totalRow_le hr hX (i := 2) (by norm_num)
  have T3 := h.totalRow_le hr hX (i := 3) (by norm_num)
  have T4 := h.totalRow_le hr hX (i := 4) (by norm_num)
  have T5 := h.totalRow_le hr hX (i := 5) (by norm_num)
  have T6 := h.totalRow_le hr hX (i := 6) (by norm_num)
  have R1 := h.restRow_le hr hX hs (i := 1) (by norm_num)
  have R2 := h.restRow_le hr hX hs (i := 2) (by norm_num)
  have R3 := h.restRow_le hr hX hs (i := 3) (by norm_num)
  have R4 := h.restRow_le hr hX hs (i := 4) (by norm_num)
  have R5 := h.restRow_le hr hX hs (i := 5) (by norm_num)
  rw [show (∑ j : Fin 6 with j.val < 1, σ j) = σ 0 by
    simp [Finset.sum_filter]] at T1
  rw [show (∑ j : Fin 6 with j.val < 2, σ j) = σ 0 + σ 1 by
    simp [Finset.sum_filter, Fin.sum_univ_six]] at T2
  rw [show (∑ j : Fin 6 with j.val < 3, σ j) = σ 0 + σ 1 + σ 2 by
    simp [Finset.sum_filter, Fin.sum_univ_six]] at T3
  rw [show (∑ j : Fin 6 with j.val < 4, σ j) = σ 0 + σ 1 + σ 2 + σ 3 by
    simp [Finset.sum_filter, Fin.sum_univ_six]] at T4
  rw [show (∑ j : Fin 6 with j.val < 5, σ j) = σ 0 + σ 1 + σ 2 + σ 3 + σ 4 by
    simp [Finset.sum_filter, Fin.sum_univ_six]] at T5
  rw [show (∑ j : Fin 6 with j.val < 6, σ j) = σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5 by
    simp [Fin.sum_univ_six]] at T6
  rw [show (∑ j : Fin 5 with j.val < 1, σ j.succ) = σ 1 by
    simp [Finset.sum_filter]] at R1
  rw [show (∑ j : Fin 5 with j.val < 2, σ j.succ) = σ 1 + σ 2 by
    simp [Finset.sum_filter, Fin.sum_univ_five]] at R2
  rw [show (∑ j : Fin 5 with j.val < 3, σ j.succ) = σ 1 + σ 2 + σ 3 by
    simp [Finset.sum_filter, Fin.sum_univ_five]] at R3
  rw [show (∑ j : Fin 5 with j.val < 4, σ j.succ) = σ 1 + σ 2 + σ 3 + σ 4 by
    simp [Finset.sum_filter, Fin.sum_univ_five]] at R4
  rw [show (∑ j : Fin 5 with j.val < 5, σ j.succ) = σ 1 + σ 2 + σ 3 + σ 4 + σ 5 by
    simp [Fin.sum_univ_five]] at R5
  have hq6 : ((6 * (boxUnit - X.rhoHi X.b) : ℕ) : ℝ)
      ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5) := by
    rw [Nat.cast_mul]
    have h1 : ((boxUnit - X.rhoHi X.b : ℕ) : ℝ) ≤ boxUnit * (1 - ρ) :=
      natSub_le (mul_nonneg hu.le (by linarith [h.rho_le_one])) (by linarith)
    rw [hsum]
    push_cast
    linarith
  unfold FiveBox.sums
  dsimp only
  generalize X.totalRow 1 = t1 at T1 ⊢
  generalize X.totalRow 2 = t2 at T2 ⊢
  generalize X.totalRow 3 = t3 at T3 ⊢
  generalize X.totalRow 4 = t4 at T4 ⊢
  generalize X.totalRow 5 = t5 at T5 ⊢
  generalize X.totalRow 6 = t6 at T6 ⊢
  generalize X.restRow s 1 = r1 at R1 ⊢
  generalize X.restRow s 2 = r2 at R2 ⊢
  generalize X.restRow s 3 = r3 at R3 ⊢
  generalize X.restRow s 4 = r4 at R4 ⊢
  generalize X.restRow s 5 = r5 at R5 ⊢
  generalize 6 * (boxUnit - X.rhoHi X.b) = w6 at hq6 ⊢
  have P1 : ((max X.l t1 : ℕ) : ℝ) ≤ boxUnit * σ 0 := by
    rw [Nat.cast_max]; exact max_le hl T1
  have Q2 : ((max (2 * X.l) t2 : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1) := by
    rw [Nat.cast_max]; exact max_le (by push_cast; linarith) T2
  have Q3 : ((max (3 * X.l) t3 : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2) := by
    rw [Nat.cast_max]; exact max_le (by push_cast; linarith) T3
  have Q4 : ((max (4 * X.l) t4 : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3) := by
    rw [Nat.cast_max]; exact max_le (by push_cast; linarith) T4
  have Q5 : ((max (5 * X.l) t5 : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4) := by
    rw [Nat.cast_max]; exact max_le (by push_cast; linarith) T5
  have Q6 : ((max w6 t6 : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5) := by
    rw [Nat.cast_max]; exact max_le hq6 T6
  generalize max X.l t1 = p1 at P1 ⊢
  generalize max (2 * X.l) t2 = q2 at Q2 ⊢
  generalize max (3 * X.l) t3 = q3 at Q3 ⊢
  generalize max (4 * X.l) t4 = q4 at Q4 ⊢
  generalize max (5 * X.l) t5 = q5 at Q5 ⊢
  generalize max w6 t6 = q6 at Q6 ⊢
  have V1 : ((max (max X.l (q2 - X.u)) r1 : ℕ) : ℝ) ≤ boxUnit * σ 1 := by
    simp only [Nat.cast_max]
    exact max_le (max_le (by linarith) (natSub_le (by linarith) (by linarith))) R1
  generalize max (max X.l (q2 - X.u)) r1 = v1 at V1 ⊢
  have V2 : ((max v1 (max (max (2 * X.l) (q3 - X.u)) r2) : ℕ) : ℝ) ≤ boxUnit * (σ 1 + σ 2) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le (max_le (by push_cast; linarith)
      (natSub_le (by linarith) (by linarith))) R2)
  have V2' : v1 ≤ max v1 (max (max (2 * X.l) (q3 - X.u)) r2) := le_max_left _ _
  generalize max v1 (max (max (2 * X.l) (q3 - X.u)) r2) = v2 at V2 V2' ⊢
  have V3 : ((max v2 (max (max (3 * X.l) (q4 - X.u)) r3) : ℕ) : ℝ)
      ≤ boxUnit * (σ 1 + σ 2 + σ 3) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le (max_le (by push_cast; linarith)
      (natSub_le (by linarith) (by linarith))) R3)
  have V3' : v2 ≤ max v2 (max (max (3 * X.l) (q4 - X.u)) r3) := le_max_left _ _
  generalize max v2 (max (max (3 * X.l) (q4 - X.u)) r3) = v3 at V3 V3' ⊢
  have V4 : ((max v3 (max (max (4 * X.l) (q5 - X.u)) r4) : ℕ) : ℝ)
      ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le (max_le (by push_cast; linarith)
      (natSub_le (by linarith) (by linarith))) R4)
  have V4' : v3 ≤ max v3 (max (max (4 * X.l) (q5 - X.u)) r4) := le_max_left _ _
  generalize max v3 (max (max (4 * X.l) (q5 - X.u)) r4) = v4 at V4 V4' ⊢
  have V5 : ((max v4 (max (max (5 * X.l) (q6 - X.u)) r5) : ℕ) : ℝ)
      ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4 + σ 5) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le (max_le (by push_cast; linarith)
      (natSub_le (by linarith) (by linarith))) R5)
  have V5' : v4 ≤ max v4 (max (max (5 * X.l) (q6 - X.u)) r5) := le_max_left _ _
  generalize max v4 (max (max (5 * X.l) (q6 - X.u)) r5) = v5 at V5 V5' ⊢
  have P2 : ((max p1 (max q2 (p1 + v1)) : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le Q2 (by push_cast; linarith))
  have P2' : p1 ≤ max p1 (max q2 (p1 + v1)) := le_max_left _ _
  generalize max p1 (max q2 (p1 + v1)) = p2 at P2 P2' ⊢
  have P3 : ((max p2 (max q3 (p1 + v2)) : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le Q3 (by push_cast; linarith))
  have P3' : p2 ≤ max p2 (max q3 (p1 + v2)) := le_max_left _ _
  generalize max p2 (max q3 (p1 + v2)) = p3 at P3 P3' ⊢
  have P4 : ((max p3 (max q4 (p1 + v3)) : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le Q4 (by push_cast; linarith))
  have P4' : p3 ≤ max p3 (max q4 (p1 + v3)) := le_max_left _ _
  generalize max p3 (max q4 (p1 + v3)) = p4 at P4 P4' ⊢
  have P5 : ((max p4 (max q5 (p1 + v4)) : ℕ) : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le Q5 (by push_cast; linarith))
  have P5' : p4 ≤ max p4 (max q5 (p1 + v4)) := le_max_left _ _
  generalize max p4 (max q5 (p1 + v4)) = p5 at P5 P5' ⊢
  have P6 : ((max p5 (max q6 (p1 + v5)) : ℕ) : ℝ)
      ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5) := by
    simp only [Nat.cast_max]
    exact max_le (by linarith) (max_le Q6 (by push_cast; linarith))
  exact ⟨P1, P2, P3, P4, P5, P6, ⟨P2', P3', P4', P5', le_max_left _ _⟩, V1, V2, V3, V4, V5,
    ⟨V2', V3', V4', V5'⟩⟩

/-- No partial sum exceeds the average bound (`main.tex` lines 729–731). -/
theorem tooLarge_eq_false (h : FiveSphereData r ρ η ω y σ a t p g)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) {P : FiveSums} (hP : P.Below σ) :
    P.tooLarge X.u (boxUnit - X.rhoLo) = false := by
  have hu := boxUnit_pos
  have m1 : σ 0 ≤ σ 1 := h.sigma_mono (by decide)
  have m2 : σ 1 ≤ σ 2 := h.sigma_mono (by decide)
  have m3 : σ 2 ≤ σ 3 := h.sigma_mono (by decide)
  have m4 : σ 3 ≤ σ 4 := h.sigma_mono (by decide)
  have m5 : σ 4 ≤ σ 5 := h.sigma_mono (by decide)
  have hsum := h.sum_sigma
  rw [Fin.sum_univ_six] at hsum
  have he : boxUnit * (1 - ρ) ≤ ((boxUnit - X.rhoLo : ℕ) : ℝ) :=
    le_trans (by linarith [h.rhoLo_le hX]) (sub_le_natSub _ _)
  generalize boxUnit - X.rhoLo = e at he ⊢
  have e2 : ∀ {m n : ℕ}, (n : ℝ) ≤ m → Nat.blt m n = false := by
    intro m n hmn
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq, not_lt]
    exact_mod_cast hmn
  -- the first `i` entries have at most `i` times the average `1 - ρ`
  have a1 := mul_le_mul_of_nonneg_left (show σ 0 ≤ 1 - ρ by linarith) hu.le
  have a2 := mul_le_mul_of_nonneg_left (show σ 0 + σ 1 ≤ 2 * (1 - ρ) by linarith) hu.le
  have a3 := mul_le_mul_of_nonneg_left (show σ 0 + σ 1 + σ 2 ≤ 3 * (1 - ρ) by linarith) hu.le
  have a4 := mul_le_mul_of_nonneg_left
    (show σ 0 + σ 1 + σ 2 + σ 3 ≤ 4 * (1 - ρ) by linarith) hu.le
  have a5 := mul_le_mul_of_nonneg_left
    (show σ 0 + σ 1 + σ 2 + σ 3 + σ 4 ≤ 5 * (1 - ρ) by linarith) hu.le
  have a6 := mul_le_mul_of_nonneg_left
    (show σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5 ≤ 6 * (1 - ρ) by linarith) hu.le
  unfold FiveSums.tooLarge
  rw [e2 (hP.p1.trans hX.le_u), e2 (hP.p1.trans (a1.trans he)),
    e2 (by push_cast; linarith [hP.p2]), e2 (by push_cast; linarith [hP.p3]),
    e2 (by push_cast; linarith [hP.p4]), e2 (by push_cast; linarith [hP.p5]),
    e2 (by push_cast; linarith [hP.p6])]
  rfl

/-- `𝓑(p) ≤ (25 / 36) (∑ √σ_i)²` (`main.tex` lines 669–687). -/
theorem massAll_le (h : FiveSphereData r ρ η ω y σ a t p g) {P : FiveSums} (hP : P.Below σ) :
    (P.massAll : ℝ) ≤ boxUnit * (25 / 36 * (∑ i, √(σ i)) ^ 2) := by
  have hu := boxUnit_pos
  obtain ⟨o1, o2, o3, o4, o5⟩ := hP.p_mono
  refine massOf_le ?_
  -- the sequences of `sum_sqrt_sub_le_sum_sqrt`
  have key := sum_sqrt_sub_le_sum_sqrt (m := 6)
    (z := fun i => if hi : i < 6 then σ ⟨i, hi⟩ else 0)
    (P := fun i => ((![0, P.p1, P.p2, P.p3, P.p4, P.p5, P.p6] : Fin 7 → ℕ) (Fin.ofNat 7 i) : ℝ)
      / boxUnit)
    (fun i hi => by simpa [hi] using h.sigma_nonneg _)
    (fun i j hij hj => by
      simp only [hj, lt_of_le_of_lt hij hj, dite_true]
      exact h.sigma_mono hij)
    (by simp)
    (fun i hi => by
      refine div_le_div_of_nonneg_right ?_ hu.le
      interval_cases i <;> simp [Fin.ofNat] <;> omega)
    (fun i hi => by
      rw [div_le_iff₀' hu]
      interval_cases i
      · simp
      · change (P.p1 : ℝ) ≤ _
        simpa [Finset.sum_range_succ] using hP.p1
      · simpa [Finset.sum_range_succ] using hP.p2
      · simpa [Finset.sum_range_succ] using hP.p3
      · simpa [Finset.sum_range_succ] using hP.p4
      · simpa [Finset.sum_range_succ] using hP.p5
      · simpa [Finset.sum_range_succ] using hP.p6)
  have key2 : √((P.p1 : ℝ) / boxUnit) + √((P.p2 : ℝ) / boxUnit - P.p1 / boxUnit)
      + √((P.p3 : ℝ) / boxUnit - P.p2 / boxUnit) + √((P.p4 : ℝ) / boxUnit - P.p3 / boxUnit)
      + √((P.p5 : ℝ) / boxUnit - P.p4 / boxUnit) + √((P.p6 : ℝ) / boxUnit - P.p5 / boxUnit)
      ≤ ∑ i, √(σ i) := by
    simpa [Finset.sum_range_succ, Fin.sum_univ_six, Fin.ofNat] using key
  have h0 := rootLo_sub_le (Nat.zero_le P.p1)
  rw [Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero] at h0
  have h1 := mul_le_mul_of_nonneg_left key2 hu.le
  push_cast
  linarith [rootLo_sub_le o1, rootLo_sub_le o2, rootLo_sub_le o3, rootLo_sub_le o4,
    rootLo_sub_le o5]

/-- `𝓑(v) ≤ (25 / 36) (∑_{i ≥ 2} √σ_i)²` (`main.tex` lines 669–687). -/
theorem massRest_le (h : FiveSphereData r ρ η ω y σ a t p g) {P : FiveSums} (hP : P.Below σ) :
    (P.massRest : ℝ) ≤ boxUnit * (25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2) := by
  have hu := boxUnit_pos
  obtain ⟨o1, o2, o3, o4⟩ := hP.v_mono
  refine massOf_le ?_
  have key := sum_sqrt_sub_le_sum_sqrt (m := 5)
    (z := fun i => if hi : i < 5 then σ (Fin.succ ⟨i, hi⟩) else 0)
    (P := fun i => ((![0, P.v1, P.v2, P.v3, P.v4, P.v5] : Fin 6 → ℕ) (Fin.ofNat 6 i) : ℝ)
      / boxUnit)
    (fun i hi => by simpa [hi] using h.sigma_nonneg _)
    (fun i j hij hj => by
      simp only [hj, lt_of_le_of_lt hij hj, dite_true]
      exact h.sigma_mono (Fin.succ_le_succ_iff.mpr hij))
    (by simp)
    (fun i hi => by
      refine div_le_div_of_nonneg_right ?_ hu.le
      interval_cases i <;> simp [Fin.ofNat] <;> omega)
    (fun i hi => by
      rw [div_le_iff₀' hu]
      interval_cases i
      · simp
      · change (P.v1 : ℝ) ≤ _
        simpa [Finset.sum_range_succ] using hP.v1
      · simpa [Finset.sum_range_succ] using hP.v2
      · simpa [Finset.sum_range_succ] using hP.v3
      · simpa [Finset.sum_range_succ] using hP.v4
      · simpa [Finset.sum_range_succ] using hP.v5)
  have key2 : √((P.v1 : ℝ) / boxUnit) + √((P.v2 : ℝ) / boxUnit - P.v1 / boxUnit)
      + √((P.v3 : ℝ) / boxUnit - P.v2 / boxUnit) + √((P.v4 : ℝ) / boxUnit - P.v3 / boxUnit)
      + √((P.v5 : ℝ) / boxUnit - P.v4 / boxUnit)
      ≤ ∑ i : Fin 5, √(σ i.succ) := by
    simpa [Finset.sum_range_succ, Fin.sum_univ_five, Fin.ofNat] using key
  have h0 := rootLo_sub_le (Nat.zero_le P.v1)
  rw [Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero] at h0
  have h1 := mul_le_mul_of_nonneg_left key2 hu.le
  push_cast
  linarith [rootLo_sub_le o1, rootLo_sub_le o2, rootLo_sub_le o3, rootLo_sub_le o4]

/-- The quantities subtracted in `eq:momentfive` are at most `loss` (`main.tex` lines 756–760). -/
theorem le_loss (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    boxUnit * (σ 0 + 12 / 5 * (r - 7 * ρ) + √(2 * σ 0 * (r - 7 * ρ))
      + √(252 / 5 * (1 - ρ)
          * min ((r - 7 * ρ) / 9) ((∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) / 59)))
      ≤ X.loss s := by
  have hu := boxUnit_pos
  have hf := h.le_fHi hX
  have hf0 : 0 ≤ r - 7 * ρ := by linarith [h.seven_rho_le]
  have hσ := h.sigma_nonneg 0
  have hres := (h.reserve_le_box hr hX hs).trans
    (le_trans (by push_cast; exact le_rfl) (sub_le_natSub (X.reserve X.b) (boxUnit + s)))
  have hR : boxUnit * (1 - ρ) ≤ ((boxUnit - X.rhoLo : ℕ) : ℝ) :=
    le_trans (by linarith [h.rhoLo_le hX]) (sub_le_natSub _ _)
  have hρ1 : 0 ≤ 1 - ρ := by linarith [h.rho_le_one]
  have hsum0 : 0 ≤ ∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ) :=
    Finset.sum_nonneg fun i _ => by
      have := h.p_nonneg i.succ
      have := h.g_nonneg i.succ
      positivity
  unfold FiveBox.loss
  generalize X.fHi = F at hf ⊢
  generalize X.reserve X.b - (boxUnit + s) = M at hres ⊢
  generalize boxUnit - X.rhoLo = e at hR ⊢
  generalize (∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) = T at hres hsum0 ⊢
  -- the linear term
  have h1 := div_le_ceilDiv (12 * F) (y := 5) (by norm_num)
  -- the first root
  have h2 : boxUnit * √(2 * σ 0 * (r - 7 * ρ)) ≤ rootHi (ceilDiv (2 * X.u * F) boxUnit) := by
    refine sqrt_le_rootHi (le_trans ?_ (div_le_ceilDiv _ (by unfold boxUnit; norm_num)))
    rw [le_div_iff₀ hu]
    have := mul_le_mul hX.le_u hf (by positivity) (Nat.cast_nonneg _)
    push_cast
    nlinarith
  -- the second root
  have h3 : boxUnit * √(252 / 5 * (1 - ρ) * min ((r - 7 * ρ) / 9) (T / 59))
      ≤ rootHi (ceilDiv (252 * e * min (ceilDiv F 9) (ceilDiv M 59)) (5 * boxUnit)) := by
    refine sqrt_le_rootHi (le_trans ?_ (div_le_ceilDiv _ (by unfold boxUnit; norm_num)))
    have h4 : boxUnit * min ((r - 7 * ρ) / 9) (T / 59)
        ≤ ((min (ceilDiv F 9) (ceilDiv M 59) : ℕ) : ℝ) := by
      rw [mul_min_of_nonneg _ _ hu.le, Nat.cast_min]
      refine min_le_min ?_ ?_
      · refine le_trans ?_ (div_le_ceilDiv F (y := 9) (by norm_num))
        rw [← mul_div_assoc]
        push_cast
        linarith
      · refine le_trans ?_ (div_le_ceilDiv M (y := 59) (by norm_num))
        rw [← mul_div_assoc]
        push_cast
        linarith
    have hm0 : 0 ≤ min ((r - 7 * ρ) / 9) (T / 59) := le_min (by positivity) (by positivity)
    generalize min (ceilDiv F 9) (ceilDiv M 59) = m at h4 ⊢
    generalize min ((r - 7 * ρ) / 9) (T / 59) = z at h4 hm0 ⊢
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul hR h4 (by positivity) (Nat.cast_nonneg _)
    nlinarith
  push_cast at h1 ⊢
  linarith [hX.le_u]

end FiveSphereData

end HarmonicMap
