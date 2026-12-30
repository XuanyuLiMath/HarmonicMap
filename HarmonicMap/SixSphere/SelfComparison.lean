module

public import HarmonicMap.SixSphere.InitialSlots
public import HarmonicMap.Defs.InitialBracket

/-!
# III.1.3: the scalar comparisons in (19)

The weights of II.1.3 allow three slots throughout, including the range where the
third entry of the majorizing vector is zero. Lower bounds on the three pairwise
geometric means give affine lower bounds on the squared sum of roots. After clearing
positive denominators, the two comparisons reduce to polynomial inequalities.
-/

public section

namespace HarmonicMap

/-- Lower bounds for the squared sum of the roots of the three entries in (19).
The break at `r = 1.8` corresponds to the two upper bounds on the mean. -/
private theorem self_root_sum {r p q t L : ℝ} (hr : 1.55 ≤ r) (hu : r ≤ 27 / 8)
    (hp : p = 0.2943 * (6 + r)) (ht : t = 7 - 7 * r / 8) (hq : q = min (0.55 * (6 + r)) t)
    (hL : (r ≤ 1.8 ∧ L = 16.1 - 8.2 * (r - 1.55)) ∨
      (1.8 ≤ r ∧ L = 15.92 - 8.2 * (r - 1.8))) :
    q - p ≤ p ∧ t - q ≤ q - p ∧ L ≤ (√p + √(q - p) + √(t - q)) ^ 2 := by
  have hp0 : 0 ≤ p := by linarith
  have hqp : 0 ≤ q - p := sub_nonneg.mpr (by rw [hq]; exact le_min (by linarith) (by linarith))
  have htq : 0 ≤ t - q := sub_nonneg.mpr (by rw [hq]; exact min_le_right _ _)
  have hsq : (√p + √(q - p) + √(t - q)) ^ 2 =
      t + 2 * √(p * (q - p)) + 2 * √(p * (t - q)) + 2 * √((q - p) * (t - q)) := by
    rw [Real.sqrt_mul hp0, Real.sqrt_mul hp0, Real.sqrt_mul hqp]
    linarith only [Real.sq_sqrt hp0, Real.sq_sqrt hqp, Real.sq_sqrt htq]
  rw [hsq]
  rcases le_total (0.55 * (6 + r)) t with h | h
  · rw [min_eq_left h] at hq
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : 0.2743 * (6 + r) ≤ √(p * (q - p)) := by
      apply Real.le_sqrt_of_sq_le
      rw [hp, hq]
      linarith only [sq_nonneg (6 + r)]
    rcases hL with ⟨_, hL⟩ | ⟨hr', hL⟩
    · have h2 : 1.22 * (t - q) ≤ √(p * (t - q)) := Real.le_sqrt_of_sq_le (by
        linarith only [mul_le_mul_of_nonneg_right (show 1.22 ^ 2 * (t - q) ≤ p by linarith) htq])
      have h3 : 1.13 * (t - q) ≤ √((q - p) * (t - q)) := Real.le_sqrt_of_sq_le (by
        linarith only [mul_le_mul_of_nonneg_right
          (show 1.13 ^ 2 * (t - q) ≤ q - p by linarith) htq])
      linarith
    · have h2 : 1.421 * (t - q) ≤ √(p * (t - q)) := Real.le_sqrt_of_sq_le (by
        linarith only [mul_le_mul_of_nonneg_right (show 1.421 ^ 2 * (t - q) ≤ p by linarith) htq])
      have h3 : 1.325 * (t - q) ≤ √((q - p) * (t - q)) := Real.le_sqrt_of_sq_le (by
        linarith only [mul_le_mul_of_nonneg_right
          (show 1.325 ^ 2 * (t - q) ≤ q - p by linarith) htq])
      linarith
  · rw [min_eq_right h] at hq
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : L = 15.92 - 8.2 * (r - 1.8) := hL.resolve_left (by rintro ⟨_, _⟩; linarith) |>.2
    rw [hq, sub_self, mul_zero, mul_zero, Real.sqrt_zero]
    rcases le_total L t with hlt | hlt
    · linarith [Real.sqrt_nonneg (p * (t - p))]
    have h2 : (L - t) / 2 ≤ √(p * (t - p)) := by
      apply Real.le_sqrt_of_sq_le
      rw [h1, hp, ht]
      have hl : 148 / 57 ≤ r := by linarith
      have hh : r ≤ 3.24 := by linarith
      nlinarith only [hl, hh, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
    linarith

/-- Scale the trace to `t₀` and choose three weights as in II.1.3. -/
theorem self_slot_weights {r L : ℝ} {σ : Fin 7 → ℝ} (hr : 1.55 ≤ r) (hu : r ≤ 27 / 8)
    (hL : (r ≤ 1.8 ∧ L = 16.1 - 8.2 * (r - 1.55)) ∨
      (1.8 ≤ r ∧ L = 15.92 - 8.2 * (r - 1.8)))
    (hσ : Antitone σ) (hσ0 : ∀ i, 0 ≤ σ i) (hs : 7 - 7 * r / 8 ≤ ∑ i, σ i)
    (h1 : σ 0 ≤ 0.2943 * (6 + r)) (h2 : σ 0 + σ 1 ≤ 0.55 * (6 + r)) :
    ∃ (τ : ℝ) (w : Fin 7 → ℝ), 0 < τ ∧ τ ≤ 1 ∧ ∑ i, τ * σ i = 7 - 7 * r / 8 ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ ∑ i, w i = 3 ∧
      L ≤ (∑ i, √(w i * (τ * σ i))) ^ 2 := by
  set t := 7 - 7 * r / 8
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hS := ht0.trans_le hs
  let τ := t / ∑ i, σ i
  have hτ : 0 < τ := div_pos ht0 hS
  have hτ1 : τ ≤ 1 := (div_le_one hS).mpr hs
  have hτσ : ∀ i, τ * σ i ≤ σ i := fun i => mul_le_of_le_one_left (hσ0 i) hτ1
  have h0 : ∀ i, 0 ≤ τ * σ i := fun i => mul_nonneg hτ.le (hσ0 i)
  have hsum : ∑ i, τ * σ i = t := by rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hS.ne'
  obtain ⟨r1, r2, r3⟩ := self_root_sum hr hu rfl (show t = _ from rfl) rfl hL
  obtain ⟨w, w0, w1, w3, hw⟩ := exists_slot_weights (l := fun i => τ * σ i)
    (fun i i' h => mul_le_mul_of_nonneg_left (hσ h) hτ.le) h0 hsum ((hτσ 0).trans h1)
    (le_min (by linarith [hτσ 0, hτσ 1]) (by
      rw [← hsum, Fin.sum_univ_seven]
      linarith [h0 2, h0 3, h0 4, h0 5, h0 6])) r1 r2 (min_le_right _ _)
  exact ⟨τ, w, hτ, hτ1, hsum, w0, w1, w3, r3.trans (pow_le_pow_left₀ (by positivity) hw 2)⟩

/-- The first comparison in (19), with the positive denominator cleared. -/
theorem self_first_comparison {r μ L : ℝ} (hr : 1.55 ≤ r) (hu : r ≤ 27 / 8)
    (hL : (r ≤ 1.8 ∧ L = 16.1 - 8.2 * (r - 1.55) ∧ 0.10 ≤ μ) ∨
      (1.8 ≤ r ∧ L = 15.92 - 8.2 * (r - 1.8) ∧ 0.075 ≤ μ)) :
    0.89 * (6 + r) * ((13.5 - 4 * r) * (1 + 0.275 * (6 + r) + 6 * μ)
      - 37.5 * (5 - 0.275 * (6 + r)) * μ) <
      L * (81 / 49 * (1 + μ)) * (1 + 0.275 * (6 + r) + 6 * μ) := by
  rcases hL with ⟨_, rfl, hμ⟩ | ⟨hr', rfl, hμ⟩
  · obtain ⟨x, hx, hx'⟩ : ∃ x, 0 ≤ x ∧ r = 1.55 + x := ⟨r - 1.55, by linarith, by ring⟩
    obtain ⟨y, hy, hy'⟩ : ∃ y, 0 ≤ y ∧ μ = 0.1 + y := ⟨μ - 0.1, by linarith, by ring⟩
    subst r μ
    linarith only [hx, hy, sq_nonneg x, sq_nonneg y, mul_nonneg hx hy, mul_nonneg (sq_nonneg x) hy,
      mul_nonneg (sq_nonneg x) hx, mul_nonneg (show 0 ≤ 1.85 - x by linarith) (sq_nonneg y)]
  · obtain ⟨x, hx, hx'⟩ : ∃ x, 0 ≤ x ∧ r = 1.8 + x := ⟨r - 1.8, by linarith, by ring⟩
    obtain ⟨y, hy, hy'⟩ : ∃ y, 0 ≤ y ∧ μ = 0.075 + y := ⟨μ - 0.075, by linarith, by ring⟩
    subst r μ
    linarith only [hx, hy, sq_nonneg x, sq_nonneg y, mul_nonneg hx hy, mul_nonneg (sq_nonneg x) hy,
      mul_nonneg (sq_nonneg x) hx, mul_nonneg (show 0 ≤ 1.85 - x by linarith) (sq_nonneg y)]

/-- The second comparison in (19), retaining the exact coefficient `375/73` from the test. -/
theorem self_second_comparison {r μ g : ℝ} (hr : 1.8 ≤ r) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 0.075)
    (hg : g = 13.5 - 4 * r + 375 / 73 * μ) :
    g * secondBracket 0 (r - 4 / 3) μ 0.86 <
      (15.92 - 8.2 * (r - 1.8)) * ((22.5 / 7) ^ 2 * (1 + μ) + 2 / 7 * g) := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, 0 ≤ x ∧ r = 1.8 + x := ⟨r - 1.8, by linarith, by ring⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, 0 ≤ y ∧ μ = 0.075 - y := ⟨0.075 - μ, by linarith, by ring⟩
  subst g r μ
  unfold secondBracket
  linarith only [hx, hy, mul_nonneg hx hy, mul_nonneg hy hμ0, sq_nonneg x, sq_nonneg (x - 0.15)]

/-- The two bounds on the weighted conformal mass used in (19). -/
theorem self_weighted_mass {A n μ : ℝ} (hn : 7.55 ≤ n) (hμ : μ ≤ (n - 6) / 11)
    (h : (A - 3 / 7 * n) ^ 2 * (63 / 81)
      ≤ 50 / 147 * (355 / 72 * (n * (1 + μ)) - 21 / 81 * n ^ 2)) :
    A ≤ 0.89 * n ∧ (7.8 ≤ n → μ ≤ 0.075 → A ≤ 0.86 * n) := by
  have h0 : 0 < n := by linarith
  constructor
  · by_contra! hA
    have h' : ((0.89 - 3 / 7) * n) ^ 2 < (A - 3 / 7 * n) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    linarith only [h, h', h0, mul_nonneg h0.le (sub_nonneg.mpr hμ),
      mul_nonneg h0.le (sub_nonneg.mpr hn)]
  · intro hn' hμ'
    by_contra! hA
    have h' : ((0.86 - 3 / 7) * n) ^ 2 < (A - 3 / 7 * n) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    linarith only [h, h', h0, mul_nonneg h0.le (sub_nonneg.mpr hμ'),
      mul_nonneg h0.le (sub_nonneg.mpr hn')]

end HarmonicMap
