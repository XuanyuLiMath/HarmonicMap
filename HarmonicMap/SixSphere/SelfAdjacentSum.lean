module

public import HarmonicMap.SixSphere.CoreEven
public import HarmonicMap.SixSphere.SelfHighSum
public import HarmonicMap.SixSphere.SelfQuadraticMoment

/-!
# Absorbing the adjacent even degrees in rows I and II

III.1.8–9, following (MM) and in (26)–(27). The pairs starting at degrees two and four have
free positive weights at the upper degree. The pair starting at six costs
one unit at degree six. Its cost at degree eight fits in the same multiple
of the eigenvalue as the rest of the tail.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

private theorem normalized_pair_sq (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {c : ℝ} (hc : x 0 / 4 ≤ c) {j : ℕ} (hj : 2 ≤ j) :
    let D := sixHarmonics u x
    D.N j ^ 2 ≤ c ^ 2 * (D.q j * D.q (j + 2)) := by
  have hn := (self_pair_le hF hs j).trans (mul_le_mul_of_nonneg_right
    hc (Real.sqrt_nonneg _))
  have h := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs, mul_pow, Real.sq_sqrt
    (mul_nonneg (degreeMass_nonneg u _) (degreeMass_nonneg u _))] at h
  dsimp only
  rw [(sixHarmonics_MN (show j ≠ 1 by omega)).2, sixHarmonics_q (show j ≠ 1 by omega),
    sixHarmonics_q (show j + 2 ≠ 1 by omega), div_pow]
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq
    (by rw [div_mul_div_comm, ← sq, mul_div_assoc])

private theorem adjacent_sum_bound (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (G L J γ : ℝ) {c p : ℝ} (hc : x 0 / 4 ≤ c) (hp : 0.146 + 0.056 * (x 0 - 2) ≤ p)
    {h₄ h₆ p₂ p₄ r₆ κ τ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆)
    (hκ : 0 ≤ κ) (hτ : 2 * κ ≤ τ) (h₈ : κ * 104 + r₆ ≤ τ * 104) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + p * D.θ
    A 2 ^ 2 ≤ 4 * p₂ → (A 4 * c) ^ 2 ≤ 4 * p₄ → (A 6 * c) ^ 2 ≤ 4 * r₆ →
    (∀ j, 8 ≤ j → |A j| * c ≤ 2 * (κ * sphericalEigenvalue 6 j)) →
    -(p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
      + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D Q A P p2 p4 p6 pj
  obtain ⟨-, -, hN2, hθ, -⟩ := degree_coupling hu hF hs ht
  obtain ⟨hq, hsq⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hx := (frame_weights hF hs).1 0
  have hc0 : 0 ≤ c := by linarith only [hx, hc]
  have hp0 : 0 ≤ p := by linarith only [hx, hp]
  have hp₂ : 0 ≤ p₂ := by linarith only [p2, sq_nonneg (A 2)]
  have hp₄ : 0 ≤ p₄ := by linarith only [p4, sq_nonneg (A 4 * c)]
  have hr₆ : 0 ≤ r₆ := by linarith only [p6, sq_nonneg (A 6 * c)]
  have hd : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hP : 0 ≤ P := by unfold P D; positivity
  have hN2' : D.N 2 ^ 2 ≤ P * (D.q 2 * D.q 4) := by
    refine hN2.trans ?_
    rw [mul_comm P]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hq _) (hq _))
    unfold P D
    exact add_le_add_right (mul_le_mul_of_nonneg_right hp hθ) _
  have hl : ∀ j : ℕ, 0 ≤ sphericalEigenvalue 6 j := fun j => by
    rw [sphericalEigenvalue]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let U : ℕ → ℝ := fun i => match i with
    | 0 => p₂ / h₄ * P
    | 1 => p₄ / h₆
    | 2 => 1
    | (i + 3) => κ * sphericalEigenvalue 6 (2 * i + 8)
  let V : ℕ → ℝ := fun i => match i with
    | 0 => h₄
    | 1 => h₆
    | 2 => r₆
    | (i + 3) => κ * sphericalEigenvalue 6 (2 * i + 8)
  have hU : ∀ i, 0 ≤ U i := fun i => by
    match i with
    | 0 => exact mul_nonneg (div_nonneg hp₂ hh₄.le) hP
    | 1 => exact div_nonneg hp₄ hh₆.le
    | 2 => exact zero_le_one
    | (i + 3) => exact mul_nonneg hκ (hl _)
  let f : ℕ → ℝ := fun i => match i with
    | 0 => (h₄ + p₄ / h₆) * D.q 4
    | 1 => (h₆ + 1) * D.q 6
    | (i + 2) => τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
  have sf : Summable f := by
    have he : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
    refine (summable_nat_add_iff 2).mp (((hsq.comp_injective he).mul_left τ).congr fun i => ?_)
    change τ * (sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) =
      τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    rw [mul_assoc]
  have sg := self_adjacent_summable hu hharm hF hs G L J γ
  have key := tsum_absorb (c := p₂ / h₄ * P * D.q 2) (q := fun i => D.q (2 * i + 2))
    (u := U) (v := V) le_rfl (fun i => ?_) (fun i => ?_)
    (fun i => mul_nonneg (hU i) (hq _)) sf sg
  · have hsplit : ∑' i, f i = (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8) := by
      rw [← sf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hsplit] at key
    rw [neg_le_iff_add_nonneg']
    simpa only [add_assoc, A, D, Q] using key
  · match i with
    | 0 =>
      change (p₄ / h₆ + h₄) * D.q 4 ≤ (h₄ + p₄ / h₆) * D.q 4
      rw [add_comm]
    | 1 =>
      change (1 + h₆) * D.q 6 ≤ (h₆ + 1) * D.q 6
      rw [add_comm]
    | 2 =>
      change (κ * sphericalEigenvalue 6 8 + r₆) * D.q 8 ≤ τ * sphericalEigenvalue 6 8 * D.q 8
      apply mul_le_mul_of_nonneg_right _ (hq _)
      norm_num [sphericalEigenvalue]
      exact h₈
    | (i + 3) =>
      change (κ * sphericalEigenvalue 6 (2 * (i + 1) + 8) + κ * sphericalEigenvalue 6 (2 * i + 8))
        * D.q (2 * (i + 3 + 1) + 2) ≤
        τ * sphericalEigenvalue 6 (2 * (i + 1) + 8) * D.q (2 * (i + 1) + 8)
      rw [show 2 * (i + 3 + 1) + 2 = 2 * (i + 1) + 8 by omega]
      apply mul_le_mul_of_nonneg_right _ (hq _)
      have hev : sphericalEigenvalue 6 (2 * i + 8) ≤ sphericalEigenvalue 6 (2 * (i + 1) + 8) := by
        simp only [sphericalEigenvalue]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      linarith only [mul_le_mul_of_nonneg_left hev hκ,
        mul_le_mul_of_nonneg_right hτ (hl (2 * (i + 1) + 8))]
  · match i with
    | 0 =>
      change -(p₂ / h₄ * P * D.q 2 + h₄ * D.q 4) ≤ A 2 * D.N 2
      refine pairing_ge (hq 2) (hq 4) (hU 0) hh₄.le hN2' ?_
      exact (mul_le_mul_of_nonneg_right p2 hP).trans_eq (by field_simp)
    | 1 =>
      change -(p₄ / h₆ * D.q 4 + h₆ * D.q 6) ≤ A 4 * D.N 4
      refine pairing_ge (hq 4) (hq 6) (div_nonneg hp₄ hh₆.le) hh₆.le
        (normalized_pair_sq hF hs hc (by norm_num : 2 ≤ 4)) ?_
      rw [← mul_pow]
      exact p4.trans_eq (by field_simp)
    | 2 =>
      change -(1 * D.q 6 + r₆ * D.q 8) ≤ A 6 * D.N 6
      refine pairing_ge (hq 6) (hq 8) zero_le_one hr₆
        (normalized_pair_sq hF hs hc (by norm_num : 2 ≤ 6)) ?_
      rwa [← mul_pow, mul_one]
    | (i + 3) =>
      have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hc0)
        (pj (2 * i + 8) (by omega)) 2
      rw [mul_pow, sq_abs] at h
      change -(κ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * (i + 3) + 2)
        + κ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * (i + 3 + 1) + 2)) ≤
        A (2 * (i + 3) + 2) * D.N (2 * (i + 3) + 2)
      rw [show 2 * (i + 3) + 2 = 2 * i + 8 by omega,
        show 2 * (i + 3 + 1) + 2 = 2 * i + 8 + 2 by omega]
      exact pairing_ge (hq _) (hq _) (mul_nonneg hκ (hl _)) (mul_nonneg hκ (hl _))
        (normalized_pair_sq hF hs hc (by omega)) (h.trans_eq (by ring))

/-- III.1.9, (26)–(27). Retain the frame coefficient in both the quadratic
pair and the subsequent pairs. The two positive budgets are `K₄` and
`42 H + C₆ - 1` in the paper. -/
theorem self_adjacent_general (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (G L J γ : ℝ) {h₄ h₆ p₂ p₄ r₆ κ τ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆)
    (hκ : 0 ≤ κ) (hτ : 2 * κ ≤ τ) (h₈ : κ * 104 + r₆ ≤ τ * 104) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    A 2 ^ 2 ≤ 4 * p₂ → (A 4 * (x 0 / 4)) ^ 2 ≤ 4 * p₄ →
    (A 6 * (x 0 / 4)) ^ 2 ≤ 4 * r₆ →
    (∀ j, 8 ≤ j → |A j| * (x 0 / 4) ≤ 2 * (κ * sphericalEigenvalue 6 j)) →
    -(p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
      + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  exact adjacent_sum_bound hu hharm hF hs ht G L J γ (p₂ := p₂) (p₄ := p₄)
    le_rfl le_rfl hh₄ hh₆ hκ hτ h₈

/-- (AC) with general bounds for the first three pairs and for the tail.
The diagonal budget at degree eight includes the upper cost of the pair (6, 8). -/
theorem self_adjacent_sum_of_bounds (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.963)
    (G L J γ : ℝ) {h₄ h₆ p₂ p₄ r₆ κ τ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆)
    (hκ : 0 ≤ κ) (hτ : 2 * κ ≤ τ) (h₈ : κ * 104 + r₆ ≤ τ * 104) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + 0.20 * D.θ
    A 2 ^ 2 ≤ 4 * p₂ → (A 4 * 0.741) ^ 2 ≤ 4 * p₄ → (A 6 * 0.741) ^ 2 ≤ 4 * r₆ →
    (∀ j, 8 ≤ j → |A j| * 0.741 ≤ 2 * (κ * sphericalEigenvalue 6 j)) →
    -(p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
      + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  exact adjacent_sum_bound hu hharm hF hs ht G L J γ (c := 0.741) (p := 0.20)
    (p₂ := p₂) (p₄ := p₄) (by linarith only [hX]) (by linarith only [hX]) hh₄ hh₆ hκ hτ h₈

/-- (AC), rows I and II, with free positive budgets at degrees four and six. -/
theorem self_adjacent_sum (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.963)
    (β γ : ℝ) {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let D := sixHarmonics u x
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + 0.20 * D.θ
    let loss := fun p₂ p₄ τ : ℝ =>
      p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    (β = 0.30 → γ = 0.02 →
      -loss 101.5 31.1 0.20 ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2)) ∧
    (β = 0.42 → γ = 0.08 →
      -loss 166 51.7 0.30 ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2)) := by
  intro D a h₀ T₀ Q G L J A P loss
  constructor
  · rintro rfl rfl
    refine self_adjacent_sum_of_bounds hu hharm hF hs ht hX G L J 0.02
      (p₂ := 101.5) (p₄ := 31.1) (r₆ := 9.6) (κ := 0.082) (τ := 0.20) hh₄ hh₆
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · intro j hj
      have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.741), ← abs_mul, abs_le]
      simp only [G, L, J, T₀, h₀, a, cDegree, sphericalEigenvalue]
      push_cast
      constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  · rintro rfl rfl
    refine self_adjacent_sum_of_bounds hu hharm hF hs ht hX G L J 0.08
      (p₂ := 166) (p₄ := 51.7) (r₆ := 16.8) (κ := 0.101) (τ := 0.30) hh₄ hh₆
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · norm_num [G, L, J, T₀, h₀, a, cDegree]
    · intro j hj
      have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.741), ← abs_mul, abs_le]
      simp only [G, L, J, T₀, h₀, a, cDegree, sphericalEigenvalue]
      push_cast
      constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]

end HarmonicMap
