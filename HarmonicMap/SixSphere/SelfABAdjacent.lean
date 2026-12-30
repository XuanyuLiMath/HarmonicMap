module

public import HarmonicMap.SixSphere.SelfAdjacentSum

/-!
# Adjacent even degrees in the two comparisons after (TH)

III.1.10, `main.tex` lines 7022–7044. Use the common axis bound
`X / 4 ≤ 0.5475` and the same tail weight `κ = 0.061` in both rows.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

private theorem ab_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆)
    (G L J γ : ℝ) {p₂ p₄ r₆ τ : ℝ} (hτ : 2 * 0.061 ≤ τ) (h₈ : 0.061 * 104 + r₆ ≤ τ * 104) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    let loss := fun p₂ p₄ τ : ℝ =>
      p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    A 2 ^ 2 ≤ 4 * p₂ → (A 4 * 0.5475) ^ 2 ≤ 4 * p₄ → (A 6 * 0.5475) ^ 2 ≤ 4 * r₆ →
    (∀ j, 8 ≤ j → |A j * 0.5475| ≤ 2 * (0.061 * sphericalEigenvalue 6 j)) →
    -loss p₂ p₄ τ ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D Q A P loss h2 h4 h6 hj
  have hx0 := (frame_weights hF hs).1 0
  have hc : x 0 / 4 ≤ 0.5475 := by linarith only [hX]
  have hsq (j : ℕ) : (A j * (x 0 / 4)) ^ 2 ≤ (A j * 0.5475) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx0 (by norm_num)) hc 2) (sq_nonneg _)
  refine self_adjacent_general hu hharm hF hs ht G L J γ
    (p₂ := p₂) (p₄ := p₄) (r₆ := r₆) (κ := 0.061) (τ := τ) hh₄ hh₆
    (by norm_num) hτ h₈ h2 ((hsq 4).trans h4) ((hsq 6).trans h6) ?_
  intro j h
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg (A j))).trans ?_
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.5475), ← abs_mul]
  exact hj j h

/-- Row A of the adjacent-pair estimate, with weight 0.20 in the tail. -/
theorem self_a_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let D := sixHarmonics u x
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    let loss := fun p₂ p₄ τ : ℝ =>
      p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    (-loss 107 19.2 0.20) ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro β γ D a h₀ T₀ Q G L J A P loss
  refine ab_adjacent hu hharm hF hs ht hX hh₄ hh₆ G L J γ
    (p₂ := 107) (p₄ := 19.2) (r₆ := 7.4) (τ := 0.20) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_le]
    simp only [G, L, J, T₀, h₀, a, β, γ, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]

/-- Row B of the adjacent-pair estimate, with weight 0.25 in the tail. -/
theorem self_b_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let D := sixHarmonics u x
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    let loss := fun p₂ p₄ τ : ℝ =>
      p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    (-loss 166.5 32.5 0.25) ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro β γ D a h₀ T₀ Q G L J A P loss
  refine ab_adjacent hu hharm hF hs ht hX hh₄ hh₆ G L J γ
    (p₂ := 166.5) (p₄ := 32.5) (r₆ := 15.4) (τ := 0.25) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_le]
    simp only [G, L, J, T₀, h₀, a, β, γ, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]

end HarmonicMap
