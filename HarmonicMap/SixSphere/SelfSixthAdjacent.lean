module

public import HarmonicMap.SixSphere.SelfAdjacentSum

/-!
# Adjacent even degrees after (G3)

III.1.9, `main.tex` lines 6776–6795. Use the first row with
`X / 4 ≤ 0.5475` to reduce the weight at degree four to 17.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- The sixth comparison uses (26)–(27) with the improved largest axis. -/
theorem self_sixth_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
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
    (-loss 101.5 17 0.20) ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro β γ D a h₀ T₀ Q G L J A P loss
  have hx0 := (frame_weights hF hs).1 0
  have hc : x 0 / 4 ≤ 0.5475 := by linarith only [hX]
  have hsq (j : ℕ) : (A j * (x 0 / 4)) ^ 2 ≤ (A j * 0.5475) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx0 (by norm_num)) hc 2) (sq_nonneg _)
  refine self_adjacent_general hu hharm hF hs ht G L J γ
    (p₂ := 101.5) (p₄ := 17) (r₆ := 7.5) (κ := 0.0715) (τ := 0.20) hh₄ hh₆
    (by norm_num) (by norm_num) (by norm_num) ?_ ((hsq 4).trans ?_) ((hsq 6).trans ?_) ?_
  · norm_num [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree]
  · intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    apply le_trans (mul_le_mul_of_nonneg_left hc (abs_nonneg (A j)))
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.5475), ← abs_mul, abs_le]
    simp only [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]

end HarmonicMap
