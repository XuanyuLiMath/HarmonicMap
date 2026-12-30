module

public import HarmonicMap.SixSphere.SelfAdjacentSum

/-!
# Adjacent even degrees for the positive diagonal variation

In `main.tex` III.1.13, use `X / 4 ≤ 0.4725` for the pairs starting
at degrees four and six. The tail weight `0.23` covers both the
`7.54 q₈` cost of the pair (6, 8) and the high partners in (26).
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- The adjacent-pair estimate for (J3), with free weights at degrees four and six. -/
theorem self_z_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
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
    (-loss 136.9 18.7 0.23) ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro β γ D a h₀ T₀ Q G L J A P loss
  have hx0 := (frame_weights hF hs).1 0
  have hc : x 0 / 4 ≤ 0.4725 := by linarith only [hX]
  have hsq (j : ℕ) : (A j * (x 0 / 4)) ^ 2 ≤ (A j * 0.4725) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx0 (by norm_num)) hc 2) (sq_nonneg _)
  refine self_adjacent_general hu hharm hF hs ht G L J γ
    (p₂ := 136.9) (p₄ := 18.7) (r₆ := 7.54) (κ := 0.05) (τ := 0.23) hh₄ hh₆
    (by norm_num) (by norm_num) (by norm_num) ?_ ((hsq 4).trans ?_) ((hsq 6).trans ?_) ?_
  · norm_num [G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree]
  · norm_num [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree]
  · intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    refine (mul_le_mul_of_nonneg_left hc (abs_nonneg (A j))).trans ?_
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.4725), ← abs_mul, abs_le]
    simp only [A, Q, G, L, J, T₀, h₀, a, β, γ, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 11)]

end HarmonicMap
