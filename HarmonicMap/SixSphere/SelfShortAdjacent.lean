module

public import HarmonicMap.SixSphere.SelfAdjacentSum

/-!
# Adjacent even degrees in the shorter ranges

III.1.9, `main.tex` lines 6544–6586 and 6716–6728. Keep the dependence
on the largest normalized eigenvalue in (27) and use the improved upper
bounds for that eigenvalue in (26).
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- The three applications of (26)–(27) with free positive weights at four and six. -/
theorem self_short_adjacent (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.6)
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
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    let loss := fun p₂ p₄ τ : ℝ =>
      p₂ / h₄ * P * D.q 2 + (h₄ + p₄ / h₆) * D.q 4 + (h₆ + 1) * D.q 6
        + ∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    (β = 0.30 → γ = 0.02 →
      -loss 101.5 24 0.20 ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2)) ∧
    (β = 0.42 → γ = 0.08 →
      -loss 166 40 0.30 ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2)) ∧
    (β = 0.47 → γ = 0.08 → x 0 ≤ 2.32 →
      -loss 193 39 0.30 ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2)) := by
  intro D a h₀ T₀ Q G L J A P loss
  have bound {X p₂ p₄ r₆ κ τ : ℝ} (hx : x 0 ≤ X) (hκ : 0 ≤ κ) (hτ : 2 * κ ≤ τ)
      (h₈ : κ * 104 + r₆ ≤ τ * 104) (p2 : A 2 ^ 2 ≤ 4 * p₂)
      (p4 : (A 4 * (X / 4)) ^ 2 ≤ 4 * p₄) (p6 : (A 6 * (X / 4)) ^ 2 ≤ 4 * r₆)
      (pj : ∀ j, 8 ≤ j → |A j| * (X / 4) ≤ 2 * (κ * sphericalEigenvalue 6 j)) :
      -loss p₂ p₄ τ ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
    have hx0 := (frame_weights hF hs).1 0
    have hc : x 0 / 4 ≤ X / 4 := div_le_div_of_nonneg_right hx (by norm_num)
    have hsq (j : ℕ) : (A j * (x 0 / 4)) ^ 2 ≤ (A j * (X / 4)) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hx0 (by norm_num)) hc 2) (sq_nonneg _)
    exact self_adjacent_general hu hharm hF hs ht G L J γ hh₄ hh₆ hκ hτ h₈ p2
      ((hsq 4).trans p4) ((hsq 6).trans p6) fun j hj =>
        (mul_le_mul_of_nonneg_left hc (abs_nonneg (A j))).trans (pj j hj)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl
    refine bound (r₆ := 7.5) (κ := 0.0715) hX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree]) ?_
    intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2.6 / 4), ← abs_mul, abs_le]
    simp only [A, Q, G, L, J, T₀, h₀, a, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  · rintro rfl rfl
    refine bound (r₆ := 13) (κ := 0.088) hX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree]) ?_
    intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2.6 / 4), ← abs_mul, abs_le]
    simp only [A, Q, G, L, J, T₀, h₀, a, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  · rintro rfl rfl hX'
    refine bound (r₆ := 14.4) (κ := 0.079) hX' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree])
      (by norm_num [A, Q, G, L, J, T₀, h₀, a, cDegree]) ?_
    intro j hj
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2.32 / 4), ← abs_mul, abs_le]
    simp only [A, Q, G, L, J, T₀, h₀, a, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]

end HarmonicMap
