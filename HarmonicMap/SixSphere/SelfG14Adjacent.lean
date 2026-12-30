module

public import HarmonicMap.SixSphere.SelfAdjacentSum

/-!
# Adjacent even degrees in (J9)

III.1.22, `main.tex` lines 9416–9528. Use .09 of each high eigenvalue
per partner, and allow 25 units of degree eight for the (6,8) pair.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem g_fourteen_adjacent_coeffs {X : ℝ} (hx : 0 ≤ X)
    (hX : X ≤ 1.754) :
    let a : ℝ := 0.59
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let A := fun j => 9 / 22 * 0.44 * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    ∃ r₆ : ℝ, 0.09 * 104 + r₆ ≤ 0.4 * 104 ∧ A 2 ^ 2 ≤ 4 * 275 ∧
      (A 4 * (X / 4)) ^ 2 ≤ 4 * 39.2 ∧ (A 6 * (X / 4)) ^ 2 ≤ 4 * r₆ ∧
      ∀ j, 8 ≤ j → |A j| * (X / 4) ≤ 2 * (0.09 * sphericalEigenvalue 6 j) := by
  intro a G L J A
  have hsq (j : ℕ) {c : ℝ} (hc : X / 4 ≤ c) : (A j * (X / 4)) ^ 2 ≤ (A j * c) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx (by norm_num)) hc 2) (sq_nonneg _)
  have htail (j : ℕ) (hj : 8 ≤ j) :
      |A j| * (X / 4) ≤ 2 * (0.09 * sphericalEigenvalue 6 j) := by
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    have hc : X / 4 ≤ 0.4385 := by
      linarith only [hX]
    refine (mul_le_mul_of_nonneg_left hc (abs_nonneg (A j))).trans ?_
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.4385), ← abs_mul, abs_le]
    simp only [A, G, L, J, a, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have hc : X / 4 ≤ 0.4385 := by linarith only [hX]
  refine ⟨25, by norm_num, ?_, (hsq 4 hc).trans ?_, (hsq 6 hc).trans ?_, htail⟩ <;>
    norm_num [A, G, L, J, a, cDegree]

/-- The adjacent-pair estimate for the unshifted row, with free weights
at degrees four and six. -/
theorem self_g_fourteen_adjacent {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 1.754)
    {h₄ h₆ : ℝ} (hh₄ : 0 < h₄) (hh₆ : 0 < h₆) :
    let D := sixHarmonics u x
    let a : ℝ := 0.59
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let A := fun j => 9 / 22 * 0.44 * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
    let loss := 275 / h₄ * P * D.q 2 + (h₄ + 39.2 / h₆) * D.q 4 + (h₆ + 1) * D.q 6
      + ∑' i : ℕ, 0.4 * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)
    (-loss) ≤ ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D a G L J A P loss
  obtain ⟨r₆, h₈, h₂, h₄', h₆', htail⟩ :=
    g_fourteen_adjacent_coeffs ((frame_weights hF hs).1 0) hX
  have h := self_adjacent_general hu hharm hF hs ht G L J 0
    (p₂ := 275) (p₄ := 39.2) (r₆ := r₆) (κ := 0.09) (τ := 0.4) hh₄ hh₆
    (by norm_num) (by norm_num) h₈
  simp only [mul_zero, add_zero] at h
  exact h h₂ h₄' h₆' htail

end HarmonicMap
