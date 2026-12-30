module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.StressFrame
import HarmonicMap.SixSphere.DegreeCoupling

/-!
# Weighted exterior product for the full stress variation

In `main.tex` III.1.16, lines 8264–8279, the shift by `ε V` gives a
nonnegative diagonal multiplier. A weighted square retains the contribution
of the length defect in the cross term.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem stress_exterior_square {P η a b d : ℝ} (hP : 0 < P) (hη : 0 < η)
    (h : b ^ 2 ≤ P * d) : a * b ≤ P / (4 * η) * a ^ 2 + η * d := by
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hP
  linarith only [sq_nonneg (P * a - 2 * η * b), mul_le_mul_of_nonneg_left h (sq_nonneg η)]

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

private theorem stress_exterior_inner (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 < x i) (τ : ℝ)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere 0 1) :
    ⟪normalizedHarmonic u ξ, corrMap u e (sevenTest τ x) ξ⟫ = τ * lengthDefect u ξ := by
  rw [corrMap, ContinuousLinearMap.comp_apply,
    (normSq_normalizedHarmonic_sourceDiag hF hs _ ξ).2,
    lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp hξ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (e i) ξ]
  have hi := hx i
  simp only [sevenTest]
  field_simp

/-- Pointwise bound on the cross term of the normalized first harmonic and the
seven-axis correction, with weight `η` on the shifted diagonal form. -/
theorem self_stress_exterior (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hx : ∀ i, 0 < x i) {τ η ε P : ℝ} (hη : 0 < η) (_hε : 0 ≤ ε) (hP : 0 < P)
    (hp : ∀ i, 0 ≤ (sevenTest τ x).p i + ε ∧ (sevenTest τ x).p i + ε ≤ P)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere 0 1) (y : 𝔼 k) :
    let V := normalizedHarmonic u
    let W := corrMap u e (sevenTest τ x)
    ⟪V ξ, y⟫ * ⟪W ξ, y⟫ - ⟪V ξ, W ξ⟫ * ‖y‖ ^ 2 ≤
      (P / (4 * η) - ε) * ⟪V ξ, y⟫ ^ 2 +
        (η * ε - ((1 - η) * τ + η * ε) * (1 - ‖V ξ‖ ^ 2)) * ‖y‖ ^ 2 := by
  intro V W
  let p := (sevenTest τ x).p
  let t := fun i => p i + ε
  have he : sourceDiag e t ξ = sourceDiag e p ξ + ε • ξ := by
    rw [← sourceDiag_const e ε ξ]
    simp only [sourceDiag_apply, t, add_mul, add_smul, Finset.sum_add_distrib]
  have hW : W ξ + ε • V ξ = V (sourceDiag e t ξ) := by
    rw [he, map_add, map_smul]
    rfl
  have hn : ‖W ξ + ε • V ξ‖ ^ 2 ≤ P * ⟪V ξ, W ξ + ε • V ξ⟫ := by
    obtain ⟨h₁, h₂⟩ := normSq_normalizedHarmonic_sourceDiag hF hs t ξ
    rw [hW]
    unfold V
    rw [h₁, h₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc P, sq (t i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp i).2 (hp i).1)
      (mul_nonneg (hx i).le (sq_nonneg _))
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (W ξ + ε • V ξ) y) 2
  rw [sq_abs, mul_pow] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg ‖y‖))
  rw [mul_assoc P] at h'
  have hsq := stress_exterior_square (a := ⟪V ξ, y⟫) hP hη h'
  have hdot : ⟪V ξ, W ξ⟫ = τ * (1 - ‖V ξ‖ ^ 2) := stress_exterior_inner hF hs hx τ hξ
  rw [inner_add_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hdot] at hsq
  rw [hdot]
  linarith only [hsq]

end HarmonicMap
