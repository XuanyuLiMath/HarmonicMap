module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.ExteriorTail

/-!
# The series of directional energies in (AX)

III.1.12. The contribution of the lowering step from degree `j + 1`
occurs twice, in degrees `j` and `j + 2`. Shift the latter contributions
by two, retaining the full nonnegative series.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem axis_shift {T U K : ℕ → ℝ} {A : ℝ} (ht : HasSum T A)
    (hk : ∀ j, 0 ≤ K j) (hu : ∀ j, 0 ≤ U j)
    (h₀ : T 0 = K 0) (h₁ : T 1 = K 1) (h : ∀ j, T (j + 2) = U j + K (j + 2)) :
    HasSum (fun j => U j + K j) A := by
  have hle (j : ℕ) : K j ≤ T j := by
    match j with
    | 0 => exact h₀.ge
    | 1 => exact h₁.ge
    | j + 2 => rw [h]; exact le_add_of_nonneg_left (hu j)
  have hs := (Summable.of_nonneg_of_le hk hle ht.summable).hasSum
  have hsub := ((hasSum_nat_add_iff' 2).mpr ht).sub ((hasSum_nat_add_iff' 2).mpr hs)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₁, h,
    add_sub_cancel_right, sub_sub_sub_cancel_right] at hsub
  simpa only [sub_add_cancel] using hsub.add hs

/-- The coefficient of a fixed degree, with its raising and lowering pieces orthogonal
after the two energies are combined. -/
theorem self_axis_squares (l : ℕ) (R L : 𝓛) :
    sphericalEigenvalue 6 (l + 1) * ‖R + L‖ ^ 2 - 6 * ‖R + L‖ ^ 2
        + ‖-(l : ℝ) • R + ((l : ℝ) + 7) • L‖ ^ 2 =
      (2 * (l : ℝ) + 7) * (l : ℝ) * ‖R‖ ^ 2 +
        (2 * (l : ℝ) + 7) * ((l : ℝ) + 7) * ‖L‖ ^ 2 := by
  simp only [sphericalEigenvalue, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm L R]
  push_cast
  ring

/-- The constant component of a coordinate times a function sees only degree one. -/
theorem self_axis_constant {a : 𝔼} (ha : ‖a‖ = 1) (Φ : 𝓛) :
    dirStep 6 0 a Φ = dirStep 6 0 a ((sphericalHarmonic 6 1).starProjection Φ) := by
  have h (ψ : 𝓛) (hψ : ψ ∈ sphericalHarmonic 6 0) :
      ⟪dirStep 6 0 a Φ - dirStep 6 0 a ((sphericalHarmonic 6 1).starProjection Φ), ψ⟫ = 0 := by
    rw [inner_sub_left, inner_dirStep_left _ _ _ hψ, inner_dirStep_left _ _ _ hψ,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (sphereMul_mem_of_zero ha hψ).1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (h _ (Submodule.sub_mem _ (dirStep_mem _ _ _) (dirStep_mem _ _ _))))

/-- Group the full series of (AX) by the degree of the original coordinate. -/
theorem self_axis_series {T N L : ℕ → ℝ} {A : ℝ} (ht : HasSum T A)
    (hn : ∀ j, 0 ≤ N j) (hl : ∀ j, 0 ≤ L j)
    (h₀ : T 0 = 30 * L 0) (h₁ : T 1 = 49 * L 1)
    (h : ∀ j : ℕ, T (j + 2) = ((j : ℝ) + 1) * (N (j + 1) + (2 * j + 5) * L j)
      + (2 * j + 9) * ((j : ℝ) + 8) * L (j + 2)) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * N (j + 1) +
        (2 * j + 5) * (2 * j + 7) * L j) A := by
  let U := fun j : ℕ => ((j : ℝ) + 1) * (N (j + 1) + (2 * j + 5) * L j)
  let K := fun j : ℕ => (2 * (j : ℝ) + 5) * ((j : ℝ) + 6) * L j
  have hh : HasSum (fun j => U j + K j) A := by
    apply axis_shift ht
    · intro j; unfold K; have := hl j; positivity
    · intro j; unfold U; have := hl j; have := hn (j + 1); positivity
    · norm_num [K, h₀]
    · norm_num [K, h₁]
    · intro j; rw [h]; unfold U K; push_cast; ring
  refine hh.congr_fun fun j => ?_
  dsimp only [U, K]
  ring

end HarmonicMap
