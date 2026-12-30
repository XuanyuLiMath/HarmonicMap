module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Ring

/-!
# Spectral quadratic estimate for rotation slices

III.1.18, `main.tex` lines 8707–8734. For the slice estimate in (NE1),
sum the scalar eigenvalue bounds with the squared coordinates of the
harmonic in an orthonormal eigenbasis.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- A bound on the quadratic polynomial of every eigenvalue controls the
corresponding quadratic form on the whole space. -/
theorem self_rotation_spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {A B : ℝ}
    (h : ∀ (f : E) (r : ℝ), f ≠ 0 → T f = r • f → r * (A - r) ≤ B) (x : E) :
    A * ⟪T x, x⟫ - ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner (T x) x, ← b.sum_sq_inner_left (T x),
    ← b.sum_sq_inner_left x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let r := hT.eigenvalues rfl i
  have he : T (b i) = r • b i := hT.apply_eigenvectorBasis rfl i
  have hr := h (b i) r (hT.hasEigenvector_eigenvectorBasis rfl i).2 he
  rw [hT x (b i), he, real_inner_smul_right, real_inner_comm x (b i)]
  calc
    _ = r * (A - r) * ⟪x, b i⟫ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end HarmonicMap
