module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-!
# Gram identities for the two even moments

III.2D.2, `main.tex` lines 11619–11653. In the weighted inner product,
the test functions 1 and 1/s determine a two-dimensional projection.
The error in (2D.3) pairs the two orthogonal residuals.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection preserves both moments, with squared norm Q and complementary
squared norm given by the Pythagorean identity. -/
theorem self_even_gram (x y z : E) (m b : ℝ)
    (hxx : ⟪x, x⟫ = 6 / 7) (hyy : ⟪y, y⟫ = 5 / 4) (hxy : ⟪x, y⟫ = 1)
    (hx : ⟪x, z⟫ = 6 * m / 7 - b / 14) (hy : ⟪y, z⟫ = m) :
    let p := (m - 5 / 4 * b) • x + b • y
    let Q := 6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2
    ⟪x, z - p⟫ = 0 ∧ ⟪y, z - p⟫ = 0 ∧ ⟪p, p⟫ = Q ∧
      ⟪z - p, z - p⟫ = ⟪z, z⟫ - Q := by
  intro p Q
  simp only [p, Q, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x y, real_inner_comm x z,
    real_inner_comm y z, hxx, hyy, hxy, hx, hy]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The squared error in the radius moment is controlled by the two residual
energies, with the exact coefficient in (2D.3). -/
theorem self_even_gram_error (x y z u : E) (m b M : ℝ)
    (hxx : ⟪x, x⟫ = 6 / 7) (hyy : ⟪y, y⟫ = 5 / 4) (hxy : ⟪x, y⟫ = 1)
    (hx : ⟪x, z⟫ = 6 * m / 7 - b / 14) (hy : ⟪y, z⟫ = m)
    (hu : ⟪u, u⟫ = 1) (hu₁ : ⟪u, x⟫ = M) (hu₂ : ⟪u, y⟫ = 6 / 5 * M) :
    let p := (m - 5 / 4 * b) • x + b • y
    (⟪u, z⟫ - M * (m - b / 20)) ^ 2 ≤ (1 - 59 / 50 * M ^ 2) * ⟪z - p, z - p⟫ := by
  intro p
  let v := u - (7 / 10 * M) • x - (2 / 5 * M) • y
  obtain ⟨hx₀, hy₀, _⟩ := self_even_gram x y z m b hxx hyy hxy hx hy
  have hv : ⟪v, v⟫ = 1 - 59 / 50 * M ^ 2 := by
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y, real_inner_comm u x, real_inner_comm u y, hxx, hyy, hxy, hu, hu₁, hu₂]
    ring
  have he : ⟪v, z - p⟫ = ⟪u, z⟫ - M * (m - b / 20) := by
    unfold v p
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hx₀, hy₀, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hu₁, hu₂]
    ring
  rw [← hv, ← he, sq]
  exact real_inner_mul_inner_self_le v (z - p)

end HarmonicMap
