module

public import HarmonicMap.SixSphere.SelfModeProjection

/-!
# Orthogonality in the vector harmonic decomposition

III.2C.1, `main.tex` lines 11214–11248. Pairing a projected
array with another vector array reduces to a scalar pairing
with its contraction. This also applies when the contraction
vanishes, independently of the input degree.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- A multiple of the projected array paired against a vector harmonic. -/
theorem self_mode_pair {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 i) (φ : 𝓛) (c : ℝ) :
    (∑ a, ⟪c • degreeStep 5 i a φ, b a⟫) =
      c * ⟪φ, ∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)⟫ := by
  simp_rw [real_inner_smul_left, ← mul_sum, self_mode_adjoint hb]

/-- The mass is the sum of the three masses once the mixed pairings vanish. -/
theorem self_mode_pythagoras (A L N : Fin 6 → 𝓛)
    (hal : (∑ a, ⟪A a, L a⟫) = 0) (han : (∑ a, ⟪A a, N a⟫) = 0)
    (hln : (∑ a, ⟪L a, N a⟫) = 0) :
    (∑ a, ‖A a + L a + N a‖ ^ 2) =
      (∑ a, ‖A a‖ ^ 2) + (∑ a, ‖L a‖ ^ 2) + ∑ a, ‖N a‖ ^ 2 := by
  simp only [norm_add_sq_real, inner_add_left, sum_add_distrib, ← mul_sum, hal, han, hln,
    mul_zero, add_zero]

/-- A component tangential to the sphere in L² pairs to zero with every test array. -/
theorem self_mode_tangent {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 i)
    (hz : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = 0)
    (φ : 𝓛) (c : ℝ) :
    (∑ a, ⟪c • degreeStep 5 i a φ, b a⟫) = 0 := by
  rw [self_mode_pair hb, hz, inner_zero_right, mul_zero]

end HarmonicMap
