module

public import HarmonicMap.SixSphere.SelfChainNorm
public import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Analysis.LadderNorms

/-!
# Angular raising and lowering for (XY2)

III.4C.1, `main.tex` lines 14628–14641. The sharp degree-zero chain
weight controls the raising step and its adjoint. Projection of a
general product onto a positive degree takes two inputs, while the
constant projection takes only the degree-one input.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The squared raising estimate for an angular harmonic of degree n. -/
theorem self_xy_two_steps {a : 𝔽} (ha : ‖a‖ = 1) (n : ℕ) {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 5 n) :
    ‖dirStep 5 (n + 1) a φ‖ ^ 2 ≤ selfChainWeight n 0 ^ 2 * ‖φ‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (self_chain_norm ha n hp) 2

/-- Transposition gives the same squared bound on lowering from degree n + 1. -/
theorem self_xy_two_lower {a : 𝔽} (ha : ‖a‖ = 1) (n : ℕ) {φ : 𝓛}
    (hp : φ ∈ sphericalHarmonic 5 (n + 1)) :
    ‖dirStep 5 n a φ‖ ^ 2 ≤ selfChainWeight n 0 ^ 2 * ‖φ‖ ^ 2 := by
  have hq := dirStep_mem n a φ
  refine HarmonicLadder.sq_le_of_adjoint (sq_nonneg _) ?_ (self_xy_two_steps ha n hq)
  rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
    real_inner_comm, ← inner_dirStep_left _ _ _ hp, real_inner_comm]
  exact real_inner_le_norm _ _

/-- The constant part of the product sees only the linear part of the input. -/
theorem self_xy_two_zero (a : 𝔽) (φ : 𝓛) :
    (sphericalHarmonic 5 0).starProjection (sphereMul 5 a φ) =
      dirStep 5 0 a ((sphericalHarmonic 5 1).starProjection φ) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (dirStep_mem 0 a _) ?_
  intro ψ hψ
  rw [inner_sub_left, sphereMul_symm, inner_dirStep_left _ _ _ hψ,
    (sphereMul_zero_dirStep a a hψ hψ).1, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (dirStep_mem 1 a ψ), sub_self]

/-- Each positive output degree receives its two adjacent angular inputs. -/
theorem self_xy_two_succ (a : 𝔽) (n : ℕ) (φ : 𝓛) :
    (sphericalHarmonic 5 (n + 1)).starProjection (sphereMul 5 a φ) =
      dirStep 5 (n + 1) a ((sphericalHarmonic 5 n).starProjection φ) +
      dirStep 5 (n + 1) a ((sphericalHarmonic 5 (n + 2)).starProjection φ) :=
  dirStep_eq_neighbours n a φ

end HarmonicMap
