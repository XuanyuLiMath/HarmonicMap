module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.Defs.DirStep
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.Sphere.DirStep

/-!
# Multiplication tested against an axial harmonic

III.2C.3, `main.tex` lines 11418–11440. In the middle entry of
(TM), multiplication is tested on the entire axial vector before
removing its two scalar projections.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


/-- With only multiplication present, the adjacent form is the product pairing. -/
theorem self_mode_only_product (a : 𝔽) (b c : Fin 6 → 𝓛) :
    selfModeInteraction ((1 : ℝ) • a) ((0 : ℝ) • a) ((0 : ℝ) • a) b c =
      selfModeProduct a b c := by
  rw [self_mode_line, one_mul, zero_mul, zero_mul, add_zero, add_zero]

/-- The product pairing is symmetric. -/
theorem self_mode_swap (a : 𝔽) (b c : Fin 6 → 𝓛) :
    selfModeProduct a b c = selfModeProduct a c b := by
  refine sum_congr rfl fun k _ => ?_
  rw [sphereMul_symm, real_inner_comm]

/-- Projecting the output of multiplication when tested by an axial harmonic. -/
theorem self_mode_product_axial (a : 𝔽) {i : ℕ} {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (b : Fin 6 → 𝓛) :
    selfModeProduct a b (selfModeAxial a φ) = ⟪dirStep 5 i a (selfModeAxis a b), φ⟫ := by
  rw [inner_dirStep_left _ _ _ hφ]
  simp only [selfModeProduct, selfModeAxial, selfModeAxis, sum_inner, real_inner_smul_left,
    real_inner_smul_right, sphereMul_symm]

/-- The action on the three weighted components of a field. -/
theorem self_mode_product_three (a : 𝔽) (b c d e : Fin 6 → 𝓛) (r s t : ℝ) :
    selfModeProduct a b (r • c + s • d + t • e) = r * selfModeProduct a b c +
      s * selfModeProduct a b d + t * selfModeProduct a b e := by
  simp only [selfModeProduct, Pi.add_apply, Pi.smul_apply, inner_add_right,
    real_inner_smul_right, sum_add_distrib, ← mul_sum]

end HarmonicMap
