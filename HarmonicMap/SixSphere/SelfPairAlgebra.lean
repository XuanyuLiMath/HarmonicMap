module

public import HarmonicMap.Defs.SelfRadialPair
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.Sphere.LadderPolar

/-!
# Contraction algebra for the adjacent pairs

III.2C.4, `main.tex` lines 11444–11482. The mixed radial derivative
acts by the difference of the two contractions. This permits a
separate integration by parts in each fixed vector direction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Add vector coefficients in the contraction pairing. -/
theorem self_pair_add (a b : 𝔽) (x y : 𝓑) :
    selfPairI (a + b) x y = selfPairI a x y + selfPairI b x y := by
  simp only [selfPairI, selfModeAxis, PiLp.add_apply, add_smul, sum_add_distrib,
    inner_add_right]

/-- Subtract vector coefficients in the contraction pairing. -/
theorem self_pair_sub (a b : 𝔽) (x y : 𝓑) :
    selfPairI (a - b) x y = selfPairI a x y - selfPairI b x y := by
  simp only [selfPairI, selfModeAxis, PiLp.sub_apply, sub_smul, sum_sub_distrib,
    inner_sub_right]

/-- Extract a scalar profile from a directional coefficient. -/
theorem self_pair_smul (t : ℝ) (a : 𝔽) (x y : 𝓑) :
    selfPairI (t • a) x y = t * selfPairI a x y := by
  rw [selfPairI, self_mode_axis_smul, real_inner_smul_right, selfPairI]

/-- All three coefficients of the angular form. -/
theorem self_pair_form (a b c : 𝔽) (x y : 𝓑) :
    selfModeInteraction a b c x y = selfModeProduct a x y + selfPairI b x y +
      selfPairI c y x := rfl

/-- The skew angular form 𝒵. -/
theorem self_pair_skew (a : 𝔽) (x y : 𝓑) :
    selfModeInteraction 0 (-a) a x y = selfPairI a y x - selfPairI a x y := by
  have hz : selfModeProduct 0 x y = 0 := by
    have h (φ : 𝓛) : sphereMul 5 (0 : 𝔽) φ = 0 := by
      simpa only [zero_smul] using sphereMul_smul (0 : ℝ) a φ
    simp [selfModeProduct, h]
  have he : selfPairI (-a) x y = -selfPairI a x y := by
    simpa only [neg_one_smul, neg_one_mul] using self_pair_smul (-1) a x y
  rw [self_pair_form, hz, he, zero_add, neg_add_eq_sub]

/-- Subtract a scalar multiple in the contracted factor of I₁. -/
theorem self_pair_shift_left (a : 𝔽) (x X y : 𝓑) (s : ℝ) :
    selfPairI a (X - s • x) y = selfPairI a X y - s * selfPairI a x y := by
  simp only [selfPairI, selfModeContract, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
    sum_sub_distrib, ← smul_sum, inner_sub_left, real_inner_smul_left]

/-- Subtract a scalar multiple in the axial factor of I₁. -/
theorem self_pair_shift_right (a : 𝔽) (x y Y : 𝓑) (s : ℝ) :
    selfPairI a x (Y - s • y) = selfPairI a x Y - s * selfPairI a x y := by
  have he : selfModeAxis a (Y - s • y) = selfModeAxis a Y - s • selfModeAxis a y := by
    simp only [selfModeAxis, Pi.sub_apply, Pi.smul_apply, smul_sub, sum_sub_distrib,
      smul_sum, smul_comm s]
  simp only [selfPairI, he, inner_sub_right, real_inner_smul_right]

end HarmonicMap
