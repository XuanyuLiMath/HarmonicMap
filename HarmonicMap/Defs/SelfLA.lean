module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Defs.SelfOCFiveRows

/-!
# The radial coefficients of the even interactions

III.6A.3–5 of `main.tex`. The direction b is the strong quadratic
moment and v is the shifted strong mean. The two versions of G and H
correspond to the two placements of the radial derivative.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Coefficient of b in U = J + M as a polynomial in the squared radius. -/
noncomputable def selfLAUB (s : ℝ) : ℝ :=
  289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3

/-- Coefficient of v in U = J + M as a polynomial in the squared radius. -/
noncomputable def selfLAUV (s : ℝ) : ℝ :=
  102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3

/-- The combined undifferentiated coefficient of (6A.1). -/
noncomputable def selfLAU (b v : 𝔽) (z : ℝ) : 𝔽 :=
  selfLAUB (1 - z ^ 2) • b + selfLAUV (1 - z ^ 2) • v

/-- The two columns of M in (6A.1). -/
noncomputable def selfLAM (b v : 𝔽) (z : ℝ) : 𝔽 :=
  let r := Real.sqrt (1 - z ^ 2)
  selfOCFiveMB r • b + selfOCFiveMV r • v

/-- G for the degree-zero pair with the linear mode differentiated. -/
noncomputable def selfLAG (b v : 𝔽) (z : ℝ) : 𝔽 :=
  (2 : ℝ) • selfPairDOne b v z + selfPairP b v z

/-- G tilde for the degree-zero pair with the mean differentiated. -/
noncomputable def selfLAGDual (b v : 𝔽) (z : ℝ) : 𝔽 :=
  (8 : ℝ) • selfPairDOne b v z - selfPairP b v z

/-- H for the degree-one pair with the linear mode differentiated. -/
noncomputable def selfLAH (b v : 𝔽) (z : ℝ) : 𝔽 :=
  (10 : ℝ) • selfPairDOne b v z - selfPairP b v z

/-- H tilde for the degree-one pair with the quadratic differentiated. -/
noncomputable def selfLAHDual (b v : 𝔽) (z : ℝ) : 𝔽 :=
  (4 : ℝ) • selfPairDOne b v z + selfPairP b v z

end HarmonicMap
