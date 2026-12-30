module

public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Radial integrands for an adjacent angular pair

III.2C.4, `main.tex` lines 11444–11482. The variable t is height,
so the radial derivative of a profile is (1 − t²) times its ordinary
derivative. The scalar δ takes values zero and one for even and odd
profiles. All formulas are evaluated away from zero before integration.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => Fin 6 → 𝓛

/-- The radial profile d₁. -/
noncomputable def selfPairDOne (b v : 𝔽) (t : ℝ) : 𝔽 :=
  (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v

/-- The coefficient D_d of the radial derivative. -/
noncomputable def selfPairD (b v : 𝔽) (t : ℝ) : 𝔽 :=
  (13 + 6 * t ^ 2) • b + (16 : ℝ) • v

/-- The correction P_d given by radial divergence. -/
noncomputable def selfPairP (b v : 𝔽) (t : ℝ) : 𝔽 :=
  (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v

/-- The first contraction pairing with a fixed direction. -/
noncomputable def selfPairI (d : 𝔽) (x y : 𝓑) : ℝ :=
  ⟪selfModeContract x, selfModeAxis d y⟫

/-- Before integrating either radial derivative. The vectors x and y are the
two angular harmonics, with their radial derivatives X and Y. -/
noncomputable def selfPairRaw (i : ℕ) (t : ℝ) (J M d D P : 𝔽) (x y X Y : 𝓑) : ℝ :=
  selfModeInteraction J (M + P - (2 * (i : ℝ) + 8) • d)
    (M + P + (2 * (i : ℝ) + 2) • d) x y -
    2 * t * (selfPairI D X y + selfPairI D Y x)

/-- (HT2) with the first input differentiated. -/
noncomputable def selfPairLeft (i : ℕ) (t δ : ℝ) (J M d D P : 𝔽) (x y X : 𝓑) : ℝ :=
  let H := (2 * (i : ℝ) + 8) • d - P + (2 * δ) • D
  selfModeInteraction J (M - H) (M + H) x y +
    2 * t * selfModeInteraction 0 (-D) D (X - (δ / t) • x) y

/-- (HT2) with the second input differentiated. -/
noncomputable def selfPairRight (i : ℕ) (t δ : ℝ) (J M d D P : 𝔽) (x y Y : 𝓑) : ℝ :=
  let H := (2 * (i : ℝ) + 2) • d + P - (2 * δ) • D
  selfModeInteraction J (M - H) (M + H) x y -
    2 * t * selfModeInteraction 0 (-D) D x (Y - (δ / t) • y)

/-- Symmetric average of the two forms, independent of the choice of parity. -/
noncomputable def selfPairAverage (i : ℕ) (t : ℝ) (J M d D : 𝔽) (x y X Y : 𝓑) : ℝ :=
  let H := (2 * (i : ℝ) + 5) • d
  selfModeInteraction J (M - H) (M + H) x y +
    t * selfModeInteraction 0 (-D) D X y - t * selfModeInteraction 0 (-D) D x Y

/-- Divergence term for transferring a derivative between the factors of I₁. -/
noncomputable def selfPairDiv (t : ℝ) (d D P : 𝔽) (x y X Y : 𝓑) : ℝ :=
  t * (selfPairI D X y + selfPairI D x Y) + selfPairI ((3 : ℝ) • d - P) x y

end HarmonicMap
