module

public import HarmonicMap.Defs.SelfNO

/-!
# Regrouping the projected products

III.7B.6–7 of `main.tex`. Use a separate scalar multiplier
for each ordered pair of inputs. Each block has a signed
projection and an absolute price on its tail.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The projections and tail bound of a product with arbitrary shift triple. -/
def selfNPRow (ν : Measure ℝ) (P : ℝ → 𝓡) (x y z : 𝓡) (l m n : ℝ) : Prop :=
  ∀ q, selfNLBound ν (fun t => selfNJDot (P t) q)
    (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm l m n q)

/-- A block with angular multipliers in the order bb, bv, vb, vv. -/
noncomputable def selfNPBlock (A B C D : ℝ) (r s u v : 𝓡) : ℝ :=
  A * selfNJDot r u + B * selfNJDot r v + C * selfNJDot s u + D * selfNJDot s v

/-- The estimate on the same block above degree seven. -/
noncomputable def selfNPCost (A B C D l m n a b c : ℝ) (u v : 𝓡) : ℝ :=
  |A| * selfNLNorm l m n u + |B| * selfNLNorm l m n v +
    |C| * selfNLNorm a b c u + |D| * selfNLNorm a b c v

/-- The three signed terms of the low trace against the three vector products. -/
noncomputable def selfNPLow (X V Y x y z : ℝ) : ℝ :=
  X ^ 2 * x + Y * y + V ^ 2 * z

end HarmonicMap
