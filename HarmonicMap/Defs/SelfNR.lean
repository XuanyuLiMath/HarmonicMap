module

public import HarmonicMap.Defs.SelfNJ

/-!
# Coefficients of the matrix sources

III.7B.7 of `main.tex`. The diagonal pairs in each ordered
product are retained once. The mixed products remain separate
until symmetrization or antisymmetrization.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Bounds on four terms in the order bb, bv, vb, vv. -/
def selfNRWithin (r : 𝓒) (a b c d e f g h : ℝ) : Prop :=
  r.1 ∈ Set.Icc a b ∧ r.2.1 ∈ Set.Icc c d ∧
    r.2.2.1 ∈ Set.Icc e f ∧ r.2.2.2 ∈ Set.Icc g h

/-- The four ordered products, with a scale specific to the angular row. -/
noncomputable def selfNRDots (q : ℝ) (r s u v : 𝓡) : 𝓒 :=
  (q * selfNJDot r u, q * selfNJDot r v, q * selfNJDot s u, q * selfNJDot s v)

/-- Symmetric direct terms a, including (7B.5). -/
noncomputable def selfNRA (x : 𝓡) (r : 𝓒) : 𝓡 :=
  (x.1 + r.1, x.2.1 + r.2.1 + r.2.2.1, x.2.2 + r.2.2.2)

/-- The scalar contraction coefficients w. -/
noncomputable def selfNRW (A B : 𝓒) : 𝓡 :=
  (A.1 / 12 + B.1 / 24, (A.2.1 + A.2.2.1) / 12 + (B.2.1 + B.2.2.1) / 24,
    A.2.2.2 / 12 + B.2.2.2 / 24)

/-- The ordered symmetric coefficients f. -/
noncomputable def selfNRF (r A B : 𝓒) : 𝓒 :=
  let f := fun x a b c d : ℝ => x + b / 6 - a / 24 - d / 24 - c / 120
  (f r.1 A.1 A.1 B.1 B.1, f r.2.1 A.2.1 A.2.2.1 B.2.1 B.2.2.1,
    f r.2.2.1 A.2.2.1 A.2.1 B.2.2.1 B.2.1,
    f r.2.2.2 A.2.2.2 A.2.2.2 B.2.2.2 B.2.2.2)

/-- The mixed skew coefficient, including the sign of the lowering term. -/
noncomputable def selfNRSkew (x : ℝ) (n : 𝓒) : ℝ :=
  x + n.2.1 - n.2.2.1

/-- The ordered skew coefficients f. -/
noncomputable def selfNRSkewF (n D : 𝓒) : 𝓒 :=
  let f := fun x a b : ℝ => -x + b / 8 - a / 40
  (f n.1 D.1 D.1, f n.2.1 D.2.1 D.2.2.1,
    f n.2.2.1 D.2.2.1 D.2.1, f n.2.2.2 D.2.2.2 D.2.2.2)

end HarmonicMap
