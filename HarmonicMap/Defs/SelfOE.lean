module

public import HarmonicMap.Defs.SelfOB
public import HarmonicMap.Defs.SelfNW

/-!
# Products in the remaining symmetric square

III.7D.3 of `main.tex`. The direct mixed term acts on v
in the first product and appears only once.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The second vector in the product with b. -/
noncomputable def selfOEB (S : 𝕄) (b v : 𝔽) (k : ℝ) (a c : 𝓡) (f h : 𝓒) : 𝔽 :=
  (a.1 + k * c.1) • b + (a.2.1 + k * c.2.1) • v +
    (f.1 + k * h.1) • toEuclideanLin S b +
    (f.2.1 + k * h.2.1) • toEuclideanLin S v

/-- The second vector in the product with v. -/
noncomputable def selfOEV (S : 𝕄) (b v : 𝔽) (k : ℝ) (a c : 𝓡) (f h : 𝓒) : 𝔽 :=
  (a.2.2 + k * c.2.2) • v + (f.2.2.1 + k * h.2.2.1) • toEuclideanLin S b +
    (f.2.2.2 + k * h.2.2.2) • toEuclideanLin S v

/-- The projection of the sum of the two ordered products in (FI9). -/
noncomputable def selfOEProduct (b v x y : 𝔽) : 𝕄 :=
  selfNTRead selfNTUnitR (fun R => selfNTDirect R b x + selfNTDirect R v y)

end HarmonicMap
