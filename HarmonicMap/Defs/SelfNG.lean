module

public import HarmonicMap.Defs.SelfMQ
public import HarmonicMap.Defs.SelfNF

/-!
# Signed shift data on the angular frame

III.7B.4 of `main.tex`. The same eight signed triples produce
both the polynomial and its cylindrical derivative in (FL2).
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- A single signed triple evaluated as a radial polynomial. -/
noncomputable def selfNGValue (r : 𝓡) (t : ℝ) : ℝ :=
  r.1 + selfZonal 2 t * r.2.1 + selfZonal 4 t * r.2.2

/-- The corresponding derivative, with weight 1 − t². -/
noncomputable def selfNGDeriv (r : 𝓡) (t : ℝ) : ℝ :=
  selfMQT 2 t * r.2.1 + selfMQT 4 t * r.2.2

/-- The angular realization in the coordinates of (FI13). -/
noncomputable def selfNGColumns (S : 𝕄) (b v : 𝔽)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (f : 𝓡 → ℝ → ℝ) (t : ℝ) : 𝓢 :=
  let F := fun x y => f x t • b + f y t • v
  (selfLSLine (F u₁ u₂ + toEuclideanLin S (F v₁ v₂)),
    selfLARaise S (F j₁ j₂), selfLATangent S (F k₁ k₂))

/-- All signed intervals from (FI13) in the order U, V, J, K. -/
def selfNGRanges (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) : Prop :=
  selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035 ∧
  selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0 ∧
  selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051 ∧
  selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012) ∧
  selfNFWithin j₁ 1.82 3.3 (-1.14) (-0.58) 0.124 0.221 ∧
  selfNFWithin j₂ (-3.43) (-2.02) (-0.43) (-0.096) 0.042 0.081 ∧
  selfNFWithin k₁ (-1.02) (-0.65) 0.086 0.258 (-0.172) (-0.1) ∧
  selfNFWithin k₂ (-3.12) (-2.13) (-0.354) (-0.077) 0.028 0.055

end HarmonicMap
