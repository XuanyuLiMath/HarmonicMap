module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Calculus.HomExt

/-!
# Finite round and angular expansions

III.2A.1 and III.4E.3 of `main.tex`. The round harmonic of
degree j restricts to a sum of angular harmonics of degrees
k at most j. Their height factors are powers of the radius
times polynomials of degree at most j - k.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- A smooth representative on the sphere and its angular slices in a fixed frame. -/
def selfCylProfile (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (φ : 𝓛) (U : ℝ → 𝓗) : Prop :=
  let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
  let F := fun (z : ℝ) (w : 𝔽) => I (Real.sqrt (1 - z ^ 2) • w) + z • e (Fin.last 6)
  ∃ f : 𝔼 → ℝ, ContDiffOn ℝ ∞ (homExt f) {0}ᶜ ∧
    φ =ᵐ[μ] (fun ξ : 𝕊 => f ξ) ∧
    ∀ z ∈ Set.Icc (-1 : ℝ) 1, (U z : 𝕋 → ℝ) =ᵐ[σ] (fun η : 𝕋 => f (F z η))

/-- Round harmonics of degrees at most j, with no closure needed. -/
noncomputable def selfCylRound (j : ℕ) : Submodule ℝ 𝓛 :=
  Submodule.span ℝ {φ | ∃ i ≤ j, φ ∈ sphericalHarmonic 6 i}

/-- A height monomial times an angular harmonic, extended by zero off the height interval. -/
noncomputable def selfCylAtom (n k : ℕ) (v : 𝓗) : ℝ → 𝓗 :=
  fun z => if z ∈ Set.Icc (-1 : ℝ) 1 then (z ^ n * Real.sqrt (1 - z ^ 2) ^ k) • v else 0

/-- The separated functions of total degree at most j. -/
noncomputable def selfCylSpan (j : ℕ) : Submodule ℝ (ℝ → 𝓗) :=
  Submodule.span ℝ {U | ∃ n k, n + k ≤ j ∧
    ∃ v ∈ sphericalHarmonic 5 k, U = selfCylAtom n k v}

end HarmonicMap
