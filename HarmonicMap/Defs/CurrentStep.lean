module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Defs.DirStep
public import HarmonicMap.Defs.GradInner

/-!
# The components of the current of degree `2 i + 1`

`main.tex` lines 3168–3178: the projection of the current onto the gradients of the harmonics of
degree `2 i + 1` is a multiple of the vector `(2 i + 6) B_{2i}^+ - (2 i + 1) B_{2i+2}^-`.
`TestPairing` is the property of the test function that is used to find it.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `(2 i + 6) Π_{2i+1}((u_{2i} ∧ V)_p) - (2 i + 1) Π_{2i+1}((u_{2i+2} ∧ V)_p)`,
`V = normalizedHarmonic u`. -/
noncomputable def currentZ (p : Fin (k + 1) × Fin (k + 1)) (i : ℕ) : 𝓛 6 :=
  (2 * (i : ℝ) + 6) • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) p
    - (2 * (i : ℝ) + 1)
      • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) p

/-- `y` is a test function for `ψ_0, …, ψ_{N-1}`, `ψ_i` of degree `2 i + 1`: for every smooth `w`
the pairing `∫ w ⟨∇⟨ξ, a⟩, ∇y⟩` is the sum of the directional steps of `Π_{2i} w` and `Π_{2i+2} w`,
paired with `ψ_i`. -/
abbrev TestPairing (N : ℕ) (ψ : ℕ → 𝓛 6) (y : (𝔼 6) → ℝ) : Prop :=
  ∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
    (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N,
        ((2 * (i : ℝ) + 6) * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
          - (2 * (i : ℝ) + 1)
            * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫)

end HarmonicMap
