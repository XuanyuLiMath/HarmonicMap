module

public import HarmonicMap.SixSphere.SelfNKInputs
public import HarmonicMap.SixSphere.SelfNIEval
public import HarmonicMap.SixSphere.SelfNKMix
public import HarmonicMap.Defs.SelfMS

/-!
# The signed product formula at a height

III.7B.5 of `main.tex`. Use a single list of weights for the two
parts of each lowering term.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- All six rows of (EV13) before projection onto a mode. -/
theorem self_nk_high (S : 𝕄) (h : ℝ) (T N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hr : Tᵀ = T) (hu : T.trace = 0) (hn : Nᵀ = -N)
    (b v : 𝔽) (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (t : ℝ) :
    let Z := selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
    let P := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 1 0 t) t
    let Q := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 0 1 t) t
    selfMSHigh b v (Z selfNGValue t) (Z selfNGDeriv t) t (h, T, N) =
      selfNKForm S b v h T N u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
        (P selfNJHY) (Q selfNJHY) (P selfNJRY) (Q selfNJRY) (P selfNJRA) (Q selfNJRA)
        (P selfNJRN) (Q selfNJRN) (P selfNJNY) (Q selfNJNY) (P selfNJNN) (Q selfNJNN) := by
  intro Z P Q
  dsimp only [selfMSHigh, Z, selfNGColumns, selfMSHighD]
  rw [self_ni_eval S h T N hs ht hr hu hn, self_ni_eval S h T N hs ht hr hu hn,
    self_nk_values S h T N b v _ _ _ t, self_nk_flux S h T N b v _ _ _ t]
  exact self_nk_mix S b v h T N u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
    (selfNJHY 1 0 t) (selfNJHY 0 1 t)
    (selfNJRY 1 0 t) (selfNJRY 0 1 t)
    (selfNJRA 1 0 t) (selfNJRA 0 1 t)
    (selfNJRN 1 0 t) (selfNJRN 0 1 t)
    (selfNJNY 1 0 t) (selfNJNY 0 1 t)
    (selfNJNN 1 0 t) (selfNJNN 0 1 t) t

end HarmonicMap
