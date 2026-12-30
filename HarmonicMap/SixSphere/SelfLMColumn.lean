module

public import HarmonicMap.SixSphere.SelfLLSubspace

/-!
# Testing one angular component of the derivative form

III.6B.2 of `main.tex`. Continuous linear maps preserve the
weighted derivative and the parity of the profile.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The radial estimate on the image of an angular projection. -/
theorem self_lm_column (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, B (-t) = B t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • T t) t)
    {J : ℕ} {P : 𝓑 → 𝓛} (hP : ∃ Q : 𝓑 →L[ℝ] 𝓛, ∀ y, Q y = P y)
    (hm : ∀ t, P (B t) ∈ sphericalHarmonic 5 J)
    (hm' : ∀ t, P (T t) ∈ sphericalHarmonic 5 J)
    (C : ℝ) {L k τ b : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) (hc : 0 ≤ b) (hw : 0 < selfLKW L b) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := fun t => selfLLForm C L k b t (‖P (B t)‖ ^ 2) (‖P (T t)‖ ^ 2)
    Integrable Z ν ∧ selfLLBound ν C L k τ b (fun t => P (B t)) ≤
      (∫ t, Z t ∂ν) + 14 * τ * ‖selfLHQ ν (fun t => P (B t))‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ := hP
  have h : P = Q := (funext hQ).symm
  subst P
  refine self_ll_subspace (sphericalHarmonic 5 J) a ha
    (Q.continuous.comp_continuousOn hb) (Q.continuous.comp_continuousOn ht) hm hm'
    ?_ ?_ hk hτ hc hw
  · exact fun t h => congrArg Q (he t h)
  · intro t h
    exact (Q.hasFDerivAt.comp_hasDerivAt t (hd t h)).congr_deriv (map_smul Q _ _)

end HarmonicMap
