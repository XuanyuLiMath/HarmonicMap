module

public import HarmonicMap.SixSphere.SelfLVBound
public import HarmonicMap.SixSphere.SelfMDMass
public import HarmonicMap.SixSphere.SelfMDMean
public import HarmonicMap.SixSphere.SelfLUWeights
import Mathlib.Tactic.Positivity

/-!
# The two costs for the varying column

III.6B.3 of `main.tex`. Use the inverse costs on the full
norms and the excess coefficients on the projections.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The two tests together bound the actual varying quadratic source. -/
theorem self_md_bound (a : 𝔼) (ha : ‖a‖ = 1)
    (b v : 𝔽) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (ce : ∀ t, h (-t) = h t ∧ S (-t) = S t ∧ N (-t) = N t)
    (cd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h (h' t / (1 - t ^ 2)) t ∧
      (∀ i j, HasDerivAt (fun z => S z i j) (S' t i j / (1 - t ^ 2)) t) ∧
      ∀ i j, HasDerivAt (fun z => N z i j) (N' t i j / (1 - t ^ 2)) t)
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t)
    {w : ℝ} (hw : 1 < w)
    {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let y := (selfLQY p g δ c)⁻¹
    let z := (selfLQZ p g δ c)⁻¹
    (∫ t, Real.sqrt (1 - t ^ 2) * h t ∂ν) = 0 →
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * S t i j ∂ν) = 0) →
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * N t i j ∂ν) = 0) →
    selfLTVariable ν p g δ c f ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) *
        (selfMDFull ν w y z z h S N h' S' N' +
          selfMDMean ν w (selfLQMuY p g δ c) (selfLQMuZ p g δ c) (selfLQMuN p g δ c) h S N) := by
  intro ν f δ c y z mh ms mn
  obtain ⟨hz, hy, hmy, hmz, hmn, -⟩ := self_lu_weights hp hp' hg hg' hm
  have iy : 0 ≤ y := inv_nonneg.mpr (hz.le.trans hy)
  have iz : 0 ≤ z := inv_nonneg.mpr hz.le
  refine (self_lv_bound a ha b v hh hs hn hh' hs' hn' he he' hw hp hp' hg hg' hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add
    (self_md_mass a ha hh hs hn hh' hs' hn' ce cd hw iy iz iz mh ms mn)
    (self_md_mean a ha hh hs hn hh' hs' hn' cd hw hmy hmz (hmy.trans hmn) mh ms mn)

end HarmonicMap
