module

public import HarmonicMap.SixSphere.SelfNTPointN
public import HarmonicMap.SixSphere.SelfNTUnits
public import HarmonicMap.SixSphere.SelfMSLinear

/-!
# Evaluating the skew profile entrywise

III.7B.7–8 of `main.tex`. Test (FL2) at the projected
matrix units. The constant part is accounted for before
the nonconstant projections are taken.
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
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Each actual matrix entry agrees with the signed row at the specified height. -/
theorem self_nw_entry_n (ν : Measure ℝ) (p g δ c h u : ℝ) (b v m : 𝔽)
    (hm : v = m + (0.2 : ℝ) • b) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) :
    let Z := selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
    let F := selfMSForm ν p g δ c h u b v m S
    selfLTStar ν p g δ c (selfLSFixed b v h S) = Z selfNGValue →
    selfMQStar ν p g δ c (selfLSFixed b v h S) = Z selfNGDeriv →
    ∀ t : ℝ, 0 ≤ 1 - t ^ 2 → ∀ i j : Fin 6,
      selfMRSkew F t i j =
      (let P := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 1 0 t) t
       let Q := fun f : ℝ → ℝ → ℝ → ℝ × ℝ => selfNJWeights (f 0 1 t) t
       let W := fun F => selfMYRadial F (Real.sqrt 6)⁻¹ t
       selfNTN S b v (W selfNHNBV)
        (selfNRDots (Real.sqrt 30)⁻¹ (P selfNJNY) (Q selfNJNY) u₁ u₂)
        (selfNRDots (Real.sqrt 30)⁻¹ (P selfNJNY) (Q selfNJNY) v₁ v₂)
        (selfNRDots 1 (P selfNJNN) (Q selfNJNN) k₁ k₂)) (selfNTUnitN i j) := by
  intro Z F h₁ h₂ t hr i j
  have hread := (self_nt_read F t (self_ms_linear ν p g δ c h u b v m S t) i j).2
  rw [← hread]
  exact self_nt_point_n ν p g δ c h u b v m hm S hs ht u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ t hr _
    (self_nt_shape i j).2.2 h₁ h₂

end HarmonicMap
