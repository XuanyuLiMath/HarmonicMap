module

public import HarmonicMap.SixSphere.SelfNGMap
public import HarmonicMap.SixSphere.SelfLAProductLinear
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.Defs.SelfNB
public import HarmonicMap.Defs.SelfNG
public import HarmonicMap.Defs.SelfMZ

/-!
# The minimizer in angular coordinates

III.7B.4 of `main.tex`. Use the linearity of the column maps
before inserting the signed coefficients.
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

/-- Removing the angular maps from the three columns of the shift. -/
theorem self_ng_columns (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ) (S : 𝕄)
    (p g δ c t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U : (ℝ → 𝔽) → ℝ → 𝔽 := selfLRStar ν
      (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
    let J : (ℝ → 𝔽) → ℝ → 𝔽 := selfLRStar ν
      (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
    let K : (ℝ → 𝔽) → ℝ → 𝔽 := selfLRStar ν
      (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
    selfMZData ν b v h →
    selfLTStar ν p g δ c (selfLSFixed b v h S) t =
      (selfLSLine (U (selfLCVector b v h) t + toEuclideanLin S (U (selfLCLower b v) t)),
        selfLARaise S (J (selfLCRaise b v) t), selfLATangent S (K (selfLCTangent b v) t)) := by
  intro ν U J K hx
  obtain ⟨T, hT⟩ := self_ls_line
  obtain ⟨R, B, -, -, hR, hB, -⟩ := self_la_product_linear
  let L := fun i => (ContinuousLinearMap.proj i : 𝓑 →L[ℝ] 𝓛).comp (B S)
  have hl (i : Fin 6) (b : 𝔽) : L i b = selfLATangent S b i :=
    congrFun (hB S b) i
  have hy : ContinuousOn (selfNBLine b v h S) (Icc (-1) 1) :=
    hx.1.1.add ((toEuclideanLin S).continuous_of_finiteDimensional.comp_continuousOn hx.2.1.1)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h₁ := self_ng_map a ha hy T (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) t
    have h₂ := self_ng_add a ha hx.1.1 hx.2.1.1 (toEuclideanLin S).toContinuousLinearMap
      (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) t
    simp only [hT] at h₁
    exact h₁.trans (congrArg selfLSLine h₂)
  · have h₁ := self_ng_map a ha hx.2.2.1.1 (R S) (selfLPA 41.1 7.06 p g δ c)
      (selfLPP (-6.99) 2.255 p g δ) (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c) t
    simp only [hR] at h₁
    exact h₁
  · funext i
    have h₁ := self_ng_map a ha hx.2.2.2.1 (L i) (selfLPA 58 7.06 p g δ c)
      (selfLPP (-9.08) 2.255 p g δ) (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c) t
    simp only [hl] at h₁
    exact h₁

/-- Removing the angular maps from the three columns of the derivative. -/
theorem self_ng_deriv_columns (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ) (S : 𝕄)
    (p g δ c t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U : (ℝ → 𝔽) → ℝ → 𝔽 := selfMQDeriv ν
      (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
    let J : (ℝ → 𝔽) → ℝ → 𝔽 := selfMQDeriv ν
      (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
    let K : (ℝ → 𝔽) → ℝ → 𝔽 := selfMQDeriv ν
      (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
    selfMZData ν b v h →
    selfMQStar ν p g δ c (selfLSFixed b v h S) t =
      (selfLSLine (U (selfLCVector b v h) t + toEuclideanLin S (U (selfLCLower b v) t)),
        selfLARaise S (J (selfLCRaise b v) t), selfLATangent S (K (selfLCTangent b v) t)) := by
  intro ν U J K hx
  obtain ⟨T, hT⟩ := self_ls_line
  obtain ⟨R, B, -, -, hR, hB, -⟩ := self_la_product_linear
  let L := fun i => (ContinuousLinearMap.proj i : 𝓑 →L[ℝ] 𝓛).comp (B S)
  have hl (i : Fin 6) (b : 𝔽) : L i b = selfLATangent S b i :=
    congrFun (hB S b) i
  have hy : ContinuousOn (selfNBLine b v h S) (Icc (-1) 1) :=
    hx.1.1.add ((toEuclideanLin S).continuous_of_finiteDimensional.comp_continuousOn hx.2.1.1)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h₁ := self_ng_deriv_map a ha hy T (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) t
    have h₂ := self_ng_deriv_add a ha hx.1.1 hx.2.1.1 (toEuclideanLin S).toContinuousLinearMap
      (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) t
    simp only [hT] at h₁
    exact h₁.trans (congrArg selfLSLine h₂)
  · have h₁ := self_ng_deriv_map a ha hx.2.2.1.1 (R S) (selfLPA 41.1 7.06 p g δ c)
      (selfLPP (-6.99) 2.255 p g δ) (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c) t
    simp only [hR] at h₁
    exact h₁
  · funext i
    have h₁ := self_ng_deriv_map a ha hx.2.2.2.1 (L i) (selfLPA 58 7.06 p g δ c)
      (selfLPP (-9.08) 2.255 p g δ) (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c) t
    simp only [hl] at h₁
    exact h₁

end HarmonicMap
