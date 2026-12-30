module

public import HarmonicMap.SixSphere.SelfMSHigh
public import HarmonicMap.SixSphere.SelfMTLow
public import HarmonicMap.SixSphere.SelfMQStar
public import HarmonicMap.SixSphere.SelfMRIntegral

/-!
# The actual signed source in the radial integral

III.6B.4 of `main.tex`. Transfer both derivatives, then add the two mean
corrections. The same measure is used for the fixed minimizer.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The integral of (FL2) equals the three signed terms in the even comparison. -/
theorem self_mt_integral (a : 𝔼) (ha : ‖a‖ = 1) (p g δ c h₀ u : ℝ) (b v m : 𝔽) (S₀ : 𝕄)
    {W D : ℝ → 𝓦} (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := selfLSFixed b v h₀ S₀
    let V := fun t => selfLSSource b v (W t).1 (W t).2.1 (W t).2.2
      (D t).1 (D t).2.1 (D t).2.2 t
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Q := fun t => selfMEForm b v (P t) t (1 - 0.16) (1 - 0) (1 - 0)
      (W t).1 (W t).2.1 (W t).2.2 (D t).1 (D t).2.1 (D t).2.2
    let L := fun t => selfMJLinear h₀ u (W t).1 S₀ (W t).2.1
    let F := selfMSForm ν p g δ c h₀ u b v m S₀
    (∫ t, F t (W t) ∂ν) =
      (∫ t, Q t ∂ν) + (∫ t, selfLSPair (V t) (selfLTStar ν p g δ c U t) ∂ν) +
        ∫ t, L t ∂ν := by
  intro ν U V P Q L F
  let X := selfLTStar ν p g δ c U
  let Y := selfMQStar ν p g δ c U
  let B := fun t : ℝ => (21 / 4 * t * (1 - t ^ 2)) • b
  let K := fun t => selfMSLow b v (P t) (B t) t (W t)
  let J := fun t => selfMSHigh b v (X t) (Y t) t (W t)
  obtain ⟨hx, hy, dx⟩ := self_mq_star ν p g δ c U
  have h₁ : Integrable K ν ∧ (∫ t, Q t ∂ν) = ∫ t, K t ∂ν :=
    self_mt_low a ha b v m hw hd dw
  have h₂ : Integrable J ν ∧ (∫ t, selfLSPair (V t) (X t) ∂ν) = ∫ t, J t ∂ν :=
    (self_ms_high a ha b v hw hd hx.continuousOn hy.continuousOn dw dx).2
  have iL : Integrable L ν := by
    apply self_pair_integrable a ha
    have cp : ContinuousOn (fun t => ∑ i, ∑ j, S₀ i j * (W t).2.1 i j) (Icc (-1) 1) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (self_le_mat_entry hw.snd.fst i j)
    exact (continuousOn_const (c := 2 * u)).mul
      (((continuousOn_const (c := h₀)).mul hw.fst).sub cp)
  change _ = (∫ t, Q t ∂ν) + (∫ t, selfLSPair (V t) (X t) ∂ν) + ∫ t, L t ∂ν
  rw [h₁.2, h₂.2, ← integral_add h₁.1 h₂.1, ← integral_add (h₁.1.fun_add h₂.1) iL]
  rfl

end HarmonicMap
