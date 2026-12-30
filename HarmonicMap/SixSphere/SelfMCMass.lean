module

public import HarmonicMap.SixSphere.SelfMCMatrix
public import HarmonicMap.SixSphere.SelfMCPrice
public import HarmonicMap.SixSphere.SelfLUContinuous
public import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# The integrated four-row price

III.6B.3 of `main.tex`. Use the same entrywise prices
before and after integration.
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

private theorem mc_integral (a : 𝔼) (ha : ‖a‖ = 1) (w y z n : ℝ)
    {X : ℝ → 𝓧} (hx : ContinuousOn X (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfLUPrice w y z n (X t)) ν ∧
    (∫ t, selfLUPrice w y z n (X t) ∂ν) =
      selfMCPrice w y z n (∫ t, (X t).1 ^ 2 ∂ν) (∫ t, ‖(X t).2.1‖ ^ 2 ∂ν)
        (∫ t, ‖(X t).2.2.1‖ ^ 2 ∂ν) (∫ t, ‖(X t).2.2.2.1‖ ^ 2 ∂ν)
        (∫ t, ‖(X t).2.2.2.2.1‖ ^ 2 ∂ν) (∫ t, ‖(X t).2.2.2.2.2‖ ^ 2 ∂ν) := by
  intro ν
  refine ⟨self_pair_integrable a ha ((self_lu_price_continuous w y z n).comp_continuousOn hx),
    ?_⟩
  have h0 : Integrable (fun t => (X t).1 ^ 2) ν :=
    self_pair_integrable a ha (hx.fst.pow 2)
  have h1 : Integrable (fun t => ‖(X t).2.1‖ ^ 2) ν :=
    self_pair_integrable a ha (hx.snd.fst.norm.pow 2)
  have h2 : Integrable (fun t => ‖(X t).2.2.1‖ ^ 2) ν :=
    self_pair_integrable a ha (hx.snd.snd.fst.norm.pow 2)
  have h3 : Integrable (fun t => ‖(X t).2.2.2.1‖ ^ 2) ν :=
    self_pair_integrable a ha (hx.snd.snd.snd.fst.norm.pow 2)
  have h4 : Integrable (fun t => ‖(X t).2.2.2.2.1‖ ^ 2) ν :=
    self_pair_integrable a ha (hx.snd.snd.snd.snd.fst.norm.pow 2)
  have h5 : Integrable (fun t => ‖(X t).2.2.2.2.2‖ ^ 2) ν :=
    self_pair_integrable a ha (hx.snd.snd.snd.snd.snd.norm.pow 2)
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  have i₁ := (h0.const_mul (5 / 36)).const_mul (w * y)
  have i₂ := (h1.const_mul (1 / 144)).const_mul (u * y)
  have i₃ := ((h2.const_mul (3 / 16)).fun_add (h3.const_mul (1 / 24))).const_mul z
  have i₄ := ((h4.const_mul (1 / 60)).fun_add (h5.const_mul 0.30)).const_mul (v * n)
  change (∫ t, selfMCPrice w y z n ((X t).1 ^ 2) (‖(X t).2.1‖ ^ 2)
    (‖(X t).2.2.1‖ ^ 2) (‖(X t).2.2.2.1‖ ^ 2)
    (‖(X t).2.2.2.2.1‖ ^ 2) (‖(X t).2.2.2.2.2‖ ^ 2) ∂ν) = _
  dsimp only [selfMCPrice]
  rw [integral_add ((i₁.fun_add i₂).fun_add i₃) i₄, integral_add (i₁.fun_add i₂) i₃,
    integral_add i₁ i₂]
  simp only [v, u, integral_const_mul, integral_add (h2.const_mul (3 / 16)) (h3.const_mul (1 / 24)),
    integral_add (h4.const_mul (1 / 60)) (h5.const_mul 0.30)]

/-- Integrated form of the angular estimate, expressed with scalar tests. -/
theorem self_mc_mass (a : 𝔼) (ha : ‖a‖ = 1) (w y z n : ℝ)
    (X : ℝ → ℝ → ℝ → 𝓧)
    (hx : ContinuousOn (X 1 0) (Icc (-1) 1)) (hy : ContinuousOn (X 0 1) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMCRows (selfLZMass ν) w y z n X =
      ∫ t, selfLUPair w y z n (X 1 0 t) (X 0 1 t) ∂ν := by
  intro ν
  unfold selfMCRows
  rw [self_mc_matrix_mass a ha (X := fun B V t => (X B V t).2.1)
    hx.snd.fst hy.snd.fst]
  rw [self_mc_matrix_mass a ha (X := fun B V t => (X B V t).2.2.1)
    hx.snd.snd.fst hy.snd.snd.fst]
  rw [self_mc_matrix_mass a ha (X := fun B V t => (X B V t).2.2.2.1)
    hx.snd.snd.snd.fst hy.snd.snd.snd.fst]
  rw [self_mc_matrix_mass a ha (X := fun B V t => (X B V t).2.2.2.2.1)
    hx.snd.snd.snd.snd.fst hy.snd.snd.snd.snd.fst]
  rw [self_mc_matrix_mass a ha (X := fun B V t => (X B V t).2.2.2.2.2)
    hx.snd.snd.snd.snd.snd hy.snd.snd.snd.snd.snd]
  obtain ⟨i₁, h₁⟩ := mc_integral a ha w y z n hx
  obtain ⟨i₂, h₂⟩ := mc_integral a ha w y z n hy
  unfold selfLUPair ν
  rw [integral_add (i₁.div_const 20) (i₂.div_const 280), integral_div, integral_div, h₁, h₂]
  exact self_mc_price w y z n _ _ _ _ _ _ _ _ _ _ _ _

end HarmonicMap
