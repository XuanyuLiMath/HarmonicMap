module

public import HarmonicMap.SixSphere.SelfMTIntegral
public import HarmonicMap.SixSphere.SelfMTProfiles
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfMSForm
public import HarmonicMap.SixSphere.SelfMSLinear

/-!
# The projected source on the smooth link

III.6B.4 of `main.tex`. The radial functional recovers all three signed
terms with the same moment vectors and minimizing polynomial.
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

/-- Projection and both adjoint placements for (FL2) on the singular frame. -/
theorem self_mt_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (p g δ c u₀ : ℝ) (b v m : 𝔽) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let M₀ := 75 * Real.pi / 256
    let m₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m₀)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let U := selfLSFixed b v h₀ S₀
    let V := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Q := fun t => selfMEForm b v (P t) t (1 - 0.16) (1 - 0) (1 - 0)
      (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let F := selfMSForm ν p g δ c h₀ u₀ b v m S₀
    selfMPLinear ν (selfMRTrace F) (selfMRSym F) (selfMRSkew F) h S N =
      (∫ t, Q t ∂ν) + (∫ t, selfLSPair (V t) (selfLTStar ν p g δ c U t) ∂ν) +
        ∫ t, selfMJLinear h₀ u₀ (h t) S₀ (S t) ∂ν := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m₀ S₀ h₀ ν h S N h' S' N' U V P Q F
  let W := fun t => (h t, S t, N t)
  let D := fun t => (h' t, S' t, N' t)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', he, -⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  have hw : ContinuousOn W (Icc (-1) 1) := hh.prodMk (hs.prodMk hn)
  have hd : ContinuousOn D (Icc (-1) 1) := hh'.prodMk (hs'.prodMk hn')
  have dw := self_mt_profiles hu e f h₀ S₀
  have hf : ∀ x, Continuous (fun t => F t x) := self_ms_form ν p g δ c h₀ u₀ b v m S₀
  have hl : ∀ t, ∀ x y : 𝓦, ∀ q : ℝ, F t (x + q • y) = F t x + q * F t y :=
    self_ms_linear ν p g δ c h₀ u₀ b v m S₀
  exact (self_mr_integral a ha F hf hl hh hs hn he).trans
    (self_mt_integral a ha p g δ c h₀ u₀ b v m S₀ hw hd dw)

end HarmonicMap
