module

public import HarmonicMap.SixSphere.SelfLFIntegral
public import HarmonicMap.SixSphere.SelfLAZeroLink

/-!
# The mean interaction of a link with the linear mode

III.6A.4 and III.6B.1 of `main.tex`. Retain the entire derivative of the
linear coefficient when transferring the derivative off the mean.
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

/-- The source on the full angular average at the actual frame. -/
theorem self_lf_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) (b v : 𝔽) :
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
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => selfLAZeroHigh b v (F t) (X t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t))
    let W := fun t => selfLFForm b v (F t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t)) (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t))
      (selfAKSkew (E₁ t))
    Integrable W ν ∧ (∫ t, H t ∂ν) = ∫ t, W t ∂ν := by
  intro ι a r Z M₁ D₁₁ O E₁ V N F X M₀ m S₀ h₀ ν H W
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  obtain ⟨hx, hX, hdx⟩ := self_ec_profile hu e f 1 0
  obtain ⟨hy, hY, hdy⟩ := self_ec_profile hu e f 1 1
  exact self_lf_integral a (e.norm_eq_one _) b v h₀ S₀ hs ht F X O E₁ hx hy hX hY hdx hdy
    (self_la_profile hu e f)

end HarmonicMap
