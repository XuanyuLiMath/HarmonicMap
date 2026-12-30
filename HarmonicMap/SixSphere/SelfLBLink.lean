module

public import HarmonicMap.SixSphere.SelfLBIntegral
public import HarmonicMap.SixSphere.SelfLAProfile
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfAKLinkProfiles

/-!
# The linear and cubic pair of a smooth link

III.6A.5 of `main.tex`. Use the same angular projections, frame and
cubic as the signed terms of the even comparison.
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

/-- The degree-one interaction minus the cubic shift, with both derivative placements. -/
theorem self_lb_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) (b v : 𝔽) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let q := fun z w => π₀ (u (Z z w)) - w
    let d := fun z w => π₀ (conformalField u a (Z z w))
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
    let y := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := selfLAM b v
    let d₁ := selfPairDOne b v
    let D₁ := selfPairD b v
    let P := selfPairP b v
    let T := fun t => selfAKSym (O t) - S₀
    let F := fun t => selfPairRaw 1 t (J t) (M t) (d₁ t) (D₁ t) (P t)
      (x 1 t) (x 2 t) (y 1 t) (y 2 t)
    let C := fun t => selfLBCubic (selfLBGamma t • S₀ + selfLBGammaVar t • T t)
    let Q := fun t => selfPairLeft 2 t 0 (J t) (M t) (d₁ t) (D₁ t) (P t) (x 2 t) (C t) (y 2 t)
    let A := fun t => selfLBFixed b v h₀ S₀ t (x 2 t)
    let B := fun t => selfLBVarying b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      t (x 2 t) (y 2 t)
    Integrable F ν ∧ Integrable Q ν ∧ Integrable A ν ∧ Integrable B ν ∧
      (∫ t, F t ∂ν) - (∫ t, Q t ∂ν) = (∫ t, A t ∂ν) + ∫ t, B t ∂ν := by
  intro ι a r Z π₀ q d G D M₁ O x y M₀ m S₀ h₀ ν J M d₁ D₁ P T F C Q A B
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  obtain ⟨hx, hX, hdx⟩ := self_ec_profile hu e f 1 1
  obtain ⟨hy, hY, hdy⟩ := self_ec_profile hu e f 1 2
  have hS := (self_ak_link_profiles hu e f 1).1
  simp only [one_smul] at hS
  refine self_lb_integral a (e.norm_eq_one _) b v h₀ S₀ hs ht O hS hx hy hX hY hdx hdy ?_
  intro t ht
  exact ⟨(self_la_profile hu e f t ht).2.2.1, fun _ => harmonicProj_mem _ _ _,
    fun _ => harmonicProj_mem _ _ _⟩

end HarmonicMap
