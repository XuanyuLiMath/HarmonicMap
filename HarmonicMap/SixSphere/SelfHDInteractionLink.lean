module

public import HarmonicMap.SixSphere.SelfHDOriginal
public import HarmonicMap.SixSphere.SelfHDInteraction
public import HarmonicMap.SixSphere.SelfWSAdjacent
public import HarmonicMap.SixSphere.SelfWJExpansion
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.Defs.SelfWSStrong

/-!
# The integral of the original adjacent terms

III.4G.4 of `main.tex`. Use the coefficient expansion
of (WJ) in the unreflected displacement.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- The original adjacent integral, using the moment coefficients of (WJ). -/
theorem self_hd_interaction_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let P₀ := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P₀ (u (Z t w))
    let q := fun t w => p t w - w
    let d := fun t w => P₀ (conformalField u a (Z t w))
    let b := P₀ ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P₀ (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := fun t => selfHDInteraction (q t) (d t) t b v
    Integrable Y ν ∧ selfWSAdjacent u e f = ∫ t, Y t ∂ν := by
  intro B a r Z P₀ p q d₀ b m v ν Y
  let C := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let x := fun t : ℝ => t ^ 2
  let s := fun t => 1 - x t
  let q₁ := fun t => x t - 1 / 7
  let Pq := fun t => m + (21 / 8 * q₁ t) • b
  let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
    (s t • m + (1 - 1.25 * s t) • b)
  let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
    (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
  let g₀ := fun t w => (⟪w, p t w⟫ : ℝ)
  let G₀ := fun t w => (⟪conformalField u a (Z t w), C w⟫ : ℝ)
  let e' := EuclideanSpace.basisFun (Fin 6) ℝ
  let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p t x - x) w (e' i), e' i⟫ : ℝ)
  let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
  let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
  let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
  let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
  let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
  let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
  let AdjStrong := fun t w => 1 / 2 * ⟪w, J t⟫ * ‖q t w‖ ^ 2 +
    ⟪q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
    2 * ⟪q t w, d t⟫ * Tr t w - 2 * t * ⟪q t w, D t⟫ * G₀ t w
  let S := fun t => ∫ η : 𝕋, AdjStrong t η ∂σ
  have hi : Integrable S ν := (self_ws_adjacent hu e f).1
  have he : S =ᵐ[ν] Y := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have ht' := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
    obtain ⟨hf, hd, hg⟩ := self_hd_original hu e f t ht'
    have hJ : J t = selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v :=
      self_wj_expansion m b t ht'
    refine Eq.trans ?_ (self_hd_interaction (p t) (d₀ t) t b v hf hd).symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hG : G₀ t η = (⟪(η : 𝔽), d₀ t η⟫ : ℝ) := (hg η).symm
    dsimp only [AdjStrong]
    rw [hJ, hG]
    rfl
  exact ⟨hi.congr he, integral_congr_ae he⟩

end HarmonicMap
