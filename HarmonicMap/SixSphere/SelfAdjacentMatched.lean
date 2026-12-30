module

public import HarmonicMap.SixSphere.SelfAdjacentSplit
public import HarmonicMap.SixSphere.SelfAdjacentProfile
public import HarmonicMap.SixSphere.SelfStrongBasis
public import HarmonicMap.SixSphere.SelfStrongFrame

/-!
# The strong correction in the matched frames

III.2B.3, `main.tex` lines 11090–11151. Use the signed moments
in III.2A.1 and the polynomial extension of E_b. The correction
uses the source representative of j in (AF) and (JC).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- (2B.2) with the prescribed strong moment vector and the two angular averages. -/
theorem self_adjacent_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) (hT : T (e (Fin.last 6)) = 0) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let C := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let b := P₀ ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P₀ (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.10 * z ξ ^ 2
    let g := fun ξ : 𝔼 => (⟪ξ, B j⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let S := fun ξ => -75 * 1.69 * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * g ξ * τ ξ)
    let ν := (μ).map (fun ξ : 𝕊 => z ξ)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => P₀ (U t w)
    let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
    let G := fun t w => (⟪conformalField u a (F t w), C w⟫ : ℝ)
    let e' := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p₀ t x - x) w (e' i), e' i⟫ : ℝ)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    let Adj := fun t w => 1 / 2 * ⟪w, J t⟫ * N t w +
      ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
      2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G t w
    let f₀ := fun t => ∫ η : 𝕋, Q t η ∂σ
    let G₁ := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let l := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪f₀ t, j⟫ +
      (⟪f₀ t, M t • j + P t⟫ + ⟪G₁ t, E t⟫)
    ⟪a, B j⟫ = (0 : ℝ) ∧ ‖B j‖ = ‖j‖ ∧ T (B j) = C j ∧
    Integrable l ν ∧ Integrable (fun t => ∫ η : 𝕋, Adj t η ∂σ) ν ∧
      (∫ ξ : 𝕊, S ξ ∂μ) =
        -75 * 1.69 * ⟪m, j⟫ + (∫ t, l t ∂ν) + ∫ t, ∫ η : 𝕋, Adj t η ∂σ ∂ν := by
  intro B a a' P₀ C b m v j x s q Pq W E
  obtain ⟨hj, hn, hj', -⟩ := self_strong_frame e f T ht hT j
  refine ⟨hj, hn, hj', ?_⟩
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨C', hC, h', hadj⟩ := self_strong_basis f
  have hb : ⇑B' = B := funext hB
  have hc : ⇑C'.toContinuousLinearMap.adjoint = P₀ := hadj
  have hBC (w : 𝔽) : T (B' w) = C' w := by
    rw [hB, hC]
    exact (self_strong_frame e f T ht hT w).2.2.1
  have he : Continuous E := (self_adjacent_profile m b).1
  have hx := self_adjacent_split hu hharm B' C' a h (e.norm_eq_one _) a' h' (f.norm_eq_one _)
    T hT hBC b v j he
  have hC' : ⇑C' = C := funext hC
  rw [hb, hc, hC'] at hx
  exact hx

end HarmonicMap
