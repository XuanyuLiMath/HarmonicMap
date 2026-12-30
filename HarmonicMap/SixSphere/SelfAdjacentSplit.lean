module

public import HarmonicMap.SixSphere.SelfAdjacent
public import HarmonicMap.SixSphere.SelfAdjacentMean
public import HarmonicMap.SixSphere.SelfAdjacentLines
import HarmonicMap.SixSphere.SelfAdjacentTotals
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Separating the two contributions to (2B.2)

III.2B.3, `main.tex` lines 11106–11124. For continuous radial
coefficients the two contributions are separately integrable.
Extract the constant part of the linear average using the
spherical mean of u.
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

/-- The linear expression in the two angular moments and the adjacent terms of (2B.2). -/
theorem self_adjacent_split {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (a' : 𝔼) (h' : ∀ w, ⟪C w, a'⟫ = (0 : ℝ)) (ha' : ‖a'‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ht : ∀ w, T (B w) = C w)
    (b v j : 𝔽) {E : ℝ → 𝔽} (he : Continuous E) :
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
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
    let G := fun t w => (⟪conformalField u a (F t w), C w⟫ : ℝ)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p₀ t x - x) w (e i), e i⟫ : ℝ)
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
    let m := C.toContinuousLinearMap.adjoint (sphereAverage u)
    let f := fun t => ∫ η : 𝕋, Q t η ∂σ
    let G₁ := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let l := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪f t, j⟫ +
      (⟪f t, M t • j + P t⟫ + ⟪G₁ t, E t⟫)
    Integrable l ν ∧ Integrable (fun t => ∫ η : 𝕋, Adj t η ∂σ) ν ∧
      (∫ ξ : 𝕊, S ξ ∂μ) =
        -75 * 1.69 * ⟪m, j⟫ + (∫ t, l t ∂ν) + ∫ t, ∫ η : 𝕋, Adj t η ∂σ ∂ν := by
  intro z k g τ p S ν r F U p₀ g₀ G e Tr y Q N M L d D P J
    Adj m f G₁ l
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let k' := fun t : ℝ => -75 * 1.69 - 2 * (8.67 + 1.02 * t ^ 2)
  let V := fun t => M t • j + P t
  let Lin := fun t (η : 𝕋) => k' t * ⟪Q t η, j⟫ +
    (⟪Q t η, V t⟫ + ⟪(η : 𝔽), E t⟫ * (g₀ t η - 1))
  have hk : Continuous k' := by unfold k'; fun_prop
  have hv : Continuous V := by unfold V M P r; fun_prop
  obtain ⟨iL, hL⟩ := self_adjacent_lines hu B C a h ha j hk hv he
  obtain ⟨hf, hm⟩ := self_adjacent_mean hu B C a h ha j
  obtain ⟨hi, hi', hS⟩ := self_adjacent hu hharm B C a h ha a' h' ha' T hT ht b v j E
  rw [hS]
  refine self_adjacent_totals (L := Lin) (A := fun t η => Adj t η)
    (f := fun t => ⟪f t, j⟫) (g := l) (-75 * 1.69) iL hi hi' hf hm ?_
  filter_upwards [hL] with t hl
  have hl' : (∫ η : 𝕋, Lin t η ∂σ) =
      k' t * ⟪f t, j⟫ + (⟪f t, V t⟫ + ⟪G₁ t, E t⟫) := hl
  rw [hl']
  unfold k' l V
  ring

end HarmonicMap
