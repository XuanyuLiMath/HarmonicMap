module

public import HarmonicMap.SixSphere.SelfHBTwoOdd
public import HarmonicMap.SixSphere.SelfHBOddCoeff
public import HarmonicMap.SixSphere.SelfHBOddWeights

/-!
# Latitude coefficients in the odd spherical estimate

III.5D.2 and III.6A.1 of `main.tex`. The zonal series for (FO3) is charged to the
same odd projection as the quadratic energy.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- A single coordinate with the exact odd zonal series. -/
theorem self_hb_odd_coordinate {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g a₀ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := -1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun ξ => (y ξ - y (-ξ)) / 2
    let Y := fun t => ∫ η : 𝕋, (⟪u (Z t η), f k.castSucc⟫ : ℝ) ∂σ
    let W := fun t => (Y t - Y (-t)) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := fun t => ‖x t k‖ ^ 2
    let J := fun t => (‖X t k‖ ^ 2 + (12 - 24 * s t) * m t) / s t
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let n := fun j => ‖(2 : ℝ)⁻¹ • (P j - T (P j))‖ ^ 2
    let o := fun j => selfZonalCoeff ν W j
    let F₀ := fun i => selfFOWeight (2 * i + 3) * o (2 * i + 3) ^ 2
    let G := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * n (2 * i + 7)
    let V := fun i t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W' := fun i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    let A := fun i t => (‖W' i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / s t
    let E := fun i => ∫ t, A (2 * i + 4) t ∂ν
    Integrable m ν ∧ Integrable J ν ∧ Summable G ∧ Summable F₀ ∧
      (∀ i, Integrable (A i) ν) ∧ Summable E ∧
      (13.5 * g * (∫ t, m t ∂ν) + 1.44 * g * (∫ t, J t ∂ν)) + a₀ * (∑' i, F₀ i) +
        a₀ * (∑' i, E i) ≤
        a₀ * (13.5 * n 3 + 51 * n 5 + ∑' i, G i) := by
  intro B a r Z q d c F D x X y H Y W ν s m J P n o F₀ G V W' A E
  let z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
  obtain ⟨im, ij, sn, sz, ia, se, hb⟩ := self_hb_two_odd hu e f k hT h₀ hM hg ha
  obtain ⟨sf, he⟩ := self_hb_odd_weights (z := z) sz
  have h : F₀ = fun i => selfFOWeight (2 * i + 3) * z (2 * i + 3) := by
    funext i
    have ho : o (2 * i + 3) = ∫ ξ, selfZonal (2 * i + 3) ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ :=
      self_hb_odd_coeff hu e f k ⟨i + 1, by omega⟩
    unfold F₀ z
    rw [ho]
  rw [h, he]
  exact ⟨im, ij, sn, sf, ia, se, hb⟩

end HarmonicMap
