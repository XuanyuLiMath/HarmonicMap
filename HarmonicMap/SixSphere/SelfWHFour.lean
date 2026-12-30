module

public import HarmonicMap.SixSphere.SelfWHOneOdd
public import HarmonicMap.SixSphere.SelfWHOneEven
public import HarmonicMap.SixSphere.SelfWHOneSplit
public import HarmonicMap.SixSphere.SelfWHOneParity
import HarmonicMap.SixSphere.SelfCylFirst
import Mathlib.Tactic.NormNum

/-!
# Both lower bounds for the weak first angular mode

III.4F.1 of `main.tex`. Use the matched axial singular vector and the cubic
profile from (RE11). The first inequality in (WH4) keeps the full
potential and the second keeps the extra mass above degree three.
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

/-- (WH4) in the matched frame, including the decomposition of the unsplit energy. -/
theorem self_wh_four {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {r : 𝓛} {R : ℝ → 𝓗} :
    let w := f (Fin.last 6)
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun ξ => (⟪u ξ, w⟫ : ℝ)
    let g := fun ξ => (⟪conformalField u a ξ, w⟫ : ℝ)
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    let V := fun (p : 𝔼 → ℝ) z => harmonicProj 5 1 (fun η : 𝕋 => p (F z η))
    let D := fun (p : 𝔼 → ℝ) z => harmonicProj 5 1
      (fun η : 𝕋 => fderiv ℝ (homExt p) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun z => selfWHOneForm z ‖V g z‖ ‖V y z‖
    let K := fun p z => selfWHOneForm z ‖D p z‖ ‖V p z‖
    let P := fun z => selfWHOnePhi (1 - z ^ 2) * ‖V E z‖ ^ 2
    let M := ∫ z, ‖V O z‖ ^ 2 ∂ν
    selfCylProfile e (harmonicProj 6 3 (fun ξ : 𝕊 => y ξ)) R →
    selfCylProfile e r (fun t => (sphericalHarmonic 5 1).starProjection (R t)) →
    Integrable J ν ∧ Integrable (K E) ν ∧ Integrable (K O) ν ∧ Integrable P ν ∧
    (∫ z, K E z ∂ν) + (∫ z, K O z ∂ν) = (∫ z, J z ∂ν) ∧
    (∫ z, P z ∂ν) ≤ (∫ z, K E z ∂ν) ∧
    60 * M + 10 * (M - ‖r‖ ^ 2) ≤ ∫ z, K O z ∂ν := by
  intro w I a F y g E O V D ν J K P M hR hr
  obtain ⟨he, ho, -, -, hp⟩ := self_cyl_parity hu w a
  obtain ⟨φ, U, -, -, hv⟩ := self_cyl_field he e
  obtain ⟨-, cv, cd, dv⟩ := hv 1
  have hE : ∀ ξ, E (-ξ) = E ξ := by intro ξ; unfold E; rw [neg_neg, add_comm]
  have hz : V E 0 = 0 := self_wh_one_equator he e hE
  obtain ⟨ie, ip, h₁⟩ := self_wh_one_even a (e.norm_eq_one _) cv cd dv hz
  let A := fun j => harmonicProj 6 j (fun ξ : 𝕊 => O ξ)
  have hz' (j : ℕ) : A (2 * j) = 0 := (hp _).trans (ite_eq_left (even_two_mul j))
  have hc : A 3 = harmonicProj 6 3 (fun ξ : 𝕊 => y ξ) := (hp _).trans (ite_eq_right (by decide))
  have hl : T (A 1) = -A 1 := by
    have h : A 1 = harmonicProj 6 1 (fun ξ : 𝕊 => y ξ) := (hp _).trans (ite_eq_right (by decide))
    rw [h]
    exact self_cyl_first hu hA h₀ hM
  rw [← hc] at hR
  obtain ⟨io, h₂⟩ := self_wh_one_odd ho e hT h₀ hM hz' hl hR hr
  obtain ⟨ij, hj⟩ := self_wh_one_split hu e w
  refine ⟨ij, ie, io, ip, ?_, h₁, h₂⟩
  rw [← integral_add (show Integrable (K E) ν from ie) (show Integrable (K O) ν from io)]
  exact hj

end HarmonicMap
