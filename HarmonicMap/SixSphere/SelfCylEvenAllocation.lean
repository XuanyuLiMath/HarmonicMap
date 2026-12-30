module

public import HarmonicMap.SixSphere.SelfCylEvenComponent
public import HarmonicMap.SixSphere.SelfCylEta
public import HarmonicMap.SixSphere.SelfCylTarget
import HarmonicMap.SixSphere.SelfGPCubic
import HarmonicMap.Sphere.ParityParts

/-!
# The even allocation with the radial mean

III.2A.1 and III.4E.3 of `main.tex`. The two low zonal masses have
already entered the radial estimate. The angular first and second
modes use the two axial parts of the same quadratic projection.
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

/-- The even contribution to (RE11) on the seventh target component. -/
theorem self_cyl_even_allocation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsb : s ≤ 0.60 * b) (hst : s ≤ 0.60 * t) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, a'⟫)
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let p := fun z => (F z + F (-z)) / 2
    let m := ⟪sphereAverage u, a'⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := ⟪B, a'⟫
    let η := fun z => p z - (m + 21 / 8 * (z ^ 2 - 1 / 7) * β)
    let X := fun i => ∫ t, ‖E i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖E (i + 4) t‖ ^ 2
    let G := fun z => (12 / Real.sqrt (1 - z ^ 2) ^ 2 - 11.26) * ‖E 2 z‖ ^ 2
    let J := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    let R := selfEvenAngularMass e (selfWeakTarget (selfRadialEven T J))
    let U := ‖selfRadialOdd T J (Fin.last 6)‖ ^ 2
    Integrable H ν ∧ Integrable G ν ∧
    (∃ W : ℝ → 𝓗, selfCylProfile e (P 2) W ∧
      selfCylProfile e (selfRadialOdd T J (Fin.last 6))
        (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
    36 * s * (∫ z, η z ^ 2 ∂ν) +
      8.88 * b * X 1 + 32.35 * s * (X 1 - U) + s * (∫ z, G z ∂ν) +
      36 * s * X 3 + 34 * s * (∫ z, H z ∂ν) ≤
      8.88 * b * U + 1.644 * t * R +
      b * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) := by
  intro I a a' ρ y E ν P F p m B β η X H G J R U
  let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, a'⟫ ∂μ) ^ 2
  have he : X 0 - Z 0 - Z 2 = ∫ z, η z ^ 2 ∂ν := self_cyl_eta hu hA
  have hr : R = ‖selfRadialEven T J (Fin.last 6)‖ ^ 2 - Z 2 := by
    have h := (self_cyl_target e hT h₀ hM J (fun _ => harmonicProj_mem _ _ _)).1
    have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
    refine h.trans (congrArg (fun z : ℝ => ‖selfRadialEven T J (Fin.last 6)‖ ^ 2 - z) ?_)
    exact congrArg (fun z : ℝ => z ^ 2) (self_gp_projected (e.norm_eq_one (Fin.last 6)) 2
      (fun ξ => ⟪u ξ, a'⟫) (memLp_of_continuous_sphere (cu.inner continuous_const)))
  rw [← he, hr]
  exact self_cyl_even_component hu e f hT h₀ hM hb ht hs hsb hst

end HarmonicMap
