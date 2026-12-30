module

public import HarmonicMap.SixSphere.SelfCylOddComponent
public import HarmonicMap.SixSphere.SelfCylDifference
public import HarmonicMap.SixSphere.SelfGPAllocation
import HarmonicMap.SixSphere.SelfOddWeakTail
import Mathlib.Tactic.Linarith

/-!
# The odd allocation after (GP2)

III.2A.1 and III.4E.3 of `main.tex`. The two estimates use the same
round coefficients. Only the zonal part of the weak coordinate
is charged in the first two terms.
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

private theorem cyl_odd_combine {A B C D E R : ℝ} (h : B ≤ C + D + E)
    (h' : A + E + C + D ≤ R) : A + B ≤ R := by
  linarith only [h, h']

/-- The odd contribution to (RE11) with both parts of the weak coordinate. -/
theorem self_cyl_odd_allocation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {s t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hs : 0 ≤ s) (hs' : s ≤ 0.60 * (1 - m) * t) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, a'⟫)
    let X := fun i => ∫ t, ‖O i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖O (i + 4) t‖ ^ 2
    let G := fun z => (8 / Real.sqrt (1 - z ^ 2) ^ 2 - 2) * ‖O 2 z‖ ^ 2
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let e₀ := fun z => (F z - F (-z)) / 2 - α (Fin.last 6) * z
    let Z := fun i => ∫ ξ, selfZonal (2 * i + 3) ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫ ∂μ
    let W := fun i => selfWeakTarget (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
    let N := fun i => selfOddMass (W i)
    let E := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let K := 34 * N 1 + ∑' i, E i * N (i + 2)
    let R := 34 * Z 1 ^ 2 + ∑' i, E i * Z (i + 2) ^ 2
    let φ := P 3
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    let q := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z₀ := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - m) * ‖q‖ ^ 2 + 6 * m * Z₀
    Summable N → Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i) →
    Summable (fun i => E i * Z (i + 2) ^ 2) ∧
    Integrable H ν ∧ Integrable G ν ∧
    ∃ r ∈ sphericalHarmonic 6 3, (∃ U : ℝ → 𝓗, selfCylProfile e φ U ∧
      selfCylProfile e r (fun z => (sphericalHarmonic 5 1).starProjection (U z))) ∧
      ‖r‖ ^ 2 ≤ ‖p‖ ^ 2 ∧
      6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + s * (6 * Z 0 ^ 2 + R) +
        (12 * t * X 1 + 5.25 * s * (X 1 - ‖r‖ ^ 2) + s * (∫ z, G z ∂ν) +
          14 * s * X 3 + 34 * s * (∫ z, H z ∂ν)) ≤ t * (Rw + 0.671 * K) := by
  intro I a a' ρ y O ν P X H G F e₀ Z W N E K R φ p q Z₀ Rw hn hE
  have hst : s ≤ 0.60 * t := by linarith only [hs', mul_nonneg hm ht]
  obtain ⟨hr, hz, -, ha⟩ := self_gp_allocation hu hA hT h₀ hM ht hm hs hs' hn hE
  obtain ⟨hi, hg, r, hm', hw, hle, hc⟩ := self_cyl_odd_component hu hA' hT h₀ hM ht hs hst
  refine ⟨hr, hi, hg, r, hm', hw, hle, ?_⟩
  have hd := self_cyl_difference (Z := Z) hn hE hr
  change 34 * (N 1 - Z 1 ^ 2) + (∑' i, E i * (N (i + 2) - Z (i + 2) ^ 2)) = K - R at hd
  have hn' (i) : N i = ‖P (2 * i + 3)‖ ^ 2 :=
    self_odd_weak_mass (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
  change Z₀ = Z 0 ^ 2 at hz
  change 6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + s * (6 * Z 0 ^ 2 + R) + 0.671 * t * (K - R) +
    12 * t * ‖p‖ ^ 2 + 10 * s * (‖q‖ ^ 2 - Z₀) ≤ t * (Rw + 0.671 * K) at ha
  rw [hz] at ha
  refine cyl_odd_combine ?_ ha
  rw [← hd]
  simp_rw [hn']
  exact hc

end HarmonicMap
