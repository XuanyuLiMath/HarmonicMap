module

public import HarmonicMap.SixSphere.SelfCylMerge
public import HarmonicMap.SixSphere.SelfCylEvenAllocation
public import HarmonicMap.SixSphere.SelfCylOddAllocation
public import HarmonicMap.SixSphere.SelfCylTailParity
import Mathlib.Tactic.Linarith

/-!
# The two parity contributions to (RE11)

III.2A.1 and III.4E.3 of `main.tex`. Retain the common projection
profiles used in III.4F.2. The higher modes are collected in
the form required by the adjacent degree bound.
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

/-- The weak contributions in one frame, after extraction of (GP2). -/
theorem self_cyl_pair {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {b s t m : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hsb : s ≤ 0.60 * b) (hs' : s ≤ 0.60 * (1 - m) * t) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, a'⟫)
    let F := fun z => ∫ η : 𝕋, y z η ∂σ
    let p₀ := fun z => (F z + F (-z)) / 2
    let μ₀ := ⟪sphereAverage u, a'⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := ⟪B, a'⟫
    let η := fun z => p₀ z - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * β)
    let X := fun i => ∫ z, ‖E i z‖ ^ 2 ∂ν
    let Y := fun i => ∫ z, ‖O i z‖ ^ 2 ∂ν
    let H := fun z => ∑' i : ℕ, ‖V (i + 4) z‖ ^ 2
    let G₁ := fun z => (12 / ρ z ^ 2 - 11.26) * ‖E 2 z‖ ^ 2
    let G₂ := fun z => (8 / ρ z ^ 2 - 2) * ‖O 2 z‖ ^ 2
    let J := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    let Q := selfEvenAngularMass e (selfWeakTarget (selfRadialEven T J))
    let U := ‖selfRadialOdd T J (Fin.last 6)‖ ^ 2
    let e₀ := fun z => (F z - F (-z)) / 2 - α (Fin.last 6) * z
    let Z := fun i => ∫ ξ, selfZonal (2 * i + 3) ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫ ∂μ
    let W := fun i => selfWeakTarget (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
    let N := fun i => selfOddMass (W i)
    let d := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let K := 34 * N 1 + ∑' i, d i * N (i + 2)
    let R := 34 * Z 1 ^ 2 + ∑' i, d i * Z (i + 2) ^ 2
    let φ := harmonicProj 6 3 (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    let q := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z₀ := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - m) * ‖q‖ ^ 2 + 6 * m * Z₀
    Summable N → Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i) →
    Summable (fun i => d i * Z (i + 2) ^ 2) ∧
    Integrable H ν ∧ Integrable G₁ ν ∧ Integrable G₂ ν ∧
    (∃ W : ℝ → 𝓗, selfCylProfile e (P 2) W ∧
      selfCylProfile e (selfRadialOdd T J (Fin.last 6))
        (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
    ∃ r ∈ sphericalHarmonic 6 3, (∃ U : ℝ → 𝓗, selfCylProfile e φ U ∧
      selfCylProfile e r (fun z => (sphericalHarmonic 5 1).starProjection (U z))) ∧
      ‖r‖ ^ 2 ≤ ‖p‖ ^ 2 ∧
      36 * s * (∫ z, η z ^ 2 ∂ν) +
        (6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + s * (6 * Z 0 ^ 2 + R)) +
        (8.88 * b * X 1 + 32.35 * s * (X 1 - U)) +
        (12 * t * Y 1 + 5.25 * s * (Y 1 - ‖r‖ ^ 2)) +
        (s * ((∫ z, G₁ z ∂ν) + ∫ z, G₂ z ∂ν) + 36 * s * X 3 + 14 * s * Y 3 +
          34 * s * (∫ z, H z ∂ν)) ≤
        b * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) +
          8.88 * b * U + 1.644 * t * Q + t * (Rw + 0.671 * K) := by
  intro I a a' ρ y E O V ν P F p₀ μ₀ B β η X Y H G₁ G₂ J Q U e₀ Z W N d K R φ p q Z₀ Rw hn hE
  have hst : s ≤ 0.60 * t := by linarith only [hs', mul_nonneg hm ht]
  obtain ⟨hi, hg, hw, he⟩ := self_cyl_even_allocation hu hA hT h₀ hM hb ht hs hsb hst
  obtain ⟨hr, hi', hg', r, hm', hw', hl, ho⟩ :=
    self_cyl_odd_allocation hu hA hA' hT h₀ hM ht hm hs hs' hn hE
  obtain ⟨hi₀, hj⟩ := self_cyl_tail_parity hu e f hi hi'
  refine ⟨hr, hi₀, hg, hg', hw, r, hm', hw', hl, ?_⟩
  exact self_cyl_merge he ho hj

end HarmonicMap
