module

public import HarmonicMap.SixSphere.SelfHRCenter
public import HarmonicMap.SixSphere.SelfHRCubicEntry
public import HarmonicMap.SixSphere.SelfHRLinear

/-!
# Signed matrix contribution from the odd round degrees

III.3B.3, III.6A.1 and III.6B of `main.tex`. Use the cubic witnesses of (RE12)
in their original frame, with the first angular tail from the same
projections. The scalar correction remains separate.
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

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

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The centered cubic, the shifted fifth term and the full remaining shifted norm. -/
theorem self_hr_signed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {U : Fin 6 → 𝓛} (hU : ∀ j, U j ∈ sphericalHarmonic 6 3)
    (hU' : ∀ j, ⇑(U j) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e j.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (p : Fin 6 → ℕ → 𝓛) (d : Fin 6 → ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let M := 75 * Real.pi / 256
    let D := Matrix.diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M) * α i.castSucc)
    let W := fun z => A z - D
    let C := fun (Y : ℝ → 𝕄) (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * Y z i j ∂ν)
    let d₁ := Real.sqrt (6 / 7)
    let d₃ := Real.sqrt (32 / 2079)
    let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
    let e₁ := fun z => r z / d₁
    let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
    let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
    let k := (99 : ℝ) / 128
    let c := Real.sqrt (16 * firstHarmonicMass u / 6237)
    let L := Matrix.diagonal (fun i : Fin 6 => c * k * Real.sqrt (x i.castSucc))
    let ψ₁ := M / d₁
    let ψ₅ := 9 * M / (11440 * d₅)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let E := selfRadialEven T (selfStrongTarget (P 3))
    let S := fun i j : Fin 6 =>
      ⟪U j, E i.castSucc⟫ - (if i = j then c * k * Real.sqrt (x i.castSucc) else 0)
    let V := fun k t => harmonicProj 5 1 (fun η : 𝕋 => H k (Z t η))
    let m := fun j => ∑ k, ‖p k j‖ ^ 2
    let m₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7)
    let W₃ := C W e₃
    let W₅ := C W e₅ + ψ₅ • D
    let N := (∫ t, ‖A t‖ ^ 2 ∂ν) - ‖ψ₁ • D‖ ^ 2 - ‖W₃ + L‖ ^ 2 - ‖W₅‖ ^ 2
    (∀ k j, Odd j → ∃ U : ℝ → 𝓗, selfCylProfile e (P j k.castSucc) U ∧
      selfCylProfile e (p k j) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) →
    (∀ k j, p k j ∈ sphericalHarmonic 6 j) →
    (∀ k j, p k (2 * j) = 0) →
    (∀ k, HasSum (fun j => ‖p k j‖ ^ 2) (∫ t, ‖V k t‖ ^ 2 ∂ν)) →
    Summable m₇ →
    C W e₁ = 0 ∧ (∀ i j, W₃ i j = S i j) ∧
      (11.68 * ‖W₃‖ ^ 2 + (∑ i, d i * W₃ i i)) + (18.8 * ‖W₅‖ ^ 2 + 50.4 * N) ≤
        (11.68 * (∑ i, ∑ j, S i j ^ 2) + (∑ i, d i * S i i)) +
          (18.8 * m 5 + 0.60 * (∑' i, m₇ i)) := by
  intro B a r Z ν y H A M D W C d₁ d₃ d₅ e₁ e₃ e₅ k c L ψ₁ ψ₅ P E S V m m₇ W₃ W₅ N
    hp hq hz hm h₇
  obtain ⟨h₁, h₁', h₃, h₅⟩ := self_hr_center hu e f hA hα hs hx hsq
  change C A e₁ = ψ₁ • D at h₁'
  change C A e₃ = W₃ + L at h₃
  change C A e₅ = W₅ at h₅
  have hS (i j) : W₃ i j = S i j := by
    have h : ⟪U j, E i.castSucc⟫ = C A e₃ i j :=
      self_hr_cubic_entry hu e f hT h₀ hM hU hU' i j
    have he : L i j = if i = j then c * k * Real.sqrt (x i.castSucc) else 0 := by
      by_cases hi : i = j
      · subst j
        simp [L]
      · simp [L, hi]
    unfold S
    rw [h, h₃, Matrix.add_apply, he, add_sub_cancel_right]
  have hl := self_hr_linear hu e f p hp hq hz hm h₇
  change 18.8 * ‖C A e₅‖ ^ 2 +
        50.4 * ((∫ t, ‖A t‖ ^ 2 ∂ν) - ‖C A e₁‖ ^ 2 - ‖C A e₃‖ ^ 2 - ‖C A e₅‖ ^ 2) ≤
      18.8 * m 5 + 0.60 * (∑' i, m₇ i) at hl
  rw [h₅, h₁', h₃] at hl
  refine ⟨h₁, hS, add_le_add ?_ hl⟩
  rw [self_ak_frobenius]
  simp only [hS, le_refl]

end HarmonicMap
