module

public import HarmonicMap.SixSphere.SelfCylTable
public import HarmonicMap.SixSphere.SelfCylLow
public import HarmonicMap.SixSphere.SelfCylEvenCharge

/-!
# Even weak charges by angular degree

III.2A.1 and III.4E.3 of `main.tex`. Apply the even
comparison to the coefficients of a single smooth component.
The first-mode tail and the angular mean remain separate.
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

/-- Weak even round budget with its low quadratic masses identified. -/
theorem self_cyl_even {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsb : s ≤ 0.60 * b) (hst : s ≤ 0.60 * t) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
    let X := fun i => ∫ t, ‖V i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2
    let G := fun z => (12 / Real.sqrt (1 - z ^ 2) ^ 2 - 11.26) * ‖V 2 z‖ ^ 2
    let R := ‖(2 : ℝ)⁻¹ • (P 2 + T (P 2))‖ ^ 2 - Z 2
    let U := ‖(2 : ℝ)⁻¹ • (P 2 - T (P 2))‖ ^ 2
    (∀ j, P (2 * j + 1) = 0) →
      Integrable H ν ∧ Integrable G ν ∧
      (∃ W : ℝ → 𝓗, selfCylProfile e (P 2) W ∧
        selfCylProfile e ((2 : ℝ)⁻¹ • (P 2 - T (P 2)))
          (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
      36 * s * (X 0 - Z 0 - Z 2) +
        8.88 * b * X 1 + 32.35 * s * (X 1 - U) + s * (∫ z, G z ∂ν) +
        36 * s * X 3 + 34 * s * (∫ z, H z ∂ν) ≤
        8.88 * b * U + 1.644 * t * R +
        b * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) := by
  intro I a F V ν P Z X H G R U hodd
  obtain ⟨p, q, hw, -, hm, hi, hq, hl, hn, hr, hz, hq₀, he, hZ, hP, hT', ho, se, -, hg, -⟩ :=
    self_cyl_table hy e hT h₀ hM
  change ∀ j, ‖p j 0‖ ^ 2 = Z j at hZ
  obtain ⟨h₂, h₁⟩ := self_cyl_quadratic (φ := P 2) (p := p 2) (hP 2) (hT' 2) (ho 2)
  have hR : R = ‖p 2 2‖ ^ 2 := by
    unfold R
    rw [h₂, hZ 2, add_sub_cancel_left]
  have hU : U = ‖p 2 1‖ ^ 2 := congrArg (fun v : 𝓛 => ‖v‖ ^ 2) h₁
  have hc := self_cyl_even_charge (x := fun j i => ‖p j i‖ ^ 2) (N := fun j => ‖P j‖ ^ 2)
    hm hq hl (fun _ _ => sq_nonneg _) hn hr hz hq₀
    (fun j => he _ (hodd j)) se hb ht hs hsb hst hg.2
  obtain ⟨W, hw₂, hw₁⟩ := hw 2
  refine ⟨hi, hg.1, ⟨W, hw₂, ?_⟩, ?_⟩
  · rw [h₁]
    exact hw₁ 1
  rw [hR, hU, ← hZ 0, ← hZ 2]
  exact hc

end HarmonicMap
