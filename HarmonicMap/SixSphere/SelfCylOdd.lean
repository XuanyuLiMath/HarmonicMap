module

public import HarmonicMap.SixSphere.SelfCylTable
public import HarmonicMap.SixSphere.SelfCylLow
public import HarmonicMap.SixSphere.SelfCylFirst
public import HarmonicMap.SixSphere.SelfCylOddCharge

/-!
# Odd weak charges by angular degree

III.2A.1 and III.4E.3 of `main.tex`. The cubic is split
by axial reflection. The first-mode tail receives the supplement
used in III.4F.4.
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

/-- The nonzonal odd budget after the weak angular mean has been extracted. -/
theorem self_cyl_odd {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ 0.60 * t) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
    let X := fun i => ∫ t, ‖V i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2
    let G := fun z => (8 / Real.sqrt (1 - z ^ 2) ^ 2 - 2) * ‖V 2 z‖ ^ 2
    let R := ‖(2 : ℝ)⁻¹ • (P 3 + T (P 3))‖ ^ 2
    let U := ‖(2 : ℝ)⁻¹ • (P 3 - T (P 3))‖ ^ 2
    let B := fun j => ‖P j‖ ^ 2 - Z j
    let W := fun j => 2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78
    (∀ ξ, y (-ξ) = -y ξ) → (∀ j, P (2 * j) = 0) → T (P 1) = -P 1 →
      Integrable H ν ∧ Integrable G ν ∧
      ∃ r ∈ sphericalHarmonic 6 3, (∃ W : ℝ → 𝓗, selfCylProfile e (P 3) W ∧
        selfCylProfile e r (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
        ‖r‖ ^ 2 ≤ R ∧
        12 * t * X 1 + 5.25 * s * (X 1 - ‖r‖ ^ 2) + s * (∫ z, G z ∂ν) +
          14 * s * X 3 + 34 * s * (∫ z, H z ∂ν) ≤
          12 * t * R + 10 * s * (U - Z 3) +
          0.671 * t * (34 * B 5 + ∑' j, W j * B (2 * j + 7)) := by
  intro I a F V ν P Z X H G R U B W hy' heven ht₁
  obtain ⟨p, q, hw, hmem, hm, hi, hq, hl, hn, hr, hz, hq₀, he, hZ, hP, hT', ho, -, so, -, hg⟩ :=
    self_cyl_table hy e hT h₀ hM
  change ∀ j, ‖p j 0‖ ^ 2 = Z j at hZ
  obtain ⟨ig, hG⟩ := hg hy'
  obtain ⟨h₁, h₂⟩ := self_cyl_cubic (φ := P 3) (p := p 3) (hP 3) (hT' 3) (ho 3)
  have hfirst := self_cyl_linear (p := p 1) ht₁ (hP 1) (hT' 1)
  have hso : Summable (fun j => W j * (‖P (2 * j + 7)‖ ^ 2 - ‖p (2 * j + 7) 0‖ ^ 2)) := by
    simp_rw [hZ]
    exact so
  have hc := self_cyl_odd_charge (x := fun j i => ‖p j i‖ ^ 2) (N := fun j => ‖P j‖ ^ 2)
    hm hq hl (fun _ _ => sq_nonneg _) hn hr hz hq₀
    (fun j => he _ (heven j)) (by simp [hfirst]) hso ht hs hst hG
  obtain ⟨Y, hy₀, hy₁⟩ := hw 3
  refine ⟨hi, ig, p 3 1, hmem 3 1, ⟨Y, hy₀, hy₁ 1⟩, ?_, ?_⟩
  · unfold R
    rw [h₁]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · unfold R U B
    rw [h₁, h₂, hZ 3, add_sub_cancel_left]
    simp_rw [hZ] at hc
    exact hc

end HarmonicMap
