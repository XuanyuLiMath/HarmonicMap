module

public import HarmonicMap.SixSphere.SelfHRLow
public import HarmonicMap.SixSphere.SelfHRFullMass
public import HarmonicMap.SixSphere.SelfHRFloor

/-!
# The first angular tail with its constant shift

III.6A.1 and III.6B of `main.tex`. Use Parseval in the strong target
and replace the higher weights by 50.4 as in (FL3). Only three
polynomial degrees require separate projection formulas.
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

/-- The fifth matrix and the entire high residual paid for by the retained part of (RE12). -/
theorem self_hr_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 6 → ℕ → 𝓛) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let C := fun (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * A z i j ∂ν)
    let d₁ := Real.sqrt (6 / 7)
    let d₃ := Real.sqrt (32 / 2079)
    let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
    let e₁ := fun z => r z / d₁
    let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
    let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
    let V := fun k t => harmonicProj 5 1 (fun η : 𝕋 => H k (Z t η))
    let m := fun j => ∑ k, ‖p k j‖ ^ 2
    let m₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7)
    (∀ k j, Odd j → ∃ U : ℝ → 𝓗, selfCylProfile e (P j k.castSucc) U ∧
      selfCylProfile e (p k j) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) →
    (∀ k j, p k j ∈ sphericalHarmonic 6 j) →
    (∀ k j, p k (2 * j) = 0) →
    (∀ k, HasSum (fun j => ‖p k j‖ ^ 2) (∫ t, ‖V k t‖ ^ 2 ∂ν)) →
    Summable m₇ →
    18.8 * ‖C e₅‖ ^ 2 +
        50.4 * ((∫ t, ‖A t‖ ^ 2 ∂ν) - ‖C e₁‖ ^ 2 - ‖C e₃‖ ^ 2 - ‖C e₅‖ ^ 2) ≤
      18.8 * m 5 + 0.60 * (∑' i, m₇ i) := by
  intro B a r Z ν y H A P C d₁ d₃ d₅ e₁ e₃ e₅ V m m₇ hp hq hz hs h₇
  have hn : HasSum m (∫ t, ‖A t‖ ^ 2 ∂ν) := by
    rw [← show (∑ k, ∫ t, ‖V k t‖ ^ 2 ∂ν) = ∫ t, ‖A t‖ ^ 2 ∂ν from self_hr_full_mass hu e f]
    exact hasSum_sum (s := Finset.univ) fun k _ => hs k
  have he (j) : m (2 * j) = 0 := by simp [m, hz]
  obtain ⟨h₁, h₃, h₅⟩ := self_hr_low hu e f p hp hq
  rw [← h₁, ← h₃, ← h₅]
  exact self_hr_floor (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) he hn h₇

end HarmonicMap
