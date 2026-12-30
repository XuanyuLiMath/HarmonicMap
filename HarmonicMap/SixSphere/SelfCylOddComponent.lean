module

public import HarmonicMap.SixSphere.SelfCylOdd
public import HarmonicMap.SixSphere.SelfCylZonalParity
public import HarmonicMap.SixSphere.SelfCylSlices
import Mathlib.Tactic.Ring

/-!
# Odd allocation in the matched frame

III.2A.1 and III.4E.3 of `main.tex`. Use the original round
coefficients and the antipodal part of the latitude field.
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

/-- The odd contribution of the seventh target component. -/
theorem self_cyl_odd_component {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ 0.60 * t) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, a'⟫)
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, a'⟫ ∂μ) ^ 2
    let X := fun i => ∫ t, ‖O i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖O (i + 4) t‖ ^ 2
    let G := fun z => (8 / Real.sqrt (1 - z ^ 2) ^ 2 - 2) * ‖O 2 z‖ ^ 2
    let R := ‖(2 : ℝ)⁻¹ • (P 3 + T (P 3))‖ ^ 2
    let U := ‖(2 : ℝ)⁻¹ • (P 3 - T (P 3))‖ ^ 2
    let B := fun j => ‖P j‖ ^ 2 - Z j
    let W := fun j => 2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78
    Integrable H ν ∧ Integrable G ν ∧
    ∃ r ∈ sphericalHarmonic 6 3, (∃ W : ℝ → 𝓗, selfCylProfile e (P 3) W ∧
      selfCylProfile e r (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
      ‖r‖ ^ 2 ≤ R ∧
      12 * t * X 1 + 5.25 * s * (X 1 - ‖r‖ ^ 2) + s * (∫ z, G z ∂ν) +
        14 * s * X 3 + 34 * s * (∫ z, H z ∂ν) ≤
        12 * t * R + 10 * s * (U - Z 3) +
        0.671 * t * (34 * B 5 + ∑' j, W j * B (2 * j + 7)) := by
  intro I a a' ρ y O ν P Z X H G R U B W
  let g := fun ξ => (⟪u ξ, a'⟫ : ℝ)
  let h := fun ξ => (g ξ - g (-ξ)) / 2
  let A := fun j => harmonicProj 6 j (fun ξ : 𝕊 => h ξ)
  let C := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * h ξ ∂μ) ^ 2
  let V := fun i z => harmonicProj 5 i (fun η : 𝕋 => h (I (ρ z • (η : 𝔽)) + z • a))
  have hv : V = O := (self_cyl_slices g e).2
  obtain ⟨-, hh, -, -, hp⟩ := self_cyl_parity hu a' a
  have hz := (self_cyl_zonal_parity hu a' a (e.norm_eq_one _)).2
  have hA (j) (hj : ¬ Even j) : A j = P j := (hp j).trans (ite_eq_right hj)
  have hC (j) (hj : ¬ Even j) : C j = Z j := congrArg (fun z : ℝ => z ^ 2) (hz j hj)
  have he (j : ℕ) : A (2 * j) = 0 := (hp _).trans (ite_eq_left (even_two_mul j))
  have h₁ : T (A 1) = -A 1 := by
    rw [hA 1 (by decide)]
    exact self_cyl_first hu hA' h₀ hM
  have hn (j : ℕ) : ¬ Even (2 * j + 7) := Nat.not_even_iff_odd.mpr ⟨j + 3, by omega⟩
  have h₇ (j : ℕ) : A (2 * j + 7) = P (2 * j + 7) := hA _ (hn j)
  have h₇' (j : ℕ) : C (2 * j + 7) = Z (2 * j + 7) := hC _ (hn j)
  have ho (ξ) : h (-ξ) = -h ξ := by unfold h; rw [neg_neg]; ring
  unfold X H G R U B
  simp only [← hv, ← hA 3 (by decide), ← hC 3 (by decide), ← hA 5 (by decide),
    ← hC 5 (by decide), ← h₇, ← h₇']
  exact self_cyl_odd hh e hT h₀ hM ht hs hst ho he h₁

end HarmonicMap
