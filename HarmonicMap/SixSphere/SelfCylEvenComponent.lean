module

public import HarmonicMap.SixSphere.SelfCylEven
public import HarmonicMap.SixSphere.SelfCylZonalParity
public import HarmonicMap.SixSphere.SelfCylSlices
import Mathlib.Tactic.NormNum

/-!
# Even allocation in the matched frame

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

/-- The even contribution of the seventh target component. -/
theorem self_cyl_even_component {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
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
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, a'⟫ ∂μ) ^ 2
    let X := fun i => ∫ t, ‖E i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖E (i + 4) t‖ ^ 2
    let G := fun z => (12 / Real.sqrt (1 - z ^ 2) ^ 2 - 11.26) * ‖E 2 z‖ ^ 2
    let R := ‖(2 : ℝ)⁻¹ • (P 2 + T (P 2))‖ ^ 2 - Z 2
    let U := ‖(2 : ℝ)⁻¹ • (P 2 - T (P 2))‖ ^ 2
    Integrable H ν ∧ Integrable G ν ∧
    (∃ W : ℝ → 𝓗, selfCylProfile e (P 2) W ∧
      selfCylProfile e ((2 : ℝ)⁻¹ • (P 2 - T (P 2)))
        (fun z => (sphericalHarmonic 5 1).starProjection (W z))) ∧
    36 * s * (X 0 - Z 0 - Z 2) +
      8.88 * b * X 1 + 32.35 * s * (X 1 - U) + s * (∫ z, G z ∂ν) +
      36 * s * X 3 + 34 * s * (∫ z, H z ∂ν) ≤
      8.88 * b * U + 1.644 * t * R +
      b * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) := by
  intro I a a' ρ y E ν P Z X H G R U
  let g := fun ξ => (⟪u ξ, a'⟫ : ℝ)
  let h := fun ξ => (g ξ + g (-ξ)) / 2
  let A := fun j => harmonicProj 6 j (fun ξ : 𝕊 => h ξ)
  let C := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * h ξ ∂μ) ^ 2
  let V := fun i z => harmonicProj 5 i (fun η : 𝕋 => h (I (ρ z • (η : 𝔽)) + z • a))
  have hv : V = E := (self_cyl_slices g e).1
  obtain ⟨hh, -, -, hp, -⟩ := self_cyl_parity hu a' a
  have hz := (self_cyl_zonal_parity hu a' a (e.norm_eq_one _)).1
  have hA (j) (hj : Even j) : A j = P j := (hp j).trans (ite_eq_left hj)
  have hC (j) (hj : Even j) : C j = Z j := congrArg (fun z : ℝ => z ^ 2) (hz j hj)
  have ho (j : ℕ) : A (2 * j + 1) = 0 :=
    (hp _).trans (ite_eq_right (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩))
  have h₄ (j : ℕ) : A (2 * j + 4) = P (2 * j + 4) := hA _ ⟨j + 2, by omega⟩
  unfold X H G R U
  simp only [← hv, ← hA 2 (by decide), ← hC 0 (by decide), ← hC 2 (by decide), ← h₄]
  exact self_cyl_even hh e hT h₀ hM hb ht hs hsb hst ho

end HarmonicMap
