module

public import HarmonicMap.SixSphere.SelfOSColumn
public import HarmonicMap.SixSphere.SelfCylZonalParity
public import HarmonicMap.SixSphere.SelfCylSlices
import Mathlib.Tactic.NormNum

/-!
# The first angular column in a target direction

III.5F.3 of `main.tex`. Pass from the even antipodal part
to the original coefficients in the same frame.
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

/-- First angular mass for a component of the smooth link. -/
theorem self_os_component {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (a' : 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, a'⟫)
    let U := ‖(2 : ℝ)⁻¹ • (P 2 - T (P 2))‖ ^ 2
    let Y := fun j : ℕ => ‖P (2 * j + 4)‖ ^ 2
    Summable Y ∧ (∫ t, ‖E 1 t‖ ^ 2 ∂ν) ≤ U + ∑' j, Y j := by
  intro I a ρ y E ν P U Y
  let g := fun ξ => (⟪u ξ, a'⟫ : ℝ)
  let h := fun ξ => (g ξ + g (-ξ)) / 2
  let A := fun j => harmonicProj 6 j (fun ξ : 𝕊 => h ξ)
  let V := fun i z => harmonicProj 5 i (fun η : 𝕋 => h (I (ρ z • (η : 𝔽)) + z • a))
  have hv : V = E := (self_cyl_slices g e).1
  obtain ⟨hh, -, -, hp, -⟩ := self_cyl_parity hu a' a
  have hA (j) (hj : Even j) : A j = P j := (hp j).trans (ite_eq_left hj)
  have ho (j : ℕ) : A (2 * j + 1) = 0 :=
    (hp _).trans (ite_eq_right (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩))
  have h₄ (j : ℕ) : A (2 * j + 4) = P (2 * j + 4) := hA _ ⟨j + 2, by omega⟩
  unfold Y U
  simp only [← hv, ← hA 2 (by decide), ← h₄]
  exact self_os_column hh e hT h₀ hM ho

end HarmonicMap
