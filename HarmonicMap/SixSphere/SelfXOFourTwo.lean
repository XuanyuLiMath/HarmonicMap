module

public import HarmonicMap.SixSphere.SelfXOFourTwoEnergy
public import HarmonicMap.SixSphere.SelfXORemainder
import Mathlib.Tactic.NormNum

/-!
# The small even remainder of the strong angular mean

III.4D.3 of `main.tex`, (4D.2). Apply the independent tail bound
to the angular average after removing the explicit even projection.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Equation (4D.2) for the smooth stable link in the small last-axis regime. -/
theorem self_xo_four_two {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ} (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα₀ : ∀ i, 0 ≤ α i) (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let p₀ := fun z η => P (u (X z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => ∫ η, p₀ z η ∂σ
    let Fₑ := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let m := P (sphereAverage u)
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m + (0.2 : ℝ) • b
    let Pq := fun z : ℝ => (2.625 * z ^ 2 - 0.575) • b + v
    let g := fun z => Fₑ z - Pq z
    36 * (∫ z, ‖g z‖ ^ 2 ∂ν) < 0.147 := by
  intro B a P X p₀ ν F Fₑ m b v Pq g
  have he := self_xo_four_two_energy hu hF f hA hα₀ hα hs ht ht' hZ hd hz' hze
    hX h₆ hl hv hv' hw r p hp hp₀ hp' hr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (self_xo_remainder hu.toIsSmoothLink e f) (by norm_num)) he

end HarmonicMap
