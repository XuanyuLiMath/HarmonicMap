module

public import HarmonicMap.SixSphere.SelfXOFourTwo
public import HarmonicMap.SixSphere.SelfXOProfiles
public import HarmonicMap.SixSphere.SelfXOMatchedGap
public import HarmonicMap.SixSphere.SelfXOStrongMoments
public import HarmonicMap.SixSphere.SelfXOOddLinear
import HarmonicMap.SixSphere.SelfWRFourCentered
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.AngularFrame
import Mathlib.Tactic.Linarith

/-!
# The comparison of averages in the matched frame

III.4D of `main.tex`, (XO) and (4D.3). All profiles are the
actual averages of the smooth link. The last-axis budget is
(MB3), and (4D.2) uses (RE11) separately.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The strong and weak average comparison with its odd coefficient bound. -/
theorem self_xo_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ}
    (hA₀ : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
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
    let α₇ := α (Fin.last 6)
    let F := fun z => ∫ η, p₀ z η ∂σ
    let y := fun z => ∫ η, ⟪u (X z η), f (Fin.last 6)⟫ ∂σ
    let B₂ := (14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let m := P (sphereAverage u)
    let b := P B₂
    let β := (⟪B₂, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let U := fun z => (2 : ℝ)⁻¹ • (F z + F (-z))
    let V := fun z => (2 : ℝ)⁻¹ • (F z - F (-z))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    let D := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
    let Uv := h * μy + K * β / 14
    let Ub := (21 / 8 * h * β + K * (μy + β)) / 14 - Uv / 5
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let η := fun z => U z - (D z • b + v)
    let Δ := ∫ z, (1 - z ^ 2) * ‖η z‖ ^ 2 ∂ν
    let R := selfWRSixR β Y
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    let N := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let o := ∫ z, selfZonal 3 z • V z ∂ν
    let M := β + 95 * μy
    let ρ := 1 - 1.63 * α₇ ^ 2
    let τ := R / ρ
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let ηy := fun z => (y z + y (-z)) / 2 - Fy z
    let e₀ := fun z => (y z - y (-z)) / 2 - α₇ * z
    let G := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let l := firstHarmonicMass u * x (Fin.last 6)
    (1.049 + 1.30 * l) * ((0.15 * ‖B₂‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    R < ρ ∧ 0 ≤ χ ∧ χ ≤ 1 ∧ 2.6 * χ ≤ selfXOQ G + 0.27 ∧
      (0.08 ≤ G → 2.6 * χ ≤ selfXOQ G) ∧
    62.5 * α₇ ^ 2 / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      62.5 * ⟪Ub • b + Uv • v, j⟫ - α₇ ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 -
      6 * Δ - 0.152 * R ^ 2 * ‖j‖ ^ 2 - 0.30 * χ * ‖b‖ ^ 2 -
      (2.2 * χ + 15.25 * α₇ ^ 2 * R) * (∫ z, ‖g z‖ ^ 2 ∂ν) -
      (2.6 * χ + 0.09) * (∫ z, ‖V z‖ ^ 2 ∂ν) - 2 * (∫ z, z ^ 2 * ‖V z‖ ^ 2 ∂ν) -
      (0.84 + 0.38 * N) * ‖o‖ ^ 2 ≤
      62.5 * (∫ z, (α₇ * z - w z) * y z * ⟪F z, j⟫ ∂ν) +
      2 * α₇ * M * (∫ z, z * ⟪U z, V z⟫ ∂ν) + 14 * (Y / 10) ^ 2 +
      (7.324 - 2.17 * R) * (∫ z, ηy z ^ 2 ∂ν) + 13.6 * (1 - τ) * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro B a P X p₀ α₇ F y B₂ m b β Y U V ν μy h K w Fy D Uv Ub v j η Δ R g N o M ρ τ χ
    ηy e₀ G l h₃
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hℓ := (frame_facts hF hs₀).1 (Fin.last 6)
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun i _ => hNN i)
  have hα₇ : α₇ ^ 2 = l := hα (Fin.last 6)
  have h₇ : α₇ ^ 2 ≤ 0.10 := by
    rw [hα₇]
    exact (mul_le_mul_of_nonneg_right hs₁ hℓ).trans (by rwa [one_mul])
  rw [← hα₇] at h₃
  obtain ⟨hR, hc, hc', hq, hq'⟩ :=
    self_xo_matched_gap f B₂ (sphereAverage u) (sq_nonneg α₇) h₇ h₃
  refine ⟨hR, hc, hc', hq, hq', ?_⟩
  have hU := hu.toIsSmoothLink
  have cy : ContinuousOn y (Icc (-1) 1) := self_aw_mean (self_aw_coordinates hU e f).1
  have cf : ContinuousOn F (Icc (-1) 1) := self_aw_mean (self_aw_coordinates hU e f).2
  obtain ⟨-, -, he, hη, hη'⟩ := self_wr_four_centered hU hA₀
  obtain ⟨hm, hb⟩ := self_xo_strong_moments hU e f j
  have hz := self_xo_odd_linear hU hA₀
  have hg := self_xo_four_two hu hF f hA hα₀ hα hs ht ht' hZ hd hz' hze
    hX h₆ hl hv hv' hw r p hp hp₀ hp' hr
  exact self_xo_profiles a ha cf cy β Y (hα₀ _) h₇ m b hR he hη hη' hm hb hz hg

end HarmonicMap
