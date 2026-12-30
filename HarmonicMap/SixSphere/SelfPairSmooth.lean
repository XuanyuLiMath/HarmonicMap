module

public import HarmonicMap.SixSphere.SelfPairLink
public import HarmonicMap.SixSphere.SelfPairHTTwo
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The adjacent radial identity on the projected smooth link

III.2B.3 and III.2C.4, `main.tex` lines 11090–11125 and 11444–11515.
Use the same polynomial extension of E_b as in the matched frame.
All coefficient profiles and weighted radial derivatives are continuous
on the closed interval. No derivative of the radius at a pole is used.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1

/-- The two derivative placements and their average on consecutive projections
of the smooth difference from the equatorial comparison. -/
theorem self_pair_smooth {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) (i : ℕ) (δ : ℝ) (m b : 𝔽) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let s := fun t : ℝ => 1 - t ^ 2
    let Pq := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
    let M := fun t => (63.75 * (1 + 0.10 * t ^ 2) * r t) • j
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t +
      ((29.71 - 18.175 * t ^ 2) * s t) • j
    let H := fun (t : ℝ) (η : 𝕋) => B (r t • (η : 𝔽)) + t • a
    let Q := fun l t k => harmonicProj 5 l (fun η : 𝕋 =>
      (⟪u (H t η), f k⟫ : ℝ) - (η : 𝔽) k)
    let Z := fun l t k => harmonicProj 5 l (fun η : 𝕋 =>
      (⟪conformalField u a (H t η), f k⟫ : ℝ))
    let x := Q i
    let y := Q (i + 1)
    let X := Z i
    let Y := Z (i + 1)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => selfPairRaw i t (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfPairLeft i t δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t)
    let R := fun t => selfPairRight i t δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (Y t)
    let A := fun t => selfPairAverage i t (J t) (M t) (d t) (D t) (x t) (y t) (X t) (Y t)
    Integrable F ν ∧ Integrable L ν ∧ Integrable R ν ∧ Integrable A ν ∧
      (∫ t, L t ∂ν) = (∫ t, F t ∂ν) ∧ (∫ t, R t ∂ν) = (∫ t, F t ∂ν) ∧
      (∫ t, A t ∂ν) = ∫ t, F t ∂ν := by
  intro v j r s Pq W E M d D P J H Q Z x y X Y ν F L R A
  obtain ⟨hx, hX, hdx⟩ := self_pair_link hu B a h ha f i
  obtain ⟨hy, hY, hdy⟩ := self_pair_link hu B a h ha f (i + 1)
  have hM : Continuous M := by unfold M r; fun_prop
  have hJ : Continuous J := by
    unfold J E W Pq M r s d P selfPairDOne selfPairP
    fun_prop
  exact self_pair_ht_two a ha i δ b v hJ.continuousOn hM.continuousOn hx hy hX hY hdx hdy

end HarmonicMap
