module

public import HarmonicMap.SixSphere.SelfHBOneLowering
public import HarmonicMap.SixSphere.SelfHBOneCoordinates
public import HarmonicMap.SixSphere.SelfHBOneNorms
import Mathlib.Tactic.Ring

/-!
# Reflected low modes in the strong inequality

III.4F.3 of `main.tex`. The integral (WH9) at a fixed height uses
both radial parities of the angular mean and quadratic.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The two even charges and the two odd charges of (WH9) at one height. -/
theorem self_hb_one_point {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
    let Q := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let f₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z + Z 0 (-z)) - Q z)
    let g₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z - Z 0 (-z)))
    let U₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z + Z 2 (-z)) + Q z)
    let T₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z - Z 2 (-z)))
    let H := fun z => (10 * (1 - z ^ 2) + 2) * ‖f₀ z‖ ^ 2 + (6 * (1 - z ^ 2) + 1) * ‖g₀ z‖ ^ 2 +
      12 * ‖U₀ z‖ ^ 2 + 15 * ‖T₀ z‖ ^ 2
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 =>
      ∫ η : 𝕋, (⟪u₀ t η, f i.castSucc⟫ : ℝ) ∂σ)
    let L := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), p₀ t η⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let W := fun t => WithLp.toLp 2 (fun i => (V t i - V (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (L t + L (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let p := fun t => F t - P t
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let q₀ := fun t w => p₀ t w - w
    let D := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let D₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    ∀ t ∈ Icc (-1 : ℝ) 1, H t =
      (2 + 10 * (1 - t ^ 2)) * ‖p t‖ ^ 2 + 12 * ‖U t‖ ^ 2 +
        ((1 + 6 * (1 - t ^ 2)) * ‖W t‖ ^ 2 + 15 * ‖U₂ t‖ ^ 2) := by
  intro n B₀ π₀ m b v G r X u₀ p₀ B Z Q f₀ g₀ U₀ T₀ H V L F W C Y P p U q₀ D D₂ U₂ t ht
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hc (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      Z 0 z = X (V z) ∧ Z 2 z = X ((6 : ℝ) • L z - V z) :=
    self_hb_one_coordinates hu e f z hz
  have h₀ : T₀ t = U₂ t := self_hb_odd_lowering hu e f t ht
  have h := self_hb_one_norms m b (V t) (V (-t)) (L t) (L (-t)) t
  have hp : ‖f₀ t‖ = ‖p t‖ := by
    unfold f₀
    rw [(hc t ht).1, (hc (-t) hn).1]
    exact h.1
  have hw : ‖g₀ t‖ = ‖W t‖ := by
    unfold g₀
    rw [(hc t ht).1, (hc (-t) hn).1]
    exact h.2.1
  have hu' : ‖U₀ t‖ = ‖U t‖ := by
    unfold U₀
    rw [(hc t ht).2, (hc (-t) hn).2]
    exact h.2.2
  unfold H
  rw [hp, hw, hu', h₀]
  ring

end HarmonicMap
