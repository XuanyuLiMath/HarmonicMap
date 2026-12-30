module

public import HarmonicMap.SixSphere.SelfWGLower
public import HarmonicMap.SixSphere.SelfWGSpreadIntegral
import HarmonicMap.SixSphere.SelfWHLowContinuous
import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.FunProp

/-!
# The remaining first-mode estimate for a smooth link

III.4G.1–3 of `main.tex`. The strong first mode is the projection after subtracting
the angular model. The means are the residuals in III.4A.1.
Here m denotes the unshifted mean of the strong components.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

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

/-- The signed estimate of (WH13)–(FI27) in the same frame as the angular sums. -/
theorem self_wg_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m b : 𝔽) (β Y α p t : ℝ)
    (hl : α ^ 2 ≤ 0.1) (hp : p ^ 2 ≤ 1) :
    let T := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let h := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt (α ^ 2) + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let w := fun z : ℝ => 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (T (r z • η) + z • n)
    let q := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let B := fun i z => harmonicProj 5 1 (fun η : 𝕋 => q z η i - (η : 𝔽) i)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let M := fun z => 8.62 * r z * p * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)
    let K := fun z => selfWHTenD false (z ^ 2) R (α ^ 2) * ‖E z‖ ^ 2 +
      selfWHTenD true (z ^ 2) R (α ^ 2) * ‖O z‖ ^ 2 +
      2 * selfWHTenK (z ^ 2) R (α ^ 2) * ‖E z‖ * ‖O z‖
    let I := fun z => e₀ z * ⟪E z, X (J z)⟫ + η₀ z * ⟪O z, X (J z)⟫
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B i z⟫
    let F := fun z => (22.875 + (selfWHOnePhi (1 - z ^ 2) - 28.65) + 3.65 * s -
      selfWDHO (z ^ 2) s + 5.23 * s + 8.88 * (A - s)) * ‖E z‖ ^ 2 +
      (40.225 + 6 * s - selfWDHE (z ^ 2) + 12 * t - 14 * s) * ‖O z‖ ^ 2
    let C := fun z => (W + 6 * s) * e₀ z ^ 2 + 36 * s * η₀ z ^ 2
    let D := fun z => ∑ i, ‖B i z‖ ^ 2
    P + R + 1.63 * α ^ 2 ≤ 1 - 0.429 * p ^ 2 → A ≤ t →
    Integrable M ν ∧ Integrable K ν ∧ Integrable I ν ∧ Integrable U ν ∧
      Integrable F ν ∧ Integrable C ν ∧ Integrable D ν ∧
      (∫ z, 8.62 * p * r z * ‖V z‖ ^ 2 ∂ν) + (∫ z, K z ∂ν) - (∫ z, I z ∂ν) - (∫ z, U z ∂ν) ≤
        (∫ z, F z ∂ν) + (∫ z, C z ∂ν) + h * ∫ z, D z ∂ν := by
  intro T n ν v g s j P R L W A h r w J X u₀ q y B V E O y₀ e₀ η₀ M K I U F C D hB ht
  have hn : ‖n‖ = 1 := e.norm_eq_one _
  have cb : ∀ i, ContinuousOn (B i) (Icc (-1) 1) := (self_wh_strong_tail hu e f).1 1
  have cv : ContinuousOn V (Icc (-1) 1) := (self_wh_low_continuous hu e f).2.2
  obtain ⟨ce, co, hpar⟩ := self_wd_parity_continuous hu e f 1
  have hEO : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z)) := by
    intro z hz
    simpa only [pow_one, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg, one_div] using hpar z hz
  have cy : ContinuousOn y₀ (Icc (-1) 1) := self_aw_mean (self_aw_four_profiles hu e f).2.1
  have cy' : ContinuousOn (fun z => y₀ (-z)) (Icc (-1) 1) :=
    cy.comp (continuous_neg.continuousOn) fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have ce₀ : ContinuousOn e₀ (Icc (-1) 1) := by
    exact ((cy.sub cy').div_const 2).sub (continuousOn_const.mul (continuousOn_id' _))
  have cη : ContinuousOn η₀ (Icc (-1) 1) := by
    exact ((cy.add cy').div_const 2).sub
      (show ContinuousOn (fun z => selfWRSixF β Y (z ^ 2)) (Icc (-1) 1) by
        unfold selfWRSixF
        fun_prop)
  rw [← self_wg_spread_integral n hn p cv hEO]
  exact self_wg_lower n hn m b β Y α p t cb cv ce co ce₀ cη hEO hl hp hB ht

end HarmonicMap
