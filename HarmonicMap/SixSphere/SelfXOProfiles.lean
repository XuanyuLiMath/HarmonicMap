module

public import HarmonicMap.SixSphere.SelfXOParity
public import HarmonicMap.SixSphere.SelfXORetained
public import HarmonicMap.SixSphere.SelfXOPairs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The interaction of angular averages

III.4D.2–3 of `main.tex`. Combine the signed part of the
low products and both weak errors. The weighted odd cost is
written as a sum of the ordinary and height-weighted masses.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xo_profile_scalar {T J G O W N C S L A B E F χ Q : ℝ}
    (h₁ : T - J * G - 0.09 * O - 2 * W - N ≤ 62.5 * C + S + L)
    (h₂ : 0 ≤ 62.5 * A + 62.5 * B + E + F + 2.2 * χ * G + 2.6 * χ * O + Q) :
    T - Q - (2.2 * χ + J) * G - (2.6 * χ + 0.09) * O - 2 * W - N ≤
      62.5 * (A + B + C) + S + L + F + E := by
  linarith only [h₁, h₂]

/-- Inequality (XO) for height profiles with the indicated moments and (4D.2). -/
theorem self_xo_profiles (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽} {y : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (β Y : ℝ) {α : ℝ} (ha₀ : 0 ≤ α) (hl : α ^ 2 ≤ 0.10) (m b : 𝔽) :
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
    let ρ := 1 - 1.63 * α ^ 2
    let τ := R / ρ
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let ηy := fun z => (y z + y (-z)) / 2 - Fy z
    let e := fun z => (y z - y (-z)) / 2 - α * z
    R < ρ → (∫ z, z * e z ∂ν) = 0 → (∫ z, ηy z ∂ν) = 0 →
    (∫ z, (z ^ 2 - 1 / 7) * ηy z ∂ν) = 0 →
    (∫ z, ⟪U z, j⟫ ∂ν) = ⟪m, j⟫ →
    14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪U z, j⟫ ∂ν) = ⟪b, j⟫ →
    (∫ z, z • V z ∂ν) = 0 → 36 * (∫ z, ‖g z‖ ^ 2 ∂ν) < 0.147 →
    62.5 * α ^ 2 / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      62.5 * ⟪Ub • b + Uv • v, j⟫ - α ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 -
      6 * Δ - 0.152 * R ^ 2 * ‖j‖ ^ 2 - 0.30 * χ * ‖b‖ ^ 2 -
      (2.2 * χ + 15.25 * α ^ 2 * R) * (∫ z, ‖g z‖ ^ 2 ∂ν) -
      (2.6 * χ + 0.09) * (∫ z, ‖V z‖ ^ 2 ∂ν) - 2 * (∫ z, z ^ 2 * ‖V z‖ ^ 2 ∂ν) -
      (0.84 + 0.38 * N) * ‖o‖ ^ 2 ≤
      62.5 * (∫ z, (α * z - w z) * y z * ⟪F z, j⟫ ∂ν) +
      2 * α * M * (∫ z, z * ⟪U z, V z⟫ ∂ν) + 14 * (Y / 10) ^ 2 +
      (7.324 - 2.17 * R) * (∫ z, ηy z ^ 2 ∂ν) + 13.6 * (1 - τ) * (∫ z, e z ^ 2 ∂ν) := by
  intro U V ν μy h K w Fy D Uv Ub v j η Δ R g N o M ρ τ χ ηy e
    hr he hη hq hm hb hz hg
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have cy : ContinuousOn (fun z => y (-z)) (Icc (-1) 1) := hy.comp' continuous_neg.continuousOn hn
  have cf : ContinuousOn (fun z => F (-z)) (Icc (-1) 1) := hf.comp' continuous_neg.continuousOn hn
  have cu : ContinuousOn U (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ)⁻¹)).smul (hf.add cf)
  have cv : ContinuousOn V (Icc (-1) 1) :=
    (continuousOn_const (c := (2 : ℝ)⁻¹)).smul (hf.sub cf)
  have cw : ContinuousOn w (Icc (-1) 1) := by unfold w; fun_prop
  have cp : ContinuousOn Fy (Icc (-1) 1) := by unfold Fy; fun_prop
  have cη : ContinuousOn ηy (Icc (-1) 1) := ((hy.add cy).div_const 2).sub cp
  have ce : ContinuousOn e (Icc (-1) 1) :=
    ((hy.sub cy).div_const 2).sub ((continuousOn_const (c := α)).mul continuousOn_id)
  have h₁ := self_xo_retained a ha cu cv β Y hl m b hm hb hz hg
  have h₂ := self_xo_pairs a ha cu cv ce cη β Y ha₀ hl b v j hr he hη hq
  have hw (t : ℝ) : w (-t) = w t := by unfold w; rw [neg_sq]
  rw [self_xo_parity a ha hy cw cp hf hw α j]
  exact xo_profile_scalar h₁ h₂

end HarmonicMap
