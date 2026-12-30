module

public import HarmonicMap.SixSphere.SelfOFRange
public import HarmonicMap.SixSphere.SelfOFInverse
public import HarmonicMap.SixSphere.SelfOGFixed
public import HarmonicMap.SixSphere.SelfOAFrame
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfAngularBudget
public import HarmonicMap.Defs.SelfMHBalance
public import HarmonicMap.Defs.SelfMIParameters
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the joint reserve on the singular frame

III.7D.4 of `main.tex`. The new inequality follows
from the original comparison using the actual angular
coefficients and radial profiles of the map.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Cancellation of the single charge transferred from (FI12) to (FI24). -/
private theorem og_cancel {I U V G A D R T : ℝ} (h : I + U + V ≤ 0)
    (hi : -I ≤ A + D + R + T) (hu : G + R ≤ U) :
    G - (A + D + T) + V ≤ 0 := by
  linarith only [h, hi, hu]

/-- The scalar comparison with the signed trace bounds and the additional gain (FR26). -/
theorem self_og_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) < 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (hU : selfMUBalance u e f α x) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let a := e (Fin.last 6)
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ b₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
    let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
    let l := α (Fin.last 6) ^ 2
    let w := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ₀) ^ 2) / 7) →
    selfMHBounds f b₀ (sphereAverage u) p l →
    selfMIParameters p l R g (Real.sqrt w) → selfOGBalance u e f α x := by
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l w ε hε hε' hn hB hI
  have hI' := hI
  obtain ⟨hp, hp', hl₀, -, hR, -, hg, hg', -, -, hm, -⟩ := hI
  obtain ⟨-, hr, -, -, -, -, -, h₂, -⟩ := hB
  have hR' : R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * (10 * l) :=
    (le_add_of_nonneg_left hr).trans h₂
  obtain ⟨ht, ht', hgt, hcap, hZ, hZ', hc⟩ := self_of_range b v p l R (Real.sqrt w) hI' hR'
  obtain ⟨hh, hh'⟩ := self_angular_mean hε hl hε'
  obtain ⟨hsym, hz, -⟩ := self_ak_matched_scale α
  have hd (i j : Fin 6) (hij : i ≠ j) : S₀ i j = 0 := by simp [S₀, hij]
  obtain ⟨he, hK⟩ := self_oa_frame hu hF hs hα hα₂ h₆ hl.le hv hv' hw hp hp'.le hn
  obtain ⟨-, -, -, -, ⟨hc₁, hc₂⟩, -⟩ := self_fi_three hu hF hs hα hα₂ h₆ hl.le hv hv' hw
    ‖S₀‖ p rfl hp hp'.le hn
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  have hs₂ : Real.sqrt (firstHarmonicMass u) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs₁
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let z := π₀ (sphereAverage u)
  have hvz : v = z + (0.2 : ℝ) • b := rfl
  have hh₀ : ε / M₀ ∈ Icc 0 0.0203 := ⟨hh, hh'.le⟩
  obtain ⟨J, B, htrace, hinv⟩ := self_of_inverse a ha b v z hvz S₀ hsym hz hd
    (selfHRSource x (firstHarmonicMass u)) hh₀ hcap ht ht' hZ hZ' (le_max_right _ _) hc
    hv hv'.le hs₂ hc₁ hc₂ hp'.le hg'.le hgt he hK
  have hC : 0 ≤ 28 * g + 1 + 3.60 * p ^ 2 + 30 * (0.08 * (R + 10 * l)) := by positivity
  have hfix := self_og_fixed a ha b v z hvz S₀ hsym hz hd hg hg' hm hh₀ hcap.1 hC hp'
  unfold selfOGBalance
  exact ⟨J, B, htrace, og_cancel hU hinv hfix⟩

end HarmonicMap
