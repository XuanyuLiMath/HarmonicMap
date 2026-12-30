module

public import HarmonicMap.SixSphere.SelfOEJoint
public import HarmonicMap.SixSphere.SelfOEEntries
public import HarmonicMap.SixSphere.SelfOEWeight
public import HarmonicMap.SixSphere.SelfOECost
public import HarmonicMap.SixSphere.SelfOEFirst
public import HarmonicMap.SixSphere.SelfOBParallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The remaining symmetric square

III.7D.3 of `main.tex`. Combine (FI9) with the
axis-dependent completion. The reserve is written explicitly
so it can be canceled against the term in (FI12).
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

/-- The full estimate (FI24) from the two signed rows and the simultaneous cubic estimates. -/
theorem self_oe_row (S C : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0)
    (hd : ∀ i j, i ≠ j → S i j = 0) (hc : Cᵀ = C) (hc' : C.trace = 0)
    (ho : ∀ i j, i ≠ j → C i j = 0)
    (b v : 𝔽) {t u : ℝ} (ht : 0.05 ≤ t) (ht' : t ≤ 2.71)
    (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hg : 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2 ≤ t)
    {R₃ N₃ R₅ N₅ : 𝕄} (h₃ : selfNWRow selfNWThree S b v R₃ N₃)
    (h₅ : selfNWRow selfNWFive S b v R₅ N₅) :
    let p := 52 * ‖S‖ / 6.85
    let k := selfNYK 0.885 (selfNYZ t) t
    let Q := selfNYQ 0.885 (selfNYZ t) t
    let w := t / (4 * Q)
    let ρ := (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / (24 * t)
    let R := selfNEReserve p ‖b‖ ‖v‖ ⟪b, v⟫ ⟪b, toEuclideanLin S b⟫
      ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫
    p ≤ 1 →
    (∃ l : ℝ, 8.4 < l ∧ l < 9 ∧
      ∀ i, C i i + l * S i i ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2)) →
    (∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧
      (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2)) →
    ‖selfNYFirst t u R₃ R₅ S C‖ ^ 2 / (4 * Q) ≤
      w * t * ‖C‖ ^ 2 + w * selfOBAxes p k ρ ‖b‖ ‖v‖ ⟪b, v⟫ +
        w * ‖S‖ ^ 2 * selfOBShift k t u ‖b‖ ‖v‖ ⟪b, v⟫ + R := by
  intro p k Q w ρ R hp' he hr
  obtain ⟨a, f, l, _, _, h₁, e₃, -⟩ := h₃
  obtain ⟨c, h, z, _, _, h₂, e₅, -⟩ := h₅
  obtain ⟨hQ, hw, hw', hk, hk', -⟩ := self_oe_weight ht ht'
  let W := selfOBWeight k ‖b‖ ‖v‖ ⟪b, v⟫ l z
  let φ := selfOBPhi k t u W
  let D := C + φ • S
  let x := selfOEB S b v k a c f h
  let y := selfOEV S b v k a c f h
  have ht₀ : 0 < t := by linarith only [ht]
  have hp : 0 ≤ p := by unfold p; positivity
  have hD : Dᵀ = D := by simp only [D, transpose_add, transpose_smul, hc, hs]
  have hZ : D.trace = 0 := by simp [D, hc', hz]
  have hO (i j) (hij : i ≠ j) : D i j = 0 := by simp [D, ho i j hij, hd i j hij]
  obtain ⟨hdiff, q, hq, hbound⟩ := self_ob_parallel C S ho hd hp (norm_nonneg b)
    (norm_nonneg v) (abs_real_inner_le_norm b v) hk hk' ht₀ hu hu' hg h₁.2.2.1 h₂.2.2.1 he hr
  obtain ⟨α, β, κ, γ, hrows⟩ := self_oe_entries S hz hd b v hk hk' h₁ h₂ hp'
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hj := self_oe_joint S D hz hd hD hZ hO b v x y hk hk' hw hw' hq hρ α β κ γ hp'
    hbound hrows
  have hn := self_ob_nine b v x y
  have hT : ‖selfOEProduct b v x y‖ ^ 2 ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / 24 * (‖x‖ ^ 2 + ‖y‖ ^ 2 / 14) :=
    hn.1.trans hn.2
  rw [e₃, e₅, self_oe_first S C hs hz b v ht₀, self_ob_square]
  exact self_oe_cost ht₀ hQ hT hdiff hj

end HarmonicMap
