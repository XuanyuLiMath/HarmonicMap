module

public import HarmonicMap.SixSphere.SelfOEExpand
public import HarmonicMap.SixSphere.SelfNEAxes
public import HarmonicMap.SixSphere.SelfODAxis
public import HarmonicMap.SixSphere.SelfODSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint use of the axis reserve

III.7D.3 of `main.tex`. Move the diagonal shift into the
summand before applying the signed estimate. Restore the part
proportional to each shifted eigenvalue using (7B.2).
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

/-- Combining the axis bounds in (FI24) with the reserve in (FI12). -/
theorem self_oe_joint (S D : 𝕄) (hs : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    (hD : Dᵀ = D) (hz : D.trace = 0) (ho : ∀ i j, i ≠ j → D i j = 0)
    (b v x y : 𝔽) {k w q ρ : ℝ} (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (hw : 0 ≤ w) (hw' : w ≤ 0.025) (hq : q ∈ Icc 6.77 10.13) (hr : 0 ≤ ρ)
    (α β κ γ : Fin 6 → ℝ) :
    let p := 52 * ‖S‖ / 6.85
    let R := selfNEReserve p ‖b‖ ‖v‖ ⟪b, v⟫ ⟪b, toEuclideanLin S b⟫
      ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫
    p ≤ 1 →
    (∀ i, D i i + q * (S i i + 0.1203 * p) ∈ Icc (selfOBLower p) (selfOBUpper p)) →
    (∀ i, x i = α i * b i + β i * v i ∧ y i = κ i * b i + γ i * v i ∧
      -15.66 ≤ -selfOBA p k ∧ α i ∈ Icc (-selfOBA p k) (selfOBB p k) ∧
      β i ∈ Icc 21.69 79.2 ∧ |κ i| ≤ 7.44 * p ∧
      β i + κ i ∈ Icc 14 87 ∧ γ i ∈ Icc (-0.45) 35.6) →
    w * (ρ * (‖x‖ ^ 2 + ‖y‖ ^ 2 / 14) + 2 * (selfOEProduct b v x y * Dᵀ).trace) ≤
      w * selfOBAxes p k ρ ‖b‖ ‖v‖ ⟪b, v⟫ + R := by
  intro p R hp' hd' h
  have hp : 0 ≤ p := by unfold p; positivity
  let J := fun i => S i i + 0.1203 * p
  let m := fun i => α i * b i ^ 2 + (β i + κ i) * b i * v i + γ i * v i ^ 2
  let U := fun i => ρ * (x i ^ 2 + y i ^ 2 / 14) + 2 * D i i * (b i * x i + v i * y i)
  have ha (i) : -15.66 ≤ α i := (h i).2.2.1.trans (h i).2.2.2.1.1
  have hb (i) : β i + κ i ∈ Icc 14 87 := (h i).2.2.2.2.2.2.1
  have hc (i) : -0.45 ≤ γ i := (h i).2.2.2.2.2.2.2.1
  have hR : 0 ≤ R + 2 * w * q * (∑ i, J i * m i) :=
    self_ne_axes b v S hs hd w q α (fun i => β i + κ i) γ hw hw' hq.1 hq.2
      ha (fun i => (hb i).1) (fun i => (hb i).2) hc
  let L := selfOBMinus p k ρ
  let F := selfOBPlus p k ρ
  have hbound (i) : L ≤ F ∧ U i + 2 * q * (J i * m i) ≤
      selfOBX p k ρ * b i ^ 2 + selfOBV p ρ * v i ^ 2 +
        (F + L) * (b i * v i) + (F - L) * |b i * v i| := by
    obtain ⟨hx, hy, -, hα, hβ, hκ, hmix, hγ⟩ := h i
    obtain ⟨hl, hu⟩ := self_od_axis hp hp' hk hk' hr (hd' i) hα hβ hκ hmix.1 hγ (b i) (v i)
    refine ⟨hl, le_trans (le_of_eq ?_) hu⟩
    unfold U m J
    rw [hx, hy]
    ring
  have hsum : (∑ i, U i + 2 * q * (∑ i, J i * m i)) ≤
      selfOBAxes p k ρ ‖b‖ ‖v‖ ⟪b, v⟫ := by
    have he := self_od_sum b v (fun i => U i + 2 * q * (J i * m i)) (selfOBX p k ρ)
      (selfOBV p ρ) L F (hbound 0).1 (fun i => (hbound i).2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
    exact he
  rw [self_oe_expand b v x y D hD hz ho]
  change w * (∑ i, U i) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsum hw, hR]

end HarmonicMap
