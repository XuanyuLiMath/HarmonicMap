module

public import HarmonicMap.SixSphere.SelfSNGeneral
public import HarmonicMap.SixSphere.SelfREWeight
public import HarmonicMap.SixSphere.SelfRESpread

/-!
# The adjacent rotation estimate (SN1)

III.3A.2, `main.tex` lines 11957–11993. The strong rows of the skew
array are the pairwise differences of the six deviations. Its last
row and column vanish.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The normalized squared mass in each column of the skew multiplier. -/
theorem self_sn_columns {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
    (∀ i, (∑ r, selfREArray δ i r ^ 2) / 63 = B i) ∧ ∀ i, B i ≤ 2 * v / 3 := by
  intro ℓ v δ B
  obtain ⟨-, hs₂, hi, -, he, -⟩ := self_re_spread hs hl hv'
  have hv : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change ∑ i, δ i ^ 2 = 7 * v at hs₂
    linarith only [hs₂, h]
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [selfREArray, B, Fin.lastCases_last]; simp
    | cast i =>
      rw [Fin.sum_univ_castSucc]
      simp only [selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last, B]
      have h : ∑ r, (δ i - δ r) ^ 2 = 6 * δ i ^ 2 + 7 * v := he i
      have h' : (∑ r, (δ r - δ i) ^ 2) = ∑ r, (δ i - δ r) ^ 2 :=
        sum_congr rfl fun r _ => sub_sq_comm _ _
      rw [h', h]
      ring
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show B (Fin.last 6) = 0 by simp only [B, Fin.lastCases_last]]
      linarith only [hv]
    | cast i =>
      have hi' : δ i ^ 2 ≤ 35 * v / 6 := hi i
      simp only [B, Fin.lastCases_castSucc]
      linarith only [hi']

/-- **(SN1)** in the singular frame. The estimate holds for any
matrix D, in particular for a symmetric trace-free one. -/
theorem self_sn_one (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {j : ℕ} (D : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛)
    (hV : ∀ i, V i ∈ sphericalHarmonic 6 j) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
    let k := (j : ℝ) + 2
    let Γ₂ := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    (∑ r, ‖(sphericalHarmonic 6 (j + 2)).starProjection
        (selfREField e D (selfREArray δ) h V r)‖ ^ 2) ≤
      Γ₂ * ∑ i, (2 / 63 * (∑ p, ∑ q, D p q ^ 2) + h ^ 2 * B i) * ‖V i‖ ^ 2 := by
  intro ℓ v δ B k Γ₂
  have hδ : ∑ i, δ i = 0 := (self_re_spread hs hl hv').1
  have hb := (self_re_weight e hδ).2.1
  have hc : ∀ i, (∑ r, selfREArray δ i r ^ 2) / 63 = B i :=
    (self_sn_columns hs hl hv').1
  have ha := self_sn_general e D (selfREArray δ) hb h V hV
  simp only [hc] at ha
  exact ha

end HarmonicMap
