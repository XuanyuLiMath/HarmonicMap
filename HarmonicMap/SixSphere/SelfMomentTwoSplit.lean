module

public import HarmonicMap.SixSphere.SelfMomentTwoBlock
public import HarmonicMap.SixSphere.SelfMomentTwoNonneg
public import HarmonicMap.SixSphere.SelfEvenMeanSplit
public import HarmonicMap.SixSphere.SelfEvenMomentSplit
import HarmonicMap.SixSphere.SelfOddSplitTarget
import HarmonicMap.SixSphere.SelfEvenBaseFlip

/-!
# Strong and weak blocks of the moment estimate

III.3E.2, `main.tex` lines 13134–13209. Split the interpolated
form and its signed pairing in the same target frame. Keep the
reserve in each block for use in the normalization.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_two_target_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) :
    selfMomentForm e x V =
      selfMomentForm e x (selfStrongTarget V) + selfMomentForm e x (selfWeakTarget V) := by
  have he (i j) : selfEvenEntry e 0 i j = 0 := by
    simpa only [zero_smul, zero_mul] using self_even_entry_smul e 0 0 i j
  have hz : selfEvenBase e x 0 = 0 := by simp [selfEvenBase, he]
  have h : (∑ r, selfEvenBase e x (V r)) =
      (∑ r, selfEvenBase e x (selfStrongTarget V r)) +
        ∑ r, selfEvenBase e x (selfWeakTarget V r) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    unfold selfStrongTarget selfWeakTarget
    split <;> simp only [hz, add_zero, zero_add]
  simp only [selfMomentForm, self_even_target_split e x V, h, mul_add]
  exact add_add_add_comm _ _ _ _

private theorem moment_two_cost_add {A B X Y C D Z E F : ℝ}
    (h : X ≤ C * A + B - 2 * D) (k : Y ≤ C * Z + E - 2 * F) :
    X + Y ≤ C * (A + Z) + (B + E) - 2 * (D + F) := by
  linarith only [h, k]

/-- The two individual reserves and their joint upper bound in (M.2). -/
theorem self_moment_two_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
    let S := selfMomentCost e x (selfStrongTarget U) (selfStrongTarget V)
      (selfStrongMoment μ) (selfStrongMoment b)
    let W := selfMomentCost e x (selfWeakTarget U) (selfWeakTarget V)
      (selfWeakMoment μ) (selfWeakMoment b)
    2 * selfEvenAngularMass e (selfStrongTarget V) + 0.038 * (∑ r, selfStrongMoment b r ^ 2) ≤ S ∧
    2 * selfEvenAngularMass e (selfWeakTarget V) + 0.038 * (∑ r, selfWeakMoment b r ^ 2) ≤ W ∧
    S + W ≤ (3.38 + 32.5 * v + 6.72 * ℓ) *
        ((∑ r, selfStrongMoment μ r ^ 2) + ∑ r, selfWeakMoment μ r ^ 2) +
      selfMomentForm e x V - 2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ v δ A S W
  obtain ⟨us, uy⟩ := self_even_target_mem 0 U hU
  obtain ⟨vs, vy⟩ := self_even_target_mem 2 V hV
  obtain ⟨zs, zy⟩ := self_even_target_support e V hz
  obtain ⟨as', bs, ay, by'⟩ := self_even_moment_split e U V μ b hμ hb
  refine ⟨self_moment_two_nonneg e _ vs zs hs hl₀ hl hv hv' _ _ _ us as' bs,
    self_moment_two_nonneg e _ vy zy hs hl₀ hl hv hv' _ _ _ uy ay by', ?_⟩
  have hc := (self_odd_split_target e (selfREWeight δ) δ (112 / 9) U V).2.2
  unfold A
  rw [moment_two_target_split, hc]
  exact moment_two_cost_add
    (self_moment_two_block e _ vs zs hs hl₀ hl hv hv' (selfStrongTarget U)
      (selfStrongMoment μ) _ bs)
    (self_moment_two_block e _ vy zy hs hl₀ hl hv hv' (selfWeakTarget U)
      (selfWeakMoment μ) _ by')

end HarmonicMap
