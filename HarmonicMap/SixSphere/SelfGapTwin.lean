module

public import HarmonicMap.SixSphere.SelfGapEven
public import HarmonicMap.SixSphere.SelfGapTransfer
public import HarmonicMap.SixSphere.SelfGapMoments
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Two consecutive odd-sector weights with the same center

III.2D.1, `main.tex` lines 11587–11620. Apply the even gap to each
quotient twice. In the second application change center by the
three explicit moments for the squared-height weights.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem centered (n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hD : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ n * D t ^ 2) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt f (D t / (1 - t ^ 2)) t)
    (d : ℝ) (hm : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * (f t - d)) = 0) :
    4 * (n : ℝ) * (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * (f t - d) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * D t ^ 2 := by
  have h := self_gap_even_centered 1 n (hf.sub continuousOn_const)
    (fun t ht => congrArg (· - d) (he t ht)) hm hD (fun t ht h => (hd t ht h).sub_const d)
  rw [← intervalIntegral.integral_const_mul]
  simpa only [Pi.sub_apply, mul_assoc] using h

private theorem center_exists (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (h : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n) ≠ 0) :
    ∃ c, (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ n * (f t - c)) = 0 := by
  let w := fun t : ℝ => t ^ 2 * (1 - t ^ 2) ^ n
  let c := (∫ t in (-1 : ℝ)..1, w t * f t) / ∫ t in (-1 : ℝ)..1, w t
  have hw : ContinuousOn w (Icc (-1) 1) :=
    (continuousOn_id.pow 2).mul ((continuousOn_const.sub (continuousOn_id.pow 2)).pow n)
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨c, ?_⟩
  change (∫ t in (-1 : ℝ)..1, w t * (f t - c)) = 0
  simp_rw [mul_sub]
  have hp : IntervalIntegrable (fun t => w t * f t) volume (-1) 1 :=
    (hw.mul hf).intervalIntegrable_of_Icc le
  have hq : IntervalIntegrable (fun t => w t * c) volume (-1) 1 :=
    (hw.mul continuousOn_const).intervalIntegrable_of_Icc le
  rw [intervalIntegral.integral_sub hp hq, intervalIntegral.integral_mul_const]
  unfold c
  rw [mul_div_cancel₀ _ h, sub_self]

/-- The two gaps with the common center for division by height over radius in (2D.2). -/
theorem self_gap_twin_first {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hA : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ 1 * D t ^ 2) (Icc (-1) 1))
    (hB : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ 2 * D t ^ 2) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt f (D t / (1 - t ^ 2)) t)
    (d : ℝ) (hm : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ 1 * (f t - d)) = 0) :
    let w := fun (n : ℕ) (t : ℝ) => t ^ 2 * (1 - t ^ 2) ^ n
    4 * (∫ t in (-1 : ℝ)..1, w 1 t * (f t - d) ^ 2) ≤
      (∫ t in (-1 : ℝ)..1, w 1 t * D t ^ 2) ∧
    28 / 5 * (∫ t in (-1 : ℝ)..1, w 2 t * (f t - d) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, w 2 t * D t ^ 2 := by
  intro w
  have ha := centered 1 hf he hA hd d hm
  obtain ⟨h₀, h₁, h₂, _⟩ := self_gap_moments
  dsimp only at h₀ h₁ h₂
  obtain ⟨c, hc⟩ := center_exists 2 hf (by rw [h₂]; norm_num)
  have hb := centered 2 hf he hB hd c hc
  have hv := self_gap_transfer 0 hf c d hm
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd] at hv ha hb
  rw [h₀, h₁, h₂] at hv
  unfold w
  constructor
  · linarith only [ha]
  · linarith only [hb, hv]

/-- The two gaps with the common center for division by height in (Ax). -/
theorem self_gap_twin_second {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hA : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ 2 * D t ^ 2) (Icc (-1) 1))
    (hB : ContinuousOn (fun t => t ^ 2 * (1 - t ^ 2) ^ 3 * D t ^ 2) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt f (D t / (1 - t ^ 2)) t)
    (d : ℝ) (hm : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ 2 * (f t - d)) = 0) :
    let w := fun (n : ℕ) (t : ℝ) => t ^ 2 * (1 - t ^ 2) ^ n
    8 * (∫ t in (-1 : ℝ)..1, w 2 t * (f t - d) ^ 2) ≤
      (∫ t in (-1 : ℝ)..1, w 2 t * D t ^ 2) ∧
    72 / 7 * (∫ t in (-1 : ℝ)..1, w 3 t * (f t - d) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, w 3 t * D t ^ 2 := by
  intro w
  have ha := centered 2 hf he hA hd d hm
  obtain ⟨_, h₀, h₁, h₂⟩ := self_gap_moments
  dsimp only at h₀ h₁ h₂
  obtain ⟨c, hc⟩ := center_exists 3 hf (by rw [h₂]; norm_num)
  have hb := centered 3 hf he hB hd c hc
  have hv := self_gap_transfer 1 hf c d hm
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd] at hv ha hb
  rw [h₀, h₁, h₂] at hv
  unfold w
  constructor
  · linarith only [ha]
  · linarith only [hb, hv]

end HarmonicMap
