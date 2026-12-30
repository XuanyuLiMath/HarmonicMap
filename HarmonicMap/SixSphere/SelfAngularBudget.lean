module

public import HarmonicMap.SixSphere.SelfAngularMoments
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement and moment bounds in angular coordinates

III.2A.1, `main.tex` lines 10453–10467 and 10495–10526. Divide
the displacement by the radial moment and split the simultaneous
bounds (MB3) and (MB4) into strong and weak contributions.
-/

public section

namespace HarmonicMap

/-- The constant even displacement is below .0203 of the radial moment. -/
theorem self_angular_mean {ε ℓ : ℝ} (hε : 0 ≤ ε) (hl : ℓ < 0.10)
    (h : ε < 0.01465 + 0.040 * ℓ) :
    0 ≤ ε / (75 * Real.pi / 256) ∧ ε / (75 * Real.pi / 256) < 0.0203 := by
  have hp : 0 < 75 * Real.pi / 256 := by linarith only [Real.pi_pos]
  exact ⟨div_nonneg hε hp.le, (div_lt_iff₀ hp).mpr (by linarith only [hl, h, Real.pi_gt_d6])⟩

/-- The two angular budgets add to the full budget. In particular they
jointly control the strong moment combination used in the later estimates. -/
theorem self_angular_budget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b μ : V) (y m : ℝ) {B M p l : ℝ} (hB : B = ‖b‖ ^ 2 + y ^ 2)
    (hM : M = ‖μ‖ ^ 2 + m ^ 2) (hl : 0 ≤ l)
    (h₃ : (1.049 + 1.30 * l) * ((0.15 * B + 6.5 * M) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1)
    (h₄ : (0.15 * B + 6.5 * M) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l) :
    let R := (0.15 * y ^ 2 + 6.5 * m ^ 2) / 0.03857
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) / 0.03857
    let v := μ + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    0 ≤ R ∧ 0 ≤ S ∧ (1.049 + 1.30 * l) * (S + R) + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
      S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
      σ ≤ 0.60 * g ∧ g ≤ 228 * (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) ∧
      228 * (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) < 8.4 ∧ g < 8.4 := by
  intro R S v g σ
  have he : (0.15 * B + 6.5 * M) / 0.03857 = S + R := by rw [hB, hM]; unfold R S; ring
  rw [he] at h₃ h₄
  have hr : 0 ≤ R := div_nonneg (by linarith only [sq_nonneg y, sq_nonneg m]) (by norm_num)
  have hs : 0 ≤ S :=
    div_nonneg (by linarith only [sq_nonneg ‖b‖, sq_nonneg ‖μ‖]) (by norm_num)
  obtain ⟨hσ, hg, hg'⟩ := self_angular_moments b μ
  have hm : 1.049 * S < 1 := by
    linarith only [h₃, hl, hr, sq_nonneg p, mul_nonneg hl (add_nonneg hs hr)]
  unfold S at hm
  rw [← mul_div_assoc, div_lt_iff₀ (by norm_num), one_mul] at hm
  exact ⟨hr, hs, h₃, h₄, hσ, hg, by linarith only [hm], hg' hm.le⟩

end HarmonicMap
