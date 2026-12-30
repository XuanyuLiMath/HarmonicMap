module

public import HarmonicMap.Defs.SelfLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Denominators and signed ratios in (7B.3)

III.7B.3 of `main.tex`. The three columns share the same changes
to the diagonal intercepts. A lower bound on each negative mixed
entry controls both its signed ratio and the Schur correction.
-/

public section

namespace HarmonicMap

private theorem na_clip_block {A P E L : ℝ} (B k : ℝ) (he : 0 < E)
    (hp : -B ≤ P) (hp' : P ≤ 0) (hk : -k * E ≤ -B) (hk' : 0 ≤ k)
    (ha : L + k * B ≤ A) :
    L ≤ A - P ^ 2 / E ∧ -k ≤ P / E ∧ P / E ≤ 0 := by
  have h := (le_div_iff₀ he).2 (hk.trans hp)
  refine ⟨?_, h, div_nonpos_of_nonpos_of_nonneg hp' he.le⟩
  rw [sq, mul_div_assoc]
  linarith only [ha, mul_le_mul_of_nonpos_left h hp', mul_le_mul_of_nonneg_left hp hk']

/-- The five bounds in each of the lowering, raising and tangential columns at clipped q. -/
theorem self_na_clip {p q c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 0.70) (hc : c ≤ 3) :
    let δ := 0.05 + 0.19 * p ^ 2
    let A := selfLPA 38.8 9.9 p q δ c
    let P := selfLPP (-3.88) 2.664 p q δ
    let E := selfLPE 83 21.6 p q δ c
    let D := selfLPD 63 23.7 p q δ c
    let A' := selfLPA 41.1 7.06 p q δ c
    let P' := selfLPP (-6.99) 2.255 p q δ
    let E' := selfLPE 78 17.99 p q δ c
    let D' := selfLPD 49 18.8 p q δ c
    let A'' := selfLPA 58 7.06 p q δ c
    let P'' := selfLPP (-9.08) 2.255 p q δ
    let E'' := selfLPE 90 17.99 p q δ c
    let D'' := selfLPD 55 18.8 p q δ c
    30.3 + 6.7 * q ≤ A - P ^ 2 / E ∧ 81 + 18.6 * q ≤ E ∧ 63 + 20 * q ≤ D ∧
    -0.0455 ≤ P / E ∧ P / E ≤ 0 ∧
    32 + 4 * q ≤ A' - P' ^ 2 / E' ∧ 76 + 14.99 * q ≤ E' ∧ 49 + 15.8 * q ≤ D' ∧
    -0.0894 ≤ P' / E' ∧ P' / E' ≤ 0 ∧
    48 + 4 * q ≤ A'' - P'' ^ 2 / E'' ∧ 88 + 14.99 * q ≤ E'' ∧ 55 + 15.8 * q ≤ D'' ∧
    -0.101 ≤ P'' / E'' ∧ P'' / E'' ≤ 0 := by
  intro δ A P E D A' P' E' D' A'' P'' E'' D''
  have hd : 0.05 ≤ δ := by unfold δ; linarith only [sq_nonneg p]
  have hd' : δ ≤ 0.24 := by unfold δ; nlinarith only [hp, hp']
  have hc' := mul_le_mul_of_nonneg_right hc (by linarith only [hq, hd] : 0 ≤ q + δ)
  have ha : -8.25 ≤ -10.7 * p + 13.24 * δ - c * (q + δ) + 3 * q := by
    unfold δ at hc' ⊢
    linarith only [hc', hp', sq_nonneg (1 - p)]
  have he : -2 ≤ -8.65 * p + 33.6 * δ - c * (q + δ) + 3 * q := by
    unfold δ at hc' ⊢
    linarith only [hc', hp, sq_nonneg (p - 0.75)]
  have hD : 0 ≤ -5.8 * p + 34.4 * δ - c * (q + δ) + 3 * q := by
    unfold δ at hc' ⊢
    linarith only [hc', hp, sq_nonneg (p - 0.5)]
  have hE : 81 + 18.6 * q ≤ E := by unfold E selfLPE; linarith only [he]
  have hE' : 76 + 14.99 * q ≤ E' := by unfold E' selfLPE; linarith only [he]
  have hE'' : 88 + 14.99 * q ≤ E'' := by unfold E'' selfLPE; linarith only [he]
  have h₁ : 30.3 + 6.7 * q ≤ A - P ^ 2 / E ∧ -0.0455 ≤ P / E ∧ P / E ≤ 0 := by
    apply na_clip_block 3.676 0.0455
    · linarith only [hE, hq]
    · unfold P selfLPP; linarith only [hp, hd, hq]
    · unfold P selfLPP; linarith only [hp', hd', hq']
    · linarith only [hE, hq]
    · norm_num
    · unfold A selfLPA; linarith only [ha, hq]
  have h₂ : 32 + 4 * q ≤ A' - P' ^ 2 / E' ∧ -0.0894 ≤ P' / E' ∧ P' / E' ≤ 0 := by
    apply na_clip_block 6.786 0.0894
    · linarith only [hE', hq]
    · unfold P' selfLPP; linarith only [hp, hd, hq]
    · unfold P' selfLPP; linarith only [hp', hd', hq']
    · linarith only [hE', hq]
    · norm_num
    · unfold A' selfLPA; linarith only [ha, hq]
  have h₃ : 48 + 4 * q ≤ A'' - P'' ^ 2 / E'' ∧ -0.101 ≤ P'' / E'' ∧ P'' / E'' ≤ 0 := by
    apply na_clip_block 8.876 0.101
    · linarith only [hE'', hq]
    · unfold P'' selfLPP; linarith only [hp, hd, hq]
    · unfold P'' selfLPP; linarith only [hp', hd', hq']
    · linarith only [hE'', hq]
    · norm_num
    · unfold A'' selfLPA; linarith only [ha, hq]
  refine ⟨h₁.1, hE, ?_, h₁.2.1, h₁.2.2, h₂.1, hE', ?_, h₂.2.1, h₂.2.2,
    h₃.1, hE'', ?_, h₃.2⟩
  · unfold D selfLPD; linarith only [hD, hq]
  · unfold D' selfLPD; linarith only [hD]
  · unfold D'' selfLPD; linarith only [hD]

end HarmonicMap
