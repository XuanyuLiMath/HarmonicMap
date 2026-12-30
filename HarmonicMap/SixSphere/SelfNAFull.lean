module

public import HarmonicMap.Defs.SelfLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Full intervals for the three columns of the fixed shift

III.7B.4 of `main.tex`, (FI13). Keep the dependence on g in the
diagonal bounds until the ratio P/E has been estimated.
-/

public section

namespace HarmonicMap

private theorem na_full_bounds {p g c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hc : 0 ≤ c) (hc' : c ≤ 3) (a u b v e w d r : ℝ) :
    let δ := 0.05 + 0.19 * p ^ 2
    let A := selfLPA a u p g δ c
    let P := selfLPP b v p g δ
    let E := selfLPE e w p g δ c
    let D := selfLPD d r p g δ c
    a - 8.25 + (u - 3) * g ≤ A ∧ A ≤ a + 0.662 + u * g ∧
    b + 0.204 + v * g ≤ P ∧ P ≤ b + 1.929 + v * g ∧
    e - 2 + (w - 3) * g ≤ E ∧ E ≤ e + 1.68 + w * g ∧
    d + (r - 3) * g ≤ D ∧ D ≤ d + 2.456 + r * g := by
  have h : 0 ≤ g + (0.05 + 0.19 * p ^ 2) := by positivity
  have hl := mul_nonneg hc h
  have hu := mul_le_mul_of_nonneg_right hc' h
  have hy := mul_le_mul_of_nonneg_right hp' hp
  dsimp only [selfLPA, selfLPP, selfLPE, selfLPD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hu, hp', sq_nonneg (p - 1)]
  · linarith only [hl, hy, hp]
  · linarith only [hp, sq_nonneg p]
  · linarith only [hp', hy]
  · linarith only [hu, hp, sq_nonneg (p - 0.75)]
  · linarith only [hl, hy, hp]
  · linarith only [hu, hp, sq_nonneg (p - 0.5)]
  · linarith only [hl, hy, hp']

private theorem na_full_loss {P E : ℝ} (e m : ℝ) (he : 0 < e) (hE : e ≤ E)
    (hl : -m ≤ P) (hu : P ≤ m) : P ^ 2 / E ≤ m ^ 2 / e :=
  (div_le_div_of_nonneg_right (sq_le_sq' hl hu) (he.le.trans hE)).trans
    (div_le_div_of_nonneg_left (sq_nonneg m) he hE)

/-- The five interval estimates for each of the lowering, raising and tangential columns. -/
theorem self_na_full {p g c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ 5 / 3) (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let δ := 0.05 + 0.19 * p ^ 2
    (let A := selfLPA 38.8 9.9 p g δ c
     let P := selfLPP (-3.88) 2.664 p g δ
     let E := selfLPE 83 21.6 p g δ c
     let D := selfLPD 63 23.7 p g δ c
     A ∈ Set.Icc 30.55 55.97 ∧ E ∈ Set.Icc 81 120.69 ∧ D ∈ Set.Icc 63 104.96 ∧
       30.38 ≤ A - P ^ 2 / E ∧ P / E ∈ Set.Icc (-0.0455) 0.0223) ∧
    (let A := selfLPA 41.1 7.06 p g δ c
     let P := selfLPP (-6.99) 2.255 p g δ
     let E := selfLPE 78 17.99 p g δ c
     let D := selfLPD 49 18.8 p g δ c
     A ∈ Set.Icc 32.85 53.54 ∧ E ∈ Set.Icc 76 109.68 ∧ D ∈ Set.Icc 49 82.80 ∧
       32.24 ≤ A - P ^ 2 / E ∧ P / E ∈ Set.Icc (-0.0894) (-0.0118)) ∧
    (let A := selfLPA 58 7.06 p g δ c
     let P := selfLPP (-9.08) 2.255 p g δ
     let E := selfLPE 90 17.99 p g δ c
     let D := selfLPD 55 18.8 p g δ c
     A ∈ Set.Icc 49.75 70.44 ∧ E ∈ Set.Icc 88 121.68 ∧ D ∈ Set.Icc 55 88.80 ∧
       48.85 ≤ A - P ^ 2 / E ∧ P / E ∈ Set.Icc (-0.101) (-0.0278)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, a', b, b', e, e', d, d'⟩ :=
      na_full_bounds hp hp' hg hc hc' 38.8 9.9 (-3.88) 2.664 83 21.6 63 23.7
    have hE : 81 ≤ selfLPE 83 21.6 p g (0.05 + 0.19 * p ^ 2) c := by linarith only [e, hg]
    have h₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 81) hE
    refine ⟨⟨by linarith only [a, hg], by linarith only [a', hg']⟩,
      ⟨hE, by linarith only [e', hg']⟩,
      ⟨by linarith only [d, hg], by linarith only [d', hg']⟩, ?_,
      ⟨(le_div_iff₀ h₀).mpr ?_, (div_le_iff₀ h₀).mpr ?_⟩⟩
    · have h := na_full_loss (P := selfLPP (-3.88) 2.664 p g (0.05 + 0.19 * p ^ 2))
        81 3.676 (by norm_num) hE (by linarith only [b, hg]) (by linarith only [b', hg'])
      linarith only [a, hg, h]
    · linarith only [hE, b, hg]
    · linarith only [e, b', hg']
  · obtain ⟨a, a', b, b', e, e', d, d'⟩ :=
      na_full_bounds hp hp' hg hc hc' 41.1 7.06 (-6.99) 2.255 78 17.99 49 18.8
    have hE : 76 ≤ selfLPE 78 17.99 p g (0.05 + 0.19 * p ^ 2) c := by linarith only [e, hg]
    have h₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 76) hE
    refine ⟨⟨by linarith only [a, hg], by linarith only [a', hg']⟩,
      ⟨hE, by linarith only [e', hg']⟩,
      ⟨by linarith only [d, hg], by linarith only [d', hg']⟩, ?_,
      ⟨(le_div_iff₀ h₀).mpr ?_, (div_le_iff₀ h₀).mpr ?_⟩⟩
    · have h := na_full_loss (P := selfLPP (-6.99) 2.255 p g (0.05 + 0.19 * p ^ 2))
        76 6.786 (by norm_num) hE (by linarith only [b, hg]) (by linarith only [b', hg'])
      linarith only [a, hg, h]
    · linarith only [hE, b, hg]
    · linarith only [e', b', hg']
  · obtain ⟨a, a', b, b', e, e', d, d'⟩ :=
      na_full_bounds hp hp' hg hc hc' 58 7.06 (-9.08) 2.255 90 17.99 55 18.8
    have hE : 88 ≤ selfLPE 90 17.99 p g (0.05 + 0.19 * p ^ 2) c := by linarith only [e, hg]
    have h₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 88) hE
    refine ⟨⟨by linarith only [a, hg], by linarith only [a', hg']⟩,
      ⟨hE, by linarith only [e', hg']⟩,
      ⟨by linarith only [d, hg], by linarith only [d', hg']⟩, ?_,
      ⟨(le_div_iff₀ h₀).mpr ?_, (div_le_iff₀ h₀).mpr ?_⟩⟩
    · have h := na_full_loss (P := selfLPP (-9.08) 2.255 p g (0.05 + 0.19 * p ^ 2))
        88 8.876 (by norm_num) hE (by linarith only [b, hg]) (by linarith only [b', hg'])
      linarith only [a, hg, h]
    · linarith only [hE, b, hg]
    · linarith only [e', b', hg']

end HarmonicMap
