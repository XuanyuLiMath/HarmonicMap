module

public import HarmonicMap.SixSphere.SelfFinalWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first pure coefficient

III.8.4 of `main.tex`, the last line of (8.9). On the second branch the bound on the coefficient
`B` in (FI24) is linear between `g = 0` and `g = 1`; the polynomial inequality for it is checked
in the Bernstein basis of degree `(10, 3)`.
-/

public section

namespace HarmonicMap

/-- The polynomial inequality for the coefficient `B` on the unit square. -/
private theorem final_branch_poly {p g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    let τ := (1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2)
    0.704 * (23.8 + 2.09322 * p) ≤ ((1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g + 12.5 -
      2.06916 * p) * (1 + 0.246 * τ + 0.0147 * τ ^ 2) := by
  intro τ
  have h₁ : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have h₂ : 0 ≤ 1 - g := sub_nonneg.mpr hg'
  refine sub_nonneg.mp (le_of_le_of_eq (show (0 : ℝ) ≤
      ((30031167968750 * (1 - p) ^ 10 +
        429827247609375 * p * (1 - p) ^ 9 +
        2252619661189375 * p ^ 2 * (1 - p) ^ 8 +
        6598626106424075 * p ^ 3 * (1 - p) ^ 7 +
        12939379104185725 * p ^ 4 * (1 - p) ^ 6 +
        18615301151730545 * p ^ 5 * (1 - p) ^ 5 +
        20105305875438595 * p ^ 6 * (1 - p) ^ 4 +
        15748885611636128 * p ^ 7 * (1 - p) ^ 3 +
        8297246663934412 * p ^ 8 * (1 - p) ^ 2 +
        2591254176741952 * p ^ 9 * (1 - p) +
        359310561083968 * p ^ 10) * (1 - g) ^ 3 +
      (3855680265625000 * (1 - p) ^ 10 +
        35698262153296875 * p * (1 - p) ^ 9 +
        148544317399105625 * p ^ 2 * (1 - p) ^ 8 +
        366963482284303975 * p ^ 3 * (1 - p) ^ 7 +
        598532593236128675 * p ^ 4 * (1 - p) ^ 6 +
        677082067563197785 * p ^ 5 * (1 - p) ^ 5 +
        541327989835470935 * p ^ 6 * (1 - p) ^ 4 +
        303930598078976584 * p ^ 7 * (1 - p) ^ 3 +
        115279514844790436 * p ^ 8 * (1 - p) ^ 2 +
        26746988769142256 * p ^ 9 * (1 - p) +
        2881300747114304 * p ^ 10) * g * (1 - g) ^ 2 +
      (7356117183593750 * (1 - p) ^ 10 +
        66148121851265625 * p * (1 - p) ^ 9 +
        266629588702643125 * p ^ 2 * (1 - p) ^ 8 +
        635234806860465725 * p ^ 3 * (1 - p) ^ 7 +
        992739768885090175 * p ^ 4 * (1 - p) ^ 6 +
        1066835198406483935 * p ^ 5 * (1 - p) ^ 5 +
        802105441087176085 * p ^ 6 * (1 - p) ^ 4 +
        419195577745444784 * p ^ 7 * (1 - p) ^ 3 +
        146818984736857636 * p ^ 8 * (1 - p) ^ 2 +
        31356737466248656 * p ^ 9 * (1 - p) +
        3120540474206704 * p ^ 10) * g ^ 2 * (1 - g) +
      (3492110273437500 * (1 - p) ^ 10 +
        30393089383078125 * p * (1 - p) ^ 9 +
        117654697024726875 * p ^ 2 * (1 - p) ^ 8 +
        266317418285085825 * p ^ 3 * (1 - p) ^ 7 +
        389590772155647225 * p ^ 4 * (1 - p) ^ 6 +
        384023538555016695 * p ^ 5 * (1 - p) ^ 5 +
        257723853439643745 * p ^ 6 * (1 - p) ^ 4 +
        116062564000604328 * p ^ 7 * (1 - p) ^ 3 +
        33558878696001612 * p ^ 8 * (1 - p) ^ 2 +
        5651363051348352 * p ^ 9 * (1 - p) +
        427661685676368 * p ^ 10) * g ^ 3) /
      1562500000000000 by positivity) ?_)
  unfold τ
  ring

/-- The coefficient `B` of (FI24) is below the chord between its bounds at `g = 0, 1`. -/
private theorem self_final_b {p g t k : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2) ≤ t)
    (hk : k ≤ 0.704 / (1 + 0.246 * t + 0.0147 * t ^ 2)) :
    selfOBB p k ≤ (1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g := by
  have hτ : 0 ≤ (1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2) := by positivity
  have hc : 0 ≤ 4.07 + 3.55 * p - 0.95 * p ^ 2 := by nlinarith only [hp, hp']
  have h₂ : 0 ≤ 1 - g := sub_nonneg.mpr hg'
  have hn : 0 ≤ (1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g + 12.5 - 2.06916 * p := by
    nlinarith only [mul_nonneg h₂ hc, hg, hp']
  have hD : 0 < 1 + 0.246 * t + 0.0147 * t ^ 2 := by nlinarith only [hτ, ht, sq_nonneg t]
  have hm : 1 + 0.246 * ((1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2)) +
      0.0147 * ((1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2)) ^ 2 ≤
      1 + 0.246 * t + 0.0147 * t ^ 2 := by
    linarith only [ht, pow_le_pow_left₀ hτ ht 2]
  have h := (final_branch_poly hp hp' hg hg').trans (mul_le_mul_of_nonneg_left hm hn)
  have hk₂ : k * (23.8 + 2.09322 * p) ≤
      (1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g + 12.5 - 2.06916 * p := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hD).mpr h
  unfold selfOBB
  exact max_le (by linarith only [hk₂])
    (by nlinarith only [mul_nonneg h₂ hc, hg])

/-- The last line of (8.9). -/
theorem self_final_x {p g t k ρ w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) * (g + 0.05 + 0.19 * p ^ 2) ≤ t)
    (hk : 0.394 ≤ k) (hk₀ : k ≤ 0.704) (hk' : k ≤ 0.704 / (1 + 0.246 * t + 0.0147 * t ^ 2))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ (1 - 0.242 * p) / 24) (hw : 0 ≤ w) (hw' : w ≤ 0.025) :
    w * selfOBX p k ρ + 26.6 * w * ((6.85 / 52) ^ 2 * p ^ 2) * max (6.5 * k - 3) 0 ≤
      max (0.144 - 0.12 * p) (0.050 + 0.455 * p - 0.305 * p * g) := by
  obtain ⟨hA, hA', hB, -⟩ := self_final_ab hp hp' hk hk₀
  obtain ⟨hsA, hsB⟩ := self_final_scaled hp hp' hk hk₀ hρ'
  have hB' := self_final_b hp hp' hg hg' ht hk'
  have h₂ : p ^ 2 ≤ p := by nlinarith only [hp, hp']
  have hρ₁ : ρ ≤ 1 / 24 := by linarith only [hρ', hp]
  have hκ : max (6.5 * k - 3) 0 ≤ 1.576 := max_le (by linarith only [hk₀]) (by norm_num)
  have hκ₀ : (0 : ℝ) ≤ max (6.5 * k - 3) 0 := le_max_right _ _
  have he₁ : w * (3.96 * ρ * p ^ 2) ≤ 0.004125 * p ^ 2 := by
    have := mul_le_mul hw' hρ₁ hρ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg p)]
  have he₂ : 26.6 * w * ((6.85 / 52) ^ 2 * p ^ 2) * max (6.5 * k - 3) 0 ≤ 0.0182 * p ^ 2 := by
    have := mul_le_mul hw' hκ hκ₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg p), sq_nonneg p]
  have hl : 0.412 * p ≤ selfOBLower p := by unfold selfOBLower; nlinarith only [h₂]
  have hc : 0 ≤ 1 - g := sub_nonneg.mpr hg'
  unfold selfOBX
  dsimp only
  rcases max_choice (selfOBA p k * (ρ * selfOBA p k - 2 * selfOBLower p))
    (selfOBB p k * (ρ * selfOBB p k + 2 * selfOBUpper p)) with h | h <;> rw [h]
  · refine le_trans ?_ (le_max_left _ _)
    have h₁ : selfOBA p k * (ρ * selfOBA p k - 2 * selfOBLower p) ≤
        selfOBA p k * (0.487 - 0.824 * p) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsA, hl]) hA
    have h₃ : w * (selfOBA p k * (0.487 - 0.824 * p)) ≤ 0.144 - 0.12 * p - 0.0224 * p ^ 2 := by
      rcases le_total 0 (0.487 - 0.824 * p) with hs | hs
      · have h₄ := mul_le_mul hw' (mul_le_mul_of_nonneg_right hA' hs) (mul_nonneg hA hs)
          (by norm_num)
        nlinarith only [h₄, hp, sq_nonneg p]
      · have h₄ := mul_nonpos_of_nonneg_of_nonpos hw (mul_nonpos_of_nonneg_of_nonpos hA hs)
        nlinarith only [h₄, hp', h₂]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hw, h₃, he₁, he₂, sq_nonneg p]
  · refine le_trans ?_ (le_max_right _ _)
    have hu : 2 * selfOBUpper p ≤ 2.63 * p := by unfold selfOBUpper; nlinarith only [h₂, hp]
    have hs : 0 ≤ 0.247 + 2.63 * p := by positivity
    have h₁ : selfOBB p k * (ρ * selfOBB p k + 2 * selfOBUpper p) ≤
        ((1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g) * (0.247 + 2.63 * p) :=
      mul_le_mul hB' (by linarith only [hsB, hu]) (by unfold selfOBUpper; positivity)
        (hB.trans hB')
    have h₀ : 0 ≤ ((1 - g) * (4.07 + 3.55 * p - 0.95 * p ^ 2) + 2.4 * g) * (0.247 + 2.63 * p) :=
      mul_nonneg (hB.trans hB') hs
    have ha : 0.025 * ((4.07 + 3.55 * p - 0.95 * p ^ 2) * (0.247 + 2.63 * p)) + 0.0224 * p ^ 2 ≤
        0.050 + 0.455 * p := by
      nlinarith only [hp, hp', h₂, mul_nonneg hp (sq_nonneg p)]
    have hb : 0.025 * (2.4 * (0.247 + 2.63 * p)) + 0.0224 * p ^ 2 ≤ 0.050 + 0.150 * p := by
      nlinarith only [hp', h₂]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hw, mul_le_mul_of_nonneg_right hw' h₀, he₁, he₂,
      mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_left hb hg, sq_nonneg p]

end HarmonicMap
