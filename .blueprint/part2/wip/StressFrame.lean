module

public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.SixSphere.Exclusion
public import HarmonicMap.SixSphere.MatchedTest
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# II.5: the seven eigenvalues and the diagonal correction

`main.tex` lines 1930–2000. The test of chapter II.5 is `stressTest x`, whose diagonal
correction is `p_i = η (1 / x_i - 1)` with `η = 0.08 min(x_7, 0.16)`. This file collects the
elementary properties of the seven numbers `x_i` (decreasing, summing to `7`, each below `1.95`)
and of the correction `p_i`: the per-axis bounds, the sums `∑ x_i p_i`, `∑ x_i p_i²`,
`∑ (x_i p_i)²`, `∑ (0.56 + p_i)² x_i`, the dichotomy for the spread `d`, a pair-average bound, and
the operator-norm estimates for the matrices `V ∘ diag(0.56 + p)` and `V ∘ diag(p)` used by the
column argument and the comparison.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The axis bounds: `0 ≤ δ ≤ 0.16`, every `δ ≤ x_i ≤ 1.95`, and the two forms of the correction
`p_i = 0.08 δ (1/x_i - 1)` and `x_i p_i = 0.08 δ (1 - x_i)` (`main.tex` lines 1945–1990). -/
theorem stress_axis {x : Fin 7 → ℝ} {δ : ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x)
    (hX : x 0 < 1.95) (hδ : δ = min (x 6) 0.16) :
    0 ≤ δ ∧ δ ≤ 0.16 ∧ (∀ i, δ ≤ x i) ∧ (∀ i, x i ≤ 1.95) ∧
      ∀ i, (stressTest x).p i = 0.08 * δ * (1 / x i - 1) ∧
        x i * (stressTest x).p i = 0.08 * δ * (1 - x i) := by
  have hδ6 : δ ≤ x 6 := hδ ▸ min_le_left _ _
  have hδ16 : δ ≤ 0.16 := hδ ▸ min_le_right _ _
  have hδ0 : 0 ≤ δ := hδ ▸ le_min (hx 6) (by norm_num)
  have hxi : ∀ i, δ ≤ x i := fun i => hδ6.trans (ha (Fin.le_last i))
  refine ⟨hδ0, hδ16, hxi, fun i => ((ha (Fin.zero_le i)).trans_lt hX).le, fun i => ?_⟩
  have hp : (stressTest x).p i = 0.08 * δ * (1 / x i - 1) := by
    simp only [stressTest]; rw [hδ]
  refine ⟨hp, ?_⟩
  rw [hp]
  by_cases h : x i = 0
  · have hd0 : δ = 0 := le_antisymm (h ▸ hxi i) hδ0
    simp [h, hd0]
  · field_simp

/-- The per-axis estimates of the correction (`main.tex` lines 1990–2000): `-0.0064 ≤ p ≤ 0.08`,
`x p² ≤ 0.0064 δ (x-1)²`, `x p² ≤ 0.0064 δ`, and `(0.56 + p)² x ≤ 0.6116`. -/
theorem stress_scalar {δ y p : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.16) (hy : δ ≤ y) (hy1 : y ≤ 1.95)
    (hp : p = 0.08 * δ * (1 / y - 1)) :
    -0.0064 ≤ p ∧ p ≤ 0.08 ∧ y * p ^ 2 ≤ 0.0064 * δ * (y - 1) ^ 2 ∧
      y * p ^ 2 ≤ 0.0064 * δ ∧ (0.56 + p) ^ 2 * y ≤ 0.6116 := by
  rcases eq_or_lt_of_le (hδ0.trans hy) with hy0 | hy0
  · obtain rfl : y = 0 := hy0.symm
    obtain rfl : δ = 0 := le_antisymm hy hδ0
    obtain rfl : p = 0 := by rw [hp]; norm_num
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · set g := δ / y with hg
    have hg0 : 0 ≤ g := div_nonneg hδ0 hy0.le
    have hgy : g * y = δ := by rw [hg]; field_simp
    have hgle1 : g ≤ 1 := (div_le_one hy0).mpr hy
    have hg195 : δ ≤ g * 1.95 := hgy ▸ mul_le_mul_of_nonneg_left hy1 hg0
    have hprw : p = 0.08 * g - 0.08 * δ := by rw [hp, hg]; field_simp
    have hple : p ≤ 0.08 := by rw [hprw]; linarith
    have hplo : -0.0064 ≤ p := by rw [hprw]; linarith
    have h3 : y * p ^ 2 ≤ 0.0064 * δ * (y - 1) ^ 2 := by
      rw [hprw, ← hgy]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hg0 hy0.le) (sq_nonneg (y - 1)))
        (sub_nonneg.mpr hgle1)]
    refine ⟨hplo, hple, h3, ?_, ?_⟩
    · have hy1sq : (y - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy0.le (by linarith : (0:ℝ) ≤ 2 - y)]
      nlinarith [h3, mul_nonneg hδ0 (by linarith : (0:ℝ) ≤ 1 - (y - 1) ^ 2)]
    · rcases le_total y 1 with hy1' | hy1'
      · have hsq : (0.56 + p) ^ 2 ≤ 0.4096 := by nlinarith [hple, hplo]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 0.4096 - (0.56 + p) ^ 2) hy0.le, hy1']
      · have hpneg : p ≤ 0 := by
          rw [hprw, ← hgy]; nlinarith [mul_nonneg hg0 (by linarith : (0:ℝ) ≤ y - 1)]
        have hsq : (0.56 + p) ^ 2 ≤ 0.3136 := by nlinarith [hpneg, hplo]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 0.3136 - (0.56 + p) ^ 2) hy0.le, hy1]

/-- `∑ (x_i - 1)² = 7 d`. -/
private theorem sum_sq_sub_one_eq (x : Fin 7 → ℝ) : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by
  rw [spread]; ring

/-- The spread is nonnegative. -/
private theorem spread_nonneg' (x : Fin 7 → ℝ) : 0 ≤ spread x :=
  div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

/-- The sums of the diagonal correction (`main.tex` lines 1990–2000 and 2010): `∑ x_i p_i = 0`,
`∑ x_i p_i² ≤ 0.0448 δ d`, `∑ (x_i p_i)² = 7 (0.08 δ)² d`, and, for `d ≤ 0.20`,
`∑ (0.56 + p_i)² x_i ≤ 2.19664`. -/
theorem stress_sums {x : Fin 7 → ℝ} {δ : ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x)
    (hsum : ∑ i, x i = 7) (hX : x 0 < 1.95) (hδ : δ = min (x 6) 0.16) (hd : spread x ≤ 0.20) :
    (∑ i, x i * (stressTest x).p i = 0) ∧
      (∑ i, x i * (stressTest x).p i ^ 2 ≤ 0.0448 * δ * spread x) ∧
      (∑ i, (x i * (stressTest x).p i) ^ 2 = 7 * (0.08 * δ) ^ 2 * spread x) ∧
      (∑ i, (0.56 + (stressTest x).p i) ^ 2 * x i ≤ 2.19664) := by
  obtain ⟨hδ0, hδ16, hδx, hx195, hpi⟩ := stress_axis hx ha hX hδ
  have hsp := sum_sq_sub_one_eq x
  have sp0 := spread_nonneg' x
  have claim1 : ∑ i, x i * (stressTest x).p i = 0 := by
    have c1 : ∑ i, x i * (stressTest x).p i = 0.08 * δ * ∑ i, (1 - x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hpi i).2
    rw [c1, Finset.sum_sub_distrib, hsum]
    simp
  have claim2 : ∑ i, x i * (stressTest x).p i ^ 2 ≤ 0.0448 * δ * spread x := by
    calc ∑ i, x i * (stressTest x).p i ^ 2
        ≤ ∑ i, 0.0064 * δ * (x i - 1) ^ 2 := Finset.sum_le_sum fun i _ =>
          (stress_scalar hδ0 hδ16 (hδx i) (hx195 i) (hpi i).1).2.2.1
      _ = 0.0064 * δ * ∑ i, (x i - 1) ^ 2 := by rw [Finset.mul_sum]
      _ = 0.0448 * δ * spread x := by rw [hsp]; ring
  have claim3 : ∑ i, (x i * (stressTest x).p i) ^ 2 = 7 * (0.08 * δ) ^ 2 * spread x := by
    calc ∑ i, (x i * (stressTest x).p i) ^ 2
        = ∑ i, (0.08 * δ) ^ 2 * (x i - 1) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [(hpi i).2]; ring
      _ = (0.08 * δ) ^ 2 * ∑ i, (x i - 1) ^ 2 := by rw [Finset.mul_sum]
      _ = 7 * (0.08 * δ) ^ 2 * spread x := by rw [hsp]; ring
  refine ⟨claim1, claim2, claim3, ?_⟩
  have c4 : ∑ i, (0.56 + (stressTest x).p i) ^ 2 * x i
      = 0.3136 * (∑ i, x i) + 1.12 * (∑ i, x i * (stressTest x).p i)
        + ∑ i, x i * (stressTest x).p i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [c4, hsum, claim1]
  nlinarith [claim2, hδ0, hδ16, sp0, hd]

/-- The dichotomy for the spread (`main.tex` lines 1923 and 2288): either `d < 0.1176`, forcing
`δ = 0.16`, or `(1 - δ)² / 6 ≤ d`. -/
theorem stress_delta {x : Fin 7 → ℝ} {δ : ℝ} (hsum : ∑ i, x i = 7) (hδ : δ = min (x 6) 0.16) :
    (spread x < 0.1176 → δ = 0.16) ∧ (0.1176 ≤ spread x → (1 - δ) ^ 2 / 6 ≤ spread x) := by
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · rcases min_cases (x 6) 0.16 with ⟨he, hle⟩ | ⟨he, _⟩
    · exfalso
      have hx6 := sq_sub_one_le_spread hsum 6
      nlinarith [hx6, hlt, mul_nonneg (by linarith : (0:ℝ) ≤ 0.16 - x 6)
        (by linarith : (0:ℝ) ≤ 1.84 - x 6)]
    · rw [hδ, he]
  · rcases min_cases (x 6) 0.16 with ⟨he, _⟩ | ⟨he, _⟩
    · rw [hδ, he]
      nlinarith [sq_sub_one_le_spread hsum 6]
    · rw [hδ, he]; nlinarith [hge]

/-- The scalar pair bound of `main.tex` line 2127, assuming `b ≤ a`. -/
private theorem stress_pair_le {δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.16)
    (ha : δ ≤ a) (ha1 : a ≤ 1.95) (hb : δ ≤ b) (hba : b ≤ a) :
    0.195 * δ * ((a + 2 * b) * (b + 2 * a)) ≤ a * b := by
  have ha0 : 0 ≤ a := hδ0.trans ha
  have hb0 : 0 ≤ b := hδ0.trans hb
  have h1 : (a - b) ^ 2 ≤ a * (1.95 - δ) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b - δ) (by linarith : (0:ℝ) ≤ 2 * a - b - δ),
      mul_nonneg (by linarith : (0:ℝ) ≤ a - δ) hδ0, mul_nonneg ha0 (by linarith : (0:ℝ) ≤ 1.95 - a)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 0.39 * δ by positivity),
    mul_nonneg (show (0:ℝ) ≤ a * b - a * δ by nlinarith [mul_le_mul_of_nonneg_left hb ha0])
      (show (0:ℝ) ≤ 1 - 1.755 * δ by linarith),
    mul_nonneg (mul_nonneg ha0 hδ0) (show (0:ℝ) ≤ 0.2395 - 1.365 * δ by linarith)]

/-- The scalar pair bound `0.195 δ ≤ a b / ((a + 2b)(b + 2a))` for `a, b ∈ [δ, 1.95]`,
`0 ≤ δ ≤ 0.16` (`main.tex` line 2127). -/
private theorem stress_pair_scalar {δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.16)
    (ha : δ ≤ a) (ha1 : a ≤ 1.95) (hb : δ ≤ b) (hb1 : b ≤ 1.95) :
    0.195 * δ ≤ a * b / ((a + 2 * b) * (b + 2 * a)) := by
  have ha0 : 0 ≤ a := hδ0.trans ha
  have hb0 : 0 ≤ b := hδ0.trans hb
  rcases eq_or_lt_of_le hδ0 with hδ0' | hδpos
  · rw [← hδ0']; simp only [mul_zero]; positivity
  · have hap : 0 < a := hδpos.trans_le ha
    have hbp : 0 < b := hδpos.trans_le hb
    have hden : 0 < (a + 2 * b) * (b + 2 * a) := by positivity
    rw [le_div_iff₀ hden]
    rcases le_total b a with hba | hab
    · exact stress_pair_le hδ0 hδ ha ha1 hb hba
    · have h := stress_pair_le hδ0 hδ hb hb1 ha hab
      nlinarith [h]

/-- The pair-average lower bound `0.195 δ ≤ ⟨x_i x_j / ((x_i + 2x_j)(x_j + 2x_i))⟩` (`main.tex`
line 2127), for a nonconstant spectrum. -/
theorem stress_pair {x : Fin 7 → ℝ} {δ : ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x)
    (hsum : ∑ i, x i = 7) (hX : x 0 < 1.95) (hδ : δ = min (x 6) 0.16) (hspread : spread x ≠ 0) :
    0.195 * δ ≤ pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) := by
  obtain ⟨hδ0, hδ16, hδx, hx195, _⟩ := stress_axis hx ha hX hδ
  have sp0 : 0 < spread x := lt_of_le_of_ne (spread_nonneg' x) (Ne.symm hspread)
  have hw : ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / (49 * spread x) = 1 := by
    simp_rw [← Finset.sum_div]
    rw [sum_pair_sq hsum, div_self (mul_ne_zero (by norm_num) hspread)]
  have step : (∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / (49 * spread x) * (0.195 * δ))
      = 0.195 * δ := by
    simp_rw [← Finset.sum_mul]; rw [hw, one_mul]
  rw [pairAverage, ← step]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left
    (stress_pair_scalar hδ0 hδ16 (hδx i) (hx195 i) (hδx j) (hx195 j))
    (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) sp0.le))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The diagonal multiplier `diag(m)` applied to a vector. -/
theorem sourceDiag_apply (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (m : Fin 7 → ℝ) (v : 𝔼 6) :
    sourceDiag e m v = ∑ i, (m i * ⟪e i, v⟫) • e i := by
  simp only [sourceDiag, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

/-- In a singular frame `‖V e_i‖² = x_i`. -/
theorem normSq_normalizedHarmonic_basis {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ‖normalizedHarmonic u (e i)‖ ^ 2 = x i := by
  have hii := hF.inner_firstHarmonic i i
  rw [ite_eq_left rfl] at hii
  rw [← real_inner_self_eq_norm_sq]
  simp only [normalizedHarmonic, smul_apply, real_inner_smul_left, real_inner_smul_right, hii]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel_left₀ hs.ne']

/-- The diagonal bilinear forms of `V ∘ diag(m)` in a singular frame (`main.tex` line 1935):
`‖V (diag(m) v)‖² = ∑ m_i² x_i ⟨e_i, v⟩²` and `⟨V v, V (diag(m) v)⟩ = ∑ m_i x_i ⟨e_i, v⟩²`. -/
theorem normSq_normalizedHarmonic_sourceDiag {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (m : Fin 7 → ℝ)
    (v : 𝔼 6) :
    ‖normalizedHarmonic u (sourceDiag e m v)‖ ^ 2 = ∑ i, m i ^ 2 * (x i * ⟪e i, v⟫ ^ 2) ∧
    ⟪normalizedHarmonic u v, normalizedHarmonic u (sourceDiag e m v)⟫
      = ∑ i, m i * (x i * ⟪e i, v⟫ ^ 2) := by
  have hVV : ∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫
      = if i = j then x i else 0 := by
    intro i j
    simp only [normalizedHarmonic, smul_apply, real_inner_smul_left, real_inner_smul_right,
      hF.inner_firstHarmonic]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le]
    rcases eq_or_ne i j with h | h
    · subst h; simp [inv_mul_cancel_left₀ hs.ne']
    · simp [h]
  have key : ∀ (m n : Fin 7 → ℝ) (v : 𝔼 6),
      ⟪normalizedHarmonic u (sourceDiag e m v), normalizedHarmonic u (sourceDiag e n v)⟫
        = ∑ i, m i * n i * (x i * ⟪e i, v⟫ ^ 2) := by
    intro m n v
    rw [sourceDiag_apply, sourceDiag_apply, map_sum, map_sum]
    simp only [map_smul]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hVV i i, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [real_inner_smul_left, real_inner_smul_right, hVV i j, ite_eq_right fun h => hj h.symm]
      ring
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, key m m v]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 := key (fun _ => (1:ℝ)) m v
    simp only [sourceDiag_const, one_smul, one_mul] at h1
    exact h1

/-- The operator-norm estimates for the stress matrices `N = V ∘ diag(0.56 + p)` and
`Z = V ∘ diag(p)` (`main.tex` lines 1990–2010): `‖N v‖² ≤ 0.6116 ‖v‖²`,
`∑ ‖N e_i‖² ≤ 2.19664`, `‖Z v‖² ≤ 0.001024 ‖v‖²`, and `-0.01216 ‖v‖² ≤ ⟨V v, Z v⟩`. -/
theorem stress_matrix_bounds {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (ha : Antitone x) (hsum : ∑ i, x i = 7) (hX : x 0 < 1.95) {δ : ℝ} (hδ : δ = min (x 6) 0.16)
    (hd : spread x ≤ 0.20) :
    (∀ v, ‖(normalizedHarmonic u).comp (sourceDiag e fun i => 0.56 + (stressTest x).p i) v‖ ^ 2
        ≤ 0.6116 * ‖v‖ ^ 2) ∧
    (∑ i, ‖(normalizedHarmonic u).comp (sourceDiag e fun j => 0.56 + (stressTest x).p j)
        (EuclideanSpace.single i 1)‖ ^ 2 ≤ 2.19664) ∧
    (∀ v, ‖(normalizedHarmonic u).comp (sourceDiag e (stressTest x).p) v‖ ^ 2
        ≤ 0.001024 * ‖v‖ ^ 2) ∧
    (∀ v, -(0.0128 * 0.95) * ‖v‖ ^ 2
        ≤ ⟪normalizedHarmonic u v,
            (normalizedHarmonic u).comp (sourceDiag e (stressTest x).p) v⟫) := by
  obtain ⟨hδ0, hδ16, hδx, hx195, hpeq⟩ := stress_axis hx ha hX hδ
  have hF2 : ∀ i, -0.0064 ≤ (stressTest x).p i ∧ (stressTest x).p i ≤ 0.08 ∧
      x i * (stressTest x).p i ^ 2 ≤ 0.0064 * δ * (x i - 1) ^ 2 ∧
      x i * (stressTest x).p i ^ 2 ≤ 0.0064 * δ ∧ (0.56 + (stressTest x).p i) ^ 2 * x i ≤ 0.6116 :=
    fun i => stress_scalar hδ0 hδ16 (hδx i) (hx195 i) (hpeq i).1
  refine ⟨fun v => ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, (normSq_normalizedHarmonic_sourceDiag hF hs _ v).1]
    calc ∑ i, (0.56 + (stressTest x).p i) ^ 2 * (x i * ⟪e i, v⟫ ^ 2)
        ≤ ∑ i, 0.6116 * ⟪e i, v⟫ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h : (0.56 + (stressTest x).p i) ^ 2 * (x i * ⟪e i, v⟫ ^ 2)
              = ((0.56 + (stressTest x).p i) ^ 2 * x i) * ⟪e i, v⟫ ^ 2 := by ring
          rw [h]; exact mul_le_mul_of_nonneg_right (hF2 i).2.2.2.2 (sq_nonneg _)
      _ = 0.6116 * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_inner_right]
  · simp only [← EuclideanSpace.basisFun_apply]
    rw [sum_normSq_apply_orthonormalBasis (EuclideanSpace.basisFun (Fin 7) ℝ) e]
    have hNe : ∀ i, ‖(normalizedHarmonic u).comp (sourceDiag e fun j => 0.56 + (stressTest x).p j)
        (e i)‖ ^ 2 = (0.56 + (stressTest x).p i) ^ 2 * x i := fun i => by
      rw [ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, normSq_normalizedHarmonic_basis hF hs]
    simp only [hNe]
    exact (stress_sums hx ha hsum hX hδ hd).2.2.2
  · have hc : ∀ i, x i * (stressTest x).p i ^ 2 ≤ 0.001024 := fun i => by
      have h := (hF2 i).2.2.2; linarith [hδ16]
    rw [ContinuousLinearMap.comp_apply, (normSq_normalizedHarmonic_sourceDiag hF hs _ v).1]
    calc ∑ i, (stressTest x).p i ^ 2 * (x i * ⟪e i, v⟫ ^ 2)
        ≤ ∑ i, 0.001024 * ⟪e i, v⟫ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h : (stressTest x).p i ^ 2 * (x i * ⟪e i, v⟫ ^ 2)
              = (x i * (stressTest x).p i ^ 2) * ⟪e i, v⟫ ^ 2 := by ring
          rw [h]; exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
      _ = 0.001024 * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_inner_right]
  · rw [ContinuousLinearMap.comp_apply, (normSq_normalizedHarmonic_sourceDiag hF hs _ v).2]
    have hd' : ∀ i, -(0.0128 * 0.95) ≤ x i * (stressTest x).p i := fun i => by
      rw [(hpeq i).2]
      nlinarith [mul_nonneg hδ0 (by linarith [hx195 i] : (0:ℝ) ≤ 1.95 - x i), hδ16]
    calc -(0.0128 * 0.95) * ‖v‖ ^ 2
        = ∑ i, -(0.0128 * 0.95) * ⟪e i, v⟫ ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_inner_right]
      _ ≤ ∑ i, x i * (stressTest x).p i * ⟪e i, v⟫ ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hd' i) (sq_nonneg _)
      _ = ∑ i, (stressTest x).p i * (x i * ⟪e i, v⟫ ^ 2) := Finset.sum_congr rfl fun i _ => by ring

end HarmonicMap
