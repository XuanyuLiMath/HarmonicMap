module

public import HarmonicMap.SixSphere.SelfG18Diagonal
public import HarmonicMap.SixSphere.SelfG18Rotation
public import HarmonicMap.SixSphere.SelfG18Complement
public import HarmonicMap.SixSphere.SelfG15DegreeTwo
public import HarmonicMap.SixSphere.SelfG15QFour

/-!
# Degree-two comparison on the complementary input

III.1.26, `main.tex` lines 10158–10240. Work in unscaled masses
to include vanishing quadratic and quartic projections.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6

/-- The complementary coefficient after both adjacent pairings. -/
theorem self_g_eighteen_other_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x k ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x k) ^ 2 / 6)
    (hv' : spread x - (1 - x k) ^ 2 / 6 ≤ 0.059)
    {p q : Fin 7 → 𝓛} (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hq : ∀ a, q a ∈ sphericalHarmonic 6 4)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b i k = 0) {H : ℝ} (hH : 0.5166 ≤ H)
    {Z : ℝ} (hH' : H ≤ 0.572 - 0.096 * (0.388 - Z)) (hZ : Z ≤ 0.388)
    (he : ∀ i h l, h ≠ l → h ≠ k → l ≠ k →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135)) :
    let y := (7 - x k) / 6
    let r := fun i => if i = k then (0 : ℝ) else x i - y
    let κ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886 : ℝ)
    let z := fun i => x i + κ * r i
    let N := ∑ a, ‖p a‖ ^ 2
    let N₄ := ∑ a, ‖q a‖ ^ 2
    let W := fun w : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - z i)
    let B := Real.sqrt ((spread x - (1 - x k) ^ 2 / 6) / 0.059)
    let F := Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫
    (0.55 + 2.41 * x k) * N +
      (2.16 + 21.182886) * (∑ a, ⟪Q (p a), q a⟫) + 0.893 * B * (22 / 18 * |F|) ≤
        (7.029 - 10 * H - 0.417) * N + 6.08 * W x +
          0.061047 * (4 / 11) * (N - W x) -
          0.30 * (13 / 44) * 10 * (4 / 11 * W (fun i => -r i)) +
          (12 * H + 5.1) * N₄ := by
  intro y r κ z N N₄ W Q B F
  have hn : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : 0 ≤ N₄ := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : B ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by norm_num : (0 : ℝ) < 0.059)).mpr hv')
  have hw : 0 ≤ W x := mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _))
  let θ := W x / N
  obtain ⟨hW, hθ, hT⟩ := self_g_eighteen_complement e hp ha hs (hx 6) hl hv hv'
  change W x = θ * N at hW
  change N ≠ 0 → 1 / 6 + 0.78 * x k -
    0.316 * (spread x - (1 - x k) ^ 2 / 6) ≤ θ at hθ
  have hθ' (h : N ≠ 0) : 0.147 ≤ θ := by linarith only [hθ h, hx k, hv']
  have hc := self_g_eighteen_rotation_weighted e ha (hx 6) (le_trans (by norm_num) h₆)
    hs (hd.trans (by norm_num)) (by norm_num : (0 : ℝ) < 0.563) h₆ hb hb' hb₇ he p q hp hq hT
  obtain ⟨hz, hsum, hd'⟩ := self_g_fifteen_q_four_axes hx ha hs hX h₆ hl hd hv'
    (show 0 ≤ κ by unfold κ; norm_num) (by unfold κ; norm_num)
  have hA : (∑ a, ⟪Q (p a), q a⟫) ^ 2 ≤ N * N₄ * (0.059 + 0.140 * θ) := by
    refine (sq_sum_inner_quadraticOp_le (fun i => sphereMul 6 (e i))
      (fun i => 1 - z i) p hq).trans ?_
    rw [mul_right_comm N N₄]
    exact mul_le_mul_of_nonneg_right
      (self_g_eighteen_complement_q_four e hp hz hsum hd') hn'
  have h := self_g_fifteen_degree_two_scalar hn hn' hθ' hH hH' hZ hB hB' hA hc
  have hM : W (fun i => -r i) ≤ 0.587 / 0.563 * W x :=
    self_g_eighteen_diagonal_le e p hs (hx _) hl hv hv' ha h₆
  have hg : (0.55 + 2.41 * x k) * N ≤
      (0.83 - 0.28 * B + 3.1 * (θ - 0.147) + 0.80 * (0.388 - Z)) * N := by
    rcases eq_or_ne N 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ hn
    linarith only [hθ h0, hv', hx k, hB', hZ]
  linarith only [hg, hw, hW, h, hM]

end HarmonicMap
