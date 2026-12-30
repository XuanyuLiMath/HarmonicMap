module

public import HarmonicMap.SixSphere.SelfG18Diagonal
public import HarmonicMap.SixSphere.SelfG18Rotation
public import HarmonicMap.SixSphere.SelfG18RaisingSum
public import HarmonicMap.SixSphere.SelfG18MixedLoss

/-!
# Degree-two comparison on the mixed input

III.1.26, `main.tex` lines 10158–10240. Work in unscaled masses
to include vanishing quadratic and quartic projections.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6

/-- The improved mixed coefficient after both adjacent pairings. -/
theorem self_g_eighteen_mixed_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x k ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x k) ^ 2 / 6)
    (hv' : spread x - (1 - x k) ^ 2 / 6 ≤ 0.059)
    {p q : Fin 7 → 𝓛} (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hq : ∀ a, q a ∈ sphericalHarmonic 6 4)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b i k = 0) {H : ℝ} (hH : 0.5166 ≤ H)
    (hH' : H ≤ 0.572)
    (hm : ∀ a c d, (c = k ↔ d = k) → dirStep 6 0 (e d) (dirStep 6 1 (e c) (p a)) = 0) :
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
    (4.41 - 2.19 * B + 2.84 * x k) * N +
      (2.16 + 21.182886) * (∑ a, ⟪Q (p a), q a⟫) + 0.893 * B * (22 / 18 * |F|) ≤
        (7.029 - 10 * H - 0.417) * N + 6.08 * W x +
          0.061047 * (4 / 11) * (N - W x) -
          0.30 * (13 / 44) * 10 * (4 / 11 * W (fun i => -r i)) +
          (12 * H + 5.1) * N₄ + 0.200 * N + 1.2 * 0.672741 * W x := by
  intro y r κ z N N₄ W Q B F
  have hn : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : 0 ≤ N₄ := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : B ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by norm_num : (0 : ℝ) < 0.059)).mpr hv')
  have hw : 0 ≤ W x := mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _))
  let A := fun i : Fin 6 => ∑ a, 63 * ‖dirStep 6 0 (e k)
    (dirStep 6 1 (e i.castSucc) (p a))‖ ^ 2
  let R := (∑ i : Fin 6, r i.castSucc * A i) / N
  obtain ⟨hW, hM, hr, hr'⟩ :=
    self_g_eighteen_mixed_diagonal e p hp hm hs (hx _) hl hv hv'
  have hc := self_g_eighteen_rotation e hb hb' hb₇ p q hp hq hm
  have hA : (∑ a, ⟪Q (p a), q a⟫) ^ 2 ≤ N * N₄ * (0.0472 + 0.0182 * (R + 0.587)) := by
    have h := self_g_eighteen_raising_sum e hx ha hs hX h₆ hl hd hv hv' hp hq hm
    have hr₀ (i : Fin 6) : r i.castSucc = x i.castSucc - y := by
      exact ite_eq_right (Fin.castSucc_lt_last i).ne
    unfold R
    simp_rw [hr₀]
    exact h
  have h := self_g_eighteen_mixed_loss (r := R) hn hn' hH hH' hB hB' (hx k) hr hr' hA hc
  change W x = (7 / 6 + 5 * x k / 6 + R) / 2 * N at hW
  change W (fun i => -r i) = -R / 2 * N at hM
  dsimp only at h
  linarith only [h, hW, hM, hw]

end HarmonicMap
