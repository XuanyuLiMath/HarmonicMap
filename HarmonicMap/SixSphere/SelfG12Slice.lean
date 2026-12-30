module

public import HarmonicMap.SixSphere.SelfProjection
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.ThetaIdentity

/-!
# The centered multiplier on one harmonic degree

In `main.tex` III.1.20, lines 9152–9166 and 9198–9204, compare the
centered six-axis multiplier to the ordinary moment on the very same
downward slices. Their masses are allowed to vanish.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem slice_integral (u : 𝔼 → 𝔼) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (j : ℕ) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let A := quadraticOp (fun i => sphereMul 6 (e i)) w
    let φ := fun α => harmonicProj 6 j fun η => u η α
    (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) = ∑ α, ⟪A (φ α), φ α⟫ := by
  intro ζ A φ
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun α _ => L2.integrable_inner (𝕜 := ℝ) (A (φ α)) (φ α))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun α => coeFn_quadraticOp e w (φ α))] with ξ hξ
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold A
  rw [hξ α]
  change ζ ξ * ⟪φ α ξ, φ α ξ⟫ = ⟪ζ ξ * φ α ξ, φ α ξ⟫
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The same slice weights as in (Q) evaluate any trace-free diagonal multiplier. -/
theorem self_polarized_slice {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (ht : 6 < linkEnergy u) {j : ℕ} (hj : 2 ≤ j)
    {ω : Fin 7 → ℝ}
    (hw : ∀ i, (2 * (j : ℝ) + 5) * ∑ α, ‖(sphericalHarmonic 6 (j - 1)).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 j fun η => u η α))‖ ^ 2 =
        j * degreeMass u j * ω i)
    {w : Fin 7 → ℝ} (hzero : ∑ i, w i = 0) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t =
      2 * j / (2 * j + 7 : ℝ) * D.q j * ∑ i, w i * ω i := by
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  intro ζ D
  let φ := fun α => harmonicProj 6 (l + 1) fun η => u η α
  let S := fun i α => ‖(sphericalHarmonic 6 l).starProjection (sphereMul 6 (e i) (φ α))‖ ^ 2
  have hm (i) := sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  have he : (2 * (l : ℝ) + 9) * (∫ ξ, ζ ξ * ‖harmonicPart u (l + 1) ξ‖ ^ 2 ∂μ) =
      (4 * (l : ℝ) + 14) * ∑ i, w i * ∑ α, S i α := by
    rw [slice_integral u e w (l + 1)]
    simp only [Finset.mul_sum]
    rw [sum_comm (f := fun i α => (4 * (l : ℝ) + 14) * (w i * S i α))]
    refine sum_congr rfl fun α _ => ?_
    have h := inner_quadraticOp_self hm w l (φ := φ α) (harmonicProj_mem 6 (l + 1) _)
    rw [hzero] at h
    push_cast at h
    simp only [← Finset.mul_sum, S, φ] at h ⊢
    linear_combination h
  have he' : (2 * (l : ℝ) + 9) * (∫ ξ, ζ ξ * ‖harmonicPart u (l + 1) ξ‖ ^ 2 ∂μ) =
      2 * ((l : ℝ) + 1) * degreeMass u (l + 1) * ∑ i, w i * ω i := by
    rw [he, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := hw i
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    unfold S φ
    linear_combination 2 * w i * h
  have ht' : 0 < D.t := sub_pos.mpr ht
  rw [show D.q (l + 1) = degreeMass u (l + 1) / D.t from ite_eq_right (by omega)]
  push_cast
  field_simp
  linear_combination he'

/-- Comparison of the centered diagonal moment with the axis-weighted slice mass. -/
theorem self_g_twelve_slice {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (_hd : spread x ≤ 0.25)
    {j : ℕ} (hj : 2 ≤ j) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let T := 2 * j / (2 * j + 7 : ℝ) * D.q j - D.M j
    0 ≤ T ∧ -0.397 * T ≤ M j ∧ M j ≤ 0.637 / 0.53 * T := by
  intro y r ζ D M T
  obtain ⟨hx, hmax, hsum⟩ := frame_weights hF hs
  have hr : ∑ i, -r i = 0 := by
    have he (i) : r i = x i - y - (if i = Fin.last 6 then x (Fin.last 6) - y else 0) := by
      by_cases h : i = Fin.last 6
      · subst i
        simp [r]
      · simp only [r, ite_eq_right h, sub_zero]
    simp only [sum_neg_distrib, he, sum_sub_distrib, hsum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, y]
    push_cast
    ring
  have hb (i : Fin 7) : -0.397 * x i ≤ -r i ∧ -r i ≤ 0.637 / 0.53 * x i := by
    induction i using Fin.lastCases with
    | last =>
      simp only [r, ite_eq_left rfl]
      constructor <;> linarith only [hx (Fin.last 6)]
    | cast i =>
      have hi := h₆.trans (hF.antitone (show i.castSucc ≤ (5 : Fin 7) from
        Nat.le_of_lt_succ i.isLt))
      simp only [r, ite_eq_right (Fin.castSucc_lt_last i).ne, y]
      constructor <;> linarith only [hi, hmax i.castSucc, hX, hl, hx (Fin.last 6)]
  obtain ⟨ω, hω, h1, -, hw, hM, hle⟩ := self_quadratic_moment hF hs ht j hj
  let K := 2 * j / (2 * j + 7 : ℝ) * D.q j
  have hq : D.q j = degreeMass u j / D.t := ite_eq_right (by omega)
  have hK : 0 ≤ K := by
    have hq0 : 0 ≤ D.q j := hq.symm ▸ div_nonneg ((degreeMass_sums hu).2.2.2.2 j)
      (sub_pos.mpr ht).le
    unfold K
    positivity
  have hT : T = K * ∑ i, x i * ω i := by
    change K - D.M j = _
    rw [hM]
    by_cases h : degreeMass u j = 0
    · have hz : D.q j = 0 := by rw [hq, h, zero_div]
      simp only [K, D, hz, mul_zero, zero_mul, sub_zero]
    · simp only [sub_mul, one_mul, sum_sub_distrib, h1 h, K, D]
      ring
  have hζ : M j = K * ∑ i, (-r i) * ω i := by
    unfold M
    rw [ite_eq_right (by omega : j ≠ 1)]
    exact self_polarized_slice (x := x) ht hj hw hr
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  rw [hT, hζ, mul_left_comm (-0.397) K, mul_left_comm (0.637 / 0.53) K]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hK
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i).1 (hω i)
  · apply mul_le_mul_of_nonneg_left _ hK
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i).2 (hω i)

/-- The quadratic slice mass in terms of the normalized angle. -/
theorem self_g_twelve_slice_two {u : 𝔼 → 𝔼} (ht : 6 < linkEnergy u) (x : Fin 7 → ℝ) :
    let D := sixHarmonics u x
    4 / 11 * D.q 2 - D.M 2 = 4 / 11 * D.θ * D.q 2 := by
  intro D
  change 4 / 11 * (degreeMass u 2 / D.t) - weightedMass u 2 / D.t =
    4 / 11 * D.θ * (degreeMass u 2 / D.t)
  linear_combination -(4 / 11 / D.t) * (theta_mul u ht x).1

end HarmonicMap
