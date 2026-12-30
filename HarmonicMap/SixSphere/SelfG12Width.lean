module

public import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SelfEASplit

/-!
# Width of the centered multiplier

In `main.tex` III.1.20, lines 9175–9186, apply (PL) to the range of
the six centered coefficients and zero. A squared difference is at
most twice the sum of the squares of its two entries.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem width_pairing (u : 𝔼 → 𝔼) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (j k : ℕ) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let A := quadraticOp (fun i => sphereMul 6 (e i)) w
    let φ := fun m α => harmonicProj 6 m fun η => u η α
    (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫ ∂μ) =
      ∑ α, ⟪A (φ j α), φ k α⟫ := by
  intro ζ A φ
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun α _ => L2.integrable_inner (𝕜 := ℝ) (A (φ j α)) (φ k α))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun α => coeFn_quadraticOp e w (φ j α))] with ξ hξ
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold A
  rw [hξ α]
  change ζ ξ * ⟪φ j α ξ, φ k α ξ⟫ = ⟪ζ ξ * φ j α ξ, φ k α ξ⟫
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The adjacent pairing for any diagonal multiplier of width at most `4 * C`. -/
theorem self_polarized_width {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ) (ht : 6 < linkEnergy u)
    (w : Fin 7 → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i k, (w i - w k) ^ 2 ≤ 16 * C ^ 2)
    {j : ℕ} (hj : 2 ≤ j) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    |(∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t| ≤
      C * Real.sqrt (D.q j * D.q (j + 2)) := by
  intro ζ D
  let A := quadraticOp (fun i => sphereMul 6 (e i)) w
  let φ := fun m α => harmonicProj 6 m fun η => u η α
  have hφ (m : ℕ) (α : Fin 7) : φ m α ∈ sphericalHarmonic 6 m := harmonicProj_mem 6 m _
  obtain ⟨p, -, hp⟩ := exists_min_image univ w univ_nonempty
  obtain ⟨q, -, hq⟩ := exists_max_image univ w univ_nonempty
  have hup : (∑ α, ‖(sphericalHarmonic 6 (j + 2)).starProjection (A (φ j α))‖ ^ 2) ≤
      C ^ 2 * degreeMass u j := by
    rw [degreeMass_eq, Finset.mul_sum]
    refine sum_le_sum fun α _ => ?_
    have h := normSq_quadraticOp_up_le (d := 6) (by decide)
      (fun i => sphere_harmonicLadder (e.norm_eq_one i)) (sum_sphereMul_basis e)
      (c := w) (fun i => hp i (mem_univ i)) (fun i => hq i (mem_univ i))
      (fun _ _ hψ => hasSum_quadraticOp e w hψ) j (φ j α) (hφ j α)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hw q p]) (sq_nonneg _))
  have hm := (degreeMass_sums hu).2.2.2.2
  have hsq : (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) ^ 2 ≤
      C ^ 2 * degreeMass u j * degreeMass u (j + 2) := by
    rw [width_pairing u e w j (j + 2)]
    refine (sq_sum_inner_quadraticOp_le (H := sphericalHarmonic 6) (j := j + 2)
      (fun i => sphereMul 6 (e i)) w (φ j) (ψ := φ (j + 2)) (hφ (j + 2))).trans ?_
    have h := mul_le_mul_of_nonneg_right hup (hm (j + 2))
    rw [degreeMass_eq u (j + 2)] at h ⊢
    exact h
  have ht0 : 0 ≤ D.t := (sub_pos.mpr ht).le
  have he (m : ℕ) (hne : m ≠ 1) : D.q m = degreeMass u m / D.t := ite_eq_right hne
  rw [he j (by omega), he (j + 2) (by omega)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (div_nonneg (hm j) ht0)
    (div_nonneg (hm (j + 2)) ht0)), div_mul_div_comm, ← mul_div_assoc, ← sq, ← mul_assoc]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

/-- The variance bound in (G11) gives the coefficient 0.278 in (J7). -/
theorem self_g_twelve_width {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hl : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088) {j : ℕ} (hj : 2 ≤ j) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    |(∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t| ≤
      0.278 * Real.sqrt (D.q j * D.q (j + 2)) := by
  intro y r ζ D
  have hr : (∑ i, r i ^ 2) ≤ 7 * 0.088 := by
    rw [Fin.sum_univ_castSucc]
    simp only [r, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last _).ne,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    exact (self_ea_split (frame_weights hF hs).2.2 (hl.trans (by norm_num))).1.trans_le
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  refine self_polarized_width hu e x ht (fun i => -r i) (by norm_num) ?_ hj
  intro i k
  by_cases h : i = k
  · subst k
    norm_num
  have hpair : r i ^ 2 + r k ^ 2 ≤ ∑ l, r l ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    exact add_le_add le_rfl (single_le_sum (fun l _ => sq_nonneg (r l))
      (mem_erase.mpr ⟨Ne.symm h, mem_univ k⟩))
  linarith only [hpair, hr, sq_nonneg (r i + r k)]

end HarmonicMap
