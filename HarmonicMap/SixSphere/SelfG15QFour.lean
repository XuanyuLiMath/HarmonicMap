module

public import HarmonicMap.SixSphere.SelfProjection
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.DegreeSums

/-!
# The combined quadratic to quartic pairing for (G15)

III.1.23, `main.tex` lines 9713–9725. Apply the three-degree identity
of (Q4) to the modified axes. Completing the square at `4/11` gives
an affine estimate directly on each component of the quadratic part.
The bound `(1 - z i) ^ 2 ≤ 1` suffices in the diagonal moment.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The adjusted trace-free weight has controlled range and spread. -/
theorem self_g_fifteen_q_four_axes {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (ha : Antitone x) (hs : ∑ i, x i = 7) (hX : x 0 ≤ 1.754)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 0.064) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let z := fun i => x i + κ * r i
    (∀ i, 0 ≤ z i ∧ z i ≤ 2 ∧ z i ≤ 1.023 * x i) ∧
      (∑ i, z i) = 7 ∧ spread z ≤ 0.234 := by
  intro y r z
  have hz (i : Fin 6) : z i.castSucc = x i.castSucc + κ * (x i.castSucc - y) := by
    simp only [z, r, ite_eq_right (Fin.castSucc_lt_last i).ne]
  have hz' : z (Fin.last 6) = x (Fin.last 6) := by simp [z, r]
  have hsum : ∑ i, z i = 7 := by
    rw [Fin.sum_univ_castSucc] at hs ⊢
    simp only [hz, hz', sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, y]
    linear_combination (1 + κ) * hs
  refine ⟨?_, hsum, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hz']
      exact ⟨hx _, hl.trans (by norm_num), by linarith only [hx (Fin.last 6)]⟩
    | cast i =>
      have hmin := h₆.trans (ha (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
      have hmax := (ha (Fin.zero_le i.castSucc)).trans hX
      have hlo : -0.604 ≤ x i.castSucc - y := by unfold y; linarith only [hmin, hx (Fin.last 6)]
      have hhi : x i.castSucc - y ≤ 0.345 * x i.castSucc := by
        unfold y
        linarith only [hmax, hl]
      rw [hz]
      have h₁ := mul_le_mul_of_nonneg_left hlo hk
      have h₂ := mul_le_mul_of_nonneg_left hhi hk
      have h₃ := mul_le_mul_of_nonneg_right hk' (hx i.castSucc)
      refine ⟨by linarith only [h₁, hk', hmin], ?_, ?_⟩ <;> linarith only [h₂, h₃, hmax, hmin]
  · have hl' : x (Fin.last 6) ≤ 1 := hl.trans (by norm_num)
    have hvx := (self_ea_split hs hl').1
    have hvz := (self_ea_split hsum (hz'.trans_le hl')).1
    have he (i : Fin 6) : (z i.castSucc - y) ^ 2 = (1 + κ) ^ 2 * (x i.castSucc - y) ^ 2 := by
      rw [hz]; ring
    rw [hz'] at hvz
    change (∑ i : Fin 6, (z i.castSucc - y) ^ 2) = _ at hvz
    simp_rw [he] at hvz
    rw [← Finset.mul_sum, hvx] at hvz
    have hfac : 0 ≤ (1 + κ) ^ 2 - 1 := by nlinarith only [hk, sq_nonneg κ]
    have hfac' : (1 + κ) ^ 2 - 1 ≤ 0.133 := by
      nlinarith only [hk, hk', mul_nonneg hk (sub_nonneg.mpr hk')]
    linarith only [hvz, hd, mul_le_mul_of_nonneg_left hv hfac, hfac']

/-- The affine raising bound on an arbitrary harmonic component. -/
theorem self_g_fifteen_q_four_ladder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℕ → Submodule ℝ E} [∀ j, (H j).HasOrthogonalProjection]
    {m : Fin 7 → E →L[ℝ] E} (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) {x z : Fin 7 → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2 ∧ z i ≤ 1.023 * x i)
    (hs : ∑ i, z i = 7) (hd : spread z ≤ 0.234) {φ : E} (hφ : φ ∈ H 2)
    (hE : HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 2 + 4) *
      ‖(H i).starProjection (quadraticOp m (fun k => 1 - z k) φ)‖ ^ 2)
      (4 * ∑ k, (1 - z k) ^ 2 * ‖m k φ‖ ^ 2)) :
    ‖(H 4).starProjection (quadraticOp m (fun i => 1 - z i) φ)‖ ^ 2 ≤
      0.059 * ‖φ‖ ^ 2 + 0.140 * (9 / 2 * ∑ i, x i * ‖(H 1).starProjection (m i φ)‖ ^ 2) := by
  let c := fun i => 1 - z i
  let S := fun i => ‖(H 1).starProjection (m i φ)‖ ^ 2
  have hc : ∑ i, c i = 0 := by simp [c, sum_sub_distrib, hs]
  have hc' (i) : c i ≤ 1 := sub_le_self _ (hz i).1
  have hS := sum_normSq_step hm hsum (by simp) 1 hφ
  norm_num at hS
  have hT : 11 * (∑ i, c i ^ 2 * ‖m i φ‖ ^ 2) ≤ (7 * 0.234 + 4) * ‖φ‖ ^ 2 := by
    have hsq : ∑ i, c i ^ 2 ≤ 7 * 0.234 := by
      simp only [c, sub_sq_comm (1 : ℝ)]
      unfold spread at hd
      linarith only [hd]
    calc
      _ ≤ (∑ i, c i ^ 2) * ‖φ‖ ^ 2 + 18 * ∑ i, S i := by
        rw [Finset.mul_sum, sum_mul, Finset.mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have hi := (hm i).normSq_map 1 hφ
        norm_num at hi
        have hci : c i ^ 2 ≤ 1 := by
          unfold c
          linarith only [mul_nonneg (hz i).1 (sub_nonneg.mpr (hz i).2.1)]
        unfold S
        linarith only [congrArg (c i ^ 2 * ·) hi,
          mul_le_mul_of_nonneg_right hci (sq_nonneg ‖(H 1).starProjection (m i φ)‖)]
      _ ≤ _ := by
        unfold S
        linarith only [hS, mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖φ‖)]
  have hC := normSq_quadraticOp_zero_le hm hsum (by simp) hc hc' hφ
  have hM := inner_quadraticOp_self hm c 1 hφ
  rw [hc] at hM
  norm_num at hM
  have hZ : (∑ i, z i * S i) ≤ 1.023 * ∑ i, x i * S i := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hz i).2.2 (sq_nonneg _)
  have hB := sq_nonneg ‖(H 2).starProjection (quadraticOp m c φ) - (4 / 11 : ℝ) • φ‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_comm, inner_starProjection_of_mem hφ, real_inner_comm] at hB
  have hA := quadraticOp_energy_succ hm 0 hφ hE
  norm_num at hA
  simp only [c, sub_sub_cancel] at hC
  simp only [c, sub_mul, one_mul, sum_sub_distrib] at hM
  unfold S at hZ
  unfold c at hB hT
  linarith only [hA, hB, hC, hM, hS, hT, hZ, sq_nonneg ‖φ‖,
    sum_nonneg (s := univ) (fun i _ => mul_nonneg (hz i).1
      (sq_nonneg ‖(H 1).starProjection (m i φ)‖))]

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem q_four_integral (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : Fin 7 → ℝ) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let A := quadraticOp (fun i => sphereMul 6 (e i)) w
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    (∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 4 ξ⟫ ∂μ) =
      ∑ α, ⟪A (φ 2 α), φ 4 α⟫ := by
  intro ζ A φ
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun α _ => L2.integrable_inner (𝕜 := ℝ) (A (φ 2 α)) (φ 4 α))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun α => coeFn_quadraticOp e w (φ 2 α))] with ξ hξ
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold A
  rw [hξ α]
  change ζ ξ * ⟪φ 2 α ξ, φ 4 α ξ⟫ = ⟪ζ ξ * φ 2 α ξ, φ 4 α ξ⟫
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem q_four_projection (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {z : Fin 7 → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2 ∧ z i ≤ 1.023 * x i)
    (hsum : ∑ i, z i = 7) (hd : spread z ≤ 0.234) :
    let D := sixHarmonics u x
    let A := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - z i)
    let φ := fun α => harmonicProj 6 2 fun η => u η α
    (∑ α, ‖(sphericalHarmonic 6 4).starProjection (A (φ α))‖ ^ 2) ≤
      degreeMass u 2 * (0.059 + 0.140 * D.θ) := by
  intro D A φ
  obtain ⟨ω, -, -, -, hθ, -, -, hw, -⟩ := self_quadratic_projection hF hs ht
  let S := fun i α => ‖(sphericalHarmonic 6 1).starProjection (sphereMul 6 (e i) (φ α))‖ ^ 2
  have he : (9 / 2 * ∑ α, ∑ i, x i * S i α) = degreeMass u 2 * D.θ := by
    rw [sum_comm, show D.θ = ∑ i, x i * ω i from hθ, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    unfold S φ
    linear_combination x i / 2 * hw i
  calc
    _ ≤ ∑ α, (0.059 * ‖φ α‖ ^ 2 + 0.140 * (9 / 2 * ∑ i, x i * S i α)) := by
      refine sum_le_sum fun α _ => ?_
      exact self_g_fifteen_q_four_ladder (fun i => sphere_harmonicLadder (e.norm_eq_one i))
        (sum_sphereMul_basis e) hz hsum hd (harmonicProj_mem 6 2 _)
        (hasSum_quadraticOp e _ (harmonicProj_mem 6 2 _))
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, he]
      unfold φ
      rw [← degreeMass_eq u 2]
      ring

private theorem q_four_add {κ : ℝ} {a b c : Fin 7 → ℝ}
    (h : ∀ i, a i + κ * b i = c i) :
    (∑ i, a i) + κ * (∑ i, b i) = ∑ i, c i := by
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i

/-- The two adjusted pairings form a single diagonal quadratic multiplier. -/
theorem self_g_fifteen_q_four_pair (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (r : Fin 7 → ℝ) (κ : ℝ) :
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let z := fun i => x i + κ * r i
    let m := fun i => sphereMul 6 (e i)
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    weightedPair u 2 + κ * (∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 4 ξ⟫ ∂μ) =
      ∑ α, ⟪quadraticOp m (fun i => 1 - z i) (φ 2 α), φ 4 α⟫ := by
  intro ζ z m φ
  have h₁ : weightedPair u 2 =
      ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 4 α⟫ :=
    integral_lengthDefect_inner hF hs 2 4
  have h₂ : (∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 4 ξ⟫ ∂μ) =
      ∑ α, ⟪quadraticOp m (fun i => -r i) (φ 2 α), φ 4 α⟫ :=
    q_four_integral (u := u) e (fun i => -r i)
  refine (congrArg₂ (fun a b : ℝ => a + κ * b) h₁ h₂).trans ?_
  refine q_four_add fun α => ?_
  have hm (i) : HarmonicLadder 6 (sphericalHarmonic 6) (m i) :=
    sphere_harmonicLadder (e.norm_eq_one i)
  simp only [inner_quadraticOp hm]
  exact q_four_add fun i => by unfold z; ring

private theorem q_four_cs (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {z : Fin 7 → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2 ∧ z i ≤ 1.023 * x i)
    (hsum : ∑ i, z i = 7) (hd : spread z ≤ 0.234) :
    let D := sixHarmonics u x
    let m := fun i => sphereMul 6 (e i)
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    ((∑ α, ⟪quadraticOp m (fun i => 1 - z i) (φ 2 α), φ 4 α⟫) / D.t) ^ 2 ≤
      D.q 2 * D.q 4 * (0.059 + 0.140 * D.θ) := by
  intro D m φ
  have hp := q_four_projection hF hs ht hz hsum hd
  have hcs := sq_sum_inner_quadraticOp_le m (fun i => 1 - z i) (φ 2)
    (H := sphericalHarmonic 6) (j := 4) (ψ := φ 4) (fun _ => harmonicProj_mem 6 4 _)
  have hq (j : ℕ) (hj : j ≠ 1) : D.q j = degreeMass u j / D.t := ite_eq_right hj
  rw [hq 2 (by decide), hq 4 (by decide), div_pow, div_mul_div_comm, div_mul_eq_mul_div,
    sq D.t]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  have he : ∑ α, ‖φ 4 α‖ ^ 2 = degreeMass u 4 := (degreeMass_eq u 4).symm
  rw [he] at hcs
  exact (hcs.trans (mul_le_mul_of_nonneg_right hp ((degreeMass_sums hu).2.2.2.2 4))).trans_eq
    (mul_right_comm _ _ _)

/-- The (Q4) bound for the combined scalar multiplier in the localized comparison. -/
theorem self_g_fifteen_q_four (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let κ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886 : ℝ)
    (D.N 2 + κ * N 2) ^ 2 ≤ D.q 2 * D.q 4 * (0.059 + 0.140 * D.θ) := by
  intro y r ζ D N κ
  let z := fun i => x i + κ * r i
  let m := fun i => sphereMul 6 (e i)
  let φ := fun j α => harmonicProj 6 j fun η => u η α
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  obtain ⟨hz, hz', hv⟩ := self_g_fifteen_q_four_axes hx hF.antitone hsum hX h₆ hl hd hv'
    (show 0 ≤ κ by unfold κ; norm_num) (by unfold κ; norm_num)
  have hN : D.N 2 + κ * N 2 =
      (∑ α, ⟪quadraticOp m (fun i => 1 - z i) (φ 2 α), φ 4 α⟫) / D.t := by
    change weightedPair u 2 / D.t + κ *
      ((∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 4 ξ⟫ ∂μ) / D.t) = _
    rw [← mul_div_assoc, ← add_div]
    exact congrArg (· / D.t) (self_g_fifteen_q_four_pair hF hs r κ)
  rw [hN]
  exact q_four_cs hu hF hs ht hz hz' hv

end HarmonicMap
