module

public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# III.1.4 — the degree-three part of the product with a linear harmonic

The low-degree energy identity gives the sixth-moment estimate in (CM) from
fourth moments. Only a lower bound for the norm of the linear projection is needed.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (𝔼 6))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

private theorem self_coord_fourth (i j : Fin 7) {v : 𝓛}
    (hv : ⇑v =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫) :
    ‖sphereMul 6 (e j) v‖ ^ 2 = (1 + 2 * (if j = i then (1 : ℝ) else 0)) / 63 := by
  have hae : ⇑(sphereMul 6 (e j) v) =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => ⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e i⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e j) v, hv] with ξ h h'
    rw [h, h']
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hae hae]
  have h := sphere_inner_sq_mul_inner_sq (e.norm_eq_one j) (e i)
  have hinner : ⟪e i, e j⟫ ^ 2 = (if j = i then (1 : ℝ) else 0) := by
    rw [real_inner_comm, e.inner_eq_ite]
    split <;> norm_num
  rw [e.norm_eq_one, hinner] at h
  push_cast at h
  simp_rw [← sq, mul_pow]
  linarith only [h]

private theorem self_coord_sum (i : Fin 7) {v : 𝓛}
    (hv : ⇑v =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫) (a : Fin 7 → ℝ) :
    (∑ j, a j * ‖sphereMul 6 (e j) v‖ ^ 2) = ((∑ j, a j) + 2 * a i) / 63 := by
  simp_rw [self_coord_fourth i _ hv, ← mul_div_assoc, mul_add, mul_one,
    ← mul_assoc, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq' _ i]
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem self_coord_cubic_le (h7 : ∑ i, x i = 7) (i : Fin 7) {v : 𝓛}
    (hm : v ∈ sphericalHarmonic 6 1)
    (hv : ⇑v =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫) (hn : ‖v‖ ^ 2 = 1 / 7) :
    ‖(sphericalHarmonic 6 3).starProjection
      (quadraticOp (fun j => sphereMul 6 (e j)) (fun j => 1 - x j) v)‖ ^ 2 ≤
      2 / 99 * spread x + 4 / 891 * (x i - 1) ^ 2 := by
  let T := quadraticOp (fun j => sphereMul 6 (e j)) (fun j => 1 - x j)
  let P := (sphericalHarmonic 6 1).starProjection (T v)
  have hL := fun j => sphere_harmonicLadder (d := 6) (e.norm_eq_one j)
  have hsum : ∑ j, (1 - x j) = 0 := by rw [Finset.sum_sub_distrib, h7]; norm_num
  have hmom : ⟪P, v⟫ = 2 * (1 - x i) / 63 := by
    dsimp only [P, T]
    rw [real_inner_comm, inner_starProjection_of_mem hm, real_inner_comm, inner_quadraticOp hL]
    simp_rw [real_inner_self_eq_norm_sq]
    rw [self_coord_sum i hv, hsum, zero_add]
  have hp := sq_nonneg ‖P - (2 * (1 - x i) / 9) • v‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hn, hmom] at hp
  have ht : ∑ j, (1 - x j) ^ 2 = 7 * spread x := by
    simp_rw [sub_sq_comm (1 : ℝ)]
    unfold spread
    ring
  have hE := quadraticOp_energy_low hL (by decide : 1 < 2) hm
    (hasSum_quadraticOp e (fun j => 1 - x j) hm)
  rw [self_coord_sum i hv, ht] at hE
  norm_num at hE
  change 11 * ‖(sphericalHarmonic 6 3).starProjection (T v)‖ ^ 2 + 2 * ‖P‖ ^ 2 = _ at hE
  change ‖(sphericalHarmonic 6 3).starProjection (T v)‖ ^ 2 ≤ _
  linarith only [hE, hp]

private theorem self_linear_expansion (hu : IsSmoothLink 6 k u) {v : Fin 7 → 𝓛}
    (hv : ∀ i, ⇑(v i) =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫)
    (α : Fin (k + 1)) :
    harmonicProj 6 1 (fun ξ => u ξ α) =
      ∑ i, firstHarmonic u (e i) α • v i := by
  apply Lp.ext
  filter_upwards [harmonicPart_one_ae hu.contDiffOn, MeasureTheory.ae_all_iff.mpr hv,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => firstHarmonic u (e i) α • v i),
      MeasureTheory.ae_all_iff.mpr (fun i => Lp.coeFn_smul (firstHarmonic u (e i) α) (v i))]
      with ξ h1 h2 h3 h4
  change harmonicPart u 1 ξ α = _
  rw [h1, h3]
  have hA : firstHarmonic u (ξ : 𝔼 6) = ∑ i, ⟪e i, (ξ : 𝔼 6)⟫ • firstHarmonic u (e i) := by
    conv_lhs => rw [← e.sum_repr' (ξ : 𝔼 6)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  change EuclideanSpace.proj α (firstHarmonic u (ξ : 𝔼 6)) = _
  rw [hA, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h4 i, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2 i, real_inner_comm, mul_comm]
  rfl

private theorem self_sum_frame_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hF : IsSingularFrame u e x) (w : Fin 7 → H) :
    (∑ α, ‖∑ i, firstHarmonic u (e i) α • w i‖ ^ 2) =
      ∑ i, firstHarmonicMass u * x i * ‖w i‖ ^ 2 := by
  let a := fun i => firstHarmonic u (e i)
  have hc (i j : Fin 7) :
      (∑ α, a i α * (a j α * ⟪w i, w j⟫)) = ⟪a i, a j⟫ * ⟪w i, w j⟫ := by
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  change (∑ j, ∑ α, a i α * (a j α * ⟪w i, w j⟫)) = _
  simp_rw [hc, a, hF.inner_firstHarmonic, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

/-- Squared raw pair estimate before division by the excess energy.
The right side is polynomial in the squared singular values even at zero spread. -/
theorem self_cubic_raw (hu : IsSmoothLink 6 k u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    weightedPair u 1 ^ 2 ≤
      firstHarmonicMass u * (14 / 99 * spread x + 4 / 891 * ∑ i, x i * (x i - 1) ^ 2) *
        degreeMass u 3 := by
  obtain ⟨hx, -, h7⟩ := frame_weights hF hs
  choose v hm hv hn using fun i => exists_linear_mem (d := 6) (e i)
  let T := quadraticOp (fun j => sphereMul 6 (e j)) (fun j => 1 - x j)
  let R := (sphericalHarmonic 6 3).starProjection.comp T
  have hA : (∑ α, ‖R (harmonicProj 6 1 (fun ξ => u ξ α))‖ ^ 2) =
      ∑ i, firstHarmonicMass u * x i * ‖R (v i)‖ ^ 2 := by
    simp_rw [self_linear_expansion hu hv, map_sum, map_smul]
    exact self_sum_frame_sq hF (fun i => R (v i))
  have hB : (∑ i, firstHarmonicMass u * x i * ‖R (v i)‖ ^ 2) ≤
      firstHarmonicMass u * (14 / 99 * spread x + 4 / 891 * ∑ i, x i * (x i - 1) ^ 2) := by
    calc
      _ ≤ ∑ i, firstHarmonicMass u * x i *
          (2 / 99 * spread x + 4 / 891 * (x i - 1) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs.le (hx i))
        apply self_coord_cubic_le h7 i (hm i) (hv i)
        rw [hn i, e.norm_eq_one]
        norm_num
      _ = _ := by
        simp_rw [mul_assoc (firstHarmonicMass u), mul_add (x _), mul_left_comm (x _) (4 / 891)]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h7]
        ring
  rw [weightedPair, integral_lengthDefect_inner hF hs, degreeMass_eq]
  refine (sq_sum_inner_quadraticOp_le (H := sphericalHarmonic 6) (j := 3)
    (fun j => sphereMul 6 (e j)) (fun j => 1 - x j)
    (fun α => harmonicProj 6 1 fun ξ => u ξ α)
    (ψ := fun α => harmonicProj 6 3 fun ξ => u ξ α) (fun α => harmonicProj_mem 6 3 _)).trans ?_
  exact mul_le_mul_of_nonneg_right (hA.le.trans hB) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Both bounds in (CM), including the case of a frame with zero spread. -/
theorem self_cubic_mass (hu : IsSmoothLink 6 k u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
    let J := 7 / 11 + 14 / 99 * Θ
    let P := 9 * weightedPair u 1 / (linkEnergy u - 6)
    P ^ 2 ≤ 18 * D.q 3 * (J * D.m) ∧ 2 * P - J * D.m ≤ 18 * D.q 3 := by
  intro D Θ J P
  obtain ⟨hx, -, h7⟩ := frame_weights hF hs
  have hd := spread_nonneg x
  have hθ : 0 ≤ Θ :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)) (by positivity)
  have hsum : (∑ i, x i * (x i - 1) ^ 2) = 7 * spread x * Θ := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsq := sq_sub_one_le_spread h7 i
      rw [show (x i - 1) ^ 2 = 0 by linarith only [hsq, h, sq_nonneg (x i - 1)], mul_zero]
    · unfold Θ
      field_simp
  have ht' : 0 < linkEnergy u - 6 := sub_pos.mpr ht
  have hq : D.q 3 = degreeMass u 3 / (linkEnergy u - 6) := by simp [D, sixHarmonics]
  have hm : D.m = spread x * firstHarmonicMass u / (linkEnergy u - 6) :=
    div_div_eq_mul_div _ _ _
  have hp : P ^ 2 ≤ 18 * D.q 3 * (J * D.m) := by
    have h := self_cubic_raw hu hF hs
    rw [hsum] at h
    rw [hq, hm]
    dsimp only [J, P]
    field_simp
    linarith only [h]
  refine ⟨hp, ?_⟩
  have hq0 : 0 ≤ D.q 3 := by
    rw [hq, degreeMass_eq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht'.le
  have hj0 : 0 ≤ J * D.m := by rw [hm]; unfold J; positivity
  by_contra! h
  have hn : 0 ≤ 18 * D.q 3 + J * D.m := by positivity
  have hc := pow_lt_pow_left₀ (show 18 * D.q 3 + J * D.m < 2 * P by linarith) hn (by decide : 2 ≠ 0)
  linarith only [hc, hp, sq_nonneg (18 * D.q 3 - J * D.m)]

end HarmonicMap
