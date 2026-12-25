module

public import P2.ThetaIdentity
public import P2.DirStepSums

/-!
# Degree-wise exterior estimates of the link array

`main.tex` II.B.3 (lines 3184–3295). The frame bounds for the lowered contraction and exterior
masses, the transpose-mass bound by the leading axis, the degree-two contraction bound, and the
degree-two to degree-`≥ 4` exterior-product estimates (E.ZD), (E.PE2), (E.CT) and (E.PD).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The frame identity for `F i β = (V e_i)_β`, from the singular frame. -/
theorem frame_hyp (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∀ i j, ∑ β, (normalizedHarmonic u (e i)) β * (normalizedHarmonic u (e j)) β
      = if i = j then x i else 0 := fun i j => by
  rw [← (normalized_frame hF hs).1 i j, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun β _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `tensorStep l V G β α = ∑ i, (V e_i)_β • Π_l(ξ_{e_i} G_α)`. -/
theorem tensorStep_frame_expand (l : ℕ) (G : Fin (k + 1) → 𝓛 6) (β α : Fin (k + 1)) :
    tensorStep l (normalizedHarmonic u) G β α
      = ∑ i, (normalizedHarmonic u (e i)) β • dirStep 6 l (e i) (G α) := by
  rw [tensorStep, dirStep_eq_sum e l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_apply_eq_inner_adjoint]

/-- **D4.** The lowered mass is bounded by the lowered tensor: `d⁻ ≤ 7 T⁻` and
`2 d⁻ ≤ 7 (2 T⁻ - W⁻)`. -/
theorem lowered_frame_bounds (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (l : ℕ) :
    loweredMass u (l + 1) ≤ 7 * loweredTensor u l
      ∧ 2 * loweredMass u (l + 1) ≤ 7 * (2 * loweredTensor u l - loweredWedge u (l + 1)) := by
  set G := componentClass (l + 1) u with hG
  have hA5 := trace_frame_le (𝓗 := 𝓛 6) (ι := Fin 7) (κ := Fin (k + 1))
    (F := fun i β => (normalizedHarmonic u (e i)) β) (x := x)
    (frame_hyp hF hs) (normalized_frame hF hs).2.1
    (fun i α => dirStep 6 l (e i) (G α))
  simp only [← tensorStep_frame_expand l G] at hA5
  have hcard : (Fintype.card (Fin 7) : ℝ) = 7 := by simp
  rw [hcard] at hA5
  have hdiag : (∑ α, tensorStep l (normalizedHarmonic u) G α α)
      = contractStep l (normalizedHarmonic u) G := rfl
  rw [hdiag, ← loweredMass_eq u l] at hA5
  have hlw : loweredWedge u (l + 1)
      = (∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) G β α‖ ^ 2)
        - ∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) G β α,
            tensorStep l (normalizedHarmonic u) G α β⟫ := by
    have hA6 := sum_inner_wedge
      (fun β α => tensorStep l (normalizedHarmonic u) G β α)
      (fun β α => tensorStep l (normalizedHarmonic u) G β α)
    simp only [real_inner_self_eq_norm_sq] at hA6
    change (∑ p, ‖wedgeStep l (normalizedHarmonic u) G p‖ ^ 2) = _
    simp only [wedgeStep]
    exact hA6
  have hlt : loweredTensor u l
      = ∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) G β α‖ ^ 2 := rfl
  obtain ⟨h1, h2⟩ := hA5
  refine ⟨by rw [hlt]; linarith [h1], ?_⟩
  rw [hlw, hlt]; linarith [h2]

/-- **D5.** The transpose mass is controlled by the leading axis: `U'_j ≤ X n_j`. -/
theorem transposeMass_le (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    transposeMass u j ≤ x 0 * degreeMass u j := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hFhyp := frame_hyp hF hs
  set G := componentClass j u with hG
  rw [transposeMass_eq u hs e j, degreeMass_eq u j]
  have hbessel := bessel_rows (𝓗 := 𝓛 6) (ι := Fin 7) (κ := Fin (k + 1))
    (F := fun i β => (normalizedHarmonic u (e i)) β) (x := x) hFhyp hxnn G
  have hrow : ∀ i, ‖∑ α, (normalizedHarmonic u (e i)) α • G α‖ ^ 2
      = x i * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 := fun i => by
    have hsmul : (∑ α, (normalizedHarmonic u (e i)) α • G α)
        = √(x i) • ∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [smul_smul, sqrt_mul_row hFhyp hxnn i α]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hxnn i)]
  calc (∑ a, ‖∑ α, (normalizedHarmonic u (e a)) α • G α‖ ^ 2)
      = ∑ i, x i * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ ≤ ∑ i, x 0 * ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hF.antitone (Fin.zero_le i)) (sq_nonneg _)
    _ = x 0 * ∑ i, ‖∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • G α‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ x 0 * ∑ α, ‖G α‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (hxnn 0)

/-- The trace side of the degree-two Cauchy estimate equals `d⁻ / 7`. -/
private theorem lowered_two_left (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {φ : Fin 7 → 𝓛 6}
    (hφ : ∀ i, φ i = ∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • componentClass 2 u α) :
    ∑ k, ‖∑ i, √(x i) • dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ i))‖ ^ 2 = loweredMass u 2 / 7 := by
  obtain ⟨-, hxnn, -⟩ := normalized_frame hF hs
  have hFhyp := frame_hyp hF hs
  have hgphi : ∀ i, (∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α)
        • dirStep 6 1 (e i) (componentClass 2 u α)) = dirStep 6 1 (e i) (φ i) := fun i => by
    rw [hφ, map_sum]; exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
  have hc : contractStep 1 (normalizedHarmonic u) (componentClass 2 u)
      = ∑ i, √(x i) • dirStep 6 1 (e i) (φ i) := by
    rw [contractStep,
      Finset.sum_congr rfl fun α _ => tensorStep_frame_expand 1 (componentClass 2 u) α α,
      frame_sum_diag hFhyp hxnn (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))]
    exact Finset.sum_congr rfl fun i _ => by rw [hgphi i]
  have hLk : ∀ k, (∑ i, √(x i) • dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ i)))
      = dirStep 6 0 (e k) (contractStep 1 (normalizedHarmonic u) (componentClass 2 u)) := by
    intro k
    rw [hc, map_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul]).symm
  have hcmem : contractStep 1 (normalizedHarmonic u) (componentClass 2 u) ∈ sphericalHarmonic 6 1 :=
    Submodule.sum_mem _ fun α _ => dirStep_mem 1 _ _
  have hB8c := (sum_normSq_dirStep e 0 hcmem).1
  push_cast at hB8c
  rw [Finset.sum_congr rfl fun k _ => by rw [hLk k], loweredMass_eq u 1]
  linarith [hB8c]

/-- The Bessel side of the degree-two Cauchy estimate is bounded by `6 T⁻ / 7`. -/
private theorem lowered_two_right (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {φ : Fin 7 → 𝓛 6}
    (hφ : ∀ i, φ i = ∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • componentClass 2 u α) :
    6 * ∑ i, ∑ j, ∑ k, x i * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))‖ ^ 2
      ≤ 6 / 7 * loweredTensor u 1 := by
  obtain ⟨-, hxnn, -⟩ := normalized_frame hF hs
  have hFhyp := frame_hyp hF hs
  have hgphi : ∀ i j, (∑ α, ((√(x j))⁻¹ * (normalizedHarmonic u (e j)) α)
        • dirStep 6 1 (e i) (componentClass 2 u α)) = dirStep 6 1 (e i) (φ j) := fun i j => by
    rw [hφ, map_sum]; exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
  have hB8g : ∀ i j, (7 : ℝ) * ∑ k, ‖dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))‖ ^ 2
      = ‖dirStep 6 1 (e i) (φ j)‖ ^ 2 := fun i j => by
    have h := (sum_normSq_dirStep e 0 (show dirStep 6 1 (e i) (φ j) ∈ sphericalHarmonic 6 1
      from dirStep_mem 1 (e i) (φ j))).1
    push_cast at h; linarith [h]
  have hLT : loweredTensor u 1
      = ∑ i, x i * ∑ α, ‖dirStep 6 1 (e i) (componentClass 2 u α)‖ ^ 2 := by
    rw [loweredTensor, Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      rw [tensorStep_frame_expand 1 (componentClass 2 u) β α]]
    exact frame_sum_normSq hFhyp (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))
  have hBessel := frame_sum_le hFhyp hxnn (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))
  have hstep : (7 : ℝ) * (∑ i, ∑ j, ∑ k,
      x i * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))‖ ^ 2)
      = ∑ i, ∑ j, x i * ‖dirStep 6 1 (e i) (φ j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, hB8g i j]
  have hle : (∑ i, ∑ j, x i * ‖dirStep 6 1 (e i) (φ j)‖ ^ 2) ≤ loweredTensor u 1 := by
    rw [hLT, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [← hgphi i j]]
    exact hBessel
  linarith [hstep, hle]

/-- **D6.** The degree-two lowered mass is bounded by six times the lowered tensor: `d⁻ ≤ 6 T⁻`. -/
theorem lowered_two_le (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    loweredMass u 2 ≤ 6 * loweredTensor u 1 := by
  obtain ⟨-, hxnn, -⟩ := normalized_frame hF hs
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 7 → 𝓛 6, ∀ i, φ i
      = ∑ α, ((√(x i))⁻¹ * (normalizedHarmonic u (e i)) α) • componentClass 2 u α :=
    ⟨_, fun i => rfl⟩
  have hφmem : ∀ i, φ i ∈ sphericalHarmonic 6 2 := fun i => by
    rw [hφ]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (harmonicProj_mem 6 2 _)
  have hsymm : ∀ i j k, dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))
      = dirStep 6 0 (e i) (dirStep 6 1 (e k) (φ j)) :=
    fun i j k => dirStep_second_comm (e k) (e i) (hφmem j)
  have htr : ∀ j, ∑ i, dirStep 6 0 (e i) (dirStep 6 1 (e i) (φ j)) = 0 :=
    fun j => sum_dirStep_second e (hφmem j)
  have hA8 := normSq_trace_le (𝓗 := 𝓛 6) (x := x) hxnn
    (C := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))) hsymm htr
  have hleft := lowered_two_left hF hs hφ
  have hright := lowered_two_right hF hs hφ
  calc loweredMass u 2
      = 7 * (loweredMass u 2 / 7) := by ring
    _ ≤ 7 * (6 * ∑ i, ∑ j, ∑ k,
          x i * ‖dirStep 6 0 (e k) (dirStep 6 1 (e i) (φ j))‖ ^ 2) := by
        rw [← hleft]; linarith [hA8]
    _ ≤ 7 * (6 / 7 * loweredTensor u 1) := by linarith [hright]
    _ = 6 * loweredTensor u 1 := by ring

/-- `θ n₂ = 9/2 T⁻`, the degree-two weighted mass in terms of the lowered tensor. -/
private theorem theta2_eq (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (sixHarmonics u x).θ * degreeMass u 2 = 9 / 2 * loweredTensor u 1 := by
  have hD2 := (degree_lowered u hs 1).1
  have hθ := (theta_mul u ht x).1
  push_cast at hD2
  linarith [hD2, hθ]

/-- **II.B.3 (E.ZD).** The degree-two balance identity for the exterior masses. -/
theorem exterior_product_estimate_zd (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    9 * (loweredWedgeMass u + loweredMass u 2)
      = 2 * (sixHarmonics u x).θ * degreeMass u 2 + transposeMass u 2 + 7 * loweredMass u 2
        - 11 * raisedMass u 2 := by
  have hD2 := (degree_lowered u hs 1).2
  push_cast at hD2
  rw [loweredWedgeMass_eq,
    show 2 * (sixHarmonics u x).θ * degreeMass u 2
      = 2 * ((sixHarmonics u x).θ * degreeMass u 2) from by ring, theta2_eq hs ht]
  linarith [hD2]

/-- **II.B.3 (E.PE2).** The degree-two lowered exterior mass bound. -/
theorem exterior_product_estimate_pe2 (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    loweredWedgeMass u
      ≤ 4 / 9 * (sixHarmonics u x).θ * degreeMass u 2 - 2 / 7 * loweredMass u 2 := by
  have hD4 := (lowered_frame_bounds hF hs 1).2
  rw [loweredWedgeMass_eq,
    show 4 / 9 * (sixHarmonics u x).θ * degreeMass u 2
      = 4 / 9 * ((sixHarmonics u x).θ * degreeMass u 2) from by ring, theta2_eq hs ht]
  linarith [hD4]

/-- **II.B.3 (E.CT part).** The degree-two lowered contraction mass bound. -/
theorem exterior_product_estimate_ct_two (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    loweredMass u 2 ≤ 4 / 3 * (sixHarmonics u x).θ * degreeMass u 2 := by
  have hD6 := lowered_two_le hF hs
  rw [show 4 / 3 * (sixHarmonics u x).θ * degreeMass u 2
      = 4 / 3 * ((sixHarmonics u x).θ * degreeMass u 2) from by ring, theta2_eq hs ht]
  linarith [hD6]

/-- **II.B.3 (E.CT part).** The degree-four contraction cost bound. -/
theorem exterior_product_estimate_ct_four (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    contractionCost u 4 ≤ (0.20 * x 0 + 5.90 * (sixHarmonics u x).θ₄) * degreeMass u 4 := by
  have hD2a := (degree_lowered u hs 3).1
  have hD2b := (degree_lowered u hs 3).2
  have hθ := (theta_mul u ht x).2
  have hD4 := (lowered_frame_bounds hF hs 3).1
  have hD5 := transposeMass_le hF hs 4
  have hW4 : (0 : ℝ) ≤ loweredWedge u 4 := by rw [loweredWedge]; split_ifs <;> positivity
  have hd0 : (0 : ℝ) ≤ loweredMass u 4 := by rw [loweredMass]; split_ifs <;> positivity
  have hcost : contractionCost u 4
      = 1 / 8 * transposeMass u 4 + 9 / 8 * raisedMass u 4 + 11 / 4 * loweredMass u 4 := by
    rw [contractionCost]; norm_num
  have hrhs : (0.20 * x 0 + 5.90 * (sixHarmonics u x).θ₄) * degreeMass u 4
      = 0.20 * (x 0 * degreeMass u 4)
        + 5.90 * ((sixHarmonics u x).θ₄ * degreeMass u 4) := by ring
  push_cast at hD2a hD2b
  rw [hcost, hrhs]
  linarith [hD2a, hD2b, hθ, hD4, hD5, hW4, hd0]

/-- The scalar tail estimate for the contraction cost at degree `j ≥ 4`. -/
private theorem contractionCost_tail_scalar {j U dp dm X : ℝ} (hj : 4 ≤ j)
    (hdp : 0 ≤ dp) (hdm : 0 ≤ dm)
    (hlad : (2 * j + 7) / (j + 1) * dp + (2 * j + 3) / (j + 4) * dm ≤ U) (hU : U ≤ X) :
    5 / ((j + 1) * (j + 4)) * U + (j - 1) * ((2 * j + 7) / (j + 1)) / (j + 4) * dp
        + (j + 6) * ((2 * j + 3) / (j + 4)) / (j + 1) * dm
      ≤ 17 / 8 * X := by
  have h1 : (0 : ℝ) < j + 1 := by linarith
  have h4 : (0 : ℝ) < j + 4 := by linarith
  have hU0 : (0 : ℝ) ≤ U :=
    le_trans (add_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) hdp)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) hdm)) hlad
  have hcoef : (j - 1) / (j + 4) ≤ (j + 6) / (j + 1) := by
    rw [div_le_div_iff₀ h4 h1]; nlinarith
  have hcoefbound : 5 / ((j + 1) * (j + 4)) + (j + 6) / (j + 1) ≤ 17 / 8 := by
    rw [div_add_div _ _ (by positivity) h1.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hj, sq_nonneg (j - 4)]
  have b1 : (j - 1) / (j + 4) * ((2 * j + 7) / (j + 1) * dp)
      ≤ (j + 6) / (j + 1) * ((2 * j + 7) / (j + 1) * dp) :=
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg (div_nonneg (by linarith) (by linarith)) hdp)
  have b2 : (j + 6) / (j + 1) * ((2 * j + 7) / (j + 1) * dp)
      + (j + 6) / (j + 1) * ((2 * j + 3) / (j + 4) * dm) ≤ (j + 6) / (j + 1) * U := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hlad (div_nonneg (by linarith) (by linarith))
  have b3 : 5 / ((j + 1) * (j + 4)) * U + (j + 6) / (j + 1) * U ≤ 17 / 8 * U := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcoefbound hU0
  have hUX : 17 / 8 * U ≤ 17 / 8 * X := mul_le_mul_of_nonneg_left hU (by norm_num)
  have key : 5 / ((j + 1) * (j + 4)) * U + (j - 1) * ((2 * j + 7) / (j + 1)) / (j + 4) * dp
        + (j + 6) * ((2 * j + 3) / (j + 4)) / (j + 1) * dm
      = 5 / ((j + 1) * (j + 4)) * U + (j - 1) / (j + 4) * ((2 * j + 7) / (j + 1) * dp)
        + (j + 6) / (j + 1) * ((2 * j + 3) / (j + 4) * dm) := by ring
  rw [key]
  linarith [b1, b2, b3, hUX]

/-- The ladder (Bessel) bound at degree `2 i + 4`: the weighted raised and lowered masses are
dominated by the transpose mass. -/
private theorem exterior_ladder_tail (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    (2 * (2 * (i : ℝ) + 4) + 7) / (2 * (i : ℝ) + 4 + 1) * raisedMass u (2 * i + 4)
      + (2 * (2 * (i : ℝ) + 4) + 3) / (2 * (i : ℝ) + 4 + 4) * loweredMass u (2 * i + 4)
      ≤ transposeMass u (2 * i + 4) := by
  have hhmem : ∀ a, (∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
      • componentClass (2 * i + 4) u α) ∈ sphericalHarmonic 6 (2 * i + 2 + 2) := fun a =>
    Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (harmonicProj_mem 6 (2 * i + 4) _)
  have hB10 := sum_normSq_ge_steps (d := 6) (by norm_num) (2 * i + 2)
    (h := fun a => ∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
      • componentClass (2 * i + 4) u α) hhmem
  have hrais : ‖∑ a, degreeStep 6 (2 * i + 2 + 3) a
        (∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
          • componentClass (2 * i + 4) u α)‖ ^ 2 = raisedMass u (2 * i + 4) := by
    rw [← contractStep_eq_sum_degreeStep, raisedMass_eq u (2 * i + 4)]
  have hlow : ‖∑ a, degreeStep 6 (2 * i + 2 + 1) a
        (∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
          • componentClass (2 * i + 4) u α)‖ ^ 2 = loweredMass u (2 * i + 4) := by
    rw [← contractStep_eq_sum_degreeStep, loweredMass_eq u (2 * i + 3)]
  have htr : (∑ a, ‖∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
        • componentClass (2 * i + 4) u α‖ ^ 2) = transposeMass u (2 * i + 4) := by
    rw [transposeMass_eq u hs (EuclideanSpace.basisFun (Fin 7) ℝ) (2 * i + 4)]
    simp only [EuclideanSpace.basisFun_apply]
  rw [hrais, hlow, htr] at hB10
  convert hB10 using 2
  · push_cast; ring
  · push_cast; ring

/-- **II.B.3 (E.PD).** The contraction cost bound at every degree `2 i + 4`. -/
theorem exterior_product_estimate_ct_tail (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    contractionCost u (2 * i + 4) ≤ 17 / 8 * x 0 * degreeMass u (2 * i + 4) := by
  have hj : (4 : ℝ) ≤ 2 * (i : ℝ) + 4 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  have hdp : (0 : ℝ) ≤ raisedMass u (2 * i + 4) := by rw [raisedMass]; positivity
  have hdm : (0 : ℝ) ≤ loweredMass u (2 * i + 4) := by rw [loweredMass]; split_ifs <;> positivity
  have hsc := contractionCost_tail_scalar hj hdp hdm (exterior_ladder_tail hs i)
    (transposeMass_le hF hs (2 * i + 4))
  have hcost : contractionCost u (2 * i + 4)
      = 5 / ((2 * (i : ℝ) + 4 + 1) * (2 * (i : ℝ) + 4 + 4)) * transposeMass u (2 * i + 4)
        + (2 * (i : ℝ) + 4 - 1) * ((2 * (2 * (i : ℝ) + 4) + 7) / (2 * (i : ℝ) + 4 + 1))
            / (2 * (i : ℝ) + 4 + 4) * raisedMass u (2 * i + 4)
        + (2 * (i : ℝ) + 4 + 6) * ((2 * (2 * (i : ℝ) + 4) + 3) / (2 * (i : ℝ) + 4 + 4))
            / (2 * (i : ℝ) + 4 + 1) * loweredMass u (2 * i + 4) := by
    rw [contractionCost]; push_cast; ring
  rw [hcost, show (17 : ℝ) / 8 * x 0 * degreeMass u (2 * i + 4)
      = 17 / 8 * (x 0 * degreeMass u (2 * i + 4)) from by ring]
  exact hsc

/-- **D1 (E.Q / E.PE), generic degree.** The degree-`l+1` balance of the raised and lowered
exterior and contraction masses, and the weighted ladder identity (E.PE). -/
theorem degree_balance_succ (hs : 0 < firstHarmonicMass u) (l : ℕ) :
    raisedWedge u (l + 1) + raisedMass u (l + 1) + loweredWedge u (l + 1) + loweredMass u (l + 1)
        = degreeMass u (l + 1) - weightedMass u (l + 1)
      ∧ (2 * ((l + 1 : ℕ) : ℝ) + 7) / ((l + 1 : ℕ) + 1) * raisedWedge u (l + 1)
          + (2 * ((l + 1 : ℕ) : ℝ) + 3) / ((l + 1 : ℕ) + 4) * loweredWedge u (l + 1)
        = (2 + 20 / nuDegree (l + 1)) * degreeMass u (l + 1)
          - (2 + 2.5 / nuDegree (l + 1)) * weightedMass u (l + 1) - contractionCost u (l + 1) := by
  have hmem : ∀ α, componentClass (l + 1) u α ∈ sphericalHarmonic 6 (l + 1) :=
    fun α => harmonicProj_mem 6 (l + 1) _
  have hF1 := tensorStep_ladder (d := 6) l (normalizedHarmonic u) hmem
  rw [sum_normSq_adjoint_eq_seven u hs, ← degreeMass_eq] at hF1
  push_cast at hF1
  have hadd := tensorStep_add_eq (d := 6) l (normalizedHarmonic u) hmem
  have hwm := weightedMass_eq u (l + 1)
  have hF2 : (∑ β, ∑ α,
          ‖tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
        + ∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2
      = degreeMass u (l + 1) - weightedMass u (l + 1) := by rw [hadd]; linarith [hwm]
  have hlm := loweredMass_eq u l
  have hrm : raisedMass u (l + 1)
      = ‖contractStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u)‖ ^ 2 :=
    raisedMass_eq u (l + 1)
  have htm : transposeMass u (l + 1)
      = ∑ a, ‖∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
          • componentClass (l + 1) u α‖ ^ 2 := by
    rw [transposeMass_eq u hs (EuclideanSpace.basisFun (Fin 7) ℝ) (l + 1)]
    simp only [EuclideanSpace.basisFun_apply]
  have hF3 : raisedMass u (l + 1) + loweredMass u (l + 1)
      = (∑ β, ∑ α, ⟪tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α,
            tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫)
        + ∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α,
            tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫ := by
    rw [hrm, hlm]; exact contractStep_normSq_add (d := 6) l (normalizedHarmonic u) hmem
  have hF4 := contractStep_vector_ladder (d := 6) l (normalizedHarmonic u) hmem
  push_cast at hF4
  rw [← hrm] at hF4
  simp only [← hlm] at hF4
  rw [← htm] at hF4
  have hWp : raisedWedge u (l + 1)
      = (∑ β, ∑ α,
          ‖tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
        - ∑ β, ∑ α, ⟪tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α,
            tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫ := by
    have hA6 := sum_inner_wedge
      (fun β α => tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α)
      (fun β α => tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α)
    simp only [real_inner_self_eq_norm_sq] at hA6
    change (∑ p, ‖wedgeStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) p‖ ^ 2) = _
    simp only [wedgeStep]
    rw [hA6]
  have hWm : loweredWedge u (l + 1)
      = (∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
        - ∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α,
            tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫ := by
    have hA6 := sum_inner_wedge
      (fun β α => tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α)
      (fun β α => tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α)
    simp only [real_inner_self_eq_norm_sq] at hA6
    change (∑ p, ‖wedgeStep l (normalizedHarmonic u) (componentClass (l + 1) u) p‖ ^ 2) = _
    simp only [wedgeStep]
    rw [hA6]
  refine ⟨by linarith [hWp, hWm, hF2, hF3], ?_⟩
  have h2 : ((l : ℝ) + 2) ≠ 0 := by positivity
  have h5 : ((l : ℝ) + 5) ≠ 0 := by positivity
  have h7 : (2 * (l : ℝ) + 7) ≠ 0 := by positivity
  have h14 : (4 * (l : ℝ) + 14) ≠ 0 := by positivity
  have hTpv : (∑ β, ∑ α,
        ‖tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
      = (7 * degreeMass u (l + 1)
          + (2 * (l : ℝ) + 5) * (degreeMass u (l + 1) - weightedMass u (l + 1)))
          / (4 * (l : ℝ) + 14) := by
    rw [eq_div_iff h14]; linear_combination hF1 + (2 * (l : ℝ) + 5) * hF2
  have hXmv : (∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α,
          tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫)
      = (2 * loweredMass u (l + 1) - transposeMass u (l + 1)
          + (2 * (l : ℝ) + 9) * raisedMass u (l + 1)) / (2 * (l : ℝ) + 7) := by
    rw [eq_div_iff h7]; linear_combination -hF4
  have hTmv : (∑ β, ∑ α,
        ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
      = (degreeMass u (l + 1) - weightedMass u (l + 1))
        - (7 * degreeMass u (l + 1)
            + (2 * (l : ℝ) + 5) * (degreeMass u (l + 1) - weightedMass u (l + 1)))
          / (4 * (l : ℝ) + 14) := by linear_combination hF2 - hTpv
  have hXpv : (∑ β, ∑ α, ⟪tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) β α,
          tensorStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫)
      = (raisedMass u (l + 1) + loweredMass u (l + 1))
        - (2 * loweredMass u (l + 1) - transposeMass u (l + 1)
            + (2 * (l : ℝ) + 9) * raisedMass u (l + 1)) / (2 * (l : ℝ) + 7) := by
    linear_combination -hF3 - hXmv
  rw [hWp, hWm, hTpv, hTmv, hXpv, hXmv, contractionCost, nuDegree]
  push_cast
  field_simp
  ring

end HarmonicMap
