module

public import HarmonicMap.Defs.SixSphereMoments
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Sphere.Isometry

/-!
# The singular frame of a link  (`main.tex` II.B.5, lines 3453-3466)

For a singular frame `e` of the first-harmonic matrix `A` with eigenvalues `x`, the normalized
first harmonic `V = Aξ/√s` is an isometry up to the diagonal weights `x`: its Gram matrix on the
frame is `diag x`, its length is the paper's `φ(ξ) = (∑ xᵢ ξᵢ²)^{1/2}`, and the three largest
eigenvalues are positive once the spread is below `1.51`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- **Frame facts**. In a singular frame `e` with eigenvalues `x` and `s = ‖Π₁u‖² > 0`, the
normalized first harmonic `V` satisfies: `xᵢ ≥ 0`; `∑ xᵢ = 7`; `⟨V eᵢ, V eⱼ⟩ = xᵢ δᵢⱼ`;
`|V ξ| = φ(e.repr ξ)` for the length `φ`; and `|Vᵀ V ξ|² = ∑ xᵢ² ⟨eᵢ, ξ⟩²`. -/
theorem frame_facts (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
    (∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫
      = if i = j then x i else 0) ∧
    (∀ ξ, ‖normalizedHarmonic u ξ‖ = firstLength x (e.repr ξ)) ∧
    (∀ ξ, ‖(normalizedHarmonic u).adjoint (normalizedHarmonic u ξ)‖ ^ 2
      = ∑ i, x i ^ 2 * ⟪e i, ξ⟫ ^ 2) := by
  set s := firstHarmonicMass u with hsdef
  set V := normalizedHarmonic u with hVdef
  have hsqrt : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hs.le]
  have hVe : ∀ i, V (e i) = (√s)⁻¹ • firstHarmonic u (e i) := fun i => by
    rw [hVdef, normalizedHarmonic]; rfl
  -- inner formula
  have hinner : ∀ i j, ⟪V (e i), V (e j)⟫ = if i = j then x i else 0 := by
    intro i j
    rw [hVe i, hVe j, real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i j,
      ← mul_assoc, hsqrt]
    split_ifs with h
    · rw [← hsdef]; field_simp
    · ring
  have hdiag : ∀ i, ⟪V (e i), V (e i)⟫ = x i := fun i => by rw [hinner i i]; simp
  -- xᵢ ≥ 0
  have hxnn : ∀ i, 0 ≤ x i := by
    intro i; rw [← hdiag i, real_inner_self_eq_norm_sq]; positivity
  -- `V ξ = ∑ ⟨eᵢ, ξ⟩ • V eᵢ`
  have hrep : ∀ ξ : 𝔼 6, V ξ = ∑ i, ⟪e i, ξ⟫ • V (e i) := by
    intro ξ
    conv_lhs => rw [← e.sum_repr ξ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, e.repr_apply_apply]
  -- |V ξ|² = ∑ xᵢ ⟨eᵢ, ξ⟩²
  have hnormsq : ∀ ξ : 𝔼 6, ‖V ξ‖ ^ 2 = ∑ i, x i * ⟪e i, ξ⟫ ^ 2 := by
    intro ξ
    rw [← real_inner_self_eq_norm_sq, hrep ξ, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, hinner, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    ring
  refine ⟨hxnn, ?_, hinner, ?_, ?_⟩
  · -- ∑ xᵢ = 7
    have hV1 : ∫ ξ, ‖V ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have heach : ∀ ξ : sphere (0 : 𝔼 6) 1,
          ‖V (ξ : 𝔼 6)‖ ^ 2 = s⁻¹ * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 := by
        intro ξ
        rw [hVdef, normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv,
          Real.sq_sqrt (by positivity)]
      rw [integral_congr_ae (Filter.Eventually.of_forall heach), integral_const_mul,
        ← firstHarmonicMass, ← hsdef, inv_mul_cancel₀ hs.ne']
    have hsum : ∑ i, ‖V (e i)‖ ^ 2 = 7 := by
      have h := integral_normSq_clm V e
      rw [hV1, eq_div_iff (by norm_num : ((6 : ℕ) : ℝ) + 1 ≠ 0), one_mul] at h
      rw [← h]; norm_num
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hdiag i, real_inner_self_eq_norm_sq]
  · -- |V ξ| = φ(e.repr ξ)
    intro ξ
    rw [firstLength, show (∑ i, x i * (e.repr ξ) i ^ 2) = ∑ i, x i * ⟪e i, ξ⟫ ^ 2 from
      Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply], ← hnormsq ξ,
      Real.sqrt_sq (norm_nonneg _)]
  · -- |Vᵀ V ξ|² = ∑ xᵢ² ⟨eᵢ, ξ⟩²
    intro ξ
    rw [← e.sum_sq_inner_right (V.adjoint (V ξ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hrep ξ, inner_sum]
    simp only [real_inner_smul_right, hinner, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j]
    simp only [Finset.mem_univ, ite_true]
    ring

/-- **Three positive axes**. If the eigenvalues are nonnegative, antitone, sum to `7`
and have spread at most `1.51`, then the three largest are positive. -/
theorem axis_pos_of_spread_le (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hanti : Antitone x) (hd : spread x ≤ 1.51) : 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  have hpos2 : 0 < x 2 := by
    by_contra h
    rw [not_lt] at h
    have h2 : x 2 = 0 := le_antisymm h (hx 2)
    have h3 : x 3 = 0 := le_antisymm (le_trans (hanti (show (2 : Fin 7) ≤ 3 by decide)) h2.le)
        (hx 3)
    have h4 : x 4 = 0 := le_antisymm (le_trans (hanti (show (2 : Fin 7) ≤ 4 by decide)) h2.le)
        (hx 4)
    have h5 : x 5 = 0 := le_antisymm (le_trans (hanti (show (2 : Fin 7) ≤ 5 by decide)) h2.le)
        (hx 5)
    have h6 : x 6 = 0 := le_antisymm (le_trans (hanti (show (2 : Fin 7) ≤ 6 by decide)) h2.le)
        (hx 6)
    rw [Fin.sum_univ_seven] at hsum
    rw [spread, Fin.sum_univ_seven, show (1.51 : ℝ) = 151 / 100 by norm_num,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 7)] at hd
    rw [h2, h3, h4, h5, h6] at hsum hd
    nlinarith [sq_nonneg (x 0 - x 1), hd, hsum]
  exact ⟨lt_of_lt_of_le hpos2 (hanti (show (0 : Fin 7) ≤ 2 by decide)),
    lt_of_lt_of_le hpos2 (hanti (show (1 : Fin 7) ≤ 2 by decide)), hpos2⟩

/-- **Length moments in the frame**. The length moments `μ, Γᵢ, χᵢ, Var` defined in standard
coordinates equal the frame-coordinate integrals of `|V ξ|`, and mixed frame moments vanish. -/
theorem length_moments (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    lengthMean x = ∫ ξ, ‖normalizedHarmonic u ξ‖ ∂(sphereMeasure (𝔼 6)) ∧
    (∀ i, lengthGamma x i
      = 7 * ∫ ξ, ⟪e i, ξ⟫ ^ 2 / ‖normalizedHarmonic u ξ‖ ∂(sphereMeasure (𝔼 6))) ∧
    (∀ i, lengthChi x i
      = 7 * ∫ ξ, ⟪e i, ξ⟫ ^ 2 / ‖normalizedHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
    (∀ r, lengthVariance x r
      = (∫ ξ, ((‖normalizedHarmonic u ξ‖ - r) ^ 2) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - (∫ ξ, (‖normalizedHarmonic u ξ‖ - r) ^ 2 ∂(sphereMeasure (𝔼 6))) ^ 2) ∧
    (∀ i j, i ≠ j → ∀ hh : ℝ → ℝ,
      ∫ ξ, ⟪e i, ξ⟫ * ⟪e j, ξ⟫ * hh ‖normalizedHarmonic u ξ‖ ∂(sphereMeasure (𝔼 6)) = 0) := by
  obtain ⟨-, -, -, hVnorm, -⟩ := frame_facts hF hs
  set V := normalizedHarmonic u with hVdef
  set σ := sphereMeasure (𝔼 6) with hσ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- lengthMean
    have e1 : (∫ ξ, ‖V (ξ : 𝔼 6)‖ ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => firstLength x η) (e.repr (ξ : 𝔼 6)) ∂σ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => hVnorm (ξ : 𝔼 6))
    rw [lengthMean, e1, sphere_integral_comp_isometry e.repr (fun η : 𝔼 6 => firstLength x η)]
  · -- lengthGamma
    intro i
    have e1 : (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => η i ^ 2 / firstLength x η) (e.repr (ξ : 𝔼 6)) ∂σ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖
        = (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6))
      rw [hVnorm (ξ : 𝔼 6), e.repr_apply_apply]
    rw [lengthGamma, e1, sphere_integral_comp_isometry e.repr
      (fun η : 𝔼 6 => η i ^ 2 / firstLength x η)]
  · -- lengthChi
    intro i
    have e1 : (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2 ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => η i ^ 2 / firstLength x η ^ 2) (e.repr (ξ : 𝔼 6)) ∂σ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2
        = (e.repr (ξ : 𝔼 6)) i ^ 2 / firstLength x (e.repr (ξ : 𝔼 6)) ^ 2
      rw [hVnorm (ξ : 𝔼 6), e.repr_apply_apply]
    rw [lengthChi, e1, sphere_integral_comp_isometry e.repr
      (fun η : 𝔼 6 => η i ^ 2 / firstLength x η ^ 2)]
  · -- lengthVariance
    intro r
    have e1 : (∫ ξ, ((‖V (ξ : 𝔼 6)‖ - r) ^ 2) ^ 2 ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => ((firstLength x η - r) ^ 2) ^ 2) (e.repr (ξ : 𝔼 6)) ∂σ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change ((‖V (ξ : 𝔼 6)‖ - r) ^ 2) ^ 2 = ((firstLength x (e.repr (ξ : 𝔼 6)) - r) ^ 2) ^ 2
      rw [hVnorm (ξ : 𝔼 6)]
    have e2 : (∫ ξ, (‖V (ξ : 𝔼 6)‖ - r) ^ 2 ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => (firstLength x η - r) ^ 2) (e.repr (ξ : 𝔼 6)) ∂σ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change (‖V (ξ : 𝔼 6)‖ - r) ^ 2 = (firstLength x (e.repr (ξ : 𝔼 6)) - r) ^ 2
      rw [hVnorm (ξ : 𝔼 6)]
    rw [lengthVariance, e1, e2,
      sphere_integral_comp_isometry e.repr (fun η : 𝔼 6 => ((firstLength x η - r) ^ 2) ^ 2),
      sphere_integral_comp_isometry e.repr (fun η : 𝔼 6 => (firstLength x η - r) ^ 2)]
  · -- mixed moments vanish
    intro i j hij hh
    have e1 : (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ * hh ‖V (ξ : 𝔼 6)‖ ∂σ)
        = ∫ ξ, (fun η : 𝔼 6 => η i * η j * hh (firstLength x η)) (e.repr (ξ : 𝔼 6)) ∂σ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ * hh ‖V (ξ : 𝔼 6)‖
        = (e.repr (ξ : 𝔼 6)) i * (e.repr (ξ : 𝔼 6)) j * hh (firstLength x (e.repr (ξ : 𝔼 6)))
      rw [hVnorm (ξ : 𝔼 6), e.repr_apply_apply, e.repr_apply_apply]
    rw [e1, sphere_integral_comp_isometry e.repr
      (fun η : 𝔼 6 => η i * η j * hh (firstLength x η))]
    refine sphere_integral_eq_zero_of_flip (f := fun y : 𝔼 6 => y i * y j * hh (firstLength x y))
      i fun p q hqi hql => ?_
    have hfl : firstLength x q = firstLength x p := by
      rw [firstLength, firstLength]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst hl; rw [hqi]; ring
      · rw [hql l hl]
    change q i * q j * hh (firstLength x q) = -(p i * p j * hh (firstLength x p))
    rw [hfl, hql j (Ne.symm hij), hqi]; ring

end HarmonicMap
