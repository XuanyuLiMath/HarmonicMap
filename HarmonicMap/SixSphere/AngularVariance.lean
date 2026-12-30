module

public import HarmonicMap.SixSphere.AngularFrame
public import HarmonicMap.SixSphere.AngularLength
public import HarmonicMap.Sphere.AxisIntegrals
public import HarmonicMap.Sphere.AxisInequalities
public import HarmonicMap.Defs.SixSphereExterior

/-!
# The angular defect and its variance bound

The two facts on the angular defect that give the first estimate of (E.ID):

* `angularDefect_eq`: the pairwise form `ℐ = (1/98) ∑ x_i x_j (x_i - x_j)(χ_j - χ_i)`
  of the angular defect `ℐ = d - ∫ |dφ|²`, and its nonnegativity.
* `variance_le_defect`: the weighted variance of the inverse length moments is
  controlled by the defect, `∑ (x_i/7)(Γ_i⁻¹ - ḡ)² ≤ c ℐ` whenever `ν_ij ≤ 18 c (Γ_i Γ_j)²`.

See `main.tex` lines 3336–3348 (E.IA) and 3371–3382.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Each coordinate quotient `x_i ξ_i² / φ²` lies in `[0,1]` on the sphere. -/
theorem coord_quotient_le_one (hx : ∀ i, 0 ≤ x i) (i : Fin 7) (ξ : 𝔼 6) :
    x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x ξ ^ 2) ≤ 1 ∧
    0 ≤ x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x ξ ^ 2) := by
  have hnn : 0 ≤ x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x ξ ^ 2) :=
    mul_nonneg (hx i) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨?_, hnn⟩
  by_cases hφ : firstLength x ξ = 0
  · rw [hφ]; simp
  · have hpos : (0 : ℝ) < firstLength x ξ ^ 2 := by positivity
    have hsq : firstLength x ξ ^ 2 = ∑ j, x j * (ξ : 𝔼 6) j ^ 2 := by
      rw [firstLength, Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (sq_nonneg _))]
    rw [mul_div_assoc', div_le_one hpos, hsq]
    exact Finset.single_le_sum (f := fun j => x j * (ξ : 𝔼 6) j ^ 2)
      (fun j _ => mul_nonneg (hx j) (sq_nonneg _)) (Finset.mem_univ i)

/-- Measurability of `ξ_i² / φ²` on the sphere subtype. -/
theorem measurable_coord_div_sq (i : Fin 7) :
    Measurable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2) := by
  have hnum : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2) :=
    (((EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ).continuous).comp continuous_subtype_val).pow 2
  have hfl : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6)) := by
    unfold firstLength
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      continuous_const.mul
        ((((EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ).continuous).comp continuous_subtype_val).pow 2))
  exact hnum.measurable.div (hfl.pow 2).measurable

/-- The sum `∑ x_i χ_i = 7`: the angular length has `∑ x_i ξ_i² = φ²`. -/
theorem sum_x_mul_lengthChi (hx : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) :
    ∑ i, x i * lengthChi x i = 7 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hint : ∀ i, Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2)) σ := by
    intro i
    refine Integrable.mono' (integrable_const 1)
      ((measurable_coord_div_sq i).const_mul (x i)).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (coord_quotient_le_one hx i ξ).2]
    exact (coord_quotient_le_one hx i ξ).1
  have hstep : ∑ i, x i * lengthChi x i
      = 7 * ∫ ξ, ∑ i, x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2) ∂σ := by
    rw [integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lengthChi, mul_left_comm, ← integral_const_mul]
  rw [hstep]
  have hae : (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2))
      =ᵐ[σ] fun _ => 1 := by
    filter_upwards [ae_firstLength_ne_zero hx hx0] with ξ hξ
    have hsq : firstLength x (ξ : 𝔼 6) ^ 2 = ∑ j, x j * (ξ : 𝔼 6) j ^ 2 := by
      rw [firstLength, Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (sq_nonneg _))]
    have hφ2 : (0 : ℝ) < firstLength x (ξ : 𝔼 6) ^ 2 := by positivity
    rw [show (∑ i, x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2))
        = (∑ i, x i * (ξ : 𝔼 6) i ^ 2) / firstLength x (ξ : 𝔼 6) ^ 2 from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]]
    rw [← hsq, div_self (ne_of_gt hφ2)]
  rw [integral_congr_ae hae, integral_const]
  simp

/-- `∫ |dφ|² = (1/7) ∑ x_i² χ_i - 1` for the normalized first harmonic (`main.tex` line 3337). -/
theorem integral_gradNormSq_length (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = (1 / 7) * (∑ i, x i ^ 2 * lengthChi x i) - 1 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  set V := normalizedHarmonic u with hV
  obtain ⟨hxnn, hsum7, hinner, hVnorm, hadj⟩ := frame_facts hF hs
  obtain ⟨-, -, hchiform, -, -⟩ := length_moments hF hs
  have hVsq : ∀ ξ : 𝔼 6, ‖V ξ‖ ^ 2 = ∑ j, x j * ⟪e j, ξ⟫ ^ 2 := fun ξ => by
    rw [hVnorm ξ, firstLength,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hxnn j) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun j _ => by rw [e.repr_apply_apply]
  have hfb : ∀ (i : Fin 7) (ξ : 𝔼 6),
      x i * (⟪e i, ξ⟫ ^ 2 / ‖V ξ‖ ^ 2) ≤ 1 ∧ 0 ≤ x i * (⟪e i, ξ⟫ ^ 2 / ‖V ξ‖ ^ 2) := by
    intro i ξ
    have hnn : 0 ≤ x i * (⟪e i, ξ⟫ ^ 2 / ‖V ξ‖ ^ 2) :=
      mul_nonneg (hxnn i) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨?_, hnn⟩
    by_cases hφ : ‖V ξ‖ = 0
    · rw [hφ]; simp
    · have hpos : (0 : ℝ) < ‖V ξ‖ ^ 2 := by positivity
      rw [mul_div_assoc', div_le_one hpos, hVsq ξ]
      exact Finset.single_le_sum (f := fun j => x j * ⟪e j, ξ⟫ ^ 2)
        (fun j _ => mul_nonneg (hxnn j) (sq_nonneg _)) (Finset.mem_univ i)
  have hmeas : ∀ i : Fin 7, Measurable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2) := by
    intro i
    have hnum : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪e i, (ξ : 𝔼 6)⟫ ^ 2) :=
      ((continuous_const.inner continuous_subtype_val).pow 2)
    have hden : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ‖V (ξ : 𝔼 6)‖ ^ 2) :=
      ((V.continuous.comp continuous_subtype_val).norm.pow 2)
    exact hnum.measurable.div hden.measurable
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      gradNormSq (homExt fun η => ‖V η‖) (ξ : 𝔼 6)
        = ‖V.adjoint (V (ξ : 𝔼 6))‖ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2 - ‖V (ξ : 𝔼 6)‖ ^ 2 :=
    fun ξ => gradNormSq_homExt_norm_clm V ξ.2
  have hgrad_int : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun η => ‖V η‖) (ξ : 𝔼 6)) σ :=
    integrable_gradNormSq_homExt_norm_clm V
  have hnorm2_int : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖V (ξ : 𝔼 6)‖ ^ 2) σ :=
    integrable_sphere_of_continuous 6 _ ((V.continuous.comp continuous_subtype_val).norm.pow 2)
  have h1_int : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖V.adjoint (V (ξ : 𝔼 6))‖ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2) σ :=
    (hgrad_int.add hnorm2_int).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [Pi.add_apply]; rw [hpt ξ]; ring)
  have hsplit : ∫ ξ, gradNormSq (homExt fun η => ‖V η‖) (ξ : 𝔼 6) ∂σ
      = (∫ ξ, ‖V.adjoint (V (ξ : 𝔼 6))‖ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2 ∂σ)
        - ∫ ξ, ‖V (ξ : 𝔼 6)‖ ^ 2 ∂σ := by
    rw [← integral_sub h1_int hnorm2_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => hpt ξ)
  have hV1 : ∫ ξ, ‖V (ξ : 𝔼 6)‖ ^ 2 ∂σ = 1 := by
    rw [integral_normSq_clm V e]
    have hsum : ∑ i, ‖V (e i)‖ ^ 2 = 7 := by
      rw [← hsum7]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := hinner i i; simp only [↓reduceIte] at h
      rw [← real_inner_self_eq_norm_sq]; exact h
    rw [hsum]; norm_num
  have hint_term : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      x i ^ 2 * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)) σ := by
    intro i
    refine Integrable.mono' (integrable_const (x i))
        ((hmeas i).const_mul (x i ^ 2)).aestronglyMeasurable ?_
    filter_upwards with ξ
    have hb := hfb i (ξ : 𝔼 6)
    rw [Real.norm_eq_abs, abs_of_nonneg
        (by positivity : 0 ≤ x i ^ 2 * (⟪e i, (ξ:𝔼 6)⟫^2/‖V (ξ:𝔼 6)‖^2))]
    rcases eq_or_lt_of_le (hxnn i) with hx0 | hx0
    · rw [← hx0]; simp
    · have : x i ^ 2 * (⟪e i, (ξ:𝔼 6)⟫^2/‖V (ξ:𝔼 6)‖^2)
          = x i * (x i * (⟪e i, (ξ:𝔼 6)⟫^2/‖V (ξ:𝔼 6)‖^2)) := by ring
      rw [this]
      calc x i * (x i * (⟪e i, (ξ:𝔼 6)⟫^2/‖V (ξ:𝔼 6)‖^2)) ≤ x i * 1 :=
            mul_le_mul_of_nonneg_left hb.1 (hxnn i)
        _ = x i := mul_one _
  have hh1 : ∫ ξ, ‖V.adjoint (V (ξ : 𝔼 6))‖ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2 ∂σ
      = (1 / 7) * ∑ i, x i ^ 2 * lengthChi x i := by
    have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖V.adjoint (V (ξ : 𝔼 6))‖ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          ∑ i, x i ^ 2 * (⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖V (ξ : 𝔼 6)‖ ^ 2) := by
      funext ξ
      rw [hadj (ξ : 𝔼 6), Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]
    rw [hae, integral_finsetSum _ (fun i _ => hint_term i)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hchiform i]
    ring
  rw [hsplit, hh1, hV1]

/-- Weighted variance as half the mean pairwise squared difference. -/
theorem variance_pairwise {ι : Type*} [Fintype ι] (p a : ι → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * (a i - ∑ j, p j * a j) ^ 2
      = (1 / 2) * ∑ i, ∑ j, p i * p j * (a i - a j) ^ 2 := by
  set m := ∑ j, p j * a j with hm
  have hL : ∑ i, p i * (a i - m) ^ 2 = (∑ i, p i * a i ^ 2) - m ^ 2 := by
    have e : ∀ i, p i * (a i - m) ^ 2 = p i * a i ^ 2 - 2 * m * (p i * a i) + m ^ 2 * p i :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_one, show (∑ i, p i * a i) = m from hm.symm]
    ring
  have hD : ∑ i, ∑ j, p i * p j * (a i - a j) ^ 2 = 2 * (∑ i, p i * a i ^ 2) - 2 * m ^ 2 := by
    have expand : ∑ i, ∑ j, p i * p j * (a i - a j) ^ 2
        = ∑ i, ∑ j, (p i * a i ^ 2 * p j - 2 * (p i * a i) * (p j * a j) + p i * (p j * a j ^ 2)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hX : ∑ i, ∑ j, p i * a i ^ 2 * p j = (∑ i, p i * a i ^ 2) * 1 := by
      rw [← Finset.sum_mul_sum, hp]
    have hY : ∑ i, ∑ j, 2 * (p i * a i) * (p j * a j) = 2 * m ^ 2 := by
      rw [← Finset.sum_mul_sum, ← Finset.mul_sum, show (∑ i, p i * a i) = m from hm.symm]
      ring
    have hZ : ∑ i, ∑ j, p i * (p j * a j ^ 2) = 1 * (∑ i, p i * a i ^ 2) := by
      rw [← Finset.sum_mul_sum, hp]
    rw [expand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hX, hY, hZ]; ring
  rw [hL, hD]; ring

/-- The angular defect `ℐ = d - ∫ |dφ|²` has the pairwise form
`ℐ = (1/98) ∑_{i,j} x_i x_j (x_i - x_j)(χ_j - χ_i)`, and is nonnegative. -/
theorem angularDefect_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.51) :
    angularDefect u x
        = (1 / 98) * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i)) ∧
      0 ≤ angularDefect u x := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, -, -⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have hgrad := integral_gradNormSq_length hF hs
  have hχ7 := sum_x_mul_lengthChi hxnn hp0
  have hAD : angularDefect u x = spread x - ((1 / 7) * (∑ i, x i ^ 2 * lengthChi x i) - 1) := by
    rw [angularDefect, hgrad]
  have hdouble : ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i))
      = 2 * (∑ i, x i ^ 2) * (∑ i, x i * lengthChi x i)
        - 2 * (∑ i, x i) * (∑ i, x i ^ 2 * lengthChi x i) := by
    simp only [Fin.sum_univ_seven]
    ring
  have hsp : 7 * spread x = (∑ i, x i ^ 2) - 7 := by
    rw [spread]
    have hexp : ∑ i, (x i - 1) ^ 2 = (∑ i, x i ^ 2) - 2 * (∑ i, x i) + 7 := by
      simp only [Fin.sum_univ_seven]; ring
    rw [hexp, hsum7]; ring
  refine ⟨?_, ?_⟩
  · rw [hAD, hdouble, hsum7, hχ7]
    linear_combination (1 / 7) * hsp
  · rw [hAD]
    have hnn : 0 ≤ ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i)) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      rcases eq_or_ne i j with hij | hij
      · subst hij; simp
      · by_cases hxi : 0 < x i
        · by_cases hxj : 0 < x j
          · exact mul_nonneg (mul_nonneg hxi.le hxj.le)
              (lengthGamma_lengthChi_pair hxnn hij hxi hxj).1
          · rw [le_antisymm (not_lt.mp hxj) (hxnn j)]; simp
        · rw [le_antisymm (not_lt.mp hxi) (hxnn i)]; simp
    have hID : spread x - ((1 / 7) * (∑ i, x i ^ 2 * lengthChi x i) - 1)
        = (1 / 98) * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i)) := by
      rw [hdouble, hsum7, hχ7]; linear_combination (1 / 7) * hsp
    rw [hID]; positivity

/-- Scalar inequality behind the termwise comparison of (E.ID). -/
theorem gamma_ratio_bound {xi xj gi gj ν D cc : ℝ} (hxi : 0 < xi) (hxj : 0 < xj)
    (hgi : 0 < gi) (hgj : 0 < gj) (hD : 0 ≤ D)
    (hΓ : (gi - gj) ^ 2 ≤ ν / 18 * D) (hν : ν ≤ 18 * cc * (gi * gj) ^ 2) :
    xi * xj * (gi⁻¹ - gj⁻¹) ^ 2 ≤ cc * (xi * xj * D) := by
  have hg2 : 0 < (gi * gj) ^ 2 := by positivity
  have hinv : (gi⁻¹ - gj⁻¹) ^ 2 * (gi * gj) ^ 2 = (gi - gj) ^ 2 := by
    field_simp; ring
  have step1 : (gi - gj) ^ 2 ≤ cc * (gi * gj) ^ 2 * D :=
    le_trans hΓ (by apply mul_le_mul_of_nonneg_right _ hD; linarith [hν])
  have step2 : (gi⁻¹ - gj⁻¹) ^ 2 ≤ cc * D := by
    have h2 : (gi⁻¹ - gj⁻¹) ^ 2 * (gi * gj) ^ 2 ≤ (cc * D) * (gi * gj) ^ 2 := by
      rw [hinv, show (cc * D) * (gi * gj) ^ 2 = cc * (gi * gj) ^ 2 * D from by ring]; exact step1
    exact le_of_mul_le_mul_right h2 hg2
  calc xi * xj * (gi⁻¹ - gj⁻¹) ^ 2 ≤ xi * xj * (cc * D) :=
        mul_le_mul_of_nonneg_left step2 (by positivity)
    _ = cc * (xi * xj * D) := by ring

/-- The weighted variance of the inverse length moments is controlled by the defect:
`∑ (x_i/7) (Γ_i⁻¹ - ḡ)² ≤ c ℐ` when `ν_ij ≤ 18 c (Γ_i Γ_j)²`. -/
theorem variance_le_defect (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hd : spread x ≤ 1.51) {c : ℝ} (_hc : 0 ≤ c)
    (hnu : ∀ i j, i ≠ j → lengthNu x i j ≤ 18 * c * (lengthGamma x i * lengthGamma x j) ^ 2) :
    ∑ i, x i / 7 * ((lengthGamma x i)⁻¹ - ∑ j, x j / (7 * lengthGamma x j)) ^ 2
      ≤ c * angularDefect u x := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have hgamma_pos : ∀ i, 0 < lengthGamma x i :=
    fun i => (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
  have hID := (angularDefect_eq hF hs hd).1
  have hp1' : ∑ i, x i / 7 = 1 := by rw [← Finset.sum_div, hsum7]; norm_num
  have hvar : (∑ i, x i / 7 * ((lengthGamma x i)⁻¹ - ∑ j, x j / (7 * lengthGamma x j)) ^ 2)
      = (1 / 2) * ∑ i, ∑ j,
        (x i / 7) * (x j / 7) * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2 := by
    rw [show (∑ j, x j / (7 * lengthGamma x j)) = ∑ j, (x j / 7) * (lengthGamma x j)⁻¹ from
      Finset.sum_congr rfl fun j _ => by ring]
    exact variance_pairwise (fun i => x i / 7) (fun i => (lengthGamma x i)⁻¹) hp1'
  have hAeq : (∑ i, ∑ j, (x i / 7) * (x j / 7) * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2)
      = (1 / 49) * ∑ i, ∑ j, x i * x j * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have key : (∑ i, ∑ j, x i * x j * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2)
      ≤ c * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    by_cases hxi : 0 < x i
    · by_cases hxj : 0 < x j
      · rcases eq_or_ne i j with hij | hij
        · subst hij; simp
        · have hd6 := lengthGamma_lengthChi_pair hxnn hij hxi hxj
          exact gamma_ratio_bound hxi hxj (hgamma_pos i) (hgamma_pos j) hd6.1 hd6.2
            (hnu i j hij)
      · rw [le_antisymm (not_lt.mp hxj) (hxnn j)]; simp
    · rw [le_antisymm (not_lt.mp hxi) (hxnn i)]; simp
  rw [hvar, hAeq, hID]
  calc (1 / 2) * ((1 / 49) * ∑ i, ∑ j, x i * x j * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2)
      = (1 / 98) * ∑ i, ∑ j, x i * x j * ((lengthGamma x i)⁻¹ - (lengthGamma x j)⁻¹) ^ 2 := by ring
    _ ≤ (1 / 98) * (c * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i))) :=
        mul_le_mul_of_nonneg_left key (by norm_num)
    _ = c * ((1 / 98) * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i))) := by
        ring

end HarmonicMap
