module

public import HarmonicMap.Sphere.AxisIntegrals
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments

/-!
# Integrability of inverse length moments and the tangent-line bound (`main.tex` II.B.5)

For `x_i ≥ 0`, `∑ x_i = 7`, with the three largest axes positive, the coordinate moments
`ξ_j²/φ²` and `ξ_j²/φ` of the length `φ = (∑ x_i ξ_i²)^{1/2}` are integrable over `S⁶`, by a
uniform regularized bound and Fatou's lemma. The axis integral `Γ_i = 7 ∫ ξ_i²/φ` is then positive
and satisfies the tangent-line lower bound `1 ≤ Γ_i² (7 + 2 x_i)/9` (`main.tex` lines 3382–3392).
-/

open MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- A continuous real function on the (compact) unit sphere is integrable for the probability
`sphereMeasure`. -/
private theorem integrable_sphere6 (f : sphere (0 : 𝔼 6) 1 → ℝ) (hf : Continuous f) :
    Integrable f (sphereMeasure (𝔼 6)) := by
  have : IsFiniteMeasureOnCompacts (sphereMeasure (𝔼 6)) :=
    (isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace).mp inferInstance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The coordinate map is continuous on the sphere. -/
private theorem continuous_coord (k : Fin 7) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) k) :=
  (EuclideanSpace.proj k).continuous.comp continuous_subtype_val

/-- The squared length `S = ∑ xₖ ξₖ²` is continuous on the sphere. -/
private theorem continuous_sumSq (x : Fin 7 → ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ k, x k * (ξ : 𝔼 6) k ^ 2) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_coord k).pow 2)

private theorem continuous_firstLength (x : Fin 7 → ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6)) := by
  simp only [firstLength]
  exact Real.continuous_sqrt.comp (continuous_sumSq x)

/-- `a / S ≤ 1 / y` from `y a ≤ S`, for `0 ≤ S`, `0 < y`. -/
private theorem div_le_inv_aux {a S y : ℝ} (hS : 0 ≤ S) (hy : 0 < y) (h : y * a ≤ S) :
    a / S ≤ 1 / y := by
  rcases hS.eq_or_lt with hS0 | hSpos
  · rw [← hS0, div_zero]; positivity
  · rw [div_le_div_iff₀ hSpos hy, one_mul]; nlinarith [h]

/-- `a / p ≤ a + a / p²` for `a, p ≥ 0` (with the junk value `a / 0 = 0`). -/
private theorem div_le_add_div_sq {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) :
    a / p ≤ a + a / p ^ 2 := by
  rcases hp.eq_or_lt with hp0 | hp0
  · rw [← hp0, div_zero]
    have h0 : a / (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, add_zero]; exact ha
  · have hp2 : (0 : ℝ) < p ^ 2 := by positivity
    have e : a + a / p ^ 2 - a / p = a * (p ^ 2 - p + 1) / p ^ 2 := by
      field_simp; ring
    have hnn : 0 ≤ a * (p ^ 2 - p + 1) / p ^ 2 :=
      div_nonneg (mul_nonneg ha (by nlinarith [sq_nonneg (p - 1)])) hp2.le
    linarith [e, hnn]

variable {x : Fin 7 → ℝ}

/-- **Uniform bound for the regularized inverse moment**. For three positive axes and
`x j = 0`, `∫ ξⱼ²/(S + c) ≤ 1/x₀ + 1/x₁ + 1/x₂` for every `c > 0`, where `S = ∑ xₖ ξₖ²`. The bound
is uniform in `c`, feeding the Fatou passage to the limit. -/
private theorem integral_regular_le (hx : ∀ k, 0 ≤ x k) (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    {j : Fin 7} (hxj : x j = 0) {c : ℝ} (hc : 0 < c) :
    ∫ ξ, (ξ : 𝔼 6) j ^ 2 / ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ∂(sphereMeasure (𝔼 6))
      ≤ 1 / x 0 + 1 / x 1 + 1 / x 2 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hji : ∀ i : Fin 7, 0 < x i → i ≠ j := fun i hi hij => by
    rw [hij, hxj] at hi; exact hi.ne' rfl
  have hScont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) :=
    (continuous_sumSq x).add continuous_const
  have hSpos : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c := by
    intro ξ
    have : (0 : ℝ) ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
    linarith
  have hSle : ∀ (ξ : sphere (0 : 𝔼 6) 1) (i : Fin 7),
      x i * (ξ : 𝔼 6) i ^ 2 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := fun ξ i =>
    Finset.single_le_sum (f := fun k => x k * (ξ : 𝔼 6) k ^ 2)
      (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) (Finset.mem_univ i)
  have hg : ContDiffOn ℝ ∞ (fun r : ℝ => r⁻¹) (Set.Ioi 0) :=
    contDiffOn_id.inv fun r hr => ne_of_gt hr
  have hg' : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r :=
    fun r hr => hasDerivAt_inv hr.ne'
  have hinvcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) := hScont.inv₀ fun ξ => (hSpos ξ).ne'
  have hinv2cont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) :=
    (hScont.pow 2).inv₀ fun ξ => pow_ne_zero 2 (hSpos ξ).ne'
  have hPint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
      * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) σ := fun i =>
    integrable_sphere6 _ (((continuous_coord i).pow 2).mul hinvcont)
  have hRint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
      * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) σ := fun i =>
    integrable_sphere6 _ ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
      hinv2cont)
  -- The rearranged rotation identity for each positive axis `i`.
  have key : ∀ i : Fin 7, i ≠ j →
      ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ
        = (∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ)
          + 2 * (x i * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ) := by
    intro i hij
    have hrot := integral_axis_rotation hx hij hg hg' hc
    have e1 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          = (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
            - (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := fun ξ => by ring
    have e2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (-(((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
          = -((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_sub (hPint i) (hPint j),
      integral_congr_ae (Filter.Eventually.of_forall e2), integral_neg] at hrot
    rw [hxj, sub_zero] at hrot
    linarith [hrot]
  have boundP : ∀ i : Fin 7, 0 < x i →
      ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ ≤ 1 / x i := by
    intro i hi
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (ξ : 𝔼 6) i ^ 2
        * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ≤ 1 / x i := by
      intro ξ
      rw [← div_eq_mul_inv, div_le_div_iff₀ (hSpos ξ) hi, one_mul]
      nlinarith [hSle ξ i, hc.le]
    calc ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ
        ≤ ∫ _, 1 / x i ∂σ := integral_mono (hPint i) (integrable_const _) hpt
      _ = 1 / x i := by rw [integral_const, probReal_univ, one_smul]
  have boundR :
      x 0 * (∫ ξ, (ξ : 𝔼 6) 0 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
        + x 1 * (∫ ξ, (ξ : 𝔼 6) 1 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
        + x 2 * (∫ ξ, (ξ : 𝔼 6) 2 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
      ≤ ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ := by
    have hcomb : x 0 * (∫ ξ, (ξ : 𝔼 6) 0 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
        + x 1 * (∫ ξ, (ξ : 𝔼 6) 1 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
        + x 2 * (∫ ξ, (ξ : 𝔼 6) 2 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂σ)
        = ∫ ξ, (x 0 * (ξ : 𝔼 6) 0 ^ 2 + x 1 * (ξ : 𝔼 6) 1 ^ 2 + x 2 * (ξ : 𝔼 6) 2 ^ 2)
            * ((ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) ∂σ := by
      have I0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => x 0 * ((ξ : 𝔼 6) 0 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)) σ := (hRint 0).const_mul (x 0)
      have I1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => x 1 * ((ξ : 𝔼 6) 1 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)) σ := (hRint 1).const_mul (x 1)
      have I2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => x 2 * ((ξ : 𝔼 6) 2 ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)) σ := (hRint 2).const_mul (x 2)
      have I01 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
            x 0 * ((ξ : 𝔼 6) 0 ^ 2 * (ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
          + x 1 * ((ξ : 𝔼 6) 1 ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)) σ := I0.add I1
      rw [← integral_const_mul (x 0), ← integral_const_mul (x 1), ← integral_const_mul (x 2),
        ← integral_add I0 I1, ← integral_add I01 I2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [hcomb]
    refine integral_mono ?_ (hPint j) fun ξ => ?_
    · exact integrable_sphere6 _
        ((((continuous_const.mul ((continuous_coord 0).pow 2)).add
          (continuous_const.mul ((continuous_coord 1).pow 2))).add
          (continuous_const.mul ((continuous_coord 2).pow 2))).mul
          (((continuous_coord j).pow 2).mul hinv2cont))
    · have hA : x 0 * (ξ : 𝔼 6) 0 ^ 2 + x 1 * (ξ : 𝔼 6) 1 ^ 2 + x 2 * (ξ : 𝔼 6) 2 ^ 2
          ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := by
        rw [Fin.sum_univ_seven]
        have := mul_nonneg (hx 3) (sq_nonneg ((ξ : 𝔼 6) 3))
        have := mul_nonneg (hx 4) (sq_nonneg ((ξ : 𝔼 6) 4))
        have := mul_nonneg (hx 5) (sq_nonneg ((ξ : 𝔼 6) 5))
        have := mul_nonneg (hx 6) (sq_nonneg ((ξ : 𝔼 6) 6))
        linarith
      have hBnn : 0 ≤ (ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ := by
        positivity
      have hDne : ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ≠ 0 := (hSpos ξ).ne'
      have hkey : ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹
          = ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := by
        rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
      have hstep : ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
          * ((ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
          = (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := by
        rw [show ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
              * ((ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
            = (ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
                * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) from by ring, hkey]
      calc (x 0 * (ξ : 𝔼 6) 0 ^ 2 + x 1 * (ξ : 𝔼 6) 1 ^ 2 + x 2 * (ξ : 𝔼 6) 2 ^ 2)
            * ((ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
          ≤ ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
            * ((ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ hBnn
            linarith [hA, hc.le]
        _ = (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := hstep
  rw [show (∫ ξ, (ξ : 𝔼 6) j ^ 2 / ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ∂σ)
      = ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂σ from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => div_eq_mul_inv _ _)]
  linarith [key 0 (hji 0 h0), key 1 (hji 1 h1), key 2 (hji 2 h2),
    boundP 0 h0, boundP 1 h1, boundP 2 h2, boundR]

/-- **Integrability of `ξⱼ²/φ²`**. For three positive axes, `ξⱼ²/φ²` is integrable over `S⁶`
for every axis `j`, where `φ = (∑ xₖ ξₖ²)^{1/2}`. For a positive axis this is a bounded function;
for a null axis it follows from the uniform regularized bound and Fatou's lemma. -/
theorem integrable_coordSq_div_firstLengthSq (hx : ∀ k, 0 ≤ x k)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2) (j : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hSnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have hFL2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      firstLength x (ξ : 𝔼 6) ^ 2 = ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => by rw [firstLength, Real.sq_sqrt (hSnn ξ)]
  -- Measurability of `ξⱼ²/S`.
  have hmeasS : Measurable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2)) :=
    (((continuous_coord j).pow 2).measurable).div (continuous_sumSq x).measurable
  have hnn : ∀ ξ : sphere (0 : 𝔼 6) 1,
      0 ≤ (ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2) :=
    fun ξ => div_nonneg (sq_nonneg _) (hSnn ξ)
  -- It suffices to show `ξⱼ²/S` is integrable, then transfer `S = φ²`.
  suffices hmain : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2)) σ by
    refine hmain.congr ?_
    filter_upwards with ξ
    rw [hFL2 ξ]
  rcases (hx j).eq_or_lt with hxj | hxj
  · -- null axis: Fatou
    have hxj0 : x j = 0 := hxj.symm
    set B : ℝ := 1 / x 0 + 1 / x 1 + 1 / x 2 with hB
    have hBnn : 0 ≤ B := by positivity
    refine ⟨hmeasS.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
    -- The regularized sequence.
    set F : ℕ → sphere (0 : 𝔼 6) 1 → ℝ := fun n ξ =>
      (ξ : 𝔼 6) j ^ 2 / ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + 1 / (n + 1)) with hF
    have hcn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    have hFcont : ∀ n, Continuous (F n) := by
      intro n
      refine ((continuous_coord j).pow 2).div
        ((continuous_sumSq x).add continuous_const) fun ξ => ?_
      have : (0 : ℝ) < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + 1 / (n + 1) := by
        have := hSnn ξ; have := hcn n; linarith
      exact this.ne'
    have hFint : ∀ n, Integrable (F n) σ := fun n => integrable_sphere6 _ (hFcont n)
    have hFnn : ∀ n (ξ : sphere (0 : 𝔼 6) 1), 0 ≤ F n ξ := fun n ξ =>
      div_nonneg (sq_nonneg _) (by have := hSnn ξ; have := hcn n; linarith)
    have hFle : ∀ n, ∫ ξ, F n ξ ∂σ ≤ B :=
      fun n => integral_regular_le hx h0 h1 h2 hxj0 (hcn n)
    -- `∫⁻ ofReal (ξⱼ²/S) = ∫⁻ liminf (ofReal ∘ F)` a.e.
    have hpt : ∀ᵐ ξ : sphere (0 : 𝔼 6) 1 ∂σ,
        ENNReal.ofReal ((ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2))
        = Filter.liminf (fun n => ENNReal.ofReal (F n ξ)) Filter.atTop := by
      filter_upwards [ae_firstLength_ne_zero hx h0] with ξ hξ
      have hSpos : 0 < ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := by
        have : firstLength x (ξ : 𝔼 6) ^ 2 ≠ 0 := pow_ne_zero 2 hξ
        rw [hFL2 ξ] at this
        exact lt_of_le_of_ne (hSnn ξ) (Ne.symm this)
      have htend : Filter.Tendsto (fun n => F n ξ) Filter.atTop
          (nhds ((ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2))) := by
        have hden : Filter.Tendsto
            (fun n : ℕ => (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + 1 / (n + 1)) Filter.atTop
            (nhds ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hden
        exact tendsto_const_nhds.div hden hSpos.ne'
      have htend2 : Filter.Tendsto (fun n => ENNReal.ofReal (F n ξ)) Filter.atTop
          (nhds (ENNReal.ofReal ((ξ : 𝔼 6) j ^ 2 / (∑ k, x k * (ξ : 𝔼 6) k ^ 2)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp htend
      exact htend2.liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    calc ∫⁻ ξ, Filter.liminf (fun n => ENNReal.ofReal (F n ξ)) Filter.atTop ∂σ
        ≤ Filter.liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (F n ξ) ∂σ) Filter.atTop :=
          lintegral_liminf_le fun n => (ENNReal.continuous_ofReal.comp (hFcont n)).measurable
      _ = Filter.liminf (fun n => ENNReal.ofReal (∫ ξ, F n ξ ∂σ)) Filter.atTop := by
          refine congrArg (fun g => Filter.liminf g Filter.atTop) (funext fun n => ?_)
          exact (ofReal_integral_eq_lintegral_ofReal (hFint n)
            (Filter.Eventually.of_forall (hFnn n))).symm
      _ ≤ ENNReal.ofReal B :=
          liminf_le_of_frequently_le' (Filter.Eventually.frequently
            (Filter.Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hFle n)))
      _ < ⊤ := ENNReal.ofReal_lt_top
  · -- positive axis: bounded
    refine Integrable.mono' (integrable_const (1 / x j)) hmeasS.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ξ)]
    exact div_le_inv_aux (hSnn ξ) hxj
      (Finset.single_le_sum (f := fun k => x k * (ξ : 𝔼 6) k ^ 2)
        (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) (Finset.mem_univ j))

/-- **Integrability of `ξᵢ²/φ`**. Dominated by `ξᵢ² + ξᵢ²/φ²`. -/
theorem integrable_coordSq_div_firstLength (hx : ∀ k, 0 ≤ x k)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2) (i : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := by
  have hflnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ firstLength x (ξ : 𝔼 6) :=
    fun ξ => by rw [firstLength]; exact Real.sqrt_nonneg _
  refine Integrable.mono'
    (g := fun ξ => (ξ : 𝔼 6) i ^ 2 + (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2)
    ((integrable_sphere6 _ ((continuous_coord i).pow 2)).add
      (integrable_coordSq_div_firstLengthSq hx h0 h1 h2 i))
    (((continuous_coord i).pow 2).measurable.div
      (continuous_firstLength x).measurable).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hflnn ξ))]
  exact div_le_add_div_sq (sq_nonneg _) (hflnn ξ)

/-- `∫ ξᵢ² ξₖ² = (1 + 2[i=k]) / 63` on `S⁶`, from the fourth-moment formula. -/
private theorem moment_coord_sq_sq (i k : Fin 7) :
    ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2 ∂(sphereMeasure (𝔼 6))
      = (if i = k then 3 else 1) / 63 := by
  have hns : ∀ m : Fin 7, ‖(EuclideanSpace.single m (1 : ℝ) : 𝔼 6)‖ = 1 := fun m => by
    rw [PiLp.norm_single]; exact norm_one
  have h := sphere_inner_sq_mul_inner_sq (d := 6) (hns i) (EuclideanSpace.single k 1)
  have e : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪(ξ : 𝔼 6), EuclideanSpace.single i (1 : ℝ)⟫ : ℝ) ^ 2
        * (⟪(ξ : 𝔼 6), EuclideanSpace.single k (1 : ℝ)⟫ : ℝ) ^ 2
      = (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2 := fun ξ => by
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]; simp
  rw [integral_congr_ae (Filter.Eventually.of_forall e)] at h
  have hnk : ‖(EuclideanSpace.single k (1 : ℝ) : 𝔼 6)‖ ^ 2 = 1 := by rw [hns k]; norm_num
  have hik : (⟪(EuclideanSpace.single k (1 : ℝ) : 𝔼 6), EuclideanSpace.single i 1⟫ : ℝ)
      = if i = k then 1 else 0 := by
    rw [orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single k i]
    by_cases hh : i = k <;> simp [hh, eq_comm]
  rw [hnk, hik] at h
  have h63 : (63 : ℝ) * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 1 + 2 * (if i = k then (1 : ℝ) else 0) ^ 2 := by rw [← h]; norm_num
  by_cases hik2 : i = k
  · rw [ite_eq_left hik2] at h63 ⊢; rw [eq_div_iff (by norm_num : (63 : ℝ) ≠ 0)]
    linear_combination h63
  · rw [ite_eq_right hik2] at h63 ⊢; rw [eq_div_iff (by norm_num : (63 : ℝ) ≠ 0)]
    linear_combination h63

/-- `∫ ξᵢ² (∑ₖ xₖ ξₖ²) = (7 + 2 xᵢ) / 63` on `S⁶`, using `∑ xₖ = 7`. -/
private theorem moment_coordSq_mul_sumSq (hsum : ∑ k, x k = 7) (i : Fin 7) :
    ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (∑ k, x k * (ξ : 𝔼 6) k ^ 2) ∂(sphereMeasure (𝔼 6))
      = (7 + 2 * x i) / 63 := by
  have e : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (ξ : 𝔼 6) i ^ 2 * (∑ k, x k * (ξ : 𝔼 6) k ^ 2)
        = ∑ k, x k * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2) := fun ξ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ k : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      x k * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2)) (sphereMeasure (𝔼 6)) := fun k =>
    (integrable_sphere6 _ (((continuous_coord i).pow 2).mul
      ((continuous_coord k).pow 2))).const_mul (x k)
  have hterm : ∀ k : Fin 7,
      (∫ ξ, x k * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) k ^ 2) ∂(sphereMeasure (𝔼 6)))
        = x k * ((if i = k then (3 : ℝ) else 1) / 63) := fun k => by
    rw [integral_const_mul, moment_coord_sq_sq i k]
  rw [integral_congr_ae (Filter.Eventually.of_forall e),
    integral_finsetSum _ (fun k _ => hint k), Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [show (∑ k, x k * ((if i = k then (3 : ℝ) else 1) / 63))
      = (∑ k, (x k + (if i = k then 2 * x k else 0))) / 63 from by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by by_cases h : i = k <;> simp [h] <;> ring]
  rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq Finset.univ i (fun k => 2 * x k)]
  simp only [Finset.mem_univ, ite_true]

/-- `∫ ξᵢ² = 1/7` on `S⁶`, the second coordinate moment. -/
private theorem moment_coordSq (i : Fin 7) :
    ∫ ξ, (ξ : 𝔼 6) i ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 / 7 := by
  have hns : ‖(EuclideanSpace.single i (1 : ℝ) : 𝔼 6)‖ = 1 := by
    rw [PiLp.norm_single]; exact norm_one
  have h := sphere_inner_moment 6 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  have e : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪(ξ : 𝔼 6), EuclideanSpace.single i (1 : ℝ)⟫ : ℝ)
        * (⟪(ξ : 𝔼 6), EuclideanSpace.single i (1 : ℝ)⟫ : ℝ) = (ξ : 𝔼 6) i ^ 2 := fun ξ => by
    rw [EuclideanSpace.inner_single_right]; simp; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e)] at h
  rw [h, real_inner_self_eq_norm_sq, hns]; norm_num

/-- **Positivity and tangent-line bound for `Γᵢ`**. For three positive axes and `∑ xⱼ = 7`,
`Γᵢ = 7 ∫ ξᵢ²/φ` is positive and satisfies `1 ≤ Γᵢ² · (7 + 2 xᵢ)/9` (`main.tex` lines 3382–3392,
the tangent-line lower bound `√μᵢ Γᵢ ≥ 1` with `μᵢ = 7 ∫ ξᵢ² φ² = (7 + 2 xᵢ)/9`). -/
theorem lengthGamma_pos_and_tangent (hx : ∀ k, 0 ≤ x k)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2) (hsum : ∑ k, x k = 7) (i : Fin 7) :
    0 < lengthGamma x i ∧ 1 ≤ lengthGamma x i ^ 2 * ((7 + 2 * x i) / 9) := by
  have hflnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ firstLength x (ξ : 𝔼 6) :=
    fun ξ => by rw [firstLength]; exact Real.sqrt_nonneg _
  have hμipos : (0 : ℝ) < (7 + 2 * x i) / 9 := by have := hx i; positivity
  set C := Real.sqrt ((7 + 2 * x i) / 9) with hCdef
  have hCpos : 0 < C := Real.sqrt_pos.mpr hμipos
  have hC2 : C ^ 2 = (7 + 2 * x i) / 9 := Real.sq_sqrt hμipos.le
  -- `I1 = ∫ ξᵢ²/φ`, `Γ = 7 I1`.
  have hΓ : lengthGamma x i
      = 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    rw [lengthGamma]
  have hI1nn : 0 ≤ ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (hflnn ξ)
  -- Moments.
  have hm2 : ∫ ξ, (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6))
      = (7 + 2 * x i) / 63 := by
    rw [show (∫ ξ, (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (∑ k, x k * (ξ : 𝔼 6) k ^ 2) ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        simp only [firstLength]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _))])]
    exact moment_coordSq_mul_sumSq hsum i
  -- Integrated tangent inequality.
  have hf1int : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * C ^ 3 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) :=
    (integrable_coordSq_div_firstLength hx h0 h1 h2 i).const_mul _
  have hf2int : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      3 * C ^ 2 * (ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) :=
    ((integrable_sphere6 _ ((continuous_coord i).pow 2)).const_mul (3 * C ^ 2)).sub
      (integrable_sphere6 _ (((continuous_coord i).pow 2).mul
        ((continuous_firstLength x).pow 2)))
  have hae : ∀ᵐ ξ : sphere (0 : 𝔼 6) 1 ∂(sphereMeasure (𝔼 6)),
      3 * C ^ 2 * (ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2
        ≤ 2 * C ^ 3 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6)) := by
    filter_upwards [ae_firstLength_ne_zero hx h0] with ξ hξ
    have hφpos : 0 < firstLength x (ξ : 𝔼 6) := lt_of_le_of_ne (hflnn ξ) (Ne.symm hξ)
    rw [show 2 * C ^ 3 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
        = (2 * C ^ 3 * (ξ : 𝔼 6) i ^ 2) / firstLength x (ξ : 𝔼 6) from by ring,
      le_div_iff₀ hφpos]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ((ξ : 𝔼 6) i))
      (sq_nonneg (firstLength x (ξ : 𝔼 6) - C)))
      (by linarith [hCpos, hφpos] : (0 : ℝ) ≤ firstLength x (ξ : 𝔼 6) + 2 * C), hCpos.le, hφpos.le]
  have hmono := integral_mono_ae hf2int hf1int hae
  have hA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 3 * C ^ 2 * (ξ : 𝔼 6) i ^ 2)
      (sphereMeasure (𝔼 6)) :=
    (integrable_sphere6 _ ((continuous_coord i).pow 2)).const_mul (3 * C ^ 2)
  have hB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere6 _ (((continuous_coord i).pow 2).mul ((continuous_firstLength x).pow 2))
  rw [show (∫ ξ, 3 * C ^ 2 * (ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) i ^ 2 * firstLength x (ξ : 𝔼 6) ^ 2
          ∂(sphereMeasure (𝔼 6)))
      = 3 * C ^ 2 * (1 / 7) - (7 + 2 * x i) / 63 from by
    rw [integral_sub hA hB, integral_const_mul, moment_coordSq i, hm2],
    show (∫ ξ, 2 * C ^ 3 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)))
      = 2 * C ^ 3 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) from
      integral_const_mul _ _] at hmono
  -- Endgame: `1/7 ≤ C·I1 ⟹ 1 ≤ C·Γ ⟹ 1 ≤ Γ²·μᵢ`.
  have key : (1 : ℝ) / 7 ≤ C * ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6)
      ∂(sphereMeasure (𝔼 6)) := by
    have e2 : (2 : ℝ) * C ^ 3 = 2 * (C * ((7 + 2 * x i) / 9)) := by
      rw [show C ^ 3 = C * C ^ 2 from by ring, hC2]
    rw [e2] at hmono
    nlinarith [hmono, hμipos, hC2]
  have key2 : 1 ≤ C * lengthGamma x i := by rw [hΓ]; nlinarith [key]
  have hΓpos : 0 < lengthGamma x i := by nlinarith [key2, hCpos]
  refine ⟨hΓpos, ?_⟩
  have hsq : 1 ≤ (C * lengthGamma x i) ^ 2 := by nlinarith [key2]
  calc (1 : ℝ) ≤ (C * lengthGamma x i) ^ 2 := hsq
    _ = lengthGamma x i ^ 2 * ((7 + 2 * x i) / 9) := by rw [mul_pow, hC2]; ring

/-- Integrability of `ξ_i ξ_j / φ`, derived from the coordinate integrabilities. -/
theorem axis_mul_div_integrable (hx : ∀ i, 0 ≤ x i)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i j : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i * (ξ : 𝔼 6) j / firstLength x ξ) (sphereMeasure (𝔼 6)) := by
  have hA := integrable_coordSq_div_firstLength hx hx0 hx1 hx2 i
  have hB := integrable_coordSq_div_firstLength hx hx0 hx1 hx2 j
  have hg : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / 2 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
        + 1 / 2 * ((ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) :=
    (hA.const_mul (1 / 2)).add (hB.const_mul (1 / 2))
  have hi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hj : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j) :=
    (EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hfl : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6)) := by
    unfold firstLength
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ =>
      continuous_const.mul
        (((EuclideanSpace.proj l : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2))
  refine hg.mono' ((hi.measurable.mul hj.measurable).div hfl.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hflnn : (0 : ℝ) ≤ firstLength x (ξ : 𝔼 6) := by rw [firstLength]; exact Real.sqrt_nonneg _
  have hAMGM : |(ξ : 𝔼 6) i| * |(ξ : 𝔼 6) j| ≤ ((ξ : 𝔼 6) i ^ 2 + (ξ : 𝔼 6) j ^ 2) / 2 := by
    nlinarith [sq_nonneg (|(ξ : 𝔼 6) i| - |(ξ : 𝔼 6) j|), sq_abs ((ξ : 𝔼 6) i),
      sq_abs ((ξ : 𝔼 6) j), abs_nonneg ((ξ : 𝔼 6) i), abs_nonneg ((ξ : 𝔼 6) j)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hflnn]
  rcases eq_or_lt_of_le hflnn with hfl0 | hflpos
  · simp [← hfl0]
  · rw [div_le_iff₀ hflpos,
      show 1 / 2 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
            + 1 / 2 * ((ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6))
          = ((ξ : 𝔼 6) i ^ 2 + (ξ : 𝔼 6) j ^ 2) / 2 / firstLength x (ξ : 𝔼 6) from by ring,
      div_mul_cancel₀ _ (ne_of_gt hflpos)]
    exact hAMGM

end HarmonicMap
