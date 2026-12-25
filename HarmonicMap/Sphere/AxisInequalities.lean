module

public import HarmonicMap.Sphere.AxisIntegrability
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Moments

/-!
# The pair inequality and the length-weight bounds (`main.tex` II.B.5)

For two positive axes `i ≠ j`, the length moments satisfy `0 ≤ (xᵢ - xⱼ)(χⱼ - χᵢ)` and
`(Γᵢ - Γⱼ)² ≤ (νᵢⱼ/18)(xᵢ - xⱼ)(χⱼ - χᵢ)` (`main.tex` lines 3345–3380), proved by the rotation
formula and Cauchy–Schwarz for the regularized integrals, passing to the limit `c → 0⁺`. The
reverse-Hölder weight `a_* = lengthWeight s x` then satisfies `√s/μ ≤ a_* ≤ √(s(1 + 2d/9))` and
`s ≤ a_*²` (`main.tex` lines 3351–3358).
-/

open MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem integrable_sphere6 (f : sphere (0 : 𝔼 6) 1 → ℝ) (hf : Continuous f) :
    Integrable f (sphereMeasure (𝔼 6)) := by
  have : IsFiniteMeasureOnCompacts (sphereMeasure (𝔼 6)) :=
    (isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace).mp inferInstance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_coord (k : Fin 7) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) k) :=
  (EuclideanSpace.proj k).continuous.comp continuous_subtype_val

private theorem continuous_sumSq (x : Fin 7 → ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ k, x k * (ξ : 𝔼 6) k ^ 2) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_coord k).pow 2)

private theorem continuous_firstLength (x : Fin 7 → ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6)) := by
  simp only [firstLength]; exact Real.continuous_sqrt.comp (continuous_sumSq x)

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

variable {x : Fin 7 → ℝ}

private theorem sphere_sumSq_one (ξ : sphere (0 : 𝔼 6) 1) : ∑ k, (ξ : 𝔼 6) k ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp ξ.2]; norm_num

private theorem sphere_coordSq_le_one (ξ : sphere (0 : 𝔼 6) 1) (m : Fin 7) : (ξ : 𝔼 6) m ^ 2 ≤ 1 :=
  (Finset.single_le_sum (f := fun k => (ξ : 𝔼 6) k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ m)).trans_eq (sphere_sumSq_one ξ)

/-- Regularized inverse moment converges to `χₘ/7` as `c → 0⁺`. -/
private theorem dt_lim_inv (hx : ∀ k, 0 ≤ x k) {m : Fin 7} (hxm : 0 < x m) :
    Tendsto (fun c => 7 * ∫ ξ, (ξ : 𝔼 6) m ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
        ∂(sphereMeasure (𝔼 6))) (𝓝[>] 0) (𝓝 (lengthChi x m)) := by
  have hqnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have hle : ∀ ξ : sphere (0 : 𝔼 6) 1, x m * (ξ : 𝔼 6) m ^ 2 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.single_le_sum (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) (Finset.mem_univ m)
  have hwm : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) m ^ 2) :=
    (continuous_coord m).pow 2
  have hdt := tendsto_integral_regularized (q := fun ξ => ∑ k, x k * (ξ : 𝔼 6) k ^ 2)
    (w := fun ξ => (ξ : 𝔼 6) m ^ 2) (continuous_sumSq x) hqnn hwm (h := fun r => r⁻¹)
    (continuousOn_inv₀.mono (fun r hr => ne_of_gt hr)) (M := 1 / x m) ?_ ?_
  · have hlim : 7 * (∫ ξ, (ξ : 𝔼 6) m ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2))⁻¹
        ∂(sphereMeasure (𝔼 6))) = lengthChi x m := by
      rw [lengthChi]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change (ξ : 𝔼 6) m ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2))⁻¹
          = (ξ : 𝔼 6) m ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2
        rw [show firstLength x (ξ : 𝔼 6) ^ 2 = ∑ k, x k * (ξ : 𝔼 6) k ^ 2 from by
          simp only [firstLength]; exact Real.sq_sqrt (hqnn ξ), div_eq_mul_inv])
    have := hdt.const_mul 7
    rwa [hlim] at this
  · intro ξ c hc
    have hqfc : 0 < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c := by have := hqnn ξ; linarith
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ hqfc hxm, one_mul]
    nlinarith [hle ξ, hc.le]
  · intro ξ hq
    have h := hle ξ; rw [hq] at h; nlinarith [sq_nonneg ((ξ : 𝔼 6) m), hxm, h]

/-- Regularized `√`-inverse moment converges to `Γₘ/7` as `c → 0⁺`. -/
private theorem dt_lim_sqrtinv (hx : ∀ k, 0 ≤ x k) {m : Fin 7} (hxm : 0 < x m) :
    Tendsto (fun c => 7 * ∫ ξ, (ξ : 𝔼 6) m ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
        ∂(sphereMeasure (𝔼 6))) (𝓝[>] 0) (𝓝 (lengthGamma x m)) := by
  have hqnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have hle : ∀ ξ : sphere (0 : 𝔼 6) 1, x m * (ξ : 𝔼 6) m ^ 2 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.single_le_sum (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) (Finset.mem_univ m)
  have hwm : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) m ^ 2) :=
    (continuous_coord m).pow 2
  have hhsqrt : ContinuousOn (fun r : ℝ => (√r)⁻¹) (Set.Ioi 0) :=
    (Real.continuous_sqrt.continuousOn).inv₀ fun r hr => Real.sqrt_ne_zero'.mpr hr
  have hdt := tendsto_integral_regularized (q := fun ξ => ∑ k, x k * (ξ : 𝔼 6) k ^ 2)
    (w := fun ξ => (ξ : 𝔼 6) m ^ 2) (continuous_sumSq x) hqnn hwm (h := fun r => (√r)⁻¹) hhsqrt
    (M := Real.sqrt (1 / x m)) ?_ ?_
  · have hlim : 7 * (∫ ξ, (ξ : 𝔼 6) m ^ 2 * (√(∑ k, x k * (ξ : 𝔼 6) k ^ 2))⁻¹
        ∂(sphereMeasure (𝔼 6))) = lengthGamma x m := by
      rw [lengthGamma]; congr 1
    have := hdt.const_mul 7
    rwa [hlim] at this
  · intro ξ c hc
    have hqfc : 0 < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c := by have := hqnn ξ; linarith
    rw [abs_of_nonneg (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    have hsqrtsq : ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) ^ 2
        = ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hqfc.le]
    rw [mul_pow, hsqrtsq, show ((ξ : 𝔼 6) m ^ 2) ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
        = (ξ : 𝔼 6) m ^ 4 / ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) from by rw [div_eq_mul_inv]; ring,
      div_le_div_iff₀ hqfc hxm, one_mul]
    nlinarith [sphere_coordSq_le_one ξ m, hle ξ, hc.le, sq_nonneg ((ξ : 𝔼 6) m), hxm.le]
  · intro ξ hq
    have h := hle ξ; rw [hq] at h; nlinarith [sq_nonneg ((ξ : 𝔼 6) m), hxm, h]

/-- Regularized cross inverse moment converges to `νᵢⱼ/63` as `c → 0⁺`. -/
private theorem dt_lim_nu (hx : ∀ k, 0 ≤ x k) {i j : Fin 7} (hxi : 0 < x i) :
    Tendsto (fun c => 63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
        * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂(sphereMeasure (𝔼 6)))
      (𝓝[>] 0) (𝓝 (lengthNu x i j)) := by
  have hqnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  have hlei : ∀ ξ : sphere (0 : 𝔼 6) 1, x i * (ξ : 𝔼 6) i ^ 2 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.single_le_sum (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) (Finset.mem_univ i)
  have hwij : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) :=
    ((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)
  have hdt := tendsto_integral_regularized (q := fun ξ => ∑ k, x k * (ξ : 𝔼 6) k ^ 2)
    (w := fun ξ => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) (continuous_sumSq x) hqnn hwij
    (h := fun r => r⁻¹) (continuousOn_inv₀.mono (fun r hr => ne_of_gt hr)) (M := 1 / x i) ?_ ?_
  · have hlim : 63 * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2))⁻¹
        ∂(sphereMeasure (𝔼 6))) = lengthNu x i j := by
      rw [lengthNu]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2))⁻¹
          = (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2
        rw [show firstLength x (ξ : 𝔼 6) ^ 2 = ∑ k, x k * (ξ : 𝔼 6) k ^ 2 from by
          simp only [firstLength]; exact Real.sq_sqrt (hqnn ξ), div_eq_mul_inv])
    have := hdt.const_mul 63
    rwa [hlim] at this
  · intro ξ c hc
    have hqfc : 0 < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c := by have := hqnn ξ; linarith
    rw [abs_of_nonneg (by positivity),
      show (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
        = ((ξ : 𝔼 6) j ^ 2 * (ξ : 𝔼 6) i ^ 2) / ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) from by
        rw [div_eq_mul_inv]; ring, div_le_div_iff₀ hqfc hxi, one_mul]
    nlinarith [sphere_coordSq_le_one ξ j, hlei ξ, hc.le, sq_nonneg ((ξ : 𝔼 6) i),
      sq_nonneg ((ξ : 𝔼 6) j), hxi.le]
  · intro ξ hq
    have h := hlei ξ; rw [hq] at h
    have hi0 : (ξ : 𝔼 6) i ^ 2 = 0 := le_antisymm (by nlinarith [hxi, h]) (sq_nonneg _)
    rw [hi0, zero_mul]

/-- **The pair inequality for two positive axes**. For `i ≠ j` with `xᵢ, xⱼ > 0`:
`0 ≤ (xᵢ - xⱼ)(χⱼ - χᵢ)` and `(Γᵢ - Γⱼ)² ≤ (νᵢⱼ/18)(xᵢ - xⱼ)(χⱼ - χᵢ)` (`main.tex` lines
3345–3380). Proved by the rotation formula and Cauchy–Schwarz for `c > 0`, then `c → 0⁺`. -/
theorem lengthGamma_lengthChi_pair (hx : ∀ k, 0 ≤ x k) {i j : Fin 7} (hij : i ≠ j)
    (hxi : 0 < x i) (hxj : 0 < x j) :
    0 ≤ (x i - x j) * (lengthChi x j - lengthChi x i) ∧
    (lengthGamma x i - lengthGamma x j) ^ 2
      ≤ lengthNu x i j / 18 * ((x i - x j) * (lengthChi x j - lengthChi x i)) := by
  have hqnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ ∑ k, x k * (ξ : 𝔼 6) k ^ 2 :=
    fun ξ => Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  -- continuity shortcuts
  have hqfc : ∀ (ξ : sphere (0 : 𝔼 6) 1) {c : ℝ}, 0 < c → 0 < (∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c := by
    intro ξ c hc; have := hqnn ξ; linarith
  have hScont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ k, x k * (ξ : 𝔼 6) k ^ 2) :=
    continuous_sumSq x
  -- the smooth radial functions for the rotation formula
  have hg2 : ContDiffOn ℝ ∞ (fun r : ℝ => r⁻¹) (Set.Ioi 0) :=
    contDiffOn_id.inv fun r hr => ne_of_gt hr
  have hg2' : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r :=
    fun r hr => hasDerivAt_inv hr.ne'
  have hsqrtCD : ContDiffOn ℝ ∞ (fun r : ℝ => √r) (Set.Ioi 0) :=
    fun r hr => (Real.contDiffAt_sqrt (ne_of_gt hr)).contDiffWithinAt
  have hg1 : ContDiffOn ℝ ∞ (fun r : ℝ => (√r)⁻¹) (Set.Ioi 0) :=
    hsqrtCD.inv fun r hr => Real.sqrt_ne_zero'.mpr hr
  have hg1' : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => (√r)⁻¹) (-(1 / 2) * (√r)⁻¹ * r⁻¹) r :=
    fun r hr => by
    have h := (Real.hasDerivAt_sqrt hr.ne').inv (Real.sqrt_ne_zero'.mpr hr)
    have h1 : √r ≠ 0 := Real.sqrt_ne_zero'.mpr hr
    have heq : -(1 / (2 * √r)) / √r ^ 2 = -(1 / 2) * (√r)⁻¹ * r⁻¹ := by
      rw [Real.sq_sqrt hr.le]; field_simp
    rwa [heq] at h
  -- integrability for `c > 0` of the regularized integrands
  have intInv : ∀ (w : sphere (0 : 𝔼 6) 1 → ℝ), Continuous w → ∀ {c : ℝ}, 0 < c →
      Integrable (fun ξ => w ξ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) (sphereMeasure (𝔼 6)) :=
    fun w hw c hc => integrable_sphere6 _ (hw.mul ((hScont.add continuous_const).inv₀
      fun ξ => (hqfc ξ hc).ne'))
  -- **(ii)** rotation identity for `h₂ = (·)⁻¹`
  have hII : ∀ {c : ℝ}, 0 < c →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂(sphereMeasure (𝔼 6)))
        - (∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ ∂(sphereMeasure (𝔼 6)))
      = -2 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂(sphereMeasure (𝔼 6)) := by
    intro c hc
    have hrot := integral_axis_rotation hx hij hg2 hg2' hc
    have e1 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          = (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
            - (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := fun ξ => by ring
    have e2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (-(((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹)
          = -((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_sub (intInv (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2)
          ((continuous_coord i).pow 2) hc)
        (intInv (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j ^ 2) ((continuous_coord j).pow 2) hc),
      integral_congr_ae (Filter.Eventually.of_forall e2), integral_neg] at hrot
    linear_combination hrot
  -- **(i)** rotation identity for `h₁ = (√·)⁻¹`
  have hI : ∀ {c : ℝ}, 0 < c →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ ∂(sphereMeasure (𝔼 6)))
        - (∫ ξ, (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ ∂(sphereMeasure (𝔼 6)))
      = -(x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
          ∂(sphereMeasure (𝔼 6)) := by
    intro c hc
    have hrot := integral_axis_rotation hx hij hg1 hg1' hc
    have hsqcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) :=
      (Real.continuous_sqrt.comp (hScont.add continuous_const)).inv₀
        fun ξ => Real.sqrt_ne_zero'.mpr (hqfc ξ hc)
    have e1 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
          = (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
            - (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ := fun ξ => by ring
    have e2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (-(1 / 2) * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
            * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
          = -(1 / 2) * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
              * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_sub (integrable_sphere6 (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
            * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) (((continuous_coord i).pow 2).mul hsqcont))
        (integrable_sphere6 (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j ^ 2
            * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) (((continuous_coord j).pow 2).mul hsqcont)),
      integral_congr_ae (Filter.Eventually.of_forall e2), integral_const_mul] at hrot
    linear_combination hrot
  -- **(iii)** Cauchy–Schwarz `R² ≤ N·Q`
  have hCS : ∀ {c : ℝ}, 0 < c →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
          ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
            ∂(sphereMeasure (𝔼 6)))
        * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹
            ∂(sphereMeasure (𝔼 6)) := by
    intro c hc
    have hsqcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) :=
      (Real.continuous_sqrt.comp (hScont.add continuous_const)).inv₀
        fun ξ => Real.sqrt_ne_zero'.mpr (hqfc ξ hc)
    have hsq2cont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) :=
      ((hScont.add continuous_const).pow 2).inv₀ fun ξ => pow_ne_zero 2 (hqfc ξ hc).ne'
    have hinvcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) :=
      (hScont.add continuous_const).inv₀ fun ξ => (hqfc ξ hc).ne'
    refine sq_integral_le_of_sq_le
      (integrable_sphere6 _ ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
        (hsqcont.mul hinvcont)))
      (integrable_sphere6 _ ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
        hinvcont))
      (integrable_sphere6 _ ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
        hsq2cont))
      (fun ξ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (inv_nonneg.mpr (hqfc ξ hc).le))
      (fun ξ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (inv_nonneg.mpr (sq_nonneg _))) (fun ξ => ?_)
    have hs : ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) ^ 2
        = ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹ := by rw [inv_pow, Real.sq_sqrt (hqfc ξ hc).le]
    have hs2 : (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) ^ 2
        = (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ := inv_pow _ _
    have key : ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)) ^ 2
        = ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
          * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹) := by
      rw [show ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
              * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)) ^ 2
          = ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) ^ 2
            * (((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹) ^ 2
              * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹) ^ 2) from by ring, hs, hs2]
      ring
    exact le_of_eq key
  -- the DT limits
  have tΓi := dt_lim_sqrtinv hx hxi
  have tΓj := dt_lim_sqrtinv hx hxj
  have tχi := dt_lim_inv hx hxi
  have tχj := dt_lim_inv hx hxj
  have tν := dt_lim_nu hx hxi (j := j)
  -- nonnegativity of regularized `Q`, `N`
  have hQnn : ∀ {c : ℝ}, 0 < c → 0 ≤ ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
      * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂(sphereMeasure (𝔼 6)) :=
    fun hc => integral_nonneg fun ξ => by positivity
  -- **Conjunct 1**
  have hc1 : 0 ≤ (x i - x j) * (lengthChi x j - lengthChi x i) := by
    refine ge_of_tendsto ((tχj.sub tχi).const_mul (x i - x j)) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hbji : 7 * (∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
        - 7 * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
        = 14 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂(sphereMeasure (𝔼 6)) := by
      linear_combination -7 * hII hc'
    change 0 ≤ (x i - x j) * (7 * (∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
        - 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
    rw [hbji]
    nlinarith [mul_nonneg (sq_nonneg (x i - x j)) (hQnn hc')]
  refine ⟨hc1, ?_⟩
  -- **Conjunct 2**
  have htendL : Tendsto (fun c =>
      (7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ ∂(sphereMeasure (𝔼 6))
        - 7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
            ∂(sphereMeasure (𝔼 6))) ^ 2) (𝓝[>] 0)
      (𝓝 ((lengthGamma x i - lengthGamma x j) ^ 2)) := (tΓi.sub tΓj).pow 2
  have htendR : Tendsto (fun c =>
      (63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6))) / 18
        * ((x i - x j) * (7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
              ∂(sphereMeasure (𝔼 6))
            - 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
              ∂(sphereMeasure (𝔼 6))))) (𝓝[>] 0)
      (𝓝 (lengthNu x i j / 18 * ((x i - x j) * (lengthChi x j - lengthChi x i)))) :=
    ((tν.div_const 18).mul ((tχj.sub tχi).const_mul (x i - x j)))
  refine le_of_tendsto_of_tendsto htendL htendR ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : (0 : ℝ) < c := hc
  change (7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ ∂(sphereMeasure (𝔼 6))
      - 7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
          ∂(sphereMeasure (𝔼 6))) ^ 2
    ≤ (63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6))) / 18
        * ((x i - x j) * (7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
              ∂(sphereMeasure (𝔼 6))
            - 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
              ∂(sphereMeasure (𝔼 6))))
  have hLeq : (7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
          ∂(sphereMeasure (𝔼 6))
        - 7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
            ∂(sphereMeasure (𝔼 6))) ^ 2
      = 49 * (x i - x j) ^ 2 * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
          ∂(sphereMeasure (𝔼 6))) ^ 2 := by
    have h : 7 * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
          ∂(sphereMeasure (𝔼 6)))
        - 7 * (∫ ξ, (ξ : 𝔼 6) j ^ 2 * (√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹
          ∂(sphereMeasure (𝔼 6)))
        = -7 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * ((√((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c))⁻¹ * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹)
            ∂(sphereMeasure (𝔼 6)) := by linear_combination 7 * hI hc'
    rw [h]; ring
  have hReq : (63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
            ∂(sphereMeasure (𝔼 6))) / 18
          * ((x i - x j) * (7 * ∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
                ∂(sphereMeasure (𝔼 6))
              - 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
                ∂(sphereMeasure (𝔼 6))))
      = 49 * (x i - x j) ^ 2
        * ((∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
              ∂(sphereMeasure (𝔼 6)))
          * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹
              ∂(sphereMeasure (𝔼 6))) := by
    have h : 7 * (∫ ξ, (ξ : 𝔼 6) j ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
        - 7 * (∫ ξ, (ξ : 𝔼 6) i ^ 2 * ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)⁻¹
          ∂(sphereMeasure (𝔼 6)))
        = 14 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ^ 2)⁻¹ ∂(sphereMeasure (𝔼 6)) := by
      linear_combination -7 * hII hc'
    rw [h]; ring
  rw [hLeq, hReq]
  nlinarith [mul_nonneg (sq_nonneg (x i - x j)) (sub_nonneg.mpr (hCS hc'))]

/-- **The length-weight bounds**. For three positive axes, `∑ xⱼ = 7` and `0 ≤ s`
(`main.tex` lines 3351–3358): `√s/μ ≤ a_* ≤ √(s(1 + 2d/9))` and `s ≤ a_*²`, where `a_* =
lengthWeight s x`, `μ = lengthMean x`, `d = spread x`. -/
theorem lengthWeight_bounds (hx : ∀ k, 0 ≤ x k) (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2)
    (hsum : ∑ k, x k = 7) (hs : 0 ≤ s) :
    (Real.sqrt s / lengthMean x ≤ lengthWeight s x
        ∧ lengthWeight s x ≤ Real.sqrt (s * (1 + 2 * spread x / 9)))
      ∧ s ≤ lengthWeight s x ^ 2 := by
  have hflnn : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ firstLength x (ξ : 𝔼 6) :=
    fun ξ => by rw [firstLength]; exact Real.sqrt_nonneg _
  have hΓpos : ∀ i, 0 < lengthGamma x i :=
    fun i => (lengthGamma_pos_and_tangent hx h0 h1 h2 hsum i).1
  have hΓtan : ∀ i, 1 ≤ lengthGamma x i ^ 2 * ((7 + 2 * x i) / 9) :=
    fun i => (lengthGamma_pos_and_tangent hx h0 h1 h2 hsum i).2
  set Γ := lengthGamma x with hΓdef
  set W : ℝ := ∑ i, x i / (7 * Γ i) with hWdef
  have hWnn : 0 ≤ W :=
    Finset.sum_nonneg fun i _ => div_nonneg (hx i) (mul_nonneg (by norm_num) (hΓpos i).le)
  have hLW : lengthWeight s x = Real.sqrt s * W := by rw [lengthWeight, hWdef, hΓdef]
  have hLM : lengthMean x = ∫ ξ, firstLength x (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := rfl
  -- `∑ xᵢ Γᵢ = 7 μ`
  have hsumG : ∑ i, x i * Γ i = 7 * lengthMean x := by
    have e1 : (∑ i, x i * Γ i)
        = 7 * ∑ i, ∫ ξ, x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
            ∂(sphereMeasure (𝔼 6)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hΓdef, lengthGamma, integral_const_mul]; ring
    rw [e1, ← integral_finsetSum _ (fun i _ =>
      (integrable_coordSq_div_firstLength hx h0 h1 h2 i).const_mul (x i))]
    congr 1
    rw [hLM]
    refine integral_congr_ae ?_
    filter_upwards [ae_firstLength_ne_zero hx h0] with ξ hξ
    have hfl2 : firstLength x (ξ : 𝔼 6) ^ 2 = ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := by
      simp only [firstLength]; exact Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
        mul_nonneg (hx k) (sq_nonneg _))
    rw [Finset.sum_congr rfl (fun i _ => by rw [div_eq_mul_inv]; ring :
        ∀ i ∈ Finset.univ, x i * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
          = x i * (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6)), ← Finset.sum_div, ← hfl2, sq,
      mul_div_assoc, div_self hξ, mul_one]
  -- `μ > 0`
  have hμpos : 0 < lengthMean x := by
    rw [hLM]
    rcases (integral_nonneg (f := fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6))
      hflnn).lt_or_eq with hp | hp
    · exact hp
    · exfalso
      have hz := (integral_eq_zero_iff_of_nonneg hflnn
        (integrable_sphere6 _ (continuous_firstLength x))).mp hp.symm
      have hfalse : ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), False := by
        filter_upwards [hz, ae_firstLength_ne_zero hx h0] with ξ h1 h2 using h2 h1
      rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
      exact absurd (measure_univ (μ := sphereMeasure (𝔼 6))) (by rw [hfalse]; simp)
  -- `∫ φ² = 1`, hence `μ ≤ 1`
  have hμ2 : lengthMean x ^ 2 ≤ 1 := by
    have hint2 : (∫ ξ, firstLength x (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6))) = 1 := by
      have e : ∀ ξ : sphere (0 : 𝔼 6) 1, firstLength x (ξ : 𝔼 6) ^ 2
          = ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := fun ξ => by
        simp only [firstLength]; exact Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
          mul_nonneg (hx k) (sq_nonneg _))
      have hint_k : ∀ k : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => x k * (ξ : 𝔼 6) k ^ 2)
          (sphereMeasure (𝔼 6)) := fun k =>
        (integrable_sphere6 _ ((continuous_coord k).pow 2)).const_mul (x k)
      have hterm : ∀ k : Fin 7, (∫ ξ, x k * (ξ : 𝔼 6) k ^ 2 ∂(sphereMeasure (𝔼 6)))
          = x k * (1 / 7) := fun k => by rw [integral_const_mul, moment_coordSq k]
      rw [integral_congr_ae (Filter.Eventually.of_forall e),
        integral_finsetSum _ (fun k _ => hint_k k),
        Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_mul, hsum]
      norm_num
    have hcs : (∫ ξ, firstLength x (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))) ^ 2
        ≤ (∫ ξ, firstLength x (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
          * ∫ _ : sphere (0 : 𝔼 6) 1, (1 : ℝ) ∂(sphereMeasure (𝔼 6)) :=
      sq_integral_le_of_sq_le (integrable_sphere6 _ (continuous_firstLength x))
        (integrable_sphere6 _ ((continuous_firstLength x).pow 2)) (integrable_const _)
        (fun ξ => sq_nonneg _) (fun _ => zero_le_one) (fun ξ => by nlinarith [hflnn ξ])
    rw [hint2, integral_const, probReal_univ, one_smul, one_mul] at hcs
    exact hcs
  -- `1 ≤ W μ`
  have hCauchyA : 1 ≤ W * lengthMean x := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin 7))
      (f := fun i => x i / (7 * Γ i)) (g := fun i => x i * Γ i / 7) (r := fun i => x i / 7)
      (fun i _ => div_nonneg (hx i) (mul_nonneg (by norm_num) (hΓpos i).le))
      (fun i _ => div_nonneg (mul_nonneg (hx i) (hΓpos i).le) (by norm_num))
      (fun i _ => le_of_eq (by have hne := (hΓpos i).ne'; field_simp))
    rw [show (∑ i, x i / 7) = 1 from by rw [← Finset.sum_div, hsum]; norm_num] at hcs
    rw [show (∑ i, x i * Γ i / 7) = lengthMean x from by
      rw [← Finset.sum_div, hsumG]; ring] at hcs
    rw [one_pow, ← hWdef] at hcs
    exact hcs
  -- `W² ≤ 1 + 2d/9`
  have hCauchyB : W ^ 2 ≤ 1 + 2 * spread x / 9 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin 7))
      (f := fun i => x i / 7) (g := fun i => x i / (7 * Γ i ^ 2)) (r := fun i => x i / (7 * Γ i))
      (fun i _ => div_nonneg (hx i) (by norm_num))
      (fun i _ => div_nonneg (hx i) (mul_nonneg (by norm_num) (sq_nonneg _)))
      (fun i _ => le_of_eq (by have hne := (hΓpos i).ne'; field_simp))
    rw [show (∑ i, x i / 7) = 1 from by rw [← Finset.sum_div, hsum]; norm_num, one_mul,
      ← hWdef] at hcs
    refine hcs.trans ?_
    have hbnd : ∀ i, x i / (7 * Γ i ^ 2) ≤ x i * ((7 + 2 * x i) / 9) / 7 := by
      intro i
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos (hΓpos i) 2)) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left (hΓtan i)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (hx i)), hx i]
    refine (Finset.sum_le_sum (fun i _ => hbnd i)).trans (le_of_eq ?_)
    rw [← Finset.sum_div, spread]
    simp only [Fin.sum_univ_seven] at hsum ⊢
    linear_combination (11 / 63) * hsum
  -- `μ ≤ 1`, `W ≥ 1`
  have hμle1 : lengthMean x ≤ 1 := by nlinarith [hμ2, hμpos.le]
  have hW1 : 1 ≤ W := by
    have h := mul_le_mul_of_nonneg_left hμle1 hWnn
    rw [mul_one] at h; linarith [hCauchyA, h]
  have hdnn : 0 ≤ 1 + 2 * spread x / 9 := by
    have : 0 ≤ spread x := by rw [spread]; positivity
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `√s / μ ≤ a_*`
    rw [hLW, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg s)
    rw [inv_eq_one_div, div_le_iff₀ hμpos]
    exact hCauchyA
  · -- `a_* ≤ √(s (1 + 2d/9))`
    rw [hLW, Real.sqrt_mul hs]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt hWnn hdnn).mpr hCauchyB) (Real.sqrt_nonneg s)
  · -- `s ≤ a_*²`
    rw [hLW, mul_pow, Real.sq_sqrt hs]
    nlinarith [hW1, hs, mul_nonneg hs (sub_nonneg.mpr (by nlinarith [hW1] : (1 : ℝ) ≤ W ^ 2))]

end HarmonicMap
