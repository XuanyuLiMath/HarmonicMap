module

public import P2.QuadraticPart
public import HarmonicMap.Sphere.Moments

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- Linear moments of the splitting: all odd and degree-one parts vanish. -/
theorem QuadraticSplit.linear_integrals (hs : QuadraticSplit y β T h) (v : 𝔼 6) :
    (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * y ξ ^ 2 ∂(sphereMeasure (𝔼 6))
        = 2 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ∧ (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (y ξ * h ξ) ∂(sphereMeasure (𝔼 6))
        = (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ∧ (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6)))
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))|
        ≤ ‖v‖ * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) :=
    continuous_const.add cq
  -- the even quadratic part gives an odd integrand, so its integral vanishes
  have hodd : (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) = 0 :=
    sphere_integral_eq_zero_of_odd (f := fun x : 𝔼 6 => ⟪x, v⟫ * (β + ⟪x, T x⟫) ^ 2) fun x => by
      simp only [inner_neg_left, map_neg, inner_neg_right, neg_neg]; ring
  have hr1 := hs.rest_one v
  -- named integrable pieces
  have ibh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * (⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ (cv.mul ch)).const_mul _
  have ibh' : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * (⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ (cv.mul ch)).const_mul _
  have iqh : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cv.mul (cq.mul ch))
  have i2qh : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * (⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))))
      (sphereMeasure (𝔼 6)) := iqh.const_mul _
  have ih2v : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cv.mul (ch.pow 2))
  have iodd : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cv.mul (cz.pow 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- conjunct 1
    have i2qhh2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * (⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))) + ⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6) ^ 2)
        (sphereMeasure (𝔼 6)) := i2qh.add ih2v
    have ibhrest : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * (⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6))
        + (2 * (⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)))
          + ⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6) ^ 2)) (sphereMeasure (𝔼 6)) := ibh.add i2qhh2
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ⟪(ξ : 𝔼 6), v⟫ * y ξ ^ 2
        = ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          + (2 * β * (⟪(ξ : 𝔼 6), v⟫ * h ξ)
            + (2 * (⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ))
              + ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2)) := fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iodd ibhrest,
      integral_add ibh i2qhh2, integral_add i2qh ih2v, hodd, integral_const_mul, hr1,
      integral_const_mul]
    ring
  · -- conjunct 2
    have iqhh2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)) + ⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6) ^ 2)
        (sphereMeasure (𝔼 6)) := iqh.add ih2v
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ⟪(ξ : 𝔼 6), v⟫ * (y ξ * h ξ)
        = β * (⟪(ξ : 𝔼 6), v⟫ * h ξ)
          + (⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ)
            + ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2) := fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ibh' iqhh2,
      integral_add iqh ih2v, integral_const_mul, hr1]
    ring
  · -- conjunct 3
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ⟪(ξ : 𝔼 6), v⟫ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 + (β * (⟪(ξ : 𝔼 6), v⟫ * h ξ)
          + ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ)) := fun ξ => by rw [hs.eq (ξ : 𝔼 6)]; ring
    have ibhq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * (⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6))
        + ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) := ibh'.add iqh
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iodd ibhq,
      integral_add ibh' iqh, hodd, integral_const_mul, hr1]
    ring
  · -- conjunct 4
    have hb : ∀ ξ : sphere (0 : 𝔼 6) 1,
        |⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6) ^ 2| ≤ ‖v‖ * h (ξ : 𝔼 6) ^ 2 := fun ξ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (h (ξ : 𝔼 6)))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := abs_real_inner_le_norm (ξ : 𝔼 6) v
      rwa [mem_sphere_zero_iff_norm.mp ξ.2, one_mul] at this
    calc |∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))|
        ≤ ∫ ξ, |⟪(ξ : 𝔼 6), v⟫ * h ξ ^ 2| ∂(sphereMeasure (𝔼 6)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ, ‖v‖ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
          integral_mono ih2v.abs
            (integrable_sphere_of_continuous 6 _ (continuous_const.mul (ch.pow 2))) hb
      _ = ‖v‖ * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := integral_const_mul _ _

end HarmonicMap
