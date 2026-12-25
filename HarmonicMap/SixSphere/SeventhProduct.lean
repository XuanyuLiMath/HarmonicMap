module

public import HarmonicMap.Sphere.QuadraticPart
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.DegreeGap

/-!
# The energy of `(χ₀ + ⟨ξ, a⟩) y` for an omitted height `y`

`main.tex` lines 2430–2500. For the splitting `y = β + ⟨ξ, T ξ⟩ + h` the terms of the excess that do
not contain `N` are bounded below by a quadratic form in `β`, `G`, `H`, where `G² = ∫ ⟨ξ, T ξ⟩²` and
`H² = ∫ h²`, and four small pairings of `⟨ξ, T ξ⟩` and `h` with linear functions.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

section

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

end

section

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- The energy bound for the column, with the retained fields `a` (rotation) and
`g₀` (mean). -/
theorem product_part_ge (hs : QuadraticSplit y β T h)
    (hy : ContDiffOn ℝ ∞ (homExt y) ({0}ᶜ : Set (𝔼 6)))
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * y ξ ∂(sphereMeasure (𝔼 6)) = 0) (a g₀ : 𝔼 6) (χ₀ : ℝ) :
    169 / 12 * χ₀ ^ 2 * (β ^ 2 + (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 70 / 3 * χ₀ ^ 2 * β ^ 2 + 50 / 3 * χ₀ ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))
        + χ₀ * (197 / 3 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))
            + 99 / 2 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 25 * (∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6)))
        + 25 / 2 * ∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))
        + 6 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))
        + 6 * χ₀ * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 3 * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 40 / 9 * ‖a‖ ^ 2 * (β ^ 2 + (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ 5 / 3 * (∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * y ζ) ξ ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, y ξ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
            - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
            - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) ∂(sphereMeasure (𝔼 6)) := by
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) :=
    continuous_sphere_restrict hy.continuousOn
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g₀⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cχ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ + ⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_const.add cf
  have iy2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cy.pow 2)
  have ify2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cf.mul (cy.pow 2))
  have if2y2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cf.pow 2).mul (cy.pow 2))
  -- `∫ (χ y)² = χ₀² ∫ y² + 2 χ₀ ∫ f y² + ∫ f² y²`
  have hE : (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = χ₀ ^ 2 * (∫ ξ, y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 2 * χ₀ * (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have iχ2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ ^ 2 * y (ξ : 𝔼 6) ^ 2)
        (sphereMeasure (𝔼 6)) := iy2.const_mul _
    have i2χf : Integrable
        (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * χ₀ * (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2))
        (sphereMeasure (𝔼 6)) := ify2.const_mul _
    have irest : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * χ₀ * (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2) + ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y (ξ : 𝔼 6) ^ 2)
        (sphereMeasure (𝔼 6)) := i2χf.add if2y2
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ) ^ 2
        = χ₀ ^ 2 * y ξ ^ 2 + (2 * χ₀ * (⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2)
          + ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iχ2 irest,
      integral_add i2χf if2y2, integral_const_mul, integral_const_mul]
    ring
  -- `∫ (χ y) h = χ₀ ∫ h² + (J + J5)` (using `∫ y h = ∫ h²` and `∫ f (y h) = J + J5`)
  have hyh : (∫ ξ, y ξ * h ξ ∂(sphereMeasure (𝔼 6))) = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have ibh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ ch).const_mul _
    have iqh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.mul ch)
    have ih2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (ch.pow 2)
    have iqhih : Integrable
        (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6) + h (ξ : 𝔼 6) ^ 2)
        (sphereMeasure (𝔼 6)) := iqh.add ih2
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        y ξ * h ξ = β * h ξ + (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ + h ξ ^ 2) := fun ξ => by
      rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ibh iqhih,
      integral_add iqh ih2, integral_const_mul, hs.rest_zero, hs.integral_quadratic_mul_rest]
    ring
  have hfyh := (hs.linear_integrals a).2.1
  have hΦ := (hs.linear_integrals a).1
  have hΦg := (hs.linear_integrals g₀).1
  have hY := hs.integral_sq
  -- `∫ χ y h = χ₀ ∫ y h + ∫ f (y h)`
  have hχyh : (∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ * h ξ ∂(sphereMeasure (𝔼 6)))
      = χ₀ * (∫ ξ, y ξ * h ξ ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (y ξ * h ξ) ∂(sphereMeasure (𝔼 6)) := by
    have iyh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (y (ξ : 𝔼 6) * h (ξ : 𝔼 6)))
        (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ (cy.mul ch)).const_mul _
    have ifyh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), a⟫ * (y (ξ : 𝔼 6) * h (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cf.mul (cy.mul ch))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ * h ξ
        = χ₀ * (y ξ * h ξ) + ⟪(ξ : 𝔼 6), a⟫ * (y ξ * h ξ) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iyh ifyh,
      integral_const_mul]
  -- the second integral
  have hsecond : (∫ ξ, y ξ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫
        - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)
        ∂(sphereMeasure (𝔼 6)))
      = 12.5 * (∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 12 * (χ₀ * (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 37 / 4 * ∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have igy2 : Integrable
        (fun ξ : sphere (0 : 𝔼 6) 1 => 12.5 * (⟪(ξ : 𝔼 6), g₀⟫ * y (ξ : 𝔼 6) ^ 2))
        (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ (cg.mul (cy.pow 2))).const_mul _
    have ichf : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        12 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2)) (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ ((cχ.mul cf).mul (cy.pow 2))).const_mul _
    have ichi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        37 / 4 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6)) ^ 2) (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ ((cχ.mul cy).pow 2)).const_mul _
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, y ξ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫
          - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2)
        = 12.5 * (⟪(ξ : 𝔼 6), g₀⟫ * y ξ ^ 2)
          - (12 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2)
            + 37 / 4 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ) ^ 2) := fun ξ => by ring
    have hfg : (∫ ξ, 12 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2)
        ∂(sphereMeasure (𝔼 6)))
        = 12 * (χ₀ * (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
      rw [integral_const_mul]
      congr 1
      have ic : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2))
          (sphereMeasure (𝔼 6)) := ify2.const_mul _
      have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
          (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2
          = χ₀ * (⟪(ξ : 𝔼 6), a⟫ * y ξ ^ 2) + ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 := fun ξ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_add ic if2y2,
        integral_const_mul]
    have ichfi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        12 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) ^ 2)
          + 37 / 4 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6)) ^ 2) (sphereMeasure (𝔼 6)) :=
      ichf.add ichi
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub igy2 ichfi,
      integral_add ichf ichi, integral_const_mul, hfg, integral_const_mul]
    ring
  -- the third integral
  have hzsq : (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
    have i2bq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
        (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ cq).const_mul _
    have i2bqq : Integrable
        (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2)
        (sphereMeasure (𝔼 6)) := i2bq.add iq2
    have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        = β ^ 2 + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2),
      integral_add (integrable_const (β ^ 2)) i2bqq, integral_add i2bq iq2,
      integral_const, probReal_univ, integral_const_mul, hs.mean]
    simp
  have hyz : (∫ ξ, y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)))
      = β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have izz : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((continuous_const.add cq).pow 2)
    have ihz : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        h (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (ch.mul (continuous_const.add cq))
    have hhz : (∫ ξ, h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6))) = 0 := by
      have ibh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ ch).const_mul _
      have iqh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.mul ch)
      have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1, h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)
          = β * h ξ + ⟪(ξ : 𝔼 6), T ξ⟫ * h ξ := fun ξ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_add ibh iqh,
        integral_const_mul, hs.rest_zero, hs.integral_quadratic_mul_rest]
      ring
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)
        = (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 + h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) := fun ξ => by
      rw [hs.eq (ξ : 𝔼 6)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add izz ihz, hzsq, hhz,
      add_zero]
  have hfyz := (hs.linear_integrals a).2.2.1
  have hthird : (∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      = 6 * χ₀ * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 6 * (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
        - 3 * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    have i6 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        6 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫))))
        (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ (cχ.mul (cy.mul (continuous_const.add cq)))).const_mul _
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
        (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ ((continuous_const.add cq).pow 2)).const_mul _
    have h6 : (∫ ξ, 6 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
        ∂(sphereMeasure (𝔼 6)))
        = 6 * χ₀ * (∫ ξ, y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)))
          + 6 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)) := by
      rw [integral_const_mul]
      have ic : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          χ₀ * (y (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫))) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ (cy.mul (continuous_const.add cq))).const_mul _
      have id : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          ⟪(ξ : 𝔼 6), a⟫ * (y (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫))) (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ (cf.mul (cy.mul (continuous_const.add cq)))
      have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
          (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          = χ₀ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
            + ⟪(ξ : 𝔼 6), a⟫ * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_add ic id,
        integral_const_mul, mul_add, ← mul_assoc]
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, 6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        = 6 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
          - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub i6 i3, h6, hyz,
      integral_const_mul, hzsq]
  have hc4 := energy_linear_mul_ge hs hy h1 a χ₀
  have hF2 : 0 ≤ ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => by positivity
  have hkey : (∫ ξ, y ξ ^ 2 * (12.5 * ⟪(ξ : 𝔼 6), g₀⟫ - 12 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪(ξ : 𝔼 6), a⟫
          - 37 / 4 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      + (∫ ξ, (6 * (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (y ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          - 3 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) ∂(sphereMeasure (𝔼 6)))
      + 5 / 3 * (14 * (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ) ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 14 * (χ₀ * β) ^ 2 - 8 / 3 * ‖a‖ ^ 2 * (∫ ξ, y ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 10 * (2 * χ₀ * (∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y ξ * h ξ ∂(sphereMeasure (𝔼 6)))
            - χ₀ ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))))
      = (169 / 12 * χ₀ ^ 2 * (β ^ 2 + (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
            + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 70 / 3 * χ₀ ^ 2 * β ^ 2 + 50 / 3 * χ₀ ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))
          + χ₀ * (197 / 3 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))
              + 99 / 2 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 25 * (∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6)))
          + 25 / 2 * ∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))
          + 6 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))
          + 6 * χ₀ * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 3 * (β ^ 2 + ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 40 / 9 * ‖a‖ ^ 2 * (β ^ 2 + (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
            + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))))
        + 25 / 12 * ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ ^ 2 * y ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [hsecond, hthird, hE, hχyh, hyh, hfyh, hfyz, hΦg, hΦ, hY]
    ring
  linarith [hkey, hc4, hF2]

end

section

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- The four cubic/quartic couplings of the omitted height are small. -/
theorem seven_J_bounds (hs : QuadraticSplit y β T h) {G H : ℝ} (hGnn : 0 ≤ G) (hHnn : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
    (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) {a g₀ : EuclideanSpace ℝ (Fin 7)}
    {nw2 : ℝ} (ha : ‖a‖ ^ 2 ≤ 0.006624) (hg0norm : ‖g₀‖ ^ 2 ≤ 0.6326 * nw2)
    (hw : nw2 ≤ 0.00865) :
    |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))| ≤ 0.0375 * (G * H)
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.0815 * H ^ 2
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) ∂(sphereMeasure (𝔼 6))| ≤ 0.0341 * (G * H)
      ∧ |∫ ξ, ⟪(ξ : 𝔼 6), g₀⟫ * h ξ ^ 2 ∂(sphereMeasure (𝔼 6))| ≤ 0.074 * H ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le a
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, ha, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  · have hf8 := (hs.linear_integrals a).2.2.2
    rw [← hH2] at hf8
    have hanorm : ‖a‖ ≤ 0.0815 := by nlinarith [ha, norm_nonneg a]
    exact hf8.trans (mul_le_mul_of_nonneg_right hanorm (sq_nonneg H))
  · rw [abs_le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity)
    have hB9 := hs.sq_integral_linear_mul_le g₀
    rw [← hG2, ← hH2] at hB9
    nlinarith [hB9, hg0norm, hw, mul_nonneg (sq_nonneg G) (sq_nonneg H)]
  · have hf8 := (hs.linear_integrals g₀).2.2.2
    rw [← hH2] at hf8
    have hgnorm : ‖g₀‖ ≤ 0.074 := by nlinarith [hg0norm, hw, norm_nonneg g₀]
    exact hf8.trans (mul_le_mul_of_nonneg_right hgnorm (sq_nonneg H))

end

end HarmonicMap
