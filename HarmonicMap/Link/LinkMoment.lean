module

public import HarmonicMap.Link.Residual
public import HarmonicMap.Link.Conformal
public import HarmonicMap.Sphere.QuadraticMoment

/-!
# The moment in the least singular direction: `lem:moment`

`main.tex` lines 553–661 for a smooth link, before division by `c = 1 - |ū|²`. The harmonic
equation is not used. `x = ⟨ξ, e⟩` for a unit vector `e`, `v = A ξ`, `w = linkResidual u`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- The first moments of a conformal derivative (`Π₁ Z_1 = 6 Π₁(x Π₂ p)`, `main.tex` line 599):
`∫ ⟨b, Z_e⟩ ξ = (d + 1) ∫ x (b · w) ξ`. -/
theorem integral_inner_conformalField_smul (hu : IsSmoothLink d k u)
    (e : EuclideanSpace ℝ (Fin (d + 1))) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪b, conformalField u e ξ⟫ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ((d : ℝ) + 1) • quadraticMoment u e b := by
  sorry

/-- **The first claim of `lem:moment`** (`36 y ≤ a_1`, `main.tex` lines 565 and 599–600), in every
dimension: `(d + 1)³ ∑ |∫ x (b_i · w) ξ|² ≤ ∫ |Z_e|²`. -/
theorem sum_normSq_quadraticMoment_le {ι : Type*} [Fintype ι] (hu : IsSmoothLink d k u)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ((d : ℝ) + 1) ^ 3 * ∑ i, ‖quadraticMoment u e (b i)‖ ^ 2
      ≤ ∫ ξ, ‖conformalField u e ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- **The expansion of `∫ x² |u|² = 1 / (d + 1)`** (`main.tex` lines 650–658), in every
dimension: `2 c + (d + 1) ∫ |w|² - 2 |A e|² = (d + 1) (d + 3) ∫ x² (|w|² + 2 ū · w + 2 v · w)`. -/
theorem moment_master_identity (hu : IsSmoothLink d k u) {e : EuclideanSpace ℝ (Fin (d + 1))}
    (he : ‖e‖ = 1) :
    2 * (1 - ‖sphereAverage u‖ ^ 2)
        + ((d : ℝ) + 1) * (∫ ξ, ‖linkResidual u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - 2 * ‖firstHarmonic u e‖ ^ 2
      = ((d : ℝ) + 1) * ((d : ℝ) + 3)
          * ((∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            + 2 * (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪sphereAverage u, linkResidual u ξ⟫
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            + 2 * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪firstHarmonic u ξ, linkResidual u ξ⟫
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- Only the degree-two part couples with the mean (`main.tex` lines 614–615):
`|∫ x² m · w| ≤ |m| (∑ |∫ x (b_i · w) ξ|²)^{1/2}` for a unit vector `e`. -/
theorem abs_mean_coupling_le {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1) (m : EuclideanSpace ℝ (Fin (k + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    |∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪m, linkResidual u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))|
      ≤ ‖m‖ * √(∑ i, ‖quadraticMoment u e (b i)‖ ^ 2) := by
  sorry

/-- The mixed term in diagonal frames (`main.tex` lines 636–646): if `Aᵗ b_i = s_i a_i`, then
`∫ x² v · w = ∑ s_i ∫ x² ⟨ξ, a_i⟩ (b_i · w)`. -/
theorem mixed_coupling_eq {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    {a : ι → EuclideanSpace ℝ (Fin (d + 1))} {s : ι → ℝ}
    (hA : ∀ i, ContinuousLinearMap.adjoint (firstHarmonic u) (b i) = s i • a i) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪firstHarmonic u ξ, linkResidual u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∑ i, s i * cubicMoment u e (a i) (b i) := by
  sorry

end General

section Five

variable {u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}

/-- The quadratic moment of `w` on `S⁵` (`main.tex` lines 616–634), summed over a target basis. -/
theorem integral_sq_mul_normSq_linkResidual_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 23 / 200 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        + 89 / 50 * (6 * ∑ i, ‖quadraticMoment u e (b i)‖ ^ 2)
        + 1 / 10 * ∑ i, residualExcess u (b i) := by
  sorry

/-- The cubic coupling in the direction `e` itself (`main.tex` lines 639–647):
`9 · 128 (∫ x³ (b · w))² ≤ excess`. -/
theorem cubicMoment_self_sq_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1) (b : EuclideanSpace ℝ (Fin 6)) :
    9 * 128 * cubicMoment u e e b ^ 2 ≤ residualExcess u b := by
  obtain ⟨h0, h1⟩ := inner_linkResidual_moments (d := 5) (k := 5) hu b
  have hs := contDiffOn_homExt_inner_linkResidual (d := 5) (k := 5) hu b
  have h2 := sphere_cubic_moment_sq_le he hs h1 e
  have h3 := (cubicComponent_le hs h0 h1).1
  rw [he] at h2
  rw [residualExcess, residualMass, cubicMoment, finrank_euclideanSpace_fin]
  push_cast
  linarith

/-- The cubic coupling in a direction `a ⊥ e` (`main.tex` lines 637–648):
`9 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ excess` and, with `59 = 32 + 3 · 9`,
`59 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ 32 mass + 3 excess`. -/
theorem cubicMoment_sq_le_of_orthogonal (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e a : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hae : ⟪a, e⟫ = 0)
    (b : EuclideanSpace ℝ (Fin 6)) :
    9 * (1920 / 7) * cubicMoment u e a b ^ 2 ≤ residualExcess u b ∧
      59 * (1920 / 7) * cubicMoment u e a b ^ 2
        ≤ 32 * residualMass u b + 3 * residualExcess u b := by
  obtain ⟨h0, h1⟩ := inner_linkResidual_moments (d := 5) (k := 5) hu b
  have hs := contDiffOn_homExt_inner_linkResidual (d := 5) (k := 5) hu b
  have h2 := sphere_cubic_moment_sq_le_of_orthogonal he hs h1 hae
  obtain ⟨h3, h4⟩ := cubicComponent_le hs h0 h1
  rw [ha] at h2
  rw [residualExcess, residualMass, cubicMoment, finrank_euclideanSpace_fin]
  push_cast
  constructor <;> linarith

/-- **`lem:moment` before division by `c`** (`main.tex` lines 602–660): in singular frames
`Aᵗ b_i = s_i e_i`, with `Q = ∑ |∫ x (b_i · w) ξ|²` and `x = ⟨ξ, e_0⟩`. -/
theorem raw_moment_le (hu : IsSmoothLink 5 5 u)
    {e b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))} {s : Fin 6 → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hA : ∀ i, firstHarmonic u (e i) = s i • b i)
    (hA' : ∀ i, ContinuousLinearMap.adjoint (firstHarmonic u) (b i) = s i • e i) :
    (1 - ‖sphereAverage u‖ ^ 2)
        + 3 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        - s 0 ^ 2
      ≤ 24 * (23 / 200 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
            + 89 / 50 * (6 * ∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2)
            + 1 / 10 * ∑ i, residualExcess u (b i))
        + 48 * (‖sphereAverage u‖ * √(∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2))
        + 48 * ∑ i, s i * |cubicMoment u (e 0) (e i) (b i)| := by
  have he : ‖e 0‖ = 1 := e.orthonormal.1 0
  have h1 := moment_master_identity (d := 5) (k := 5) hu he
  have h2 := integral_sq_mul_normSq_linkResidual_le hu.contDiffOn he b
  have h3 := (abs_le.mp (abs_mean_coupling_le (d := 5) (k := 5) hu.contDiffOn he
    (sphereAverage u) b)).2
  have h4 := mixed_coupling_eq (d := 5) (k := 5) hu.contDiffOn (e 0) b hA'
  have h5 : ∑ i, s i * cubicMoment u (e 0) (e i) (b i)
      ≤ ∑ i, s i * |cubicMoment u (e 0) (e i) (b i)| :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hs i)
  rw [hA 0, norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs, sq_abs, h4] at h1
  push_cast at h1
  linarith

end Five

/-- **The normalization in `eq:momentfive`** (`main.tex` lines 636–660): real numbers only. The
Cauchy–Schwarz inequality for the last five components and `2304 / 128 = 18`,
`2304 · 7 / 1920 · 6 = 252 / 5` turn `raw_moment_le`, divided by `c`, into `eq:momentfive`. -/
theorem moment_of_raw {c η ρ f y : ℝ} {σ p g κ : Fin 6 → ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (hy : 0 ≤ y) (hσ : ∀ i, 0 ≤ σ i) (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i)
    (hsσ : ∑ i, σ i = 6 * (1 - ρ)) (hsg : ∑ i, g i = f)
    (hκ0 : 9 * 128 * κ 0 ^ 2 ≤ c * g 0)
    (hκ1 : ∀ i : Fin 5, 9 * (1920 / 7) * κ i.succ ^ 2 ≤ c * g i.succ)
    (hκ2 : ∀ i : Fin 5, 59 * (1920 / 7) * κ i.succ ^ 2 ≤ c * (32 * p i.succ + 3 * g i.succ))
    (hraw : c + 3 * (c * ρ) - c * σ 0
      ≤ 24 * (23 / 200 * (c * ρ) + 89 / 50 * (c * y) + 1 / 10 * (c * f))
        + 48 * (√(c * η) * √(c * y / 6)) + 48 * ∑ i, √(c * σ i) * |κ i|) :
    1 + 6 / 25 * ρ - σ 0 - 12 / 5 * f - √(2 * σ 0 * f)
        - √(252 / 5 * (1 - ρ)
            * min (f / 9) ((∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) / 59))
      ≤ 24 * (89 / 50 * y + √(2 * η * y / 3)) := by
  sorry

end HarmonicMap
