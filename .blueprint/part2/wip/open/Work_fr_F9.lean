module

public import P2.Work_fr_F1
public import HarmonicMap.Link.Residual
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.Moments

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `A = √s V`. -/
theorem firstHarmonic_eq_sqrt_smul (hs : 0 < firstHarmonicMass u) :
    firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u := by
  rw [normalizedHarmonic, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hs), one_smul]

/-- `∫ ⟨V ξ, ū⟩² = ‖Vᵗ ū‖² / 7`. -/
theorem integral_inner_normalizedHarmonic_sq (b : 𝔼 k) :
    ∫ ξ, ⟪normalizedHarmonic u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖(normalizedHarmonic u).adjoint b‖ ^ 2 / 7 := by
  have := integral_inner_CLM_sq (d := 6) (normalizedHarmonic u) b
  rw [show ((6 : ℕ) : ℝ) + 1 = 7 from by norm_num] at this
  rw [← this]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    beta_reduce; rw [real_inner_comm])

/-- **(F9)** `∫ ⟨V ξ, ū⟩ ⟨u ξ, ū⟩ = √s ∫ ⟨V ξ, ū⟩²`. -/
theorem integral_inner_normalizedHarmonic_mul_inner (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫
        ∂(sphereMeasure (𝔼 6))
      = √(firstHarmonicMass u)
        * ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  set V := normalizedHarmonic u with hVdef
  set ū := sphereAverage u with hūdef
  set g := V.adjoint ū with hgdef
  -- convert `⟨V ξ, ū⟩` to `⟨ξ, g⟩`
  have e1 : ∫ ξ, ⟪V ξ, ū⟫ * ⟪u ξ, ū⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, ū⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      beta_reduce; rw [hgdef, ContinuousLinearMap.adjoint_inner_right])
  rw [e1, sphere_integral_inner_mul_inner hu.contDiffOn g ū]
  -- `firstHarmonic u g = A g = √s V g`
  have hAg : firstHarmonic u g = √(firstHarmonicMass u) • V g := by
    rw [firstHarmonic_eq_sqrt_smul hs]; rfl
  rw [hAg, real_inner_smul_left]
  -- `⟨V g, ū⟩ = ⟨g, g⟩ = ‖g‖²`
  have hVg : ⟪V g, ū⟫ = ‖g‖ ^ 2 := by
    rw [hgdef, ← ContinuousLinearMap.adjoint_inner_right, ← hgdef, real_inner_self_eq_norm_sq]
  rw [hVg, integral_inner_normalizedHarmonic_sq, ← hgdef,
    show ((6 : ℕ) : ℝ) + 1 = 7 from by norm_num]
  ring

/-- **(F9)** `∫ ⟨u, ū⟩² ≤ s ∫ ⟨V ξ, ū⟩² + (1 - s) B`. -/
theorem integral_inner_sq_le (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u
          * ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
        + (1 - firstHarmonicMass u) * ‖sphereAverage u‖ ^ 2 := by
  have hpm := perp_mass_ge (d := 6) hu (sphereAverage u)
  have hmass : ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u :=
    rfl
  -- `‖Aᵗ ū‖² / 7 = s ∫ ⟨V ξ, ū⟩²`
  have hAadj : (firstHarmonic u).adjoint (sphereAverage u)
      = √(firstHarmonicMass u) • (normalizedHarmonic u).adjoint (sphereAverage u) := by
    rw [firstHarmonic_eq_sqrt_smul hs]
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, real_inner_smul_right,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  have hadj : ‖(firstHarmonic u).adjoint (sphereAverage u)‖ ^ 2 / ((6 : ℕ) + 1)
      = firstHarmonicMass u
        * ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_inner_normalizedHarmonic_sq, hAadj, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hs.le, show ((6 : ℕ) : ℝ) + 1 = 7 from by norm_num]
    ring
  rw [hmass] at hpm
  push_cast at hadj
  have hcomm : ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by rw [real_inner_comm])
  rw [hcomm] at hpm
  push_cast at hpm
  nlinarith [hpm, hadj]

end HarmonicMap
