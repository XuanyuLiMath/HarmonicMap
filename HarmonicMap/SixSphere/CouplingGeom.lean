module

public import HarmonicMap.SixSphere.CouplingAlpha
public import HarmonicMap.SixSphere.EvenOddPart

/-!
# The first harmonic of `V · p` as a pairing

`main.tex` lines 3307–3331. As `u · u = 1`, the parts satisfy `z_o · p = 0`, so `√s V · p = -(z_o -
v) · p`; this gives the first moments of `V · p`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The geometric identity: `√s ∫ (V·p) ⟨ξ,b⟩` is the negative of the sum over the
target coordinates of the cross pairings (`main.tex` lines 3319–3326). -/
theorem geom_identity (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) (b : 𝔼 6) :
    √(firstHarmonicMass u) * (∫ ξ, evenContraction u ξ * ⟪(ξ : 𝔼 6), b⟫ ∂(sphereMeasure (𝔼 6)))
      = -∑ α, ∫ ξ, (oddPart u ξ α - firstHarmonic u ξ α)
          * (⟪(ξ : 𝔼 6), b⟫ * (evenPart u ξ α - sphereAverage u α))
          ∂(sphereMeasure (𝔼 6)) := by
  have hsne : √(firstHarmonicMass u) ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  -- continuity
  have hbc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_sphere_evenPart hu
  have hzc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_sphere_oddPart hu
  have hvc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hWc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6) := hzc.sub hvc
  -- `⟪x, y⟫ = ∑ α, x α * y α` for real Euclidean space
  have hinner : ∀ (x y : 𝔼 k), (⟪x, y⟫ : ℝ) = ∑ α, x α * y α := fun x y => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun α _ => by rw [RCLike.inner_apply', RCLike.conj_to_real]
  -- `√s · (V·p) = ⟪v, p⟫`, so `⟪v, p⟫ = -⟪z - v, p⟫`
  have hsev : ∀ ξ : sphere (0 : 𝔼 6) 1, √(firstHarmonicMass u) * evenContraction u (ξ : 𝔼 6)
      = ⟪firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ := fun ξ => by
    rw [evenContraction, show normalizedHarmonic u (ξ : 𝔼 6)
        = (√(firstHarmonicMass u))⁻¹ • firstHarmonic u (ξ : 𝔼 6) from smul_apply _ _ _,
      real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  have hvW : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ)
        = -⟪oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ := fun ξ => by
    have h0 : (⟪oddPart u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) = 0 := by
      rw [real_inner_comm]; exact inner_evenPart_oddPart hu ξ.2
    rw [inner_sub_left, h0]; ring
  -- Step 1: `√s ∫ (V·p)⟨ξ,b⟩ = -∫ ⟪W, p⟫⟨ξ,b⟩`
  have hstep : √(firstHarmonicMass u)
        * (∫ ξ, evenContraction u ξ * ⟪(ξ : 𝔼 6), b⟫ ∂(sphereMeasure (𝔼 6)))
      = -∫ ξ, ⟪oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫
          * ⟪(ξ : 𝔼 6), b⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, hsev ξ, hvW ξ]; ring
  rw [hstep]
  -- Step 2: `∫ ⟪W, p⟫⟨ξ,b⟩ = ∑ α ∫ W_α ⟨ξ,b⟩ (p_α - ū_α)`
  have hcross : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), b⟫ : ℝ) * ((oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)) α
        * evenPart u (ξ : 𝔼 6) α) := fun α =>
    hbc.mul (((EuclideanSpace.proj α).continuous.comp hWc).mul
      ((EuclideanSpace.proj α).continuous.comp hpc))
  have hE : (∫ ξ, ⟪oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫
        * ⟪(ξ : 𝔼 6), b⟫ ∂(sphereMeasure (𝔼 6)))
      = ∑ α, ∫ ξ, (oddPart u ξ α - firstHarmonic u ξ α)
          * (⟪(ξ : 𝔼 6), b⟫ * (evenPart u ξ α - sphereAverage u α))
          ∂(sphereMeasure (𝔼 6)) := by
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ)
          * ⟪(ξ : 𝔼 6), b⟫)
        = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ α, (⟪(ξ : 𝔼 6), b⟫ : ℝ)
          * ((oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)) α * evenPart u (ξ : 𝔼 6) α) from by
      funext ξ
      rw [hinner (oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)) (evenPart u (ξ : 𝔼 6)),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring,
      integral_finsetSum _ (fun α _ => integrable_sphere_of_continuous 6 _ (hcross α))]
    refine Finset.sum_congr rfl fun α _ => ?_
    -- per-α: ∫ ⟨ξ,b⟩ W_α p_α = ∫ W_α ⟨ξ,b⟩ (p_α - ū_α)
    have hmoment : ∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) • (oddPart u ξ α - firstHarmonic u ξ α)
        ∂(sphereMeasure (𝔼 6)) = 0 := oddResidual_moment_zero hu α b
    have iWb : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), b⟫ : ℝ) * (oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
      (hbc.mul ((EuclideanSpace.proj α).continuous.comp hWc))
    have iWbp : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), b⟫ : ℝ) * ((oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α)
          * evenPart u (ξ : 𝔼 6) α)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (hbc.mul
        (((EuclideanSpace.proj α).continuous.comp hWc).mul
          ((EuclideanSpace.proj α).continuous.comp hpc)))
    have hsplit : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α)
            * (⟪(ξ : 𝔼 6), b⟫ * (evenPart u (ξ : 𝔼 6) α - sphereAverage u α))
          = (⟪(ξ : 𝔼 6), b⟫ : ℝ) * ((oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α)
              * evenPart u (ξ : 𝔼 6) α)
            - sphereAverage u α * ((⟪(ξ : 𝔼 6), b⟫ : ℝ)
              * (oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α)) := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
      integral_sub iWbp (iWb.const_mul (sphereAverage u α)), integral_const_mul]
    have hz : (∫ ξ, (⟪(ξ : 𝔼 6), b⟫ : ℝ) * (oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α)
        ∂(sphereMeasure (𝔼 6))) = 0 := by
      rw [← hmoment]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (smul_eq_mul _ _).symm)
    rw [hz, mul_zero, sub_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [PiLp.sub_apply]
  rw [hE]

end HarmonicMap
