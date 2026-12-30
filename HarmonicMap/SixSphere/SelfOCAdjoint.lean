module

public import HarmonicMap.SixSphere.SelfOCInner
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The adjoint of the lowering isometry

III.5D.3 of `main.tex`. Testing the adjoint on a vector
recovers the average and the first moment of the radial component.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

variable {L : 𝔽 →ₗᵢ[ℝ] 𝓔}

/-- The adjoint coordinate of a field characterized by its angular pairings. -/
theorem self_oc_adjoint (P : 𝓔) {G : 𝕋 → 𝔽} (hg : Continuous G)
    (hp : ∀ v, ⟪L v, P⟫ = ∫ η : 𝕋, ⟪(Real.sqrt 5)⁻¹ •
      ((6 * ⟪(η : 𝔽), v⟫) • (η : 𝔽) - v), G η⟫ ∂σ) :
    L.toContinuousLinearMap.adjoint P =
      (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η : 𝕋, ⟪(η : 𝔽), G η⟫ • (η : 𝔽) ∂σ) -
        ∫ η, G η ∂σ) := by
  let A := fun η : 𝕋 => ⟪(η : 𝔽), G η⟫ • (η : 𝔽)
  have ia : Integrable A σ := integrable_sphere_of_continuous 5 _
    ((continuous_subtype_val.inner (𝕜 := ℝ) hg).smul continuous_subtype_val)
  have ig := integrable_sphere_of_continuous 5 G hg
  refine ext_inner_left ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, hp,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right, ← integral_inner ia,
    ← integral_inner ig, ← integral_const_mul, ← integral_sub
      ((ia.const_inner v).const_mul _) (ig.const_inner v), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only [A]
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (η : 𝔽) v]
  ring

/-- Representatives of the fixed lowering isometry in vector notation. -/
theorem self_oc_vector
    (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (v : 𝔽) (i : Fin 6) :
    ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      ((Real.sqrt 5)⁻¹ • ((6 * ⟪(η : 𝔽), v⟫) • (η : 𝔽) - v)) i := by
  filter_upwards [hl v i] with η h
  rw [h, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_inv_mul]

/-- Explicit lowering coordinate of the angular projection. -/
theorem self_oc_coordinate
    (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    {G : 𝕋 → 𝔽} (hg : Continuous G) :
    let P : 𝓔 := WithLp.toLp 2 (fun i => ⟨harmonicProj 5 2 (fun η => G η i),
      harmonicProj_mem 5 2 _⟩)
    L.toContinuousLinearMap.adjoint P =
      (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η : 𝕋, ⟪(η : 𝔽), G η⟫ • (η : 𝔽) ∂σ) -
        ∫ η, G η ∂σ) := by
  intro P
  exact self_oc_adjoint P hg (fun v => self_oc_test (L v) (self_oc_vector hl v) hg)

end HarmonicMap
