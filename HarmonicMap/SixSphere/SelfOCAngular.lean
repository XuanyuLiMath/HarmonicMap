module

public import HarmonicMap.SixSphere.SelfOCAdjoint
public import HarmonicMap.SixSphere.SelfOCTheta
public import HarmonicMap.SixSphere.SelfOCThetaMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two angular bounds in the odd pairing

III.5D.3 of `main.tex`. The lowering projection of the
quadratic multiplier is obtained from its fourth moment. The full
quadratic supplies a bound on the orthogonal complement.
-/

open MeasureTheory Set
open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized lowering coordinate of the quadratic multiplier in (LI). -/
theorem self_oc_multiplier (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (F : 𝔽) (P : 𝓔) (hp : ∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η : 𝕋 => selfAKTheta K η * F i) :
    L.toContinuousLinearMap.adjoint P =
      (Real.sqrt 24 / (4 * Real.sqrt 5)) • Matrix.toEuclideanLin K F := by
  let G := fun η : 𝕋 => selfAKTheta K η • F
  have he : ∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η => G η i := hp
  have cg : Continuous G := by
    have hc : Continuous fun η : 𝕋 => Matrix.toEuclideanLin K η :=
      (Matrix.toEuclideanLin K).continuous_of_finiteDimensional.comp continuous_subtype_val
    exact (continuous_const.mul (continuous_subtype_val.inner (𝕜 := ℝ) hc)).smul continuous_const
  rw [self_oc_adjoint P cg (fun v => self_oc_inner (L v) P (self_oc_vector hl v) he),
    self_oc_zero_mean P he, sub_zero]
  unfold G
  simp_rw [real_inner_smul_right]
  rw [self_oc_theta K hs ht, smul_smul, smul_smul]
  congr 1
  ring

/-- Both estimates use the same quadratic map, including at zero spread. -/
theorem self_oc_angular (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hk : ‖K‖ ≤ 7.114 * p)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5) :
    ∃ N : 𝔽 →L[ℝ] 𝓔, (∀ w, ‖L.toContinuousLinearMap.adjoint (N w)‖ ≤ 3.56 * p * ‖w‖) ∧
      (∀ w, ‖N w‖ ≤ 7.114 * p * ‖w‖) ∧
      ∀ w (P : 𝓔) (G : 𝕋 → 𝔽), (∀ i, ⇑(↑(P i) : 𝓛) =ᵐ[σ] fun η => G η i) →
        ⟪N w, P⟫ = ∫ η : 𝕋, selfAKTheta K η * ⟪w, G η⟫ ∂σ := by
  refine (self_oc_theta_map K hs ht hk).imp ?_
  intro N hN
  refine ⟨fun w => ?_, fun w => (hN w).1, fun w P G hP => ?_⟩
  · exact (congrArg norm (self_oc_multiplier K hs ht hl w (N w) (hN w).2)).trans_le
      (self_oc_theta_bound K hs ht hk w)
  · refine (self_oc_inner (N w) P (F := fun η => selfAKTheta K η • w) (G := G)
      (hN w).2 hP).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
      real_inner_smul_left _ _ _)

end HarmonicMap
