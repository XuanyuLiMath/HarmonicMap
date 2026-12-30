module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Sphere.FirstMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# The radial moment and geometric displacement

III.1.24, `main.tex` lines 9895–9910. In matched frames the first
six coordinates pair with the link to give the moment M. Their
length is r, so the displacement integrand extends across both
poles as a difference of continuous functions.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : EuclideanSpace ℝ (Fin 7)) 1
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The length of the first six coordinates transported to the target frame. -/
theorem self_radial_norm (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (ξ : 𝕊) :
    ‖∑ i : Fin 6, (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ) • f i.castSucc‖ =
      Real.sqrt (1 - ⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2) := by
  have ho : Orthonormal ℝ (fun i : Fin 6 => f i.castSucc) :=
    f.orthonormal.comp Fin.castSucc (Fin.castSucc_injective 6)
  have h := e.sum_sq_inner_left (ξ : 𝔼)
  rw [Fin.sum_univ_castSucc, mem_sphere_zero_iff_norm.mp ξ.2, one_pow] at h
  let c := fun i : Fin 6 => (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ)
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, ho.inner_sum c c]
  simp only [c, conj_trivial, ← sq]
  exact congrArg Real.sqrt (eq_sub_of_add_eq h)

/-- The first six matched moments and the nonnegative geometric displacement.
At a pole the unnormalized vector is zero, and both integrands vanish. -/
theorem self_radial_moment {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let M := (∑ i : Fin 6, α i.castSucc) / 7
    let r := fun ξ : 𝕊 => Real.sqrt (1 - ⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2)
    let t := fun ξ : 𝕊 => ∑ i : Fin 6, (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ) • f i.castSucc
    M = (∫ ξ, ⟪u ξ, t ξ⟫ ∂μ) ∧
      (∫ ξ, r ξ ∂μ) - M = (∫ ξ, r ξ * (1 - ⟪u ξ, (r ξ)⁻¹ • t ξ⟫) ∂μ) ∧
      0 ≤ (∫ ξ, r ξ ∂μ) - M := by
  intro M r t
  have hu' : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hc (i : Fin 6) : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ht : Continuous t :=
    continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  have hr (ξ : 𝕊) : ‖t ξ‖ = r ξ := self_radial_norm e f ξ
  have Ir : Integrable r μ := by
    rw [← funext hr]
    exact integrable_sphere_of_continuous 6 _ ht.norm
  have It : Integrable (fun ξ : 𝕊 => (⟪u ξ, t ξ⟫ : ℝ)) μ :=
    integrable_sphere_of_continuous 6 _ (hu'.inner ht)
  have hM : M = ∫ ξ, ⟪u ξ, t ξ⟫ ∂μ := by
    have hi (i : Fin 6) : Integrable (fun ξ : 𝕊 =>
        (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫ : ℝ)) μ :=
      integrable_sphere_of_continuous 6 _ ((hc i).mul (hu'.inner continuous_const))
    simp only [M, t, inner_sum, real_inner_smul_right]
    rw [Finset.sum_div, integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sphere_integral_inner_mul_inner hu.contDiffOn, hA, real_inner_smul_left,
      real_inner_self_eq_norm_sq, f.norm_eq_one]
    norm_num
  refine ⟨hM, ?_, ?_⟩
  · rw [hM, ← integral_sub Ir It]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change r ξ - ⟪u ξ, t ξ⟫ = r ξ * (1 - ⟪u ξ, (r ξ)⁻¹ • t ξ⟫)
    by_cases hz : r ξ = 0
    · have ht₀ : t ξ = 0 := norm_eq_zero.mp ((hr ξ).trans hz)
      simp [hz, ht₀]
    · rw [real_inner_smul_right, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · rw [hM]
    apply sub_nonneg.mpr
    refine integral_mono It Ir fun ξ => ?_
    have h := real_inner_le_norm (u ξ) (t ξ)
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_mul, hr] at h
    exact h

end HarmonicMap
