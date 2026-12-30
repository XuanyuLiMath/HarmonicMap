module

public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfTargetSlice
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Transfer of the strong mean correction to the cylinder

III.2B.3, `main.tex` lines 11090–11151. The strong height and the
pairing with the matched frame each contribute one radius. Their
product contributes the squared radius in the coefficient L.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The adjoint of an angular isometry recovers the six coordinates orthogonal to the axis. -/
theorem self_adjacent_frame_inverse (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (ξ : 𝔼) :
    ξ = B (B.toContinuousLinearMap.adjoint ξ) + (⟪ξ, a⟫ : ℝ) • a := by
  let A : 𝔽 × ℝ →ₗ[ℝ] 𝔼 := B.toLinearMap.coprod (LinearMap.id.smulRight a)
  let P := fun x : 𝔼 => (B.toContinuousLinearMap.adjoint x, (⟪x, a⟫ : ℝ))
  have hp : Function.LeftInverse P A := by
    rintro ⟨w, t⟩
    change (B.toContinuousLinearMap.adjoint (B w + t • a), (⟪B w + t • a, a⟫ : ℝ)) = (w, t)
    apply Prod.ext
    · refine ext_inner_left ℝ fun v => ?_
      change ⟪v, B.toContinuousLinearMap.adjoint (B w + t • a)⟫ = ⟪v, w⟫
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪B v, B w + t • a⟫ = ⟪v, w⟫
      rw [inner_add_right, B.inner_map_map, real_inner_smul_right, h, mul_zero, add_zero]
    · change ⟪B w + t • a, a⟫ = t
      rw [inner_add_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq, ha,
        one_pow, mul_one, zero_add]
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hp.injective
  obtain ⟨q, rfl⟩ := hs ξ
  exact (congrArg A (hp q)).symm

/-- The whole-sphere integrand in (AF) and its expression in height and angle. -/
theorem self_adjacent_transport {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ht : ∀ w, T (B w) = C w) (j : 𝔽) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.10 * z ξ ^ 2
    let g := fun ξ : 𝔼 => (⟪ξ, B j⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let S := fun ξ => -75 * 1.69 * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * g ξ * τ ξ)
    let ν := (μ).map (fun ξ : 𝕊 => z ξ)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let y := fun t w => (⟪u (F t w), C j⟫ : ℝ)
    let g₀ := fun t w => (⟪w, C.toContinuousLinearMap.adjoint (u (F t w))⟫ : ℝ)
    let θ := fun w : 𝔽 => (⟪w, j⟫ : ℝ)
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let R := fun t w => -75 * 1.69 * y t w - 2 * (8.67 + 1.02 * t ^ 2) * y t w +
      (M t * y t w * g₀ t w - L t * θ w * g₀ t w)
    Integrable (fun ξ : 𝕊 => S ξ) μ →
    Integrable (fun q : ℝ × 𝕋 => R q.1 q.2) (ν.prod σ) ∧
      (∫ ξ : 𝕊, S ξ ∂μ) = ∫ t, ∫ η : 𝕋, R t η ∂σ ∂ν := by
  intro z k g τ p S ν r F y g₀ θ M L R hi
  obtain ⟨iS, hS⟩ := self_angular_fubini B a h ha B.toContinuousLinearMap.adjoint
    (self_adjacent_frame_inverse B a h ha) S hi
  have he (t : ℝ) (hr : 0 < 1 - t ^ 2) (η : 𝕋) : S (F t η) = R t η := by
    let ξ := F t (η : 𝔽)
    have hr' : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hr.le
    have hz : z ξ = t := by
      unfold z ξ F
      rw [inner_add_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq, ha,
        one_pow, mul_one, zero_add]
    have hg : g ξ = r t * θ η := by
      have hj : ⟪a, B j⟫ = (0 : ℝ) := (real_inner_comm _ _).trans (h j)
      unfold g ξ F θ
      rw [inner_add_left, B.inner_map_map, real_inner_smul_left, real_inner_smul_left,
        hj, mul_zero, add_zero]
    have hξ : T ξ = r t • C η := by
      unfold ξ F
      rw [map_add, ht, map_smul T t a, hT, smul_zero, add_zero, map_smul]
    have hp : p ξ = y t η := by unfold p y ξ; rw [ht]
    have hτ : τ ξ = r t * g₀ t η := by
      obtain ⟨-, -, -, -, hc, -⟩ := self_target_slice hu B C a (C j) h ha (r t) t
        (by rw [hr', sub_add_cancel]) η
      unfold τ
      rw [hξ, real_inner_smul_right]
      exact congrArg (r t * ·) hc
    change S ξ = R t η
    unfold S R k M L
    rw [hp, hz, hτ, hg, ← hr']
    ring
  have ht' : ∀ᵐ q : ℝ × 𝕋 ∂ν.prod σ, 0 < 1 - q.1 ^ 2 :=
    Measure.quasiMeasurePreserving_fst.ae (self_angular_poles a ha).1
  refine ⟨iS.congr (ht'.mono fun q hq => he q.1 hq q.2), hS.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [(self_angular_poles a ha).1] with t hr
  exact integral_congr_ae (Filter.Eventually.of_forall (he t hr))

end HarmonicMap
