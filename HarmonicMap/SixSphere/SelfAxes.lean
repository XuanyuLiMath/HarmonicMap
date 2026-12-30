module

public import HarmonicMap.SixSphere.SelfAxesJoint
public import HarmonicMap.SixSphere.SelfAxesMean
public import HarmonicMap.SixSphere.SelfAxesSlice
import HarmonicMap.SixSphere.SelfAxesIntegral
import HarmonicMap.SixSphere.SelfAngularAffine

/-!
# The axis-spread constraint

III.2B.3, `main.tex` lines 11154–11178. Keep the spread matrix T
inside the test, so the multiplier in the last term is 54 times
its quadratic coordinate. The pairing with the cubic harmonic is
the dual coordinate T : Y₃ in (AX5).
-/

open MeasureTheory Metric Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- (AX5) assuming the two entries of the matched first moment formula. -/
theorem self_axes {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (a' : 𝔼) (h' : ∀ w, ⟪C w, a'⟫ = (0 : ℝ)) (ha' : ‖a'‖ = 1)
    (α : Fin 6 → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let X := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, Q t η i * (η : 𝔽) j ∂σ)
    let τ := fun t => (X t).trace / 6
    let K := fun t => X t - τ t • (1 : 𝕄)
    let S := fun t => (2 * Real.sqrt 6)⁻¹ • (K t + (K t)ᵀ)
    let M := 75 * Real.pi / 256
    let m := (∑ i, α i) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i => α i - m)
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    let Y := fun t => ∫ η : 𝕋, r t * ⟪Q t η, H η⟫ ∂σ
    let Z := fun t => ∫ η : 𝕋, r t * (θ η * N t η) ∂σ
    (∀ i j, Integrable (fun t => r t * S t i j) ν) →
    (∀ i j, (∫ t, r t * S t i j ∂ν) =
      if i = j then Real.sqrt 6 / 7 * (α i - m) else 0) →
    Tᵀ = T ∧ T.trace = 0 ∧ Integrable Y ν ∧ Integrable Z ν ∧
      54 * M * ‖T‖ ^ 2 + Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, Z t ∂ν) = 0 := by
  intro ν r F U p₀ y Q N X τ K S M m T L H θ Y Z hi he
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  obtain ⟨hs, ht, iu, hu'⟩ := self_axes_mean (S := S) (ν := ν) (r := r) α hi he
  obtain ⟨cH, cθ⟩ := self_axes_tests_continuous T
  obtain ⟨iY, iZ, hQ⟩ := self_axes_joint hu B C a h ha a' h' ha' cH cθ
  have iy : Integrable Y ν := iY.integral_prod_left
  have iz : Integrable Z ν := iZ.integral_prod_left
  refine ⟨hs, ht, iy, iz, ?_⟩
  rw [mul_assoc (54 : ℝ) M]
  refine self_axes_integral 54 (Real.sqrt 3) iu iy iz hu' ?_
  filter_upwards [hQ] with t hq
  have heq : (∑ i, ∑ j, T i j * S t i j) + Real.sqrt 3 * (∫ η : 𝕋, ⟪Q t η, H η⟫ ∂σ) +
      (∫ η : 𝕋, θ η * N t η ∂σ) = 0 :=
    self_axes_slice (b := Q t) hq.1 T hs ht (N t) hq.2
  change r t * (∑ i, ∑ j, T i j * S t i j) + Real.sqrt 3 * Y t + Z t = 0
  unfold Y Z
  rw [integral_const_mul, integral_const_mul, mul_left_comm (Real.sqrt 3) (r t),
    ← mul_add, ← mul_add, heq, mul_zero]

end HarmonicMap
