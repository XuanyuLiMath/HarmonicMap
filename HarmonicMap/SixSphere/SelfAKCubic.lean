module

public import HarmonicMap.SixSphere.SelfAKAngular
public import HarmonicMap.SixSphere.SelfAKProjection
public import HarmonicMap.SixSphere.SelfAKLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shifted cubic mass

III.5A.1 of `main.tex`. Keep the multiplier contribution separate so that the
lowering and complementary spaces can be charged at different rates.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Exact cubic mass for a general lowering shift and a bound on the unshifted mass. -/
theorem self_ak_cubic (T S N W : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    (hw : Wᵀ = W) (hw₀ : W.trace = 0) (h a : ℝ) :
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin W w⟫) • w -
        (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin W w)
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A C : 𝕄 => (A * M * Cᵀ).trace
    let F := fun w : 𝔽 => θ T w • B P w
    let G := fun η : 𝕋 => degreePart 5 3 F η
    let I := ∫ η : 𝕋, ‖G η‖ ^ 2 ∂σ
    I ≤ 1.35 * ‖T‖ ^ 2 * ‖P‖ ^ 2 ∧
    (∫ η : 𝕋, ‖G η + (Real.sqrt 3 * a) • H η‖ ^ 2 ∂σ) =
      I + 2 * a * (0.6 * m S W - m N W - 1.5 * h * (T * Wᵀ).trace) +
        3 * a ^ 2 * ‖W‖ ^ 2 := by
  intro θ B P H M m F G I
  refine ⟨self_ak_projection T P ht ht₀, ?_⟩
  have cL (A : 𝕄) : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have cF : Continuous F :=
    ((continuous_const (y := Real.sqrt 24)).mul (continuous_id.inner (cL T))).smul
      ((continuous_const (y := Real.sqrt 6)).smul (cL P))
  have cH : Continuous H :=
    (continuous_const (y := (Real.sqrt 3)⁻¹)).smul
      ((((continuous_const (y := 2 * Real.sqrt 24)).mul
        (continuous_id.inner (cL W))).smul continuous_id).sub
        (((continuous_const (y := Real.sqrt 6)).mul (continuous_id.norm.pow 2)).smul (cL W)))
  have hh : degreePart 5 3 H =ᵐ[σ] fun η => H η := self_axes_cubic W hw hw₀
  have hnH : (∫ η : 𝕋, ‖H η‖ ^ 2 ∂σ) = ‖W‖ ^ 2 := (self_axes_isometry W hw hw₀).2
  have hx : Real.sqrt 3 * (∫ η : 𝕋, ⟪F η, H η⟫ ∂σ) =
      0.6 * m S W - m N W - 1.5 * h * (T * Wᵀ).trace := by
    simp only [F, real_inner_smul_left]
    exact (self_ak_angular T S N W ht ht₀ hs hs₀ hn hw hw₀ h).2
  refine (self_ak_lower_square F H cF cH hh (Real.sqrt 3 * a)).trans ?_
  rw [hnH, mul_pow, Real.sq_sqrt (by norm_num), ← hx]
  unfold I G
  ring

end HarmonicMap
