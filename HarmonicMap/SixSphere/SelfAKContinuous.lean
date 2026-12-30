module

public import HarmonicMap.SixSphere.SelfAKProjection
import HarmonicMap.Sphere.LadderPolar
import Mathlib.Tactic.Ring

/-!
# Continuity of the projected cubic mass

III.5A.1 of `main.tex`. The projection of each row is a fixed linear map of
the coefficient matrix, including at zero spread.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

private theorem ak_projection_continuous_row (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (i : Fin 6) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    let F := fun (P : 𝕄) (w : 𝔽) => θ w • (Real.sqrt 6 • Matrix.toEuclideanLin P w)
    Continuous (fun P => harmonicProj 5 3 (fun η : 𝕋 => F P η i)) := by
  intro θ F
  let R := fun A : 𝕄 => (WithLp.toLp 2 (A i) : 𝔽)
  let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
  let c := Real.sqrt 24 * Real.sqrt 6
  let L : 𝕄 →ₗ[ℝ] 𝓛 :=
    { toFun := fun A => sphereMul 5 (R A) φ
      map_add' := fun A B => sphereMul_add (R A) (R B) φ
      map_smul' := fun d A => sphereMul_smul d (R A) φ }
  have hR (P : 𝕄) (w : 𝔽) : ⟪w, R P⟫ = Matrix.toEuclideanLin P w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  let H := (sphericalHarmonic 5 3).starProjection
  have he (P : 𝕄) : harmonicProj 5 3 (fun η : 𝕋 => F P η i) = H (c • L P) := by
    apply harmonicProj_of_ae_eq
    filter_upwards [Lp.coeFn_smul c (L P), coeFn_sphereMul 5 (R P) φ,
      (self_multiplier_projection T hs ht).1] with η hc ha hφ
    change θ η * (Real.sqrt 6 * Matrix.toEuclideanLin P η i) = _
    rw [hc, Pi.smul_apply, smul_eq_mul]
    change _ = c * (sphereMul 5 (R P) φ η)
    rw [ha, hR, hφ]
    unfold θ c
    ring
  simp_rw [he]
  exact H.continuous.comp ((continuous_const (y := c)).smul L.continuous_of_finiteDimensional)

/-- Continuity in the linear profile of the squared projected mass in (5A.2). -/
theorem self_ak_projection_continuous (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    let F := fun (P : 𝕄) (w : 𝔽) => θ w • (Real.sqrt 6 • Matrix.toEuclideanLin P w)
    Continuous (fun P => ∫ η : 𝕋, ‖degreePart 5 3 (F P) η‖ ^ 2 ∂σ) := by
  intro θ F
  let G := fun P (i : Fin 6) => harmonicProj 5 3 (fun η : 𝕋 => F P η i)
  have he (P : 𝕄) : (∫ η : 𝕋, ‖degreePart 5 3 (F P) η‖ ^ 2 ∂σ) = ∑ i, ‖G P i‖ ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq (degreePart 5 3 (F P) _)]
    change (∫ η : 𝕋, ∑ i, G P i η ^ 2 ∂σ) = _
    rw [integral_finsetSum _ fun i _ => (Lp.memLp (G P i)).integrable_sq]
    refine sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl]
    simp only [sq]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (ak_projection_continuous_row T hs ht i).norm.pow 2

end HarmonicMap
