module

public import HarmonicMap.SixSphere.SelfModeFormIntegral
public import Mathlib.LinearAlgebra.Matrix.Trace
import HarmonicMap.SixSphere.SelfAngularLinear
import HarmonicMap.Sphere.Moments
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-!
# Angular pairing of a constant and a linear field

III.2C.4 and III.5E.2 of `main.tex`. The three second moments in the
zero-to-one pairing give the transpose, the matrix itself and the trace.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_five_trace (M : 𝕄) :
    (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin M η⟫ ∂σ) = M.trace / 6 := by
  let L := Matrix.toEuclideanLin M
  have hc : Continuous fun η : 𝕋 => L η :=
    L.continuous_of_finiteDimensional.comp continuous_subtype_val
  have ht := (self_angular_linear (b := L) hc).2
  have hm : Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, L η i * (η : 𝔽) j ∂σ) = M := by
    ext i j
    let v : 𝔽 := WithLp.toLp 2 (M i)
    have hv (w : 𝔽) : ⟪w, v⟫ = (L w i : ℝ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    have h := sphere_inner_moment 5 v (EuclideanSpace.single j 1)
    simp only [hv, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      Nat.cast_ofNat] at h
    rw [Matrix.of_apply, h]
    change 6 * (M i j / (5 + 1)) = M i j
    ring
  rw [hm] at ht
  exact ht.symm

/-- The three terms of the zero-to-one interaction in (OC5), with the raw moment matrix. -/
theorem self_oc_five_mode (F : 𝔽) (M : 𝕄) {x y : Fin 6 → 𝓛}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) k)
    (J d e : 𝔽) :
    selfModeInteraction J d e x y =
      (⟪J, Matrix.toEuclideanLin Mᵀ F⟫ + ⟪d, Matrix.toEuclideanLin M F⟫ +
        M.trace * ⟪e, F⟫) / 6 := by
  have ht (w v : 𝔽) : ⟪Matrix.toEuclideanLin M w, v⟫ =
      ⟪w, Matrix.toEuclideanLin Mᵀ v⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  have hF (w : 𝔽) : ⟪F, Matrix.toEuclideanLin M w⟫ =
      ⟪w, Matrix.toEuclideanLin Mᵀ F⟫ := by
    rw [real_inner_comm _ F, ht]
  rw [self_mode_form_integral (B := fun _ => F) (C := Matrix.toEuclideanLin M) hx hy]
  simp_rw [hF, ht]
  rw [sphere_inner_moment, sphere_inner_moment, integral_mul_const, oc_five_trace,
    ← ht F d, real_inner_comm d (Matrix.toEuclideanLin M F), real_inner_comm e F, Nat.cast_ofNat]
  ring

end HarmonicMap
