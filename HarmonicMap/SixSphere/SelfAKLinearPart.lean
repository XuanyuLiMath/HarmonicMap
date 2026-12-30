module

public import HarmonicMap.SixSphere.SelfAKProjection
import Mathlib.Tactic.Ring

/-!
# The linear projection of the strong multiplier

III.5A.1 of `main.tex`. Take the lowering projection separately in each target
component, preserving the right action of the multiplier.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_part_row (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (a : 𝔽) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    ⇑(harmonicProj 5 1 (fun η : 𝕋 => θ η * (Real.sqrt 6 * ⟪(η : 𝔽), a⟫))) =ᵐ[σ]
      fun η => Real.sqrt 6 * (Real.sqrt 24 / 4) * ⟪Matrix.toEuclideanLin T η, a⟫ := by
  intro θ
  obtain ⟨hφ, hd⟩ := self_multiplier_projection T hs ht
  let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
  let c := Real.sqrt 24 * Real.sqrt 6
  have hp : (fun η : 𝕋 => θ η * (Real.sqrt 6 * ⟪(η : 𝔽), a⟫)) =ᵐ[σ]
      ⇑(c • sphereMul 5 a φ) := by
    filter_upwards [Lp.coeFn_smul c (sphereMul 5 a φ), coeFn_sphereMul 5 a φ,
      hφ] with η hc ha h
    rw [hc, Pi.smul_apply, smul_eq_mul, ha, h]
    unfold c θ
    ring
  rw [harmonicProj_of_ae_eq hp, map_smul]
  change ⇑(c • dirStep 5 1 a φ) =ᵐ[σ] _
  filter_upwards [Lp.coeFn_smul c (dirStep 5 1 a φ), hd a] with η hc ha
  rw [hc, Pi.smul_apply, smul_eq_mul, ha, real_inner_comm a]
  unfold c
  ring

/-- Linear projection in (5A.1), including when the multiplier is zero. -/
theorem self_ak_linear_part (T P : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let M := (Real.sqrt 24 / 4) • T
    degreePart 5 1 (fun w => θ w • B P w) =ᵐ[σ] fun η => B (P * M) η := by
  intro θ B M
  let R := fun i : Fin 6 => (WithLp.toLp 2 (P i) : 𝔽)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = (Matrix.toEuclideanLin P w i : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  filter_upwards [ae_all_iff.mpr fun i => ak_part_row T hs ht (R i)] with η h
  ext i
  have hi := h i
  simp only [hR] at hi
  change harmonicProj 5 1 (fun ξ : 𝕋 =>
    θ ξ * (Real.sqrt 6 * Matrix.toEuclideanLin P ξ i)) η =
    Real.sqrt 6 * Matrix.toEuclideanLin (P * M) η i
  refine hi.trans ?_
  unfold M
  rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  have he : Matrix.toEuclideanLin (P * T) η =
      Matrix.toEuclideanLin P (Matrix.toEuclideanLin T η) := by
    exact LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 P T) (η : 𝔽)
  rw [he]

end HarmonicMap
