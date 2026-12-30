module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfMultiplierLinear
import HarmonicMap.SixSphere.SelfWJNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic projection of the angular multiplier times a linear field

III.5A.1 of `main.tex`. Apply the sharp upward estimate in (2C.3)
to each row of the linear field and sum the squared masses.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_projection_row (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (a : 𝔽) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    ‖harmonicProj 5 3 (fun η : 𝕋 => θ η * (Real.sqrt 6 * ⟪(η : 𝔽), a⟫))‖ ^ 2 ≤
      1.35 * ‖T‖ ^ 2 * ‖a‖ ^ 2 := by
  intro θ
  obtain ⟨U, hu, htr, hn, he⟩ := self_wj_normalize T hs ht
  let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin U η⟫)
  let c := ‖T‖ * Real.sqrt 6
  have hθ (η : 𝕋) : θ η = ‖T‖ * ⟪(η : 𝔽), Matrix.toEuclideanLin U η⟫ := by
    unfold θ
    linarith only [he η]
  have hp : (fun η : 𝕋 => θ η * (Real.sqrt 6 * ⟪(η : 𝔽), a⟫)) =ᵐ[σ]
      ⇑(c • sphereMul 5 a φ) := by
    filter_upwards [Lp.coeFn_smul c (sphereMul 5 a φ), coeFn_sphereMul 5 a φ,
      (self_multiplier_projection U hu htr).1] with η hc ha hφ
    rw [hc, Pi.smul_apply, smul_eq_mul, ha, hφ, hθ]
    unfold c
    ring
  rw [harmonicProj_of_ae_eq hp, map_smul]
  change ‖c • dirStep 5 3 a φ‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, show c ^ 2 = ‖T‖ ^ 2 * 6 by
    unfold c
    rw [mul_pow, Real.sq_sqrt (by norm_num)]]
  have h : 6 * ‖dirStep 5 3 a φ‖ ^ 2 ≤ 1.35 * ‖a‖ ^ 2 :=
    (self_multiplier_linear U hu htr hn a).2.2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖T‖)]

/-- The degree-three mass of the normalized product is bounded by the two matrix masses. -/
theorem self_ak_projection (T P : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    let B := fun w : 𝔽 => Real.sqrt 6 • Matrix.toEuclideanLin P w
    let F := fun w : 𝔽 => θ w • B w
    (∫ η : 𝕋, ‖degreePart 5 3 F η‖ ^ 2 ∂σ) ≤ 1.35 * ‖T‖ ^ 2 * ‖P‖ ^ 2 := by
  intro θ B F
  let R := fun i : Fin 6 => (WithLp.toLp 2 (P i) : 𝔽)
  let G := fun i : Fin 6 => harmonicProj 5 3 (fun η : 𝕋 => F η i)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = (Matrix.toEuclideanLin P w i : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hP : ‖P‖ ^ 2 = ∑ i, ‖R i‖ ^ 2 := by
    simp only [self_ak_frobenius, EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [EuclideanSpace.real_norm_sq_eq (degreePart 5 3 F _)]
  change (∫ η : 𝕋, ∑ i, G i η ^ 2 ∂σ) ≤ _
  rw [integral_finsetSum _ fun i _ => (Lp.memLp (G i)).integrable_sq, hP, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : (∫ η : 𝕋, G i η ^ 2 ∂σ) = ‖G i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl]
    simp only [sq]
  rw [hi]
  have h := ak_projection_row T hs ht (R i)
  simp only [hR] at h
  exact h

end HarmonicMap
