module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.Isometry
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unshifted first angular matrix of the odd link

III.3B.3 and III.6A.1 of `main.tex`, (DE5). Angular reflection changes
the sign of the coordinate test. The odd part therefore gives the
average of the two moment matrices before subtracting the identity.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hr_matrix_entry (g h : 𝔽 → ℝ) (i j : Fin 6)
    (cg : Continuous fun η : 𝕋 => g η) (ch : Continuous fun η : 𝕋 => h η) :
    Real.sqrt 6 * (∫ η : 𝕋, (g η - h (-(η : 𝔽))) / 2 * (η : 𝔽) j ∂σ) =
      (Real.sqrt 6)⁻¹ * (1 / 2 * ((6 * ∫ η : 𝕋, (g η - (η : 𝔽) i) * (η : 𝔽) j ∂σ) +
        (6 * ∫ η : 𝕋, (h η - (η : 𝔽) i) * (η : 𝔽) j ∂σ)) + if i = j then 1 else 0) := by
  have hc (k : Fin 6) : Continuous (fun η : 𝕋 => (η : 𝔽) k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hn : Continuous (fun η : 𝕋 => h (-(η : 𝔽))) := ch.comp continuous_neg
  have hi {v : 𝕋 → ℝ} (hv : Continuous v) : Integrable (fun η => v η * (η : 𝔽) j) σ :=
    integrable_sphere_of_continuous 5 _ (hv.mul (hc j))
  have he : (∫ η : 𝕋, h (-(η : 𝔽)) * (η : 𝔽) j ∂σ) =
      -(∫ η : 𝕋, h η * (η : 𝔽) j ∂σ) := by
    rw [← sphere_integral_comp_isometry (d := 5) (LinearIsometryEquiv.neg ℝ)
      (fun w => h w * w j), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    change h (-(η : 𝔽)) * (η : 𝔽) j = -(h (-(η : 𝔽)) * (-(η : 𝔽) j))
    rw [mul_neg, neg_neg]
  have hm : (∫ η : 𝕋, (η : 𝔽) i * (η : 𝔽) j ∂σ) = (if i = j then 1 else 0) / 6 := by
    have h' := sphere_inner_moment 5 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h'
    simpa only [EuclideanSpace.single, PiLp.single_apply, eq_comm, Nat.cast_ofNat,
      show (5 : ℝ) + 1 = 6 by norm_num] using h'
  simp only [div_mul_eq_mul_div, sub_mul, integral_div]
  have hs : Real.sqrt 6 ≠ 0 := by positivity
  rw [integral_sub (hi cg) (hi hn), he, integral_sub (hi cg) (hi (hc i)),
    integral_sub (hi ch) (hi (hc i)), hm, ← mul_right_inj' hs,
    mul_inv_cancel_left₀ hs, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  ring

/-- The normalized first moment of the odd link restores the subtracted coordinate. -/
theorem self_hr_matrix {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 * ∫ η : 𝕋,
      H i (Z t η) * (η : 𝔽) j ∂σ)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    ∀ t ∈ Icc (-1 : ℝ) 1,
      A t = (Real.sqrt 6)⁻¹ • ((1 / 2 : ℝ) • (A₀ t + A₀ (-t)) + 1) := by
  intro B a r Z y H A A₀ t ht
  obtain ⟨L, hL, hl, -⟩ := self_angular_frame e
  have cu := (self_adjacent_continuous hu L a hl (e.norm_eq_one _)).1
  rw [show ⇑L = B from funext hL] at cu
  have hz (w : 𝔽) : Z (-t) (-w) = -Z t w := by
    unfold Z r
    rw [← show ⇑L = B from funext hL, neg_sq, smul_neg, map_neg, neg_smul, neg_add]
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  ext i j
  have cy (z : ℝ) (h : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => y i (Z z η) :=
    (self_aw_slice (g := fun z η => u (Z z η)) cu h).inner (continuous_const (y := f i.castSucc))
  simp only [A, A₀, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, H, ← hz]
  exact hr_matrix_entry (fun w => y i (Z t w)) (fun w => y i (Z (-t) w)) i j
    (cy t ht) (cy (-t) ht')

end HarmonicMap
