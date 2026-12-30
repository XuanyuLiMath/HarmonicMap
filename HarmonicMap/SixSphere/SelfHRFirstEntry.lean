module

public import HarmonicMap.SixSphere.SelfAngularFirst
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The degree-one matrix entries

III.3B.3 and III.6A.1 of `main.tex`, (DE5). The first moment is
unchanged by passing to the odd part. In the matched frames it is
diagonal, with the angular coordinate normalization contributing √6.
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

/-- Testing the full odd first angular matrix against the radius recovers the frame. -/
theorem self_hr_first_entry {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 =>
      Real.sqrt 6 * ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    ∀ i j : Fin 6, (∫ t, r t * A t i j ∂ν) =
      if i = j then Real.sqrt 6 * (α i.castSucc / 7) else 0 := by
  intro B a r Z ν y H A i j
  let g := fun ξ : 𝔼 => (⟪ξ, e j.castSucc⟫ : ℝ) * H i ξ
  let G := fun ξ : 𝔼 => (⟪ξ, e j.castSucc⟫ : ℝ) * y i ξ
  have ch : Continuous fun ξ : 𝕊 => H i ξ :=
    continuous_sphere_restrict (self_cyl_parity hu (f i.castSucc) a).2.1.continuousOn
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have ig : Integrable (fun ξ : 𝕊 => g ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_subtype_val.inner continuous_const).mul ch)
  have iG : Integrable (fun ξ : 𝕊 => G ξ) μ :=
    integrable_sphere_of_continuous 6 _
      ((continuous_subtype_val.inner continuous_const).mul (cu.inner continuous_const))
  have he : (∫ ξ : 𝕊, g ξ ∂μ) = ∫ ξ : 𝕊, G ξ ∂μ := by
    rw [← sub_eq_zero, ← integral_sub ig iG]
    apply sphere_integral_eq_zero_of_odd (d := 6) (f := fun ξ => g ξ - G ξ)
    intro ξ
    simp only [g, G, H, inner_neg_left, neg_neg]
    ring
  obtain ⟨L, P, hL, h, hc, hp, hi, -⟩ := self_angular_coordinates e
  have hB : ⇑L = B := funext hL
  have hf := (self_angular_fubini L a h (e.norm_eq_one _) P hp g ig).2
  rw [hB] at hf
  calc
    _ = Real.sqrt 6 * (∫ ξ : 𝕊, g ξ ∂μ) := by
      rw [hf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change r t * (Real.sqrt 6 * ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ) =
        Real.sqrt 6 * ∫ η : 𝕋, g (Z t η) ∂σ
      rw [mul_left_comm, ← integral_const_mul (r t)]
      refine congrArg (Real.sqrt 6 * ·) (integral_congr_ae (ae_of_all _ fun η => ?_))
      have hz : ⟪Z t η, e j.castSucc⟫ = r t * (η : 𝔽) j := by
        rw [← hc]
        unfold Z
        rw [← hB, hi]
        rfl
      change r t * (H i (Z t η) * (η : 𝔽) j) = g (Z t η)
      unfold g
      rw [hz]
      ring
    _ = _ := by
      rw [he]
      unfold G y
      rw [sphere_integral_inner_mul_inner hu.contDiffOn, hA, real_inner_smul_left]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, f.norm_eq_one]
        norm_num
      · have hji : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective 6 h.symm)
        rw [ite_eq_right hij, f.orthonormal.2 hji, mul_zero, zero_div, mul_zero]

end HarmonicMap
