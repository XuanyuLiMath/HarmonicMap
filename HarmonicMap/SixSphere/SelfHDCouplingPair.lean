module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAKLowerProfile
public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfAngularLinear
import HarmonicMap.SixSphere.SelfAWTwoLinear
import HarmonicMap.SixSphere.SelfModeCubicPair
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Sphere.TensorStep
import Mathlib.Tactic.NormNum

/-!
# Pairing the first angular field with the cubic

III.5A.1, (5A.1)–(5A.2) of `main.tex`. The multiplier pairs with the
first and third projections. The lowering test of the symmetric first
moment gives the inner product of the two normalized contractions.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_cubic_project (F G : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η) :
    (∫ η : 𝕋, ⟪degreePart 5 3 F η, degreePart 5 3 G η⟫ ∂σ) =
      ∫ η : 𝕋, ⟪F η, degreePart 5 3 G η⟫ ∂σ := by
  let P := fun k => harmonicProj 5 3 (fun η : 𝕋 => F η k)
  let Q := fun k => harmonicProj 5 3 (fun η : 𝕋 => G η k)
  have h (k : Fin 6) : MemLp (fun η : 𝕋 => F η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hF)
  have hi (i) : Integrable (fun η : 𝕋 => F η i * Q i η) σ :=
    (h i).integrable_mul (Lp.memLp (Q i))
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  change (∫ η : 𝕋, ∑ i, P i η * Q i η ∂σ) = ∫ η : 𝕋, ∑ i, F η i * Q i η ∂σ
  rw [integral_finsetSum _ fun i _ => integrable_coeFn_mul (P i) (Q i),
    integral_finsetSum _ fun i _ => hi i]
  refine sum_congr rfl fun i _ => ?_
  have hm : Q i ∈ sphericalHarmonic 5 3 := harmonicProj_mem 5 3 _
  rw [← inner_eq_integral_of_aeeq (P i) (Q i) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl,
    ← inner_eq_integral_of_aeeq _ (Q i) (h i).coeFn_toLp Filter.EventuallyEq.rfl]
  unfold P
  rw [harmonicProj_of_ae_eq (h i).coeFn_toLp.symm, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hm]

private theorem hd_cubic_lower (F : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η)
    (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    (∫ η : 𝕋, ⟪selfAKLower T η, degreePart 5 3 F η⟫ ∂σ) =
      ∫ η : 𝕋, ⟪F η, selfAKLower T η⟫ ∂σ := by
  have h : degreePart 5 3 (selfAKLower T) =ᵐ[σ] fun η => selfAKLower T η :=
    self_axes_cubic T hs ht
  refine Eq.trans ?_ ((hd_cubic_project F (selfAKLower T) hF).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [h] with η he
    rw [he, real_inner_comm]
  · refine integral_congr_ae ?_
    filter_upwards [h] with η he
    rw [he]

/-- The three common cubic pairings before multiplication by the radial factors. -/
theorem self_hd_coupling_pair (F : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η)
    (T : 𝕄) (hT : Tᵀ = T) (ht : T.trace = 0)
    (M : 𝕄) (hm : M = Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ)) :
    let S := selfAKSym M
    let P := S + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)
    let B₁ := degreePart 5 1 F
    let B₃ := degreePart 5 3 F
    let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let A := (selfModeU 1)⁻¹ • (∑ k, degreeStep 5 2 k (x 1 k))
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x 3 k))
    (∫ η : 𝕋, ⟪selfAKProduct T P η, B₃ η⟫ ∂σ) =
      (∫ η : 𝕋, selfAKTheta T η * ⟪B₁ η, B₃ η⟫ ∂σ) ∧
    (∫ η : 𝕋, ⟪selfAKLower S η, B₃ η⟫ ∂σ) = ⟪A, L⟫ ∧
    (∫ η : 𝕋, ⟪selfAKLower T η, B₃ η⟫ ∂σ) = ∫ η : 𝕋, ⟪F η, selfAKLower T η⟫ ∂σ := by
  intro S P B₁ B₃ x A L
  obtain ⟨hs, hs₀, -, he, -⟩ := self_ak_frame M
  refine ⟨?_, ?_, hd_cubic_lower F hF T hT ht⟩
  · have hb : B₁ =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) := by
      rw [hm]
      exact (self_angular_linear hF).1
    refine (hd_cubic_project _ F ((self_ak_product_field T P).comp continuous_subtype_val)).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hb] with η hη
    have h₁ : B₁ η = selfAKLinear P η := by
      rw [hη, he, map_smul, LinearMap.smul_apply]
      rfl
    rw [h₁, real_inner_smul_left]
  · have hu : (selfModeU 1)⁻¹ = 2 := by
      rw [show selfModeU 1 = Real.sqrt ((1 / 2 : ℝ) ^ 2) by
            unfold selfModeU; congr 1; norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hv : selfModeV 3 = Real.sqrt 3 / 2 := by
      rw [show selfModeV 3 = Real.sqrt (3 / 2 ^ 2) by norm_num [selfModeV],
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hA : A = harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta S η) := by
      unfold A S
      rw [hu, hm]
      exact (self_aw_two_linear hF).2.2
    unfold L
    rw [hA, hv, hd_cubic_lower F hF S hs hs₀]
    exact (self_mode_cubic_pair hF S hs hs₀ (harmonicProj_mem 5 2 _)
      (self_aw_two_isometry S hs hs₀).2).symm

end HarmonicMap
