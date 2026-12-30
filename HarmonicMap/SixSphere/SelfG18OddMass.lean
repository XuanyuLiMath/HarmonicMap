module

public import HarmonicMap.SixSphere.SelfFrameReflection
public import HarmonicMap.Defs.Link
import HarmonicMap.SixSphere.SelfG18Slice
import HarmonicMap.SixSphere.SelfG18Product
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.Measure

/-!
# The mass of the mixed quadratic input

III.1.26, `main.tex` lines 9956–9967 and 10149–10176. The mixed
coordinate products change sign under the last reflection, so their
pairings survive unchanged in the odd part. Summing in the target
frame recovers the squared norms of the six vector moments.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem half_sub_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    (2 : ℝ)⁻¹ • (v - -v) = v := by
  rw [sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem odd_mixed_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (hT : ∀ φ ∈ sphericalHarmonic 6 2, T φ ∈ sphericalHarmonic 6 2)
    {φ : 𝓛} (hp : φ ∈ sphericalHarmonic 6 2) :
    ‖(2 : ℝ)⁻¹ • (φ - T φ)‖ ^ 2 =
      ∑ i : Fin 6, 63 * ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e i.castSucc) φ)‖ ^ 2 := by
  have ho : (2 : ℝ)⁻¹ • (φ - T φ) ∈ sphericalHarmonic 6 2 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hp (hT _ hp))
  refine (self_g_eighteen_slice e ho (self_reflection_mixed e h₀ hd φ) 0).1.symm.trans ?_
  refine sum_congr rfl fun i _ => ?_
  have h := self_reflection_slice e (Fin.last 6) h₀ hd φ i.castSucc (Fin.last 6)
  dsimp only at h ⊢
  rw [ite_eq_right (fun he => (Fin.castSucc_lt_last i).ne (he.mpr rfl))] at h
  rw [map_smul, map_sub, map_smul, map_sub, h, half_sub_neg]

/-- The reflection-odd mass of the degree-two projection equals the
mass of the six normalized mixed coordinate products. -/
theorem self_g_eighteen_odd_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (hT : ∀ φ ∈ sphericalHarmonic 6 2, T φ ∈ sphericalHarmonic 6 2) :
    let P := fun a => harmonicProj 6 2 (fun ξ => ⟪u ξ, f a⟫)
    (∑ a, ‖(2 : ℝ)⁻¹ • (P a - T (P a))‖ ^ 2) =
      ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫) •
        u ξ ∂μ‖ ^ 2 := by
  intro P
  have hp (a : Fin 7) : P a ∈ sphericalHarmonic 6 2 := harmonicProj_mem 6 2 _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  rw [sum_congr rfl fun a _ => odd_mixed_mass e h₀ hd hT (hp a), sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have ce (j : Fin 7) : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), e j⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hi : Integrable (fun ξ : 𝕊 =>
      (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫) • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (((ce i.castSucc).mul (ce (Fin.last 6))).smul cu)
  rw [← f.sum_sq_inner_right, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := self_g_eighteen_product e i (fun ξ => ⟪u ξ, f a⟫) (cu.inner continuous_const)
  rw [← integral_inner hi]
  apply congrArg (fun t : ℝ => 63 * t)
  refine h.trans (congrArg (fun t : ℝ => t ^ 2) (integral_congr_ae ?_))
  filter_upwards with ξ
  rw [real_inner_smul_right, real_inner_comm (f a)]

end HarmonicMap
