module

public import HarmonicMap.SixSphere.SelfG18OddMass
public import HarmonicMap.SixSphere.SelfG18Zonal
public import HarmonicMap.SixSphere.SelfG18Target

/-!
# Orthogonal angular masses at degree two

III.1.25–26, `main.tex` lines 9948–9970 and 10141–10168.
The constant and mixed components fit inside the same quadratic projection.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The mixed mass is the odd mass under the last reflection, and the
zonal mass belongs to the orthogonal complement. -/
theorem self_g_eighteen_decomposition {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {S : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (heR : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(S φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hS : Function.Involutive S)
    (hmS : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ)) :
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫)
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let M := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫) •
      u ξ ∂μ‖ ^ 2
    (∑ i, ‖(2 : ℝ)⁻¹ • (P i - S (P i))‖ ^ 2) = M ∧
      0 ≤ M ∧ 0 ≤ degreeMass u 2 - 3 / 16 * ‖b‖ ^ 2 - M := by
  intro P b M
  have h₀ := self_reflection_constants ha
  have h := self_flip_degree e hS h₀ hmS
  have ho := self_g_eighteen_odd_mass hu e f h₀ (fun j => (h j).2.2) (h 2).1
  refine ⟨ho, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have hz := self_g_eighteen_zonal hu e heR ha
  let A : 𝓛 →L[ℝ] 𝓛 := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ 𝓛 - S.toContinuousLinearMap)
  have hm : M = ∑ i, ‖A (componentClass 2 u i)‖ ^ 2 :=
    ho.symm.trans (self_g_eighteen_target_mass hu f 2 A)
  rw [hm, sub_nonneg, le_sub_iff_add_le, add_comm]
  exact hz

end HarmonicMap
