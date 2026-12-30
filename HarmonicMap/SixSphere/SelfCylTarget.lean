module

public import HarmonicMap.SixSphere.SelfCylCore
public import HarmonicMap.SixSphere.SelfCylZonalFlip
import HarmonicMap.SixSphere.SelfEvenRadial
import HarmonicMap.SixSphere.SelfEvenEntryFlip
import HarmonicMap.SixSphere.SelfEvenMeanSplit

/-!
# Quadratic mass in the two target blocks

III.2A.1 and III.4E.3 of `main.tex`. The weak and strong
parts of the degree-two price in (RE11) involve angular degree
two. Only the seventh target component enters the weak part.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

variable (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))

include hT h₀ hM

/-- Identification of the degree-two angular masses in both terms of (RE11). -/
theorem self_cyl_target (J : Fin 7 → 𝓛) (hJ : ∀ r, J r ∈ sphericalHarmonic 6 2) :
    let a := e (Fin.last 6)
    let E := selfRadialEven T J
    let R := fun r => ‖E r‖ ^ 2 - (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * J r ξ ∂μ) ^ 2
    selfEvenAngularMass e (selfWeakTarget E) = R (Fin.last 6) ∧
      selfEvenAngularMass e (selfStrongTarget E) = ∑ r : Fin 6, R r.castSucc := by
  intro a E R
  obtain ⟨-, he, -, he', -⟩ := self_even_radial e hT h₀ hM hJ
  have hz (r) := self_even_entry_even e hT h₀ hM (he r) (he' r)
  obtain ⟨hs, hw⟩ := self_even_target_mem 2 E he
  obtain ⟨h₁, h₂⟩ := self_even_target_support e E hz
  let Z := fun φ : 𝓛 => ∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ
  have hf (r) : Z (E r) = Z (J r) := self_cyl_zonal_flip e hT h₀ hM (J r)
  have hzero : Z 0 = 0 := by
    unfold Z
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ξ hξ
    rw [hξ, Pi.zero_apply, mul_zero]
  rw [self_cyl_core e _ hw h₂, self_cyl_core e _ hs h₁]
  change (∑ r, (‖selfWeakTarget E r‖ ^ 2 - Z (selfWeakTarget E r) ^ 2)) = R (Fin.last 6) ∧
    (∑ r, (‖selfStrongTarget E r‖ ^ 2 - Z (selfStrongTarget E r) ^ 2)) =
      ∑ r : Fin 6, R r.castSucc
  have hR : R = fun r => ‖E r‖ ^ 2 - Z (J r) ^ 2 := rfl
  simp only [Fin.sum_univ_castSucc (n := 6)]
  simp only [selfWeakTarget, selfStrongTarget, Fin.castSucc_ne_last, ite_false, ite_true,
    hR, hf, hzero]
  simp

end HarmonicMap
