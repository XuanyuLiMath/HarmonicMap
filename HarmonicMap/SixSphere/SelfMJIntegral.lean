module

public import HarmonicMap.SixSphere.SelfMJEntry
public import HarmonicMap.SixSphere.SelfMJShift
import HarmonicMap.SixSphere.SelfMJRadius
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Tactic.FunProp

/-!
# Integrating the centered first-mode form

III.6B.4 and III.7C.1 of `main.tex`. Separate the three radial
energies and the pairing with the mean. The remaining constant
integrates to itself in the signed height law.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Integrated splitting of (ET) into the three entries and the shift terms of (FL2). -/
theorem self_mj_integral (a : 𝔼) (ha : ‖a‖ = 1) (O D : ℝ → 𝕄) (S₀ : 𝕄)
    (h₀ p l R β u : ℝ) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (D t)
    let S' := fun t => selfAKSym (D t)
    let N' := fun t => selfAKSkew (D t)
    ContinuousOn h (Icc (-1) 1) → ContinuousOn h' (Icc (-1) 1) →
    ContinuousOn S (Icc (-1) 1) → ContinuousOn N (Icc (-1) 1) →
    ContinuousOn S' (Icc (-1) 1) → ContinuousOn N' (Icc (-1) 1) →
    (∫ t, selfETForm (O t) (D t) S₀ h₀ p l R β u (r t) ∂ρ) =
      (∫ t, selfMJEntry t (h t) (h' t) (selfETTrace p l R (r t) - u) ∂ρ) +
      (∫ t, selfMJEntry t ‖S t‖ ‖S' t‖ (selfETSym p β (r t) - u) ∂ρ) +
      (∫ t, selfMJEntry t ‖N t‖ ‖N' t‖ (selfETSkew p (r t) - u) ∂ρ) +
      (∫ t, selfMJLinear h₀ u (h t) S₀ (S t) ∂ρ) - u * (h₀ ^ 2 + ‖S₀‖ ^ 2) := by
  intro ρ r h S N h' S' N' ch ch' cs cn cs' cn'
  have : IsProbabilityMeasure ρ := (self_angular_zonal a ha).1
  have vh : ContinuousOn (fun t => selfETTrace p l R (r t) - u) (Icc (-1) 1) :=
    (self_mj_radius p l R).continuousOn.sub continuousOn_const
  have vs : ContinuousOn (fun t => selfETSym p β (r t) - u) (Icc (-1) 1) := by
    dsimp only [selfETSym, r]
    fun_prop
  have vn : ContinuousOn (fun t => selfETSkew p (r t) - u) (Icc (-1) 1) := by
    dsimp only [selfETSkew, r]
    fun_prop
  have ih := self_pair_integrable a ha (self_mj_continuous ch ch' vh)
  have iS := self_pair_integrable a ha (self_mj_continuous cs.norm cs'.norm vs)
  have iN := self_pair_integrable a ha (self_mj_continuous cn.norm cn'.norm vn)
  have iL : Integrable (fun t => selfMJLinear h₀ u (h t) S₀ (S t)) ρ := by
    apply self_pair_integrable a ha
    have cp : ContinuousOn (fun t => ∑ i, ∑ j, S₀ i j * S t i j) (Icc (-1) 1) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (self_le_mat_entry cs i j)
    exact (continuousOn_const (c := 2 * u)).mul (((continuousOn_const (c := h₀)).mul ch).sub cp)
  have ic : (∫ _t : ℝ, u * (h₀ ^ 2 + ‖S₀‖ ^ 2) ∂ρ) = u * (h₀ ^ 2 + ‖S₀‖ ^ 2) := by
    rw [integral_const, probReal_univ, one_smul]
  have i₁ := ih.fun_add iS
  have i₂ := i₁.fun_add iN
  rw [← integral_add ih iS, ← integral_add i₁ iN, ← integral_add i₂ iL, ← ic,
    ← integral_sub (i₂.fun_add iL) (integrable_const (u * (h₀ ^ 2 + ‖S₀‖ ^ 2)))]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have he := self_mj_shift (O t) (D t) S₀ h₀ p l R β u (r t)
  dsimp only at he
  rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le] at he
  exact he

end HarmonicMap
