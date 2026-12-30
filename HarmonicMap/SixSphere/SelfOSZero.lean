module

public import HarmonicMap.SixSphere.SelfOSCorrection
public import HarmonicMap.SixSphere.SelfOSWeights
public import HarmonicMap.SixSphere.SelfOSMove
public import HarmonicMap.SixSphere.SelfAKApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vanishing of the three correction terms

III.5F.1–2 of `main.tex`. The two divergences use different
polynomials. The angular energy shift acts only on S.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_zero_add {ν : Measure ℝ} {S N M : ℝ → ℝ}
    (iS : Integrable S ν) (iN : Integrable N ν) (iM : Integrable M ν)
    (eS : (∫ t, S t ∂ν) = 0) (eN : (∫ t, N t ∂ν) = 0) (eM : (∫ t, M t ∂ν) = 0)
    (g : ℝ) :
    Integrable (fun t => S t + N t + g * M t) ν ∧
      (∫ t, S t + N t + g * M t ∂ν) = 0 := by
  have i : Integrable (fun t => S t + N t) ν := iS.add iN
  refine ⟨i.add (iM.const_mul g), ?_⟩
  rw [integral_add i (iM.const_mul g), integral_add iS iN, integral_const_mul,
    eS, eN, eM, mul_zero, add_zero, add_zero]

/-- All corrections have zero integral on the same first matrix. -/
theorem self_os_zero (a : 𝔼) (ha : ‖a‖ = 1) {O E : ℝ → 𝕄}
    (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : O 0 = 0) (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t)
    (g : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let W := fun t => selfOSCorrection t (r t) (selfOSU (r t)) (selfOSU' (r t)) (S t) (U t) +
      selfOSCorrection t (r t) (selfONZ (r t)) (selfONZ' (r t)) (N t) (V t) +
      g * selfOSMove t (S t) (U t)
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν s r S N U V W
  obtain ⟨A, J, _, hA, hJ, -⟩ := self_ak_frame_maps
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn co
  have cn : ContinuousOn N (Icc (-1) 1) := by
    unfold N
    rw [← hJ]
    exact J.continuous.comp_continuousOn co
  have cu : ContinuousOn U (Icc (-1) 1) := by
    unfold U
    rw [← hA]
    exact A.continuous.comp_continuousOn ce
  have cv : ContinuousOn V (Icc (-1) 1) := by
    unfold V
    rw [← hJ]
    exact J.continuous.comp_continuousOn ce
  have hs : S 0 = 0 := by unfold S; rw [← hA, ho, map_zero]
  have hn : N 0 = 0 := by unfold N; rw [← hJ, ho, map_zero]
  have ds : ∀ i j, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (fun u => S u i j) (U t i j / (1 - t ^ 2)) t := by
    unfold S U
    rw [← hA]
    exact self_ak_entry_derivative A dO
  have dn : ∀ i j, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (fun u => N u i j) (V t i j / (1 - t ^ 2)) t := by
    unfold N V
    rw [← hJ]
    exact self_ak_entry_derivative J dO
  obtain ⟨iS, eS⟩ := self_os_correction a ha cs cu hs ds self_os_u.1 self_os_u.2
  obtain ⟨iN, eN⟩ := self_os_correction a ha cn cv hn dn self_on_z.1 self_on_z.2
  obtain ⟨iM, eM⟩ := self_os_move a ha cs cu hs ds
  exact os_zero_add iS iN iM eS eN eM g

end HarmonicMap
