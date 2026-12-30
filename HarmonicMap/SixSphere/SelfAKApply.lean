module

public import HarmonicMap.SixSphere.SelfAKOne
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfWDMeridian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Passing to the odd angular coefficients

III.5A.2 of `main.tex`. Take the odd part of the first moment in height.
Its weighted derivative is the even part of the derivative matrix.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The weighted derivative commutes with a fixed linear matrix map and entry evaluation. -/
theorem self_ak_entry_derivative (L : 𝕄 →L[ℝ] 𝕄)
    {f D : ℝ → 𝕄} (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - z ^ 2)⁻¹ • D z) z)
    (i j : Fin 6) (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => L (f t) i j) (L (D z) i j / (1 - z ^ 2)) z := by
  let e : 𝕄 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C : 𝕄 →L[ℝ] ℝ := e.toContinuousLinearMap.comp L
  have h := C.hasFDerivAt.comp_hasDerivAt z (hd z hz)
  have he : C ((1 - z ^ 2)⁻¹ • D z) = C (D z) / (1 - z ^ 2) := by
    rw [C.map_smul, smul_eq_mul, div_eq_inv_mul]
  change HasDerivAt (⇑C ∘ f) (C (D z) / (1 - z ^ 2)) z
  rw [← he]
  exact h

/-- (AK1) on the odd part of an unnormalized first moment matrix. -/
theorem self_ak_apply (a : 𝔼) (ha : ‖a‖ = 1) (u : Fin 6 → ℝ) (hu : (diagonal u).trace = 0)
    {M D : ℝ → 𝕄} (cM : ContinuousOn M (Icc (-1) 1)) (cD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt M ((1 - z ^ 2)⁻¹ • D z) z)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal u‖ ≤ 7.114 * p) :
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z + D (-z))
    let S := fun z => selfAKSym (O z)
    let N := fun z => selfAKSkew (O z)
    let h := fun z => selfAKTrace (O z)
    let DS := fun z => selfAKSym (E z)
    let DN := fun z => selfAKSkew (E z)
    let H := fun z => selfAKTrace (E z)
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let F := fun z => B z * ‖DS z‖ ^ 2 + B z * ‖DN z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddRaw (diagonal u) (S z) (N z) (h z) z
    let G := fun z => B z * ‖DS z - selfAKShift z • S z‖ ^ 2 +
      B z * ‖DN z - selfAKShift z • N z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddBound p (S z) (N z) (h z) z
    Integrable G ρ ∧ Integrable F ρ ∧ (∫ z, G z ∂ρ) ≤ ∫ z, F z ∂ρ := by
  intro O E S N h DS DN H ρ B F G
  obtain ⟨cO, cE, hz, hO⟩ := self_wd_meridian cM cD hd
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn cO
  have cn : ContinuousOn N (Icc (-1) 1) := by
    unfold N
    rw [← hJ]
    exact J.continuous.comp_continuousOn cO
  have ch : ContinuousOn h (Icc (-1) 1) := by
    unfold h
    rw [← hC]
    exact C.continuous.comp_continuousOn cO
  have cDS : ContinuousOn DS (Icc (-1) 1) := by
    unfold DS
    rw [← hA]
    exact A.continuous.comp_continuousOn cE
  have cDN : ContinuousOn DN (Icc (-1) 1) := by
    unfold DN
    rw [← hJ]
    exact J.continuous.comp_continuousOn cE
  have cH : ContinuousOn H (Icc (-1) 1) := by
    unfold H
    rw [← hC]
    exact C.continuous.comp_continuousOn cE
  refine self_ak_one a ha u hu cs cn ch cDS cDN cH
    (fun z _ => (self_ak_frame (O z)).1) (fun z _ => (self_ak_frame (O z)).2.1)
    (fun z _ => (self_ak_frame (O z)).2.2.1) ?_ ?_ ?_ ?_ hp hp' hk
  · change O 0 = 0 at hz
    unfold S
    rw [← hA, hz, map_zero]
  · change O 0 = 0 at hz
    unfold N
    rw [← hJ, hz, map_zero]
  · unfold S DS
    rw [← hA]
    exact self_ak_entry_derivative A hO
  · unfold N DN
    rw [← hJ]
    exact self_ak_entry_derivative J hO

end HarmonicMap
