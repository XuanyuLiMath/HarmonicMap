module

public import HarmonicMap.SixSphere.SelfAdjacentData
public import HarmonicMap.SixSphere.SelfAdjacentMeridian
import HarmonicMap.SixSphere.SelfTargetAngular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# The two vanishing current integrals for each strong direction

III.2B.3, `main.tex` lines 11124–11151. Use (2A.2) with the quadratic
profile d and the meridian identity with the affine profile D.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Apply the two identities in their respective orders of integration. -/
theorem self_adjacent_source {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (π₀ : 𝔼 → 𝔽) (hπ : ∀ ξ, ξ = B (π₀ ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (c : 𝔽) (l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let V := fun t w => conformalField u a (F t w)
    let p := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let G := fun t w => (⟪V t w, C w⟫ : ℝ)
    let b := C c
    let θ := fun w : 𝔽 => (⟪w, c⟫ : ℝ)
    let y := fun t w => (⟪U t w, b⟫ : ℝ)
    let Y := fun t w => (⟪V t w, b⟫ : ℝ)
    let R := fun t w =>
      (⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ : ℝ)
    let d := fun t : ℝ => l + m * t ^ 2
    let D := fun t : ℝ => 2 * (l - m) + 4 * m * t ^ 2
    let A := fun t : ℝ => (1 - 7 * t ^ 2) * D t + 2 * t ^ 2 * (1 - t ^ 2) * (4 * m)
    let Z := fun t w => -t * D t * (g t w * Y t w - y t w * G t w) +
      d t * (2 * R t w - 5 * g t w * y t w)
    let H := fun t w => t * D t * (G t w * (y t w - 2 * θ w) + g t w * Y t w) +
      A t * (g t w * (y t w - 2 * θ w))
    Integrable (fun q : ℝ × 𝕋 => Z q.1 q.2) (ν.prod σ) ∧
      Integrable (fun q : ℝ × 𝕋 => H q.1 q.2) (ν.prod σ) ∧
      (∫ t, ∫ η : 𝕋, Z t η ∂σ ∂ν) = 0 ∧
      ∀ η : 𝕋, (∫ t, H t η ∂ν) = 0 := by
  intro ν r F U V p g G b θ y Y R d D A Z H
  obtain ⟨iZ, iH⟩ := self_adjacent_data hu B C a h ha c l m
  refine ⟨iZ, iH, ?_, fun η => ?_⟩
  · have hd : ContDiff ℝ ∞ d := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    have hd' (t : ℝ) : (1 - t ^ 2) * deriv d t - 2 * t * d t = -t * D t := by
      have he : HasDerivAt d (m * (2 * t)) t := by
        simpa [d] using (((hasDerivAt_id' t).pow 2).const_mul m).const_add l
      rw [he.deriv]
      unfold d D
      ring
    have ht := (self_target_angular hu hharm B C a b h ha π₀ hπ).2 d hd
    simp_rw [hd'] at ht
    exact ht
  · have hg (t : ℝ) : ⟪u (F t η), C η⟫ = g t η := by
      unfold g p U
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      rfl
    have hr := (self_adjacent_meridian hu B a h ha η b (C η) (θ η) (2 * (l - m)) (4 * m)).2
    change (∫ t, t * D t * (G t η * (y t η - 2 * θ η) + ⟪u (F t η), C η⟫ * Y t η) +
        A t * (⟪u (F t η), C η⟫ * (y t η - 2 * θ η)) ∂ν) = 0 at hr
    simp_rw [hg] at hr
    exact hr

end HarmonicMap
