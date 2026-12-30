module

public import HarmonicMap.SixSphere.SelfTargetConvergence
public import HarmonicMap.SixSphere.SelfTargetContinuous
import Mathlib.Tactic.Ring

/-!
# Rotation profiles with a quadratic radial factor

III.2A.2 and III.2B.3, `main.tex` lines 10572–10602 and 11128–11139.
Use smooth tests with one additional radius, then remove it by dominated
convergence. This covers the polynomial strong profiles in (2B.2).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- (2A.2) with profile r² d(z), including integrability at the poles. -/
theorem self_target_quadratic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (ha : ‖a‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
    let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
    let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
      2 * z x * τ x * Y x - 5 * τ x * y x
    let s := fun x => 1 - z x ^ 2
    let I := fun ξ : 𝕊 => ((s ξ * deriv d (z ξ) - 2 * z ξ * d (z ξ)) * J ξ +
      d (z ξ) * L ξ) / Real.sqrt (s ξ)
    Integrable I μ ∧ (∫ ξ, I ξ ∂μ) = 0 := by
  intro z τ y Y J L s I
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  have cs : Continuous fun ξ : 𝕊 => s ξ := continuous_const.sub (cz.pow 2)
  obtain ⟨cj, cl⟩ := self_target_continuous hu a b T
  change Continuous (fun ξ : 𝕊 => J ξ) at cj
  change Continuous (fun ξ : 𝕊 => L ξ) at cl
  have cd : Continuous (fun ξ : 𝕊 => d (z ξ)) := hd.continuous.comp cz
  have cd' : Continuous (fun ξ : 𝕊 => deriv d (z ξ)) := (hd.continuous_deriv (by simp)).comp cz
  let A := fun ξ : 𝕊 => s ξ * deriv d (z ξ) * J ξ
  let B := fun ξ : 𝕊 => z ξ * d (z ξ) * J ξ
  let C := fun ξ : 𝕊 => d (z ξ) * L ξ
  have he : I = fun ξ => (A ξ - 2 * B ξ + C ξ) / Real.sqrt (s ξ) := by
    funext ξ
    unfold I A B C
    ring
  rw [he]
  refine self_target_convergence a ha (A := A) (B := B) (C := C)
    ((cs.mul cd').mul cj) ((cz.mul cd).mul cj) (cd.mul cl) ?_
  intro ε hε
  let H := fun t : ℝ => Real.sqrt (Real.sqrt ((1 - t ^ 2) ^ 2 + ε))
  let w := fun t => d t / H t
  obtain ⟨hw, hder⟩ := self_target_regularize hd hε
  have hp : (∫ ξ : 𝕊, ((1 - z ξ ^ 2) * deriv w (z ξ) - 3 * z ξ * w (z ξ)) * J ξ +
      w (z ξ) * L ξ ∂μ) = 0 :=
    self_target_profile hu hharm a b ha T hT w hw
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)) hp
  have hdw : (1 - z ξ ^ 2) * deriv w (z ξ) - 3 * z ξ * w (z ξ) =
      (s ξ * deriv d (z ξ) - (3 - s ξ ^ 2 / (s ξ ^ 2 + ε)) * z ξ * d (z ξ)) / H (z ξ) :=
    hder (z ξ)
  rw [hdw]
  unfold A B C w H s z
  ring

end HarmonicMap
