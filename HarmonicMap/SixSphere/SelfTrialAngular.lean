module

public import HarmonicMap.SixSphere.SelfCylinderEnergy
public import HarmonicMap.SixSphere.SelfCylinderShift
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfTrialSplit
import HarmonicMap.Calculus.LinearHomExt
import Mathlib.Tactic.Ring

/-!
# Angular energy in the two target components of (W7)

III.2A.3–4, `main.tex` lines 10712–10736 and 10784–10791. Subtract the
target position field on the slice, then split the shifted energy of the
resulting displacement along the matched target frame.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The shifted angular energy splits into the displacement in the first six
coordinates and the seventh coordinate, including on the polar slices. -/
theorem self_trial_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let F := fun w => B (r • w) + z • a
    let p := fun w => WithLp.toLp 2 (fun i : Fin 6 => (⟪u (F w), f i.castSucc⟫ : ℝ))
    let q := fun w => p w - w
    let y := fun w => (⟪u (F w), b⟫ : ℝ)
    let G := fun w => ‖conformalField u a (F w)‖ ^ 2
    (∫ η : 𝕋, (1 - z ^ 2) * gradNormSq (homExt u) (F η) - G η - 5 ∂σ) =
      ∫ η : 𝕋, gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2 +
        gradNormSq (homExt y) η - 5 * y η ^ 2 ∂σ := by
  intro B a b F p q y G
  obtain ⟨E, hE, ha, -⟩ := self_angular_frame e
  have hF : F = fun w => E (r • w) + z • a := by
    funext w
    rw [hE]
  let U := fun w => u (F w)
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ ∧ ∀ η ∈ sphere (0 : 𝔽) 1, ‖U η‖ = 1 := by
    unfold U
    rw [hF]
    obtain ⟨hc, hs⟩ := self_angular_smooth hu E a ha (e.norm_eq_one _) r z hr
    exact ⟨hc, fun η hη => (hs η hη).2.1⟩
  have hA (η : 𝕋) : (1 - z ^ 2) * gradNormSq (homExt u) (F η) - G η =
      gradNormSq (homExt U) η := by
    unfold G U
    rw [hF]
    exact (self_cylinder_energy hu e E hE ha r z hr η η.2).symm
  obtain ⟨L, P, _, hL, hP, _, hi, _, hn⟩ := self_angular_coordinates f
  let X := fun w => U w - L w
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    hU.1.sub (contDiffOn_homExt_clm (d := 5) L.toContinuousLinearMap)
  have hq : (fun w => P (X w)) = q := by
    funext w
    have h₁ : P (U w) = p w := PiLp.ext (hP (U w))
    have h₂ : P (L w) = w := by simpa only [zero_smul, add_zero] using hi w 0
    unfold X
    rw [map_sub, h₁, h₂]
  have hy : (fun w => (⟪X w, b⟫ : ℝ)) = y := by
    funext w
    unfold X b
    rw [inner_sub_left, hL, sub_zero]
  have hs : (∫ η, gradNormSq (homExt U) η - 5 ∂σ) =
      ∫ η, gradNormSq (homExt X) η - 5 * ‖X η‖ ^ 2 ∂σ :=
    (self_cylinder_shift L.toContinuousLinearMap hU.1 hU.2).symm
  simp_rw [hA]
  refine hs.trans (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  have hd := (self_trial_split hX P b hn).2.2 η η.2
  rw [hq, hy] at hd
  have hx : ‖X η‖ ^ 2 = ‖q η‖ ^ 2 + y η ^ 2 := by
    rw [← hq, ← hy]
    exact hn _
  simp only [hd, hx]
  ring

end HarmonicMap
