module

public import HarmonicMap.SixSphere.SelfJCAngular
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Linarith

/-!
# Continuous profiles for the weak diagonal

III.4C.2, (4C.2) of `main.tex` lines 14689–14703. The angular energy
is the squared radius times the full energy minus the squared axial
velocity. This identity holds at both collapsed slices.
-/

open Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The weak height, axial velocity and both energy densities on the closed cylinder. -/
theorem self_aw_diagonal_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) 𝕂 ∧ ContinuousOn D.uncurry 𝕂 ∧
      ContinuousOn G.uncurry 𝕂 ∧ ContinuousOn H.uncurry 𝕂 := by
  intro I
  obtain ⟨J, hI, h, -⟩ := self_angular_frame e
  rw [← show ⇑J = I from funext hI]
  intro a b r F w y D G H
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu J a h ha
  have cD : ContinuousOn D.uncurry 𝕂 := cd.inner (𝕜 := ℝ) (continuousOn_const (c := b))
  have hr (q : ℝ × 𝕋) (hq : q ∈ 𝕂) : r q.1 ^ 2 + q.1 ^ 2 = 1 := by
    have hs : 0 ≤ 1 - q.1 ^ 2 := by nlinarith [hq.1.1, hq.1.2]
    unfold r
    rw [Real.sq_sqrt hs, sub_add_cancel]
  have hx : MapsTo (fun q : ℝ × 𝕋 => F q.1 q.2) 𝕂 {0}ᶜ := by
    intro q hq
    have hF := ((self_angular_smooth hu J a h ha _ _ (hr q hq)).2 q.2 q.2.2).1
    exact ne_of_mem_sphere hF one_ne_zero
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cH : ContinuousOn H.uncurry 𝕂 :=
    (continuousOn_gradNormSq hw).comp (self_angular_map_continuous J a).continuousOn hx
  refine ⟨cu.inner (𝕜 := ℝ) (continuousOn_const (c := b)), cD, ?_, cH⟩
  have cs : ContinuousOn (fun q : ℝ × 𝕋 => 1 - q.1 ^ 2) 𝕂 :=
    (continuous_const.sub (continuous_fst.pow 2)).continuousOn
  refine ((cs.mul cH).sub (cD.pow 2)).congr fun q hq => ?_
  exact self_jc_angular_energy hu e J hI h _ _ (hr q hq) b q.2

end HarmonicMap
