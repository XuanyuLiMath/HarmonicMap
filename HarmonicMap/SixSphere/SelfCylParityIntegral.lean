module

public import HarmonicMap.SixSphere.SelfWHReflect
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Even weights and the angular parity masses

III.4E.2–4 of `main.tex`, (WH12). The weighted sum of the two parity
masses is the symmetric average of the weighted angular mass at opposite
heights. Reflection preserves the signed height law.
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

/-- Splitting a single angular mode by parity preserves its mass against an even weight. -/
theorem self_cyl_parity_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (n : ℕ) (w : ℝ → ℝ) (hw : ∀ z, w (-z) = w z) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let g := fun z => w z * ‖V n z‖ ^ 2
    let h := fun z => w z * (‖E n z‖ ^ 2 + ‖O n z‖ ^ 2)
    Integrable g ν → Integrable h ν ∧ (∫ z, h z ∂ν) = ∫ z, g z ∂ν := by
  intro I a a' ρ y E O V ν g h hg
  have hr := self_angular_reflect a
  have hi : Integrable (fun z => g (-z)) ν := hr.integrable_comp_of_integrable hg
  have he : (∫ z, g (-z) ∂ν) = ∫ z, g z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
  have hy (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z
      ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))).inner ℝ contDiffOn_const
  refine self_pair_mean (H := h) hg hi rfl he ?_
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with z hz
  have ht : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
  have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hp : (‖V n z‖ ^ 2 + ‖V n (-z)‖ ^ 2) / 2 = ‖E n z‖ ^ 2 + ‖O n z‖ ^ 2 :=
    (self_wh_reflect (hy z ht) (hy (-z) hn) n).2.2
  unfold g h
  rw [hw z, ← hp]
  ring

end HarmonicMap
