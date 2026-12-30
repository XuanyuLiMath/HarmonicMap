module

public import HarmonicMap.SixSphere.SelfCylParityIntegral
public import HarmonicMap.SixSphere.SelfCylStrip
public import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAWProjection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The two diagonal contributions before (RE11)

III.2A.1 and III.4E.3 of `main.tex`. The degree-two multiplier is even
in the height. At degree three the weight is constant.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Express the unweighted and weighted masses in terms of their antipodal parts. -/
theorem self_cyl_base {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun z => 22.49 + 53.31 * (1 - z ^ 2) + 9.34 / (1 - z ^ 2) - 14 * ρ z
    let A := fun z => w z * ‖V 2 z‖ ^ 2
    let B := fun z => w z * (‖E 2 z‖ ^ 2 + ‖O 2 z‖ ^ 2)
    Integrable A ν ∧ Integrable B ν ∧ (∫ z, B z ∂ν) = (∫ z, A z ∂ν) ∧
      (∫ z, ‖E 3 z‖ ^ 2 ∂ν) + (∫ z, ‖O 3 z‖ ^ 2 ∂ν) = ∫ z, ‖V 3 z‖ ^ 2 ∂ν := by
  intro I a a' ρ y E O V ν w A B
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cv (n : ℕ) : ContinuousOn (fun z => ‖V n z‖ ^ 2) (Icc (-1) 1) :=
    (self_aw_projection hu e a' n).1.norm.pow 2
  let L := fun z => 22.49 + 53.31 * (1 - z ^ 2) - 14 * ρ z
  have cL : Continuous L := by unfold L ρ; fun_prop
  have hi : Integrable A ν := by
    refine (self_wj_integrable a ha cL (cv 2) 9.34).congr (ae_of_all _ fun z => ?_)
    unfold A w L
    ring
  obtain ⟨hb, he⟩ := self_cyl_parity_integral hu e f 2 w (fun z => by unfold w ρ; rw [neg_sq]) hi
  refine ⟨hi, hb, he, ?_⟩
  obtain ⟨ce, co, -⟩ := self_wd_parity_continuous hu e f 3
  have ie : Integrable (fun z => ‖E 3 z‖ ^ 2) ν := self_pair_integrable a ha (ce.norm.pow 2)
  have io : Integrable (fun z => ‖O 3 z‖ ^ 2) ν := self_pair_integrable a ha (co.norm.pow 2)
  rw [← integral_add ie io]
  simpa only [one_mul] using (self_cyl_parity_integral hu e f 3 (fun _ => 1) (fun _ => rfl)
    ((self_pair_integrable a ha (cv 3)).const_mul 1)).2

end HarmonicMap
