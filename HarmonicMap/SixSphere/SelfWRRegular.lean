module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfPairProjection
import HarmonicMap.SixSphere.SelfJCMeridian
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Regularity of the weak angular average

III.2A.1 and III.4A.1, `main.tex` lines 10425–10468 and 13618–13643.
The angular mean is the degree-zero projection paired with the constant
one. Its weighted height derivative is the mean of the axial field.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

private theorem wr_regular_average {y d : ℝ → 𝕋 → ℝ}
    (hy : ContinuousOn (Function.uncurry y) 𝕂) (hd : ContinuousOn (Function.uncurry d) 𝕂)
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => y z η) (d t η / (1 - t ^ 2)) t) :
    let F := fun z => ∫ η, y z η ∂σ
    let D := fun z => ∫ η, d z η ∂σ
    ContinuousOn F (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t := by
  intro F D
  let one : Lp ℝ 2 σ := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
  have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  let P : Lp ℝ 2 σ →L[ℝ] ℝ := innerSL ℝ one
  have hp {g : ℝ → 𝕋 → ℝ} (hg : ContinuousOn (Function.uncurry g) 𝕂)
      (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      (∫ η, g t η ∂σ) = P (harmonicProj 5 0 (g t)) := by
    have cg : Continuous (g t) :=
      hg.comp_continuous (continuous_const.prodMk continuous_id) (fun η => ⟨ht, mem_univ η⟩)
    have hm := self_mode_mean (memLp_of_continuous_sphere cg)
    change _ = ⟪one, harmonicProj 5 0 (g t)⟫
    rw [inner_eq_integral_of_aeeq _ _ hone hm]
    simp
  obtain ⟨cy, cd, hproj⟩ := self_pair_projection 0 hy hd h
  refine ⟨(P.continuous.comp_continuousOn cy).congr (hp hy),
    (P.continuous.comp_continuousOn cd).congr (hp hd), fun t ht => ?_⟩
  have ht' := P.hasFDerivAt.comp_hasDerivAt t (hproj t ht)
  rw [map_smul, ← hp hd t (Ioo_subset_Icc_self ht), smul_eq_mul, ← div_eq_inv_mul] at ht'
  refine ht'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact hp hy z (Ioo_subset_Icc_self hz)

/-- The weak angular mean and its weighted derivative extend continuously to both poles. -/
theorem self_wr_regular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let D := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    ContinuousOn F (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t := by
  intro B a r X y F D
  obtain ⟨B', hb, h, -⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have he : ⇑B' = B := funext hb
  obtain ⟨cu, cv, -⟩ := self_adjacent_continuous hu B' a h ha
  rw [he] at cu cv
  let d := fun z η => (⟪conformalField u a (X z η), f (Fin.last 6)⟫ : ℝ)
  refine wr_regular_average (y := y) (d := d) ?_ ?_ (fun t ht η => ?_)
  · exact cu.inner (𝕜 := ℝ) (continuousOn_const (c := f (Fin.last 6)))
  · exact cv.inner (𝕜 := ℝ) (continuousOn_const (c := f (Fin.last 6)))
  · have hd := (self_jc_meridian hu B' a h ha (f (Fin.last 6)) η).2.2 t ht
    rw [he] at hd
    exact hd

end HarmonicMap
