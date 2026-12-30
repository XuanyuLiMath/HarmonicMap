module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfAngularSmooth
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Link.ColumnForms
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
# Continuity on the closed height interval and angular sphere

III.2B.3, `main.tex` lines 11090–11151. The full cylinder measure is
supported on a compact set. The link, its axial velocity, and its
angular differential extend continuously to that set.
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

local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

/-- Continuous expressions on the closed cylinder are integrable in the product law. -/
theorem self_adjacent_integrable (a : 𝔼) (ha : ‖a‖ = 1)
    {V : Type*} [NormedAddCommGroup V] {g : ℝ × 𝕋 → V} (hg : ContinuousOn g 𝕂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable g (ν.prod σ) := by
  intro ν
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have : CompactSpace 𝕋 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have h₁ : IsCompact 𝕂 := isCompact_Icc.prod isCompact_univ
  have h₂ : ∀ᵐ q ∂ν.prod σ, q ∈ 𝕂 := by
    apply (Measure.ae_prod_iff_ae_ae h₁.measurableSet).mpr
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact Filter.Eventually.of_forall fun w => ⟨⟨by nlinarith, by nlinarith⟩, mem_univ w⟩
  have hi := (hg.integrableOn_compact («μ» := ν.prod σ) h₁).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem h₂] at hi

/-- Joint continuity, with angular tangent vectors allowed to vary along the cylinder. -/
theorem self_adjacent_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    ContinuousOn (fun q : ℝ × 𝕋 => U q.1 q.2) 𝕂 ∧
      ContinuousOn (fun q : ℝ × 𝕋 => conformalField u a (F q.1 q.2)) 𝕂 ∧
      ∀ v : ℝ × 𝕋 → 𝔽, ContinuousOn v 𝕂 →
        ContinuousOn (fun q : ℝ × 𝕋 => fderiv ℝ (homExt (U q.1)) q.2 (v q)) 𝕂 := by
  intro r F U
  let X := fun q : ℝ × 𝕋 => F q.1 q.2
  have cX : Continuous X := self_angular_map_continuous B a
  have hr (q : ℝ × 𝕋) (hq : q ∈ 𝕂) : r q.1 ^ 2 + q.1 ^ 2 = 1 := by
    have hs : 0 ≤ 1 - q.1 ^ 2 := by nlinarith [hq.1.1, hq.1.2]
    unfold r
    rw [Real.sq_sqrt hs, sub_add_cancel]
  have hX (q : ℝ × 𝕋) (hq : q ∈ 𝕂) : X q ∈ sphere (0 : 𝔼) 1 :=
    ((self_angular_smooth hu B a h ha _ _ (hr q hq)).2 q.2 q.2.2).1
  have hx : MapsTo X 𝕂 {0}ᶜ := fun q hq => ne_of_mem_sphere (hX q hq) one_ne_zero
  have cd : ContinuousOn (fun q => fderiv ℝ (homExt u) (X q)) 𝕂 :=
    (hu.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by simp)).comp cX.continuousOn hx
  refine ⟨?_, cd.clm_apply continuousOn_const, fun v cv => ?_⟩
  · exact (hu.contDiffOn.continuousOn.comp cX.continuousOn hx).congr
      fun q hq => (homExt_apply_sphere u (hX q hq)).symm
  · have cw : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    have cr : ContinuousOn (fun q : ℝ × 𝕋 => r q.1) 𝕂 :=
      (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
    have cB := B.continuous.comp_continuousOn (cr.smul (cv.sub ((cw.inner (𝕜 := ℝ) cv).smul cw)))
    refine (cd.clm_apply cB).congr fun q hq => ?_
    exact ((self_angular_smooth hu B a h ha _ _ (hr q hq)).2 q.2 q.2.2).2.2 (v q)

end HarmonicMap
