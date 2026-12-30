module

public import HarmonicMap.SixSphere.SelfGapRadius
public import HarmonicMap.SixSphere.SelfZonalDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.ProjIcc

/-!
# Zonal approximation in the signed height law

III.2D.3, `main.tex` lines 11662–11776. Extend continuous interval profiles
by their endpoint values. The extension gives a continuous linear map
into L² and agrees with the original profile almost everywhere.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "J" => Icc (-1 : ℝ) 1

/-- Finite zonal expansions approximate any continuous height profile in L². -/
theorem self_zonal_approx (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f J) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∀ (P : ℕ → Lp ℝ 2 ν) (g : Lp ℝ 2 ν), (∀ j, ⇑(P j) =ᵐ[ν] selfZonal j) →
      ⇑g =ᵐ[ν] f → g ∈ (Submodule.span ℝ (Set.range P)).topologicalClosure := by
  intro ν P g hP hg
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  let π : C(ℝ, J) := ⟨projIcc (-1) 1 le, continuous_projIcc⟩
  have hπ : ∀ᵐ t ∂ν, (π t : ℝ) = t := by
    filter_upwards [(self_gap_radius a ha).2.2] with t ht
    have hs : 0 ≤ 1 - t ^ 2 := ht ▸ sq_nonneg _
    have h : t ∈ J := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_nonneg.mp hs))
    exact congrArg Subtype.val (projIcc_of_mem le h)
  let B := (ContinuousMap.linearIsometryBoundedOfCompact J ℝ ℝ).toContinuousLinearEquiv
  let E := (BoundedContinuousFunction.compContinuousCLM ℝ ℝ π).comp B.toContinuousLinearMap
  let T : C(J, ℝ) →L[ℝ] Lp ℝ 2 ν := (BoundedContinuousFunction.toLp 2 ν ℝ).comp E
  have hT (u : C(J, ℝ)) : ⇑(T u) =ᵐ[ν] fun t => u (π t) :=
    BoundedContinuousFunction.coeFn_toLp 2 ν ℝ (E u)
  let F : C(J, ℝ) := ⟨fun t => f t, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let Z : ℕ → C(J, ℝ) := fun j =>
    ⟨fun t => selfZonal j t, (self_zonal_continuous j).comp continuous_subtype_val⟩
  have hF : T F = g := by
    refine Lp.ext ((hT F).trans (Filter.EventuallyEq.trans ?_ hg.symm))
    exact hπ.mono fun t ht => congrArg f ht
  have hZ (j : ℕ) : T (Z j) = P j := by
    refine Lp.ext ((hT (Z j)).trans (Filter.EventuallyEq.trans ?_ (hP j).symm))
    exact hπ.mono fun t ht => congrArg (selfZonal j) ht
  have hsub : Submodule.span ℝ (Set.range Z) ≤
      (Submodule.span ℝ (Set.range P)).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, (hZ j).symm⟩
  rw [← hF]
  exact map_mem_closure T.continuous (self_zonal_dense F)
    (show MapsTo T (Submodule.span ℝ (Set.range Z)) (Submodule.span ℝ (Set.range P)) from
      fun _ hu => hsub hu)

end HarmonicMap
