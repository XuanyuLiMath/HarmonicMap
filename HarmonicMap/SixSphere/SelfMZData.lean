module

public import HarmonicMap.SixSphere.SelfMZRow
public import HarmonicMap.SixSphere.SelfMZYB
public import HarmonicMap.SixSphere.SelfMZYV
public import HarmonicMap.SixSphere.SelfMYRaise
public import HarmonicMap.SixSphere.SelfMYLower
public import HarmonicMap.SixSphere.SelfMYTangent
public import HarmonicMap.SixSphere.SelfMYVector
public import HarmonicMap.SixSphere.SelfMYBoundAB
public import HarmonicMap.SixSphere.SelfMYBoundAV
public import HarmonicMap.SixSphere.SelfMYBoundDB
public import HarmonicMap.SixSphere.SelfMYBoundDV
public import HarmonicMap.SixSphere.SelfMYBoundNB
public import HarmonicMap.SixSphere.SelfMYBoundNV
import Mathlib.Tactic.Positivity

/-!
# All four low vector inputs

III.7B.2 of `main.tex`. The signed triples in (7B.1) and the
two scalar lowering entries are valid for the same frame and height law.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- All of the (EV9) input data used by III.7B.3 and III.7B.4. -/
theorem self_mz_data (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMZData ν b v h := by
  intro ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine self_mz_row a ha b v ?_ ?_ (self_my_vector b v h) (by positivity)
      (by positivity) (self_mz_yb a ha hh hh') (self_mz_yv a ha hh hh')
    · unfold selfMYRadial selfMYYB selfMYHB
      fun_prop
    · unfold selfMYRadial selfMYYV selfMYHV
      fun_prop
  · refine self_mz_row a ha b v ?_ ?_ (self_my_lower b v) (by positivity)
      (by positivity) (self_my_db a ha) (self_my_dv a ha)
    · unfold selfMYRadial selfMYDB
      fun_prop
    · unfold selfMYRadial selfMYDV
      fun_prop
  · refine self_mz_row a ha b v ?_ ?_ (self_my_raise b v) (by positivity)
      (by positivity) (self_my_ab a ha) (self_my_av a ha)
    · unfold selfMYRadial selfMYAB
      fun_prop
    · unfold selfMYRadial selfMYAV
      fun_prop
  · refine self_mz_row a ha b v ?_ ?_ (self_my_tangent b v) (by positivity)
      (by positivity) (self_my_nb a ha) (self_my_nv a ha)
    · unfold selfMYRadial selfMYNB
      fun_prop
    · unfold selfMYRadial selfMYNV
      fun_prop

end HarmonicMap
