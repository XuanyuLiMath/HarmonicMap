module

public import HarmonicMap.SixSphere.SelfJCColumn
public import HarmonicMap.SixSphere.SelfJCAxis
public import HarmonicMap.SixSphere.SelfJCScaled
import HarmonicMap.SixSphere.TestRotation
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Linarith

/-!
# Cost of the projection part of the strong correction

III.2B.2, `main.tex` lines 11021–11048. The remaining potential in
the seventh column is nonpositive. The two energy estimates apply
to every direction.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Upper bound for the scaled array of height times projection. -/
theorem self_jc_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b c : 𝔼) (hb : ‖b‖ = 1) :
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let U := fun ξ => f ξ • u ξ
    let h := hShift 6
    let n := 1 - firstHarmonicMass u
    let B := ‖sphereAverage u‖ ^ 2
    let D := min (5.44 * n) (3.8 * n + 4.2 * B)
    let l := ‖(firstHarmonic u).adjoint b‖ ^ 2
    reducedTrace (d := 6) 6 h u U 0 +
        0.10 * shiftedJacobiForm h u (arrayColumn (d := 6) u U 0 b) ≤
      (83 / 14 + 1.7 / 28 + (2 * 4.1 / 5) * D +
        0.3 * (linkEnergy u - 6 + 5 * B + n + l / 7)) * ‖c‖ ^ 2 +
        (2 * 4.1 / 7) * ‖firstHarmonic u c‖ ^ 2 := by
  intro f U h n B D l
  let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
  have hn : (∫ ξ : 𝕊, (1.75 * f ξ ^ 2 - 2 * ‖c‖ ^ 2) * y ξ ^ 2 ∂μ) ≤ 0 := by
    refine integral_nonpos fun ξ => mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have he : |f ξ| ≤ ‖c‖ := by
      simpa only [mem_sphere_zero_iff_norm.mp ξ.2, one_mul] using abs_real_inner_le_norm (ξ : 𝔼) c
    have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hd
    linarith only [hd, sq_nonneg ‖c‖]
  have he : (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) = ‖c‖ ^ 2 / 7 := by
    simp only [f, sq, sphere_inner_moment, real_inner_self_eq_norm_sq]
    norm_num
  have h₀ : reducedTrace (d := 6) 6 h u U 0 =
      12.25 * 6 * (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) -
        (6 - 2) * ∫ ξ : 𝕊, gradNormSq (homExt u) ξ * f ξ ^ 2 ∂μ :=
    reducedTrace_inner_smul hu hharm 6 c
  have h₁ := self_jc_column hu hharm b c hb
  have h₂ := (self_jc_axis hu hharm c).1
  have h₃ := self_jc_scaled hu b c hb
  dsimp only at h₁ h₃
  rw [h₀, he]
  unfold U h D n B l
  unfold f y at *
  linarith only [hn, h₁, h₂, h₃]

end HarmonicMap
