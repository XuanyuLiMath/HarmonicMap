module

public import HarmonicMap.SixSphere.CubicMoments
public import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.Sphere.QuadraticMoment
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.NormNum

/-!
# The linear rows in the first two moment pairings

III.3E.4, `main.tex` lines 13309–13339. Use the first harmonic
of the smooth link in the matched frame. Each coordinate has mass
one seventh, including the last coordinate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- All seven linear profiles in the frame used for (M.7). -/
theorem self_moment_seven_axes {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) :
    ∃ L : Fin 7 → 𝓛, (∀ i, L i ∈ sphericalHarmonic 6 1) ∧
      (∀ i, ⇑(L i) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫) ∧
      (∀ i j, ⟪L i, L j⟫ = if i = j then 1 / 7 else 0) ∧
      ∀ i, harmonicProj 6 1 (fun ξ => ⟪u ξ, f i⟫) = α i • L i := by
  choose L hL hl _ using fun i => exists_linear_mem (d := 6) (e i)
  refine ⟨L, hL, hl, fun i j => ?_, fun i => ?_⟩
  · rw [inner_eq_integral_of_aeeq _ _ (hl i) (hl j), sphere_inner_moment, e.inner_eq_ite]
    split <;> norm_num
  · rw [harmonicProj_inner_const 1 hu.contDiffOn]
    apply Lp.ext
    filter_upwards [eta_ae (u := u) 1 (f i), harmonicPart_one_ae hu.contDiffOn,
      Lp.coeFn_smul (α i) (L i), hl i] with ξ h h₁ hs hξ
    rw [h, h₁, ← ContinuousLinearMap.adjoint_inner_right, hA i, real_inner_smul_right,
      hs, Pi.smul_apply, smul_eq_mul, hξ]

end HarmonicMap
