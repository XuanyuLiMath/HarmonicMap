module

public import HarmonicMap.SixSphere.SelfCylZonal
public import HarmonicMap.SixSphere.SelfWHOneRaise
import HarmonicMap.SixSphere.SelfCylLinear
import HarmonicMap.SixSphere.SelfWHZonal
import HarmonicMap.Analysis.L2Parseval

/-!
# Height steps for profiles of angular degree one

III.4F.1, (WH4) of `main.tex`, lines 15620–15656. A profile in
angular degree one has zero angular mean. Its round harmonic is
therefore orthogonal to the zonal mode of that degree, so both
height steps satisfy the nonzonal bounds.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- An angular-degree-one round harmonic has vanishing zonal coefficient. -/
theorem self_wh_one_perp {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {j : ℕ} {p z : 𝓛}
    {W : ℝ → 𝓗} (hp : p ∈ sphericalHarmonic 6 j)
    (hw : selfCylProfile e p (fun t => (sphericalHarmonic 5 1).starProjection (W t)))
    (hz : ⇑z =ᵐ[μ] fun ξ => selfZonal j ⟪(ξ : 𝔼), e (Fin.last 6)⟫) : ⟪p, z⟫ = 0 := by
  have hzero : (fun t => (sphericalHarmonic 5 0).starProjection
      ((sphericalHarmonic 5 1).starProjection (W t))) = 0 := by
    funext t
    rw [Pi.zero_apply, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun v hv => sphericalHarmonic_orthogonalFamily 5 (show 0 ≠ 1 by decide)
      ⟨v, hv⟩ ⟨_, (sphericalHarmonic 5 1).starProjection_apply_mem (W t)⟩
  have h := self_cyl_zonal hp hw (p := 0) (by rw [hzero]; exact self_cyl_profile_zero e)
  rw [real_inner_comm, inner_eq_integral_of_aeeq z p hz Filter.EventuallyEq.rfl]
  exact sq_eq_zero_iff.mp (h.symm.trans (by simp))

/-- The two adjacent round degrees receive the angular-degree-one step bounds. -/
theorem self_wh_one_steps {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {j : ℕ} {p : 𝓛}
    {W : ℝ → 𝓗} (hp : p ∈ sphericalHarmonic 6 j)
    (hw : selfCylProfile e p (fun t => (sphericalHarmonic 5 1).starProjection (W t))) :
    ‖dirStep 6 (j + 1) (e (Fin.last 6)) p‖ ≤ selfWHOneStep j * ‖p‖ ∧
      (1 ≤ j → ‖dirStep 6 (j - 1) (e (Fin.last 6)) p‖ ≤ selfWHOneStep (j - 1) * ‖p‖) := by
  have ha := e.norm_eq_one (Fin.last 6)
  obtain ⟨P, hz, -, h₀, -, hP, hu, -⟩ := self_wh_zonal _ ha
  have ho := self_wh_one_perp hp hw (hz j)
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (self_wh_one_step j).1 (norm_nonneg _))
    rw [mul_pow, (self_wh_one_step j).2.1]
    exact self_wh_one_raise ha P h₀ hP hu j hp ho
  · intro hj
    apply le_of_sq_le_sq _ (mul_nonneg (self_wh_one_step (j - 1)).1 (norm_nonneg _))
    rw [mul_pow, (self_wh_one_step (j - 1)).2.1]
    exact self_wh_one_lower ha P h₀ hP hu (j - 1)
      (by rw [Nat.sub_add_cancel hj]; exact hp) (by rw [Nat.sub_add_cancel hj]; exact ho)

end HarmonicMap
