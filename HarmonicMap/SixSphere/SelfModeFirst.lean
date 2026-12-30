module

public import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First angular projection of the contraction

III.2C.1, `main.tex` lines 11261–11275. Testing the first harmonic of
the scalar contraction against linear coordinates identifies its vector
with six times the moment G₁ in the normalized angular measure.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The moment G₁ gives the linear representative and its squared mass in (2C.1). -/
theorem self_mode_first {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let G := ∫ η : 𝕋, (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽) ∂σ
    let p := harmonicProj 5 1 (fun η => ⟪(η : 𝔽), b η⟫)
    (⇑p =ᵐ[σ] fun η => 6 * ⟪(η : 𝔽), G⟫) ∧ ‖p‖ ^ 2 = ‖(6 : ℝ) • G‖ ^ 2 / 6 := by
  intro G p
  let f := fun η : 𝕋 => (⟪(η : 𝔽), b η⟫ : ℝ)
  have cf : Continuous f := continuous_subtype_val.inner (𝕜 := ℝ) hb
  have hf : MemLp f 2 σ := cf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ig : Integrable (fun η : 𝕋 => f η • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ (cf.smul continuous_subtype_val)
  obtain ⟨a, ha, hn⟩ := self_mode_linear (harmonicProj_mem 5 1 f)
  have he : a = (6 : ℝ) • G := by
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨ψ, hψ, hv, -⟩ := exists_linear_mem (d := 5) v
    have hp : ⟪harmonicProj 5 1 f, ψ⟫ = ⟪hf.toLp f, ψ⟫ := by
      rw [harmonicProj_of_ae_eq hf.coeFn_toLp.symm, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hψ]
    rw [inner_eq_integral_of_aeeq _ _ ha hv, sphere_inner_moment,
      show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num, inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hv] at hp
    have hm : (∫ η : 𝕋, f η * ⟪(η : 𝔽), v⟫ ∂σ) = ⟪G, v⟫ := by
      rw [real_inner_comm v G, show G = ∫ η : 𝕋, f η • (η : 𝔽) ∂σ from rfl, ← integral_inner ig]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [real_inner_smul_right, real_inner_comm v (η : 𝔽)]
    rw [hm] at hp
    rw [real_inner_smul_left, (div_eq_iff (by norm_num : (6 : ℝ) ≠ 0)).mp hp, mul_comm]
  rw [he] at ha hn
  constructor
  · exact ha.trans (Filter.Eventually.of_forall fun η => real_inner_smul_right _ _ _)
  · change ‖harmonicProj 5 1 f‖ ^ 2 = _
    rw [hn]
    ring

end HarmonicMap
