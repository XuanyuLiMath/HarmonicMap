module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Ring

/-!
# The angular mean and first harmonic in (4C.5)

III.4C.2, `main.tex` lines 14727–14738. Isolate the angular average
in the pairing with the strong field. The linear test in the other
pairing sees only the first harmonic of the weak coordinate.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Pairing with the linear test before and after angular projection. -/
theorem self_aw_five_first (y : 𝕋 → ℝ) (hy : Continuous y) (j : 𝔽) :
    let g := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
    (∫ η, g η * y η ∂σ) = ⟪harmonicProj 5 1 g, harmonicProj 5 1 y⟫ ∧
      ⟪harmonicProj 5 1 g, harmonicProj 5 1 y⟫ = ∫ η, g η * (harmonicProj 5 1 y) η ∂σ := by
  intro g
  obtain ⟨v, hv, he, -⟩ := exists_linear_mem (d := 5) j
  have hg : harmonicProj 5 1 g = v :=
    (harmonicProj_of_ae_eq he.symm).trans (Submodule.starProjection_eq_self_iff.mpr hv)
  rw [hg]
  constructor
  · have hm : MemLp y 2 σ := hy.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hv]
    exact (inner_eq_integral_of_aeeq v _ he hm.coeFn_toLp).symm
  · exact inner_eq_integral_of_aeeq v (harmonicProj 5 1 y) he Filter.EventuallyEq.rfl

/-- The mean, centered pairing and first harmonic on one angular slice of (4C.5). -/
theorem self_aw_five_slice (y : 𝕋 → ℝ) (p : 𝕋 → 𝔽) (hy : Continuous y) (hp : Continuous p)
    (j : 𝔽) (c d : ℝ) :
    let Y := ∫ η, y η ∂σ
    let F := ∫ η, p η ∂σ
    let g := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
    (∫ η, c * y η * ⟪p η, j⟫ + d * g η * y η ∂σ) =
      c * Y * ⟪F, j⟫ + c * (∫ η, (y η - Y) * ⟪p η, j⟫ ∂σ) +
        d * ⟪harmonicProj 5 1 g, harmonicProj 5 1 y⟫ := by
  intro Y F g
  have ip := integrable_sphere_of_continuous 5 _ hp
  have hF : (∫ η, ⟪p η, j⟫ ∂σ) = ⟪F, j⟫ := by
    rw [real_inner_comm j F, show F = ∫ η, p η ∂σ from rfl, ← integral_inner ip]
    exact integral_congr_ae (ae_of_all _ fun η => real_inner_comm j (p η))
  have hg : Continuous g := continuous_subtype_val.inner (𝕜 := ℝ) continuous_const
  have i₁ : Integrable (fun η => y η * ⟪p η, j⟫) σ :=
    integrable_sphere_of_continuous 5 _ (hy.mul (hp.inner continuous_const))
  have i₂ : Integrable (fun η => g η * y η) σ :=
    integrable_sphere_of_continuous 5 _ (hg.mul hy)
  have h₁ : (∫ η, g η * y η ∂σ) = ⟪harmonicProj 5 1 g, harmonicProj 5 1 y⟫ :=
    (self_aw_five_first y hy j).1
  simp only [mul_assoc c, mul_assoc d, sub_mul]
  rw [integral_add (i₁.const_mul c) (i₂.const_mul d), integral_const_mul, integral_const_mul,
    integral_sub i₁ ((ip.inner_const (𝕜 := ℝ) j).const_mul Y), integral_const_mul, hF, h₁]
  ring

end HarmonicMap
