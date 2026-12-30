module

public import HarmonicMap.Defs.SelfLB
import HarmonicMap.SixSphere.SelfAKLowerPair
import HarmonicMap.SixSphere.SelfECTranslate
import HarmonicMap.Sphere.DirStep
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The projected lowering cubic as a linear map

III.6A.5 of `main.tex`, before (EV9). The projection is linear in
the matrix on the entire Frobenius space.
-/

open MeasureTheory Metric
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓑" => (Fin 6 → Lp ℝ 2 σ)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The lowering cubic followed by angular degree-three projection is continuous linear. -/
theorem self_lb_cubic_map : ∃ C : 𝕄 →L[ℝ] 𝓑, ⇑C = selfLBCubic := by
  have hm (A : 𝕄) (k : Fin 6) : MemLp (fun η : 𝕋 => selfAKLower A η k) 2 σ :=
    memLp_piLp_iff.mp (self_ak_lower_mem A) k
  have h (A B : 𝕄) (c d : ℝ) :
      selfLBCubic (c • A + d • B) = c • selfLBCubic A + d • selfLBCubic B := by
    funext k
    simpa only [selfLBCubic, self_ak_lower_add, self_ec_lower_smul, PiLp.add_apply,
      PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      harmonicProj_linear_combo (j := 3) c d (hm A k).coeFn_toLp.symm (hm B k).coeFn_toLp.symm
  have ha (A B : 𝕄) : selfLBCubic (A + B) = selfLBCubic A + selfLBCubic B := by
    simpa only [one_smul] using h A B 1 1
  have hs (c : ℝ) (A : 𝕄) : selfLBCubic (c • A) = c • selfLBCubic A := by
    simpa only [zero_smul, add_zero] using h A A c 0
  exact ⟨LinearMap.toContinuousLinearMap
    { toFun := selfLBCubic, map_add' := ha, map_smul' := hs }, rfl⟩

end HarmonicMap
