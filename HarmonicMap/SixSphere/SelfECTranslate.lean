module

public import HarmonicMap.Defs.SelfAK
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfAxesCubic
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Module

/-!
# Translation by the lowering cubic

III.5G.1 of `main.tex`. The shift for (EC1) is a pure cubic on the
angular sphere. It therefore passes unchanged through the degree-three
projection, both in each coordinate and as a vector field.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Scaling the matrix scales its lowering field by the same factor. -/
theorem self_ec_lower_smul (c : ℝ) (W : 𝕄) (w : 𝔽) :
    selfAKLower (c • W) w = c • selfAKLower W w := by
  simp only [selfAKLower, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  module

/-- A lowering shift commutes with the cubic projection on continuous angular data. -/
theorem self_ec_translate (F : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η)
    (W : 𝕄) (hw : Wᵀ = W) (hw₀ : W.trace = 0) (c : ℝ) :
    let Q := fun w : 𝔽 => F w + c • selfAKLower W w
    Continuous (fun η : 𝕋 => Q η) ∧
      (∀ k, harmonicProj 5 3 (fun η : 𝕋 => Q η k) =
        harmonicProj 5 3 (fun η : 𝕋 => F η k) +
          c • harmonicProj 5 3 (fun η : 𝕋 => selfAKLower W η k)) ∧
      (degreePart 5 3 Q =ᵐ[σ] fun η : 𝕋 => degreePart 5 3 F η + c • selfAKLower W η) := by
  intro Q
  have cw : Continuous (selfAKLower W) := (self_axes_tests_continuous W).1
  have cl : Continuous (fun η : 𝕋 => selfAKLower W η) := cw.comp continuous_subtype_val
  let P := fun (U : 𝔽 → 𝔽) (k : Fin 6) => harmonicProj 5 3 (fun η : 𝕋 => U η k)
  have hp (k : Fin 6) : P Q k = P F k + c • P (selfAKLower W) k := by
    let L : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hf : MemLp (fun η : 𝕋 => F η k) 2 σ := memLp_of_continuous_sphere (L.continuous.comp hF)
    have hl : MemLp (fun η : 𝕋 => selfAKLower W η k) 2 σ :=
      memLp_of_continuous_sphere (L.continuous.comp cl)
    simpa only [P, Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, one_smul] using
      harmonicProj_linear_combo (j := 3) 1 c hf.coeFn_toLp.symm hl.coeFn_toLp.symm
  refine ⟨hF.add ((continuous_const (y := c)).smul cl), hp, ?_⟩
  have he (k : Fin 6) : ⇑(P Q k) =ᵐ[σ] fun η => P F k η + c * P (selfAKLower W) k η := by
    rw [hp k]
    filter_upwards [Lp.coeFn_add (P F k) (c • P (selfAKLower W) k),
      Lp.coeFn_smul c (P (selfAKLower W) k)] with η h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
  have hl : degreePart 5 3 (selfAKLower W) =ᵐ[σ] fun η => selfAKLower W η :=
    self_axes_cubic W hw hw₀
  filter_upwards [ae_all_iff.mpr he, hl] with η hη hwη
  rw [← hwη]
  ext k
  exact hη k

end HarmonicMap
