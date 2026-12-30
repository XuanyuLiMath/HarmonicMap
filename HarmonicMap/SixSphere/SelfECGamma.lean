module

public import HarmonicMap.SixSphere.SelfECTranslate
public import HarmonicMap.Defs.SelfAKDiagonal
public import HarmonicMap.SixSphere.SelfAKLowerPair
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The signed lowering direction in the cubic correction

III.5G.1 of `main.tex`. Expand the matrix shift into its constant
and variable parts before taking the angular pairing.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- The two coefficients of (EC1), evaluated on the actual lowering projection. -/
theorem self_ec_gamma (S₀ S : 𝕄) (z : ℝ) :
    let W := (54 : ℝ) • S₀ - (selfAKRatio z / 2) • S
    let Γ := (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := -Real.sqrt 3 / 600 * selfAKRatio z
    let P := fun (U : 𝕄) k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower U w k)
    (Real.sqrt 3 * (1 / 2) / 150) • P W = P (Γ • S₀ + γ • (S - S₀)) := by
  intro W Γ γ P
  let c := Real.sqrt 3 * (1 / 2) / 150
  have he : Γ • S₀ + γ • (S - S₀) = c • W := by
    unfold Γ γ c W
    module
  rw [he]
  funext k
  have hl : MemLp (fun w : 𝕋 => selfAKLower W w k) 2 σ :=
    memLp_piLp_iff.mp (self_ak_lower_mem W) k
  change c • harmonicProj 5 3 (fun w : 𝕋 => selfAKLower W w k) =
    harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (c • W) w k)
  symm
  simpa only [self_ec_lower_smul, PiLp.smul_apply, smul_eq_mul, zero_mul, zero_add,
    zero_smul] using
    harmonicProj_linear_combo (j := 3) 0 c hl.coeFn_toLp.symm hl.coeFn_toLp.symm

end HarmonicMap
