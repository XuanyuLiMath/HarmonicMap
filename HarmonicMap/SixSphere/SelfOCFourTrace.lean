module

public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum

/-!
# Trace mass of the odd first angular harmonic

III.5E.1 of `main.tex`, (OC4). The degree-zero lowering of each
linear coordinate contributes one sixth of the corresponding
diagonal entry of its matrix.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- The squared norm of the lowered linear mode is the squared normalized trace. -/
theorem self_oc_four_trace (M : Matrix (Fin 6) (Fin 6) ℝ) {B : Fin 6 → 𝓛}
    (hB : ∀ k, ⇑(B k) =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) k) :
    ‖(selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B k))‖ ^ 2 = selfAKTrace M ^ 2 := by
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
  have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hn : ⟪one, one⟫ = (1 : ℝ) := by
    rw [inner_eq_integral_of_aeeq _ _ hone hone]
    simp
  have hrow (k : Fin 6) : ⟪degreeStep 5 0 k (B k), one⟫ = M k k / 6 := by
    let v : 𝔽 := WithLp.toLp 2 (M k)
    have hv : ⇑(B k) =ᵐ[σ] fun η => ⟪(η : 𝔽), v⟫ := by
      refine (hB k).trans (Filter.Eventually.of_forall fun η => ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    exact self_mode_linear_constant hv k
  have hm : (∑ k, degreeStep 5 0 k (B k)) ∈ sphericalHarmonic 5 0 :=
    Submodule.sum_mem _ fun k _ => degreeStep_mem (d := 5) 0 k (B k)
  rw [sphericalHarmonic_zero_eq] at hm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = ∑ k, degreeStep 5 0 k (B k) :=
    Submodule.mem_span_singleton.mp hm
  have htrace : ⟪∑ k, degreeStep 5 0 k (B k), one⟫ = M.trace / 6 := by
    rw [sum_inner]
    simp only [hrow, Matrix.trace, Matrix.diag_apply, Finset.sum_div]
  rw [← hc, real_inner_smul_left, hn, mul_one] at htrace
  have hv : selfModeV 1 = 1 := by norm_num [selfModeV]
  rw [hv, inv_one, one_smul, ← hc, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, hn, mul_one, htrace, selfAKTrace, neg_sq, sq]

end HarmonicMap
