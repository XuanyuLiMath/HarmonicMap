module

public import HarmonicMap.Defs.SelfLV
import HarmonicMap.SixSphere.SelfLSLine
import HarmonicMap.SixSphere.SelfLAProductLinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Separation of the two input directions in the six rows

III.6A.5 and III.6B.3 of `main.tex`. The rows of (6A.3) are linear
in the four input vectors. Separate the two directions before applying
the angular maps for (6B.4).
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Each of the three outputs is the sum of the two scalar-column actions. -/
theorem self_lv_rows (b v : 𝔽) (h : ℝ) (S N : 𝕄) (U M H A U' M' H' A' c : ℝ) :
    selfLSRows h S N (U • b + U' • v) (M • b + M' • v) (H • b + H' • v) (A • b + A' • v) c =
      selfLUAct b (selfLVRows h S N U M H A c) +
      selfLUAct v (selfLVRows h S N U' M' H' A' c) := by
  let d := fun r s : ℝ => r • b + s • v
  have da (r s t u : ℝ) : d r s + d t u = d (r + t) (s + u) := by
    unfold d
    rw [add_smul, add_smul, add_add_add_comm]
  have ds (r s t u : ℝ) : d r s - d t u = d (r - t) (s - u) := by
    unfold d
    rw [sub_smul, sub_smul]
    abel
  have dm (r s t : ℝ) : r • d s t = d (r * s) (r * t) := by
    unfold d
    rw [smul_add, smul_smul, smul_smul]
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨P, T, -, -, hp, ht, -⟩ := self_la_product_linear
  change selfLSRows h S N (d U U') (d M M') (d H H') (d A A') c = _
  simp only [selfLSRows, selfLVRows, selfLUAct, da, ds, dm, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [← hl, ← map_add L]
    apply congrArg L
    simp only [d, map_add, map_smul, LinearMap.smul_apply]
    module
  · simp only [d, ← hp, map_add, map_smul, smul_apply]
  · simp only [d, ← ht, map_add, map_smul, smul_apply]
    abel

end HarmonicMap
