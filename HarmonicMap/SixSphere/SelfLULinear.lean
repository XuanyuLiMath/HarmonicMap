module

public import HarmonicMap.Defs.SelfLU
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductLinear
import Mathlib.Tactic.Abel

/-!
# Linearity in each six-entry column

III.6B.3 of `main.tex`. A fixed direction gives a
continuous linear operator on the finite-dimensional
column space. It commutes with the radial mean.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Addition and scaling of the six inputs can be done before taking the angular action. -/
theorem self_lu_linear (a : 𝔽) : ∃ L : 𝓧 →L[ℝ] 𝓢, ∀ X, L X = selfLUAct a X := by
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨A, B, -, -, hA, hB, -⟩ := self_la_product_linear
  let T : 𝓧 →ₗ[ℝ] 𝓢 :=
    { toFun := selfLUAct a
      map_add' := by
        rintro ⟨h, S, P, Q, N, R⟩ ⟨k, S', P', Q', N', R'⟩
        simp only [selfLUAct, ← hl, ← hA, ← hB, Prod.mk_add_mk, map_add, LinearMap.add_apply,
          _root_.add_apply, add_mul, add_smul, smul_add, map_sub, map_smul,
          Prod.mk.injEq]
        repeat' constructor
        all_goals abel
      map_smul' := by
        rintro c ⟨h, S, P, Q, N, R⟩
        simp only [selfLUAct, ← hl, ← hA, ← hB, Prod.smul_mk, RingHom.id_apply, smul_eq_mul,
          map_smul, LinearMap.smul_apply, _root_.smul_apply, mul_assoc,
          mul_smul, map_add, map_sub, smul_sub, smul_add, smul_comm c] }
  exact ⟨T.toContinuousLinearMap, fun _ => rfl⟩

end HarmonicMap
