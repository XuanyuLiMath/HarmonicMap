module

public import HarmonicMap.SixSphere.SelfLAQuadratic
public import HarmonicMap.SixSphere.SelfLAProductPair
public import HarmonicMap.SixSphere.SelfLALadder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The raising product in (EV8)

III.6A.3 of `main.tex`. Pair the cubic harmonics using the polarized
ladder identity and the linear traces of the two products.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Polarization of the two normalized cubic parts, before identifying the projections. -/
theorem self_la_cubic_pair (M R : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0)
    (hr : Rᵀ = R) (hu : R.trace = 0) (a b : 𝔽) :
    let c := Real.sqrt 6 / selfModeU 2
    ⟪c • dirStep 5 3 a (selfLAQuadratic M), c • dirStep 5 3 b (selfLAQuadratic R)⟫ =
      (M * Rᵀ).trace * ⟪a, b⟫ / 12 + ⟪toEuclideanLin M b, toEuclideanLin R a⟫ / 6 -
        ⟪toEuclideanLin M a, toEuclideanLin R b⟫ / 24 := by
  intro c
  have hc : c * c = 20 := by
    unfold c
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]
    unfold selfModeU
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hM : selfLAQuadratic M ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have hR : selfLAQuadratic R ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have h := self_la_ladder 1 a b hM hR
  simp only [Nat.cast_one, self_la_quadratic_pair M R hm ht hr hu, self_la_quadratic_step M hm ht,
    self_la_quadratic_step R hr hu, real_inner_smul_left, real_inner_smul_right] at h
  rw [self_la_linear_pair (toEuclideanLin M a) (toEuclideanLin R b),
    self_la_linear_pair (toEuclideanLin M b) (toEuclideanLin R a)] at h
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc]
  change (2 * (1 : ℝ) + 8) * ⟪dirStep 5 3 a (selfLAQuadratic M),
    dirStep 5 3 b (selfLAQuadratic R)⟫ = _ at h
  rw [show (20 : ℝ) = 2 * (2 * 1 + 8) by norm_num, mul_assoc, h]
  ring

end HarmonicMap
