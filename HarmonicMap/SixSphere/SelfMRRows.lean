module

public import HarmonicMap.Defs.SelfLS
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductLinear
import Mathlib.Tactic.Abel

/-!
# Linear and bilinear maps for the rows of (FL2)

III.6B.4 of `main.tex`. In the derivative term the first two vector
arguments vanish, so the last two act linearly and the scalar coefficient
no longer occurs.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

private theorem mr_rows_map (x y z d e f : 𝔽) :
    ∃ L : 𝓦 →L[ℝ] 𝓢, ∀ h S N, L (h, S, N) =
      (selfLSLine ((h * (Real.sqrt 5 / 6)) • x + (Real.sqrt 120)⁻¹ • toEuclideanLin S y -
        (Real.sqrt 30)⁻¹ • toEuclideanLin N z),
        selfLARaise S d, selfLATangent S e + selfLATangent N f) := by
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨A, B, -, -, hA, hB, -⟩ := self_la_product_linear
  let T : 𝓦 →ₗ[ℝ] 𝓢 :=
    { toFun := fun ⟨h, S, N⟩ =>
        (L ((h * (Real.sqrt 5 / 6)) • x + (Real.sqrt 120)⁻¹ • toEuclideanLin S y -
          (Real.sqrt 30)⁻¹ • toEuclideanLin N z), A S d, B S e + B N f)
      map_add' := by
        rintro ⟨h, S, N⟩ ⟨k, S', N'⟩
        simp only [Prod.mk_add_mk, map_add, LinearMap.add_apply, _root_.add_apply,
          add_mul, add_smul, smul_add, map_sub, map_smul, Prod.mk.injEq]
        repeat' constructor
        all_goals abel
      map_smul' := by
        rintro c ⟨h, S, N⟩
        simp only [Prod.smul_mk, RingHom.id_apply, smul_eq_mul, map_smul,
          LinearMap.smul_apply, _root_.smul_apply, mul_assoc, mul_smul, map_add, map_sub,
          smul_sub, smul_add, smul_comm c] }
  simp_rw [← hl, ← hA, ← hB]
  exact ⟨T.toContinuousLinearMap, fun _ _ _ => rfl⟩

/-- For fixed vector arguments the rows act linearly on the three angular coefficients. -/
theorem self_mr_rows (U M H A : 𝔽) (c : ℝ) :
    ∃ L : 𝓦 →L[ℝ] 𝓢, ∀ h S N, L (h, S, N) = selfLSRows h S N U M H A c :=
  mr_rows_map (U + H) ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A)
    (U + (4 : ℝ) • M + (5 : ℝ) • H) (U - H + (c / 45) • (U + (20 : ℝ) • M) +
      (1 / 5 : ℝ) • A) (U - (3 : ℝ) • M + (2 : ℝ) • H -
      (c / 9) • (U + (5 : ℝ) • M) - (2 / 3 : ℝ) • A) (U - M)

private theorem mr_flux_right (h : ℝ) (S N : 𝕄) :
    ∃ L : (𝔽 × 𝔽) →L[ℝ] 𝓢, ∀ H A c, L (H, A) = selfLSRows h S N 0 0 H A c := by
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨P, Q, -, -, hP, hQ, -⟩ := self_la_product_linear
  let X := ContinuousLinearMap.fst ℝ 𝔽 𝔽
  let Y := ContinuousLinearMap.snd ℝ 𝔽 𝔽
  let Z := (h * (Real.sqrt 5 / 6)) • X +
    (Real.sqrt 120)⁻¹ • (toEuclideanLin S).toContinuousLinearMap.comp ((7 : ℝ) • X + Y) -
    (Real.sqrt 30)⁻¹ • (toEuclideanLin N).toContinuousLinearMap.comp ((5 : ℝ) • X)
  let V := (P S).comp (-X + (1 / 5 : ℝ) • Y)
  let W := (Q S).comp ((2 : ℝ) • X - (2 / 3 : ℝ) • Y)
  refine ⟨(L.comp Z).prod (V.prod W), fun H A c => ?_⟩
  simp only [selfLSRows, smul_zero, zero_add, add_zero, sub_zero, zero_sub, ← hl, ← hP,
    ← hQ, map_zero]
  rfl

private theorem mr_bilinear {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : E → V → ℝ → Z)
    (hl : ∀ v, ∃ L : E →L[ℝ] Z, ∀ x, L x = f x v 0)
    (hr : ∀ x, ∃ T : V →L[ℝ] Z, ∀ v c, T v = f x v c) :
    ∃ L : E →L[ℝ] V →L[ℝ] Z, ∀ x v c, L x v = f x v c := by
  choose T ht using hr
  let F : E →ₗ[ℝ] V →L[ℝ] Z :=
    { toFun := T
      map_add' := by
        intro x y
        refine ContinuousLinearMap.ext fun v => ?_
        obtain ⟨L, hL⟩ := hl v
        change T (x + y) v = T x v + T y v
        simp_rw [fun x => ht x v 0, ← hL, map_add]
      map_smul' := by
        intro t x
        refine ContinuousLinearMap.ext fun v => ?_
        obtain ⟨L, hL⟩ := hl v
        change T (t • x) v = t • T x v
        simp_rw [fun x => ht x v 0, ← hL, map_smul] }
  exact ⟨F.toContinuousLinearMap, ht⟩

private theorem mr_flux_map :
    ∃ L : 𝓦 →L[ℝ] (𝔽 × 𝔽) →L[ℝ] 𝓢, ∀ (x : 𝓦) (v : 𝔽 × 𝔽) c,
      L x v = selfLSRows x.1 x.2.1 x.2.2 0 0 v.1 v.2 c := by
  refine mr_bilinear (E := 𝓦) (V := 𝔽 × 𝔽) (Z := 𝓢)
    (fun x v c => selfLSRows x.1 x.2.1 x.2.2 0 0 v.1 v.2 c) ?_ ?_
  · intro v
    have h := self_mr_rows 0 0 v.1 v.2 0
    exact ⟨h.choose, fun x => h.choose_spec x.1 x.2.1 x.2.2⟩
  · intro x
    have h := mr_flux_right x.1 x.2.1 x.2.2
    exact ⟨h.choose, fun v => h.choose_spec v.1 v.2⟩

/-- The rows acting on the derivative give a continuous bilinear map. -/
theorem self_mr_flux :
    ∃ L : 𝓦 →L[ℝ] (𝔽 × 𝔽) →L[ℝ] 𝓢, ∀ h S N H A c,
      L (h, S, N) (H, A) = selfLSRows h S N 0 0 H A c := by
  exact ⟨mr_flux_map.choose, fun h S N H A => mr_flux_map.choose_spec (h, S, N) (H, A)⟩

end HarmonicMap
