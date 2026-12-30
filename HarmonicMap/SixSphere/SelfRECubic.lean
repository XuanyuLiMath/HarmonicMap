module

public import HarmonicMap.SixSphere.SelfRELinear
import HarmonicMap.Sphere.CurrentOperator

/-!
# The projected cubic of a single diagonal row

III.3A.3, `main.tex` lines 12013–12061. A quadratic times a linear
harmonic has only degrees one and three. Use the linear moment and
the low-degree energy identity to compute its cubic norm.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_cubic_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℕ → Submodule ℝ E) [∀ j, (H j).HasOrthogonalProjection]
    (U : E) (hp : ∀ ψ : E,
      HasSum (fun j => ⟪(H j).starProjection U, (H j).starProjection ψ⟫) ⟪U, ψ⟫)
    (hz : ∀ j, j ≠ 1 → j ≠ 3 → (H j).starProjection U = 0) :
    U = (H 1).starProjection U + (H 3).starProjection U := by
  refine ext_inner_right ℝ fun ψ => ?_
  let F := fun j => ⟪(H j).starProjection U,
    (H j).starProjection ψ⟫
  have h0 : ∀ j ∉ ({1, 3} : Finset ℕ), F j = 0 := by
    intro j hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    unfold F
    rw [hz j hj.1 hj.2, inner_zero_left]
  have h := (hp ψ).unique
    (hasSum_sum_of_ne_finset_zero h0)
  rw [sum_pair (by decide : (1 : ℕ) ≠ 3)] at h
  rw [h, inner_add_left]
  rw [inner_starProjection_of_mem (Submodule.starProjection_apply_mem _ _),
    inner_starProjection_of_mem (Submodule.starProjection_apply_mem _ _)]

private theorem re_cubic_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hm : φ ∈ sphericalHarmonic 6 1) (w : Fin 7 → ℝ) :
    let U := quadraticOp (fun j => sphereMul 6 (e j)) w φ
    U = (sphericalHarmonic 6 1).starProjection U + (sphericalHarmonic 6 3).starProjection U := by
  intro U
  refine re_cubic_pair (sphericalHarmonic 6) U (hasSum_inner_starProjection (d := 6) U) ?_
  intro j hj hk
  exact starProjection_quadraticOp_eq_zero
    (fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)) w hm hj hk (by omega)

private theorem re_coord_energy (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7)
    {φ : 𝓛} (hm : φ ∈ sphericalHarmonic 6 1)
    (hφ : ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫) (w : Fin 7 → ℝ) :
    ‖φ‖ ^ 2 = 1 / 7 ∧ (∑ j, w j ^ 2 * ‖sphereMul 6 (e j) φ‖ ^ 2) =
      ((∑ j, w j ^ 2) + 2 * w i ^ 2) / 63 := by
  have hn : ‖φ‖ ^ 2 = 1 / 7 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hφ hφ,
      sphere_inner_moment, e.inner_eq_one]
    norm_num
  have hL := fun j => sphere_harmonicLadder (d := 6) (e.norm_eq_one j)
  let w₂ := fun j => w j ^ 2
  have h2 : (∑ j, w j ^ 2 * ‖sphereMul 6 (e j) φ‖ ^ 2) =
      ((∑ j, w j ^ 2) + 2 * w i ^ 2) / 63 := by
    have hp := self_re_linear e i hm hφ w₂
    have hh := congrArg (fun p => ⟪φ, p⟫) hp
    rw [inner_starProjection_of_mem hm, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, real_inner_comm, inner_quadraticOp hL] at hh
    simp only [w₂, real_inner_self_eq_norm_sq] at hh
    linarith only [hh]
  exact ⟨hn, h2⟩

/-- The degree-three part and its squared norm in any source basis. -/
theorem self_re_cubic (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7)
    {φ : 𝓛} (hm : φ ∈ sphericalHarmonic 6 1)
    (hφ : ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫) (w : Fin 7 → ℝ) :
    let U := quadraticOp (fun j => sphereMul 6 (e j)) w φ
    let P := (sphericalHarmonic 6 3).starProjection U
    let c := ((∑ j, w j) + 2 * w i) / 9
    P = U - c • φ ∧
      ‖P‖ ^ 2 = 2 / 693 * ((∑ j, w j ^ 2) + 2 * w i ^ 2 - 9 * c ^ 2) := by
  intro U P c
  have h1 : (sphericalHarmonic 6 1).starProjection U = c • φ :=
    self_re_linear e i hm hφ w
  constructor
  · have h : U = (sphericalHarmonic 6 1).starProjection U + P :=
      re_cubic_split e hm w
    rw [h1] at h
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm))
  obtain ⟨hn, h2⟩ := re_coord_energy e i hm hφ w
  have hL := fun j => sphere_harmonicLadder (d := 6) (e.norm_eq_one j)
  have hE := quadraticOp_energy_low hL (by decide : 1 < 2) hm (hasSum_quadraticOp e w hm)
  rw [h2] at hE
  push_cast at hE
  change (2 * (1 : ℝ) + 6 + 3) * ‖P‖ ^ 2 +
    2 * ‖(sphericalHarmonic 6 1).starProjection U‖ ^ 2 = _ at hE
  rw [h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn] at hE
  linarith only [hE]

end HarmonicMap
