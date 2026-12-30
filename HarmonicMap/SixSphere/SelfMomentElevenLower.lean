module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lowering a cubic profile against a strong quadratic

III.3E.6, `main.tex` lines 13539–13555. Polarization gives the
axial factor 1/11 on angular degree two. The constant part of the
product of two linear coordinates is orthogonal to this component.
Subtracting 1/9 from the radial square gives the signed coefficient.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem moment_eleven_quadratic_axis (z : 𝔼) (hz : ‖z‖ = 1) {Q P : 𝓛}
    (hQ : Q ∈ sphericalHarmonic 6 2) (hd : dirStep 6 1 z Q = 0)
    (hP : P ∈ sphericalHarmonic 6 2) :
    ⟪sphereMul 6 z Q, sphereMul 6 z P⟫ = 1 / 11 * ⟪Q, P⟫ := by
  have hn {Y : 𝓛} (hY : Y ∈ sphericalHarmonic 6 2) :
      11 * ‖dirStep 6 3 z Y‖ ^ 2 = ‖Y‖ ^ 2 + 7 * ‖dirStep 6 1 z Y‖ ^ 2 := by
    have h := (sphereMul_eq_dirStep_add (l := 1) z hY).2
    norm_num [hz] at h
    exact h
  have h := hn (Submodule.add_mem _ hQ hP)
  have h₀ := hn hQ
  simp only [map_add, hd, zero_add, norm_zero, norm_add_sq_real] at h h₀
  rw [inner_sphereMul_dirStep (l := 1) z z hQ hP, hd, inner_zero_left]
  linarith only [h, h₀, hn hP]

private theorem moment_eleven_linear_axis (z x : 𝔼) (hz : ‖z‖ = 1) {Q L : 𝓛}
    (hQ : Q ∈ sphericalHarmonic 6 2) (hd : dirStep 6 1 z Q = 0)
    (hL : L ∈ sphericalHarmonic 6 1) :
    ⟪sphereMul 6 x Q, sphereMul 6 z (sphereMul 6 z L)⟫ =
      1 / 11 * ⟪sphereMul 6 x Q, L⟫ := by
  have h₃ : sphereMul 6 z Q ∈ sphericalHarmonic 6 3 := by
    rw [(sphereMul_eq_dirStep_add (l := 1) z hQ).1, hd, add_zero]
    exact dirStep_mem 3 z Q
  have h₂ := dirStep_mem (d := 6) 2 x L
  have hc := inner_dirStep_cross (d := 6) (l := 1) x z hL h₃
  rw [inner_sphereMul_comm (d := 6) x z Q, sphereMul_comm (d := 6) x z L,
    ← sphereMul_symm 6 z (sphereMul 6 z Q), real_inner_comm, ← hc,
    real_inner_comm, inner_dirStep_left 2 z _ h₂,
    moment_eleven_quadratic_axis z hz hQ hd h₂, real_inner_comm _ Q,
    inner_dirStep_left 2 x L hQ, real_inner_comm _ L]

/-- The angular degree-two pairing with a normalized cubic profile in (M.11). -/
theorem self_moment_eleven_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i j : Fin 6)
    {Q L U : 𝓛} (hQ : Q ∈ sphericalHarmonic 6 2)
    (hd : dirStep 6 1 (e (Fin.last 6)) Q = 0) (hL : L ∈ sphericalHarmonic 6 1)
    (hl : ⇑L =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e j.castSucc⟫)
    (hu : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e j.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    ⟪sphereMul 6 (e i.castSucc) Q, U⟫ =
      (-2 / 99 * Real.sqrt (6237 / 16)) * ⟪sphereMul 6 (e i.castSucc) Q, L⟫ := by
  let z := e (Fin.last 6)
  let c := Real.sqrt (6237 / 16)
  let Y := sphereMul 6 z L
  have hU : U = c • (sphereMul 6 z Y - (1 / 9 : ℝ) • L) := by
    refine Lp.ext ?_
    filter_upwards [hu, Lp.coeFn_smul c (sphereMul 6 z Y - (1 / 9 : ℝ) • L),
      Lp.coeFn_sub (sphereMul 6 z Y) ((1 / 9 : ℝ) • L), Lp.coeFn_smul (1 / 9 : ℝ) L,
      coeFn_sphereMul 6 z Y, coeFn_sphereMul 6 z L, hl] with ξ h₃ hs ht hl' ha hb hξ
    rw [h₃, hs, Pi.smul_apply, smul_eq_mul, ht, Pi.sub_apply, hl', Pi.smul_apply,
      smul_eq_mul, ha, show Y ξ = _ from hb, hξ]
    unfold c z
    ring
  rw [hU, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  unfold Y c z
  rw [moment_eleven_linear_axis _ _ (e.norm_eq_one _) hQ hd hL]
  ring

end HarmonicMap
