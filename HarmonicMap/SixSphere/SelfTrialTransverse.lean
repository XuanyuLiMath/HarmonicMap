module

public import HarmonicMap.SixSphere.SelfTrialCoordinates
public import HarmonicMap.Defs.ConformalField
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Transverse derivative in the matched trial coordinates

III.2A.4, `main.tex` lines 10797–10814. The angular tangent vector
projects the strong coordinates off the angular radius. Removing the
radial derivative of the homogeneous extension gives the correction
along the seventh direction, including on the two polar slices.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The ambient transverse term is the scaled angular derivative and height term in (W7). -/
theorem self_trial_transverse {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc)
    (ht' : ∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) {η : 𝔽} (hη : η ∈ sphere (0 : 𝔽) 1) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let L := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let ξ := B (r • η) + z • a
    let U := u ξ
    let p : 𝔽 := WithLp.toLp 2 (fun i : Fin 6 => (⟪U, f i.castSucc⟫ : ℝ))
    let y := (⟪U, b⟫ : ℝ)
    let g := (⟪η, p⟫ : ℝ)
    let _X := U - L η
    let t := p - g • η
    let U₀ := fun w => u (B (r • w) + z • a)
    2 * (1 - z ^ 2) * ⟪conformalField u (T.adjoint U) ξ, b⟫ +
      2 * z * ⟪U, T ξ⟫ * ⟪conformalField u a ξ, b⟫ - 5 * ⟪U, T ξ⟫ * y =
      r * (2 * ⟪fderiv ℝ (homExt U₀) η t, b⟫ - 5 * g * y) := by
  intro B L a b ξ U p y g X t U₀
  obtain ⟨hξ, -, -, hp, -, hτ, -, -, -⟩ := self_trial_coordinates hu e f T ht ht' r z hr hη
  have hP : T.adjoint U = B p := hp
  have hG : ⟪U, T ξ⟫ = r * g := hτ
  have h₀ : fderiv ℝ (homExt u) ξ ξ = 0 :=
    fderiv_homExt_apply_self_eq_zero hu.contDiffOn (ne_of_mem_sphere hξ one_ne_zero)
  have htan : ⟪η, t⟫ = (0 : ℝ) := by
    unfold t
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp hη, one_pow, mul_one]
    exact sub_self g
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  have hB' : ⇑B' = B := funext hB
  have he : B' (r • t) = r • B p - g • (ξ - z • a) := by
    rw [show ξ - z • a = B (r • η) by unfold ξ; rw [add_sub_cancel_right], ← hB']
    unfold t
    rw [smul_sub, smul_comm r g, map_sub, map_smul, map_smul]
  have hd : fderiv ℝ (homExt U₀) η t =
      fderiv ℝ (homExt u) ξ (r • B p - g • (ξ - z • a)) := by
    have hd' := ((self_angular_smooth hu B' a h (e.norm_eq_one _) r z hr).2 η hη).2.2 t
    rw [htan, zero_smul, sub_zero, he, hB'] at hd'
    exact hd'
  rw [hd, map_sub, map_smul, map_smul, map_sub, map_smul, h₀, hP, hG,
    show 1 - z ^ 2 = r ^ 2 from sub_eq_iff_eq_add.mpr hr.symm]
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, conformalField]
  ring

end HarmonicMap
