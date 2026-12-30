module

public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfAngularDisplacement
public import HarmonicMap.SixSphere.SelfAngularSmooth
import Mathlib.Tactic.Ring

/-!
# Trial quantities in matched angular coordinates

III.2A.3–4, `main.tex` lines 10712–10737 and 10753–10770. Evaluate the
linear profile and its adjoint in the same two frames as the displacement.
The identities also hold on the two polar slices.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The linear comparison, the displacement and the tangential part of the strong coordinates. -/
theorem self_trial_coordinates {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let X := U - L η
    let t := p - g • η
    ξ ∈ sphere (0 : 𝔼) 1 ∧ ⟪ξ, a⟫ = z ∧ T ξ = r • L η ∧ T.adjoint U = B p ∧
      ‖T.adjoint U‖ ^ 2 = 1 - y ^ 2 ∧ ⟪U, T ξ⟫ = r * g ∧
      ‖X‖ ^ 2 = ‖p - η‖ ^ 2 + y ^ 2 ∧ ‖X‖ ^ 2 = 2 * (1 - g) ∧
      ‖t‖ ^ 2 + y ^ 2 = 1 - g ^ 2 := by
  intro B L
  obtain ⟨B', P, hB, h, hc, -, hi, hz, -⟩ := self_angular_coordinates e
  obtain ⟨L', hL, h', hp⟩ := self_angular_frame f
  have he : ⇑B' = B := funext hB
  have hf : ⇑L' = L := funext hL
  rw [← he, ← hf]
  intro a b ξ U p y g X t
  obtain ⟨hξ, hu', -⟩ := (self_angular_smooth hu B' a h (e.norm_eq_one _) r z hr).2 η hη
  have hP : P ξ = r • η := hi _ _
  have hT : T ξ = r • L' η := by
    rw [ht, ← map_smul, hL]
    simp only [← hc, hP]
  have hT' : T.adjoint U = B' p := (ht' U).trans (hB p).symm
  have hU : U = L' p + y • b := hp U
  have hn : ‖L' p + y • b‖ = 1 := by rw [← hU]; exact hu'
  have hb : ‖b‖ = 1 := f.norm_eq_one _
  obtain ⟨hX, -, -, -, -, ht₀, hg⟩ :=
    self_angular_displacement L' b h' hb p η y hn (mem_sphere_zero_iff_norm.mp hη)
  refine ⟨hξ, hz _ _, hT, hT', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT', B'.norm_map]
    apply eq_sub_of_add_eq
    rw [← self_angular_norm L' b h' hb, hn, one_pow]
  · rw [hT, real_inner_smul_right, hU]
    exact congrArg (r * ·) hg
  · unfold X
    rw [hU, add_comm (L' p), add_sub_assoc, add_comm (y • b), ← map_sub,
      self_angular_norm L' b h' hb]
  · unfold X
    rw [hU]
    exact hX
  · exact ht₀.trans (show 2 * (1 - g) - (1 - g) ^ 2 = 1 - g ^ 2 by ring)

end HarmonicMap
