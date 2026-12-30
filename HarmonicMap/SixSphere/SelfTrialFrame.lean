module

public import HarmonicMap.SixSphere.SelfAngularCoordinates

/-!
# The matched linear map for the trial profile

III.2A.1–3, `main.tex` lines 10425–10464, 10528–10533 and 10604–10629.
The map carrying the first six source axes to their target partners
represents the profile `r Ω` everywhere, including the poles.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem trial_frame_axes (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (L : 𝔼 →L[ℝ] 𝔼) (hL : ∀ ξ, L ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) :
    L (e (Fin.last 6)) = 0 ∧ ∀ i : Fin 6, L (e i.castSucc) = f i.castSucc := by
  constructor
  · rw [hL]
    refine sum_eq_zero fun i _ => ?_
    rw [e.inner_eq_zero (Fin.castSucc_ne_last i).symm, zero_smul]
  · intro i
    simp only [hL, e.inner_eq_ite, Fin.castSucc_inj, ite_smul, one_smul, zero_smul,
      sum_ite_eq, mem_univ, ite_true]

/-- The strong-coordinate map and its adjoint in the two matched frames. -/
theorem self_trial_frame (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    ∃ T : 𝔼 →L[ℝ] 𝔼,
      (∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) ∧
      (∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc) ∧
      T (e (Fin.last 6)) = 0 ∧ T.adjoint (f (Fin.last 6)) = 0 ∧
      (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
      (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) ∧
      (∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2) ∧
      (∀ ξ, ⟪T ξ, f (Fin.last 6)⟫ = 0) := by
  obtain ⟨_, P, _, _, hP, _, _, _, hn⟩ := self_angular_coordinates e
  obtain ⟨B, hB, ho, _⟩ := self_angular_frame f
  let T := B.toContinuousLinearMap.comp P
  have hT (ξ : 𝔼) : T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc := by
    change B (P ξ) = _
    simp only [hB, hP]
  have hT' (ξ : 𝔼) : T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc := by
    refine ext_inner_left ℝ fun η => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hT, sum_inner, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm ξ, mul_comm]
  obtain ⟨ha, he⟩ := trial_frame_axes e f T hT
  obtain ⟨hb, hf⟩ := trial_frame_axes f e T.adjoint hT'
  refine ⟨T, hT, hT', ha, hb, he, hf, fun ξ => ?_, fun ξ => ho (P ξ)⟩
  change ‖B (P ξ)‖ ^ 2 = _
  rw [B.norm_map, hn ξ, add_sub_cancel_right]

end HarmonicMap
