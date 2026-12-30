module

public import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# The strong vector in the two matched frames

III.2B.1 and III.2B.3, `main.tex` lines 10824–10883 and 11090–11117.
Embed the same six coordinates into source and target to identify the
transverse height, target component and angular pairing on each slice.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Source and target realizations of the strong parameter and their height pairings. -/
theorem self_strong_frame (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) (hT : T (e (Fin.last 6)) = 0)
    (j : 𝔽) :
    let a := e (Fin.last 6)
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let B' := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • f i.castSucc
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    ⟪a, B j⟫ = (0 : ℝ) ∧ ‖B j‖ = ‖j‖ ∧ T (B j) = B' j ∧
      (∀ x, ⟪x, T (B j)⟫ = ⟪P x, j⟫) ∧
      ∀ (w : 𝔽) (r z : ℝ), let ξ := B (r • w) + z • a
        ⟪ξ, B j⟫ = r * ⟪w, j⟫ ∧ ∀ x, ⟪x, T ξ⟫ = r * ⟪w, P x⟫ := by
  intro a B B' P
  obtain ⟨E, hE, hEa, -⟩ := self_angular_frame e
  obtain ⟨F, hF, hFb, hx⟩ := self_angular_frame f
  have he : B = ⇑E := (funext hE).symm
  have hf : B' = ⇑F := (funext hF).symm
  have ho : ⟪a, E j⟫ = (0 : ℝ) := (real_inner_comm _ _).trans (hEa j)
  have hEF (w : 𝔽) : T (E w) = F w := by
    simp only [hE, map_sum, map_smul, ht, hF]
  have hp (x : 𝔼) (w : 𝔽) : ⟪x, F w⟫ = ⟪P x, w⟫ := by
    conv_lhs => rw [real_inner_comm, hx x]
    change ⟪F w, F (P x) + (⟪x, f (Fin.last 6)⟫ : ℝ) • f (Fin.last 6)⟫ = _
    rw [inner_add_right, F.inner_map_map, real_inner_smul_right, hFb, mul_zero, add_zero,
      real_inner_comm]
  rw [he, hf]
  refine ⟨ho, E.norm_map j, hEF j, fun x => ?_, fun w r z => ?_⟩
  · rw [hEF, hp]
  · intro ξ
    have hTa : T a = 0 := hT
    unfold ξ
    rw [inner_add_left, E.inner_map_map, real_inner_smul_left, real_inner_smul_left, ho,
      mul_zero, add_zero]
    refine ⟨rfl, fun x => ?_⟩
    rw [map_add, map_smul T z a, hTa, smul_zero, add_zero, hEF, hp, real_inner_smul_right,
      real_inner_comm]

end HarmonicMap
