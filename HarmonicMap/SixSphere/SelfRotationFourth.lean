module

public import HarmonicMap.Sphere.DirStepSums

/-!
# The fourth-degree tensor in the rotation pairing

III.1.18, `main.tex` lines 8760–8782. Adjacent lowering steps commute,
so the four-index tensor is symmetric. Summing the squared norms from
the last step to the first gives its normalization in (SN3).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The three adjacent symmetries and squared norm of the fourfold lowering. -/
theorem self_rotation_fourth (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 4) :
    let G := fun a b c d => dirStep 6 0 (e d) (dirStep 6 1 (e c)
      (dirStep 6 2 (e b) (dirStep 6 3 (e a) φ)))
    (∀ a b c d, G a b c d = G b a c d) ∧
      (∀ a b c d, G a b c d = G a c b d) ∧
      (∀ a b c d, G a b c d = G a b d c) ∧
      (∑ a, ∑ b, ∑ c, ∑ d, ‖G a b c d‖ ^ 2) = 24 / (7 * 9 * 11 * 13) * ‖φ‖ ^ 2 := by
  intro G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    exact congrArg (fun ψ => dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ))
      (dirStep_second_comm (l := 2) (e b) (e a) hφ)
  · intro a b c d
    exact congrArg (fun ψ => dirStep 6 0 (e d) ψ)
      (dirStep_second_comm (l := 1) (e c) (e b) (dirStep_mem 3 (e a) φ))
  · intro a b c d
    exact dirStep_second_comm (l := 0) (e d) (e c)
      (dirStep_mem 2 (e b) (dirStep 6 3 (e a) φ))
  · let P := fun a => dirStep 6 3 (e a) φ
    let Q := fun a b => dirStep 6 2 (e b) (P a)
    let R := fun a b c => dirStep 6 1 (e c) (Q a b)
    have hd (a b c) : (∑ d, ‖G a b c d‖ ^ 2) = 1 / 7 * ‖R a b c‖ ^ 2 := by
      have h := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e c) (Q a b))).1
      push_cast at h
      change (∑ d, ‖dirStep 6 0 (e d) (R a b c)‖ ^ 2) = _
      unfold R
      linarith only [h]
    have hc (a b) : (∑ c, ‖R a b c‖ ^ 2) = 2 / 9 * ‖Q a b‖ ^ 2 := by
      have h := (sum_normSq_dirStep e 1 (dirStep_mem 2 (e b) (P a))).1
      push_cast at h
      unfold R Q
      linarith only [h]
    have hb (a) : (∑ b, ‖Q a b‖ ^ 2) = 3 / 11 * ‖P a‖ ^ 2 := by
      have h := (sum_normSq_dirStep e 2 (dirStep_mem 3 (e a) φ)).1
      push_cast at h
      unfold Q P
      linarith only [h]
    simp only [hd, hc, hb, ← mul_sum]
    have h := (sum_normSq_dirStep e 3 hφ).1
    push_cast at h
    unfold P
    linarith only [h]

end HarmonicMap
