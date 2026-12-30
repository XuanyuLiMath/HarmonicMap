module

public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.Defs.SelfEven
import HarmonicMap.SixSphere.SelfEvenBaseFlip

/-!
# Restricting the two moments to the target blocks

III.3C.4–5, `main.tex` lines 12600–12629 and 12815–12844. The
constant rows and zonal entries have the same coordinate restrictions
as the two moment vectors.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_moment_restrict (U : Fin 7 → 𝓛) (a : Fin 7 → ℝ)
    (p : 𝓛 → ℝ → Prop) (h₀ : p 0 0) (h : ∀ r, p (U r) (a r)) :
    (∀ r, p (selfStrongTarget U r) (selfStrongMoment a r)) ∧
      (∀ r, p (selfWeakTarget U r) (selfWeakMoment a r)) := by
  constructor
  · intro r
    unfold selfStrongTarget selfStrongMoment
    split
    · exact h₀
    · exact h r
  · intro r
    unfold selfWeakTarget selfWeakMoment
    split
    · exact h r
    · exact h₀

/-- The mean and normalized zonal diagonal identities on both target blocks. -/
theorem self_even_moment_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (U V : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    (∀ r, ⇑(selfStrongTarget U r) =ᵐ[sphereMeasure 𝔼] fun _ => selfStrongMoment μ r) ∧
    (∀ r, selfEvenEntry e (selfStrongTarget V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * selfStrongMoment b r) ∧
    (∀ r, ⇑(selfWeakTarget U r) =ᵐ[sphereMeasure 𝔼] fun _ => selfWeakMoment μ r) ∧
    (∀ r, selfEvenEntry e (selfWeakTarget V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * selfWeakMoment b r) := by
  obtain ⟨hμs, hμy⟩ := even_moment_restrict U μ
    (fun φ t => ⇑φ =ᵐ[sphereMeasure 𝔼] fun _ => t) (Lp.coeFn_zero ℝ 2 _) hμ
  have hz : selfEvenEntry e 0 (Fin.last 6) (Fin.last 6) = 0 := by
    simpa only [zero_smul, zero_mul] using self_even_entry_smul e 0 0 (Fin.last 6) (Fin.last 6)
  obtain ⟨hbs, hby⟩ := even_moment_restrict V b
    (fun φ t => selfEvenEntry e φ (Fin.last 6) (Fin.last 6) = Real.sqrt (63 / 2) / 14 * t)
    (hz.trans (mul_zero _).symm) hb
  exact ⟨hμs, hbs, hμy, hby⟩

end HarmonicMap
