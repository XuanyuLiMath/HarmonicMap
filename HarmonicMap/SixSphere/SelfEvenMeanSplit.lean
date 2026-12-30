module

public import HarmonicMap.SixSphere.SelfEvenTargetSplit
import HarmonicMap.SixSphere.SelfOddSplitTarget
import HarmonicMap.SixSphere.SelfEvenBaseFlip

/-!
# Splitting the mean interaction between the target blocks

III.3C.4, `main.tex` lines 12600–12629. The strong and weak target
projections preserve harmonic degree and the vanishing of mixed source
entries. Both the even form and the pairing with the mean split across
these targets.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_target_property (V : Fin 7 → 𝓛) (p : 𝓛 → Prop)
    (h₀ : p 0) (hV : ∀ r, p (V r)) :
    (∀ r, p (selfStrongTarget V r)) ∧ (∀ r, p (selfWeakTarget V r)) := by
  constructor
  · intro r
    unfold selfStrongTarget
    split
    · exact h₀
    · exact hV r
  · intro r
    unfold selfWeakTarget
    split
    · exact hV r
    · exact h₀

/-- Each target block preserves the harmonic degree of the input rows. -/
theorem self_even_target_mem (j : ℕ) (V : Fin 7 → 𝓛)
    (hV : ∀ r, V r ∈ sphericalHarmonic 6 j) :
    (∀ r, selfStrongTarget V r ∈ sphericalHarmonic 6 j) ∧
      (∀ r, selfWeakTarget V r ∈ sphericalHarmonic 6 j) :=
  even_target_property V (fun φ => φ ∈ sphericalHarmonic 6 j) (Submodule.zero_mem _) hV

/-- Both target blocks inherit the absence of mixed last-axis entries. -/
theorem self_even_target_support (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (V : Fin 7 → 𝓛)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0) :
    (∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) →
      selfEvenEntry e (selfStrongTarget V r) i j = 0) ∧
    (∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) →
      selfEvenEntry e (selfWeakTarget V r) i j = 0) := by
  refine even_target_property V (fun φ => ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) →
    selfEvenEntry e φ i j = 0) ?_ hz
  intro i j _
  simpa only [zero_smul, zero_mul] using self_even_entry_smul e 0 0 i j

/-- The even form including its mean pairing separates into strong and weak targets. -/
theorem self_even_mean_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ)
    (δ : Fin 6 → ℝ) (h : ℝ) (U V : Fin 7 → 𝓛) :
    let C := fun M W : Fin 7 → 𝓛 =>
      ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h M r, W r⟫
    selfEvenForm e x V - 2 * C U V =
      (selfEvenForm e x (selfStrongTarget V) - 2 * C (selfStrongTarget U) (selfStrongTarget V)) +
      (selfEvenForm e x (selfWeakTarget V) - 2 * C (selfWeakTarget U) (selfWeakTarget V)) := by
  intro C
  have hc : C U V = C (selfStrongTarget U) (selfStrongTarget V) +
      C (selfWeakTarget U) (selfWeakTarget V) :=
    (self_odd_split_target e (selfREWeight δ) δ h U V).2.2
  rw [self_even_target_split e x V, hc, mul_add, add_sub_add_comm]

end HarmonicMap
