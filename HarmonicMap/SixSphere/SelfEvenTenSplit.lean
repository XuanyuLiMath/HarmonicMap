module

public import HarmonicMap.SixSphere.SelfRETen
public import HarmonicMap.SixSphere.SelfEvenMeanSplit
public import HarmonicMap.SixSphere.SelfEvenMomentSplit
public import HarmonicMap.Defs.SelfSphere

/-!
# Both target blocks in (RE10)

III.3C.4, `main.tex` lines 12599–12814. Use the same pair of
moments in the two bounds, retaining their separate prices.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The complete price of the reflection-even quadratic with its mean pairing. -/
theorem self_even_ten_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
    selfRETenCost e ℓ v 13.25 (selfStrongMoment μ) (selfStrongMoment b) (selfStrongTarget V) +
      selfRETenCost e ℓ v 8.5 (selfWeakMoment μ) (selfWeakMoment b) (selfWeakTarget V) ≤
      selfEvenForm e x V - 2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ v δ A
  obtain ⟨us, uy⟩ := self_even_target_mem 0 U hU
  obtain ⟨vs, vy⟩ := self_even_target_mem 2 V hV
  obtain ⟨zs, zy⟩ := self_even_target_support e V hz
  obtain ⟨as', bs, ay, by'⟩ := self_even_moment_split e U V μ b hμ hb
  have hy (i : Fin 6) : selfWeakTarget U i.castSucc = 0 := by
    exact ite_eq_right (Fin.castSucc_ne_last i)
  refine le_trans ?_ (self_even_mean_split e x δ (112 / 9) U V).symm.le
  exact add_le_add
    (self_re_ten e _ vs zs hs hl₀ hl hv hv' _ _ _ us as' bs (c := 13.25) (Or.inl rfl))
    (self_re_ten e _ vy zy hs hl₀ hl hv hv' _ _ _ uy ay by' (c := 8.5) (Or.inr ⟨rfl, hy⟩))

end HarmonicMap
