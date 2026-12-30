module

public import HarmonicMap.SixSphere.SelfEvenRadial
public import HarmonicMap.SixSphere.SelfRENine

/-!
# The mixed estimate on a general quadratic

III.3C.3, `main.tex` lines 12527–12599. Extract the cost of the
angular-linear part of (3C.1), leaving the entire form on the
reflection-even part and its pairing with the mean.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The mixed estimate with no support hypothesis on the original input. -/
theorem self_even_radial_nine (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {V U : Fin 7 → 𝓛} (hV : ∀ i, V i ∈ sphericalHarmonic 6 2)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 0) (h : ℝ) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let E := selfRadialEven T V
    let O := selfRadialOdd T V
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h U
    8.88 * (1 - Real.sqrt v) * selfOddMass O + selfEvenForm e x E -
        2 * (∑ r, ⟪A r, E r⟫) ≤
      selfEvenForm e x V - 2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ v δ E O A
  obtain ⟨heq, he, ho, he', ho'⟩ := self_even_radial e hT h₀ hm hV
  have h₁ : selfEvenForm e x V = selfEvenForm e x E + selfEvenForm e x O :=
    (congrArg (selfEvenForm e x) heq).trans (self_even_form_flip e hT h₀ hm x he ho he' ho')
  have h₂ (r) : ⟪A r, V r⟫ = ⟪A r, E r⟫ := by
    have ha : ⟪A r, O r⟫ = (0 : ℝ) := self_even_mean_flip e hT h₀ hm (selfREWeight δ) δ h hU ho' r
    have hb : V r = E r + O r := congrFun heq r
    rw [hb, inner_add_right, ha, add_zero]
  rw [h₁, sum_congr rfl (fun r _ => h₂ r), add_comm (selfEvenForm e x E)]
  exact sub_le_sub (add_le_add (self_re_nine e O ho
    (fun r => self_even_entry_odd e hT h₀ hm (ho r) (ho' r)) hs hl₀ hl hv hv') le_rfl) le_rfl

end HarmonicMap
