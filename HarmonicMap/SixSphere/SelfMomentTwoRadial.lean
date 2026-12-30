module

public import HarmonicMap.Defs.SelfMomentTwo
public import HarmonicMap.SixSphere.SelfEvenRadial
import HarmonicMap.SixSphere.SelfRENine
import HarmonicMap.SixSphere.SelfMomentTwoRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The angular-linear term in the even moment estimate

III.3E.2, `main.tex` lines 13134–13195. Both terms of the interpolation
split under reflection. On the odd part the uncharged form dominates
the form of (RE9), so the full interpolation retains its lower bound.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Extract the angular-linear mass in (M.2), keeping the mean pairing on the even part. -/
theorem self_moment_two_radial (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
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
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let E := selfRadialEven T V
    let O := selfRadialOdd T V
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h U
    6.72 * selfOddMass O + selfMomentForm e x E - 2 * (∑ r, ⟪A r, E r⟫) ≤
      selfMomentForm e x V - 2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ δ E O A
  let v := spread x - (1 - ℓ) ^ 2 / 6
  obtain ⟨heq, he, ho, he', ho'⟩ := self_even_radial e hT h₀ hm hV
  have hsplit : selfMomentForm e x V = selfMomentForm e x E + selfMomentForm e x O := by
    have hf : selfEvenForm e x V = selfEvenForm e x E + selfEvenForm e x O :=
      (congrArg (selfEvenForm e x) heq).trans (self_even_form_flip e hT h₀ hm x he ho he' ho')
    have hb (i) : selfEvenBase e x (V i) = selfEvenBase e x (E i) + selfEvenBase e x (O i) :=
      (congrArg (selfEvenBase e x) (congrFun heq i)).trans
        (self_even_base_flip e hT h₀ hm x (he i) (ho i) (he' i) (ho' i))
    simp only [selfMomentForm, hf, hb, sum_add_distrib, mul_add]
    rw [add_add_add_comm]
  have hmean (r) : ⟪A r, V r⟫ = ⟪A r, E r⟫ := by
    have ha : ⟪A r, O r⟫ = (0 : ℝ) := self_even_mean_flip e hT h₀ hm (selfREWeight δ) δ h hU ho' r
    have hb : V r = E r + O r := congrFun heq r
    rw [hb, inner_add_right, ha, add_zero]
  have hm' : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  obtain ⟨-, hθ, -, hr, -⟩ := self_moment_two_rates (Real.sqrt_nonneg v) hm'
  have hmass : 0 ≤ selfOddMass O := sum_nonneg fun _ _ => sq_nonneg _
  have hb : selfEvenForm e x O ≤ ∑ r, selfEvenBase e x (O r) := by
    unfold selfEvenForm
    exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hodd : 6.72 * selfOddMass O ≤ selfMomentForm e x O := by
    refine (mul_le_mul_of_nonneg_right hr hmass).trans ?_
    refine (self_re_nine e O ho (fun r => self_even_entry_odd e hT h₀ hm (ho r) (ho' r))
      hs hl₀ hl hv hv').trans ?_
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hθ)))
    rw [← add_mul, add_comm _ (1 - _), sub_add_cancel, one_mul]
  rw [hsplit, sum_congr rfl (fun r _ => hmean r), add_comm (selfMomentForm e x E)]
  exact sub_le_sub (add_le_add hodd le_rfl) le_rfl

end HarmonicMap
