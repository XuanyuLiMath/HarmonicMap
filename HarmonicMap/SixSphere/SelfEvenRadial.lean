module

public import HarmonicMap.SixSphere.SelfEvenFieldFlip
public import HarmonicMap.SixSphere.SelfEvenMeanFlip
public import HarmonicMap.SixSphere.SelfEvenBaseFlip
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfFlipDegree

/-!
# Splitting the quadratic harmonic by last-coordinate parity

III.3C.3–4, `main.tex` lines 12527–12629. On degree two, the odd part
under this reflection has angular degree one. Only the even part can
pair with the mean through the scalar and skew multipliers.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

variable (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))

include hT h₀ hm

/-- The two reflection components have the same round degree. -/
theorem self_even_radial {V : Fin 7 → 𝓛} (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) :
    let E := selfRadialEven T V
    let O := selfRadialOdd T V
    V = E + O ∧ (∀ i, E i ∈ sphericalHarmonic 6 2) ∧ (∀ i, O i ∈ sphericalHarmonic 6 2) ∧
      (∀ i, T (E i) = E i) ∧ (∀ i, T (O i) = -O i) := by
  intro E O
  have ht (i) := (self_flip_degree e hT h₀ hm 2).1 _ (hV i)
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · funext r
    change V r = selfRadialEven T V r + selfRadialOdd T V r
    unfold selfRadialEven selfRadialOdd
    rw [← smul_add, show (V r + T (V r)) + (V r - T (V r)) = V r + V r by abel,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hV i) (ht i))
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hV i) (ht i))
  · unfold E selfRadialEven
    rw [map_smul, map_add, hT, add_comm]
  · unfold O selfRadialOdd
    rw [map_smul, map_sub, hT, ← neg_sub, smul_neg]

/-- The degree-two form is additive on opposite reflection components. -/
theorem self_even_form_flip (x : Fin 7 → ℝ) {E O : Fin 7 → 𝓛}
    (he : ∀ i, E i ∈ sphericalHarmonic 6 2) (ho : ∀ i, O i ∈ sphericalHarmonic 6 2)
    (he' : ∀ i, T (E i) = E i) (ho' : ∀ i, T (O i) = -O i) :
    selfEvenForm e x (E + O) = selfEvenForm e x E + selfEvenForm e x O := by
  have hb (i) : selfEvenBase e x ((E + O) i) = selfEvenBase e x (E i) + selfEvenBase e x (O i) :=
    self_even_base_flip e hT h₀ hm x (he i) (ho i) (he' i) (ho' i)
  have hp := fun c δ h => self_even_field_norm_add e hT h₀ hm c δ h he' ho'
  simp only [selfEvenForm, hb, hp, sum_add_distrib, add_div]
  abel

end HarmonicMap
