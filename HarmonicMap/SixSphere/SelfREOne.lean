module

public import HarmonicMap.SixSphere.SelfRESeries
public import HarmonicMap.SixSphere.SelfREDiagonal
public import HarmonicMap.SixSphere.SelfREWeight
public import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CubicMoments
import HarmonicMap.Sphere.CurrentOperator

/-!
# The rotation identity for the diagonal deviations

III.3A.2, `main.tex` lines 11922–11958. Use the same source and
target bases throughout. The degree-one diagonal is explicit, and
the remaining pair at degree one acts through the projected cubic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(RE1)** in series form, with both contributions of degree one. -/
theorem self_re_one {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let P := fun r => (sphericalHarmonic 6 3).starProjection
      (selfREField e D (selfREArray δ) 16 (V 1) r)
    Summable M ∧ Summable C ∧ HasSum (fun j => -M j - 2 * C j) 0 ∧
      -M 1 = 23 * (s - s * ℓ) / 63 + 4 * s * v ∧ C 1 = ∑ r, ⟪P r, V 3 r⟫ := by
  intro s ℓ v δ Ξ M V h D C P
  have hδ : ∑ i, δ i = 0 := (self_re_spread (frame_facts hF hs).2.1 hl hv').1
  obtain ⟨hw, hb, hΞ⟩ := self_re_weight e hδ
  have hM : M = fun j => ∫ ξ, (∑ i, selfREWeight δ i * ⟪(ξ : 𝔼), e i⟫ ^ 2) *
      ‖harmonicPart u j ξ‖ ^ 2 ∂μ := by
    funext j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      congrArg (· * ‖harmonicPart u j ξ‖ ^ 2) (hΞ ξ))
  obtain ⟨hm, hc, heq⟩ := self_re_series hu hharm e f hw hb
  refine ⟨?_, hc, ?_, ?_⟩
  · rw [hM]
    exact hm
  · rw [hM]
    exact heq
  · constructor
    · unfold M
      refine Eq.trans (congrArg Neg.neg ?_) (self_re_diagonal hF hs hl).2
      refine integral_congr_ae ?_
      filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
      rw [hξ]
    · have h₁ : h 1 = 16 := by norm_num [h]
      unfold C
      rw [h₁]
      refine sum_congr rfl fun r _ => ?_
      have hp : V 3 r ∈ sphericalHarmonic 6 3 := harmonicProj_mem 6 3 _
      have he := Submodule.starProjection_inner_eq_zero
        (selfREField e D (selfREArray δ) 16 (V 1) r) (V 3 r) hp
      rw [inner_sub_left, sub_eq_zero] at he
      exact he

end HarmonicMap
