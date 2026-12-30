module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfRotationMass
public import HarmonicMap.SixSphere.SelfREPairing
public import HarmonicMap.SixSphere.SelfREWeight
public import HarmonicMap.SixSphere.DegreeSums

/-!
# The odd comparison for the harmonic projections of a link

III.3B, `main.tex` lines 12142–12161. Pass from the unprojected
notation of (3A.2) to the sequence of odd degrees in the target
frame. Both the energy and mass hypotheses follow from smoothness.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Summability on the sequence of odd round degrees starting at three. -/
theorem self_odd_energy {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let V := fun i r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫)
    Summable (fun i => selfOddMass (V i)) ∧
    Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i)) := by
  intro V
  obtain ⟨hN, hE, -⟩ := degreeMass_sums hu
  have hi : Function.Injective (fun i : ℕ => 2 * i + 3) := by
    intro i j h
    dsimp only at h
    omega
  have hm (i) : selfOddMass (V i) = degreeMass u (2 * i + 3) :=
    self_rotation_mass hu f _
  simp only [hm]
  exact ⟨hN.summable.comp_injective hi, hE.summable.comp_injective hi⟩

/-- The entire odd term of (3A.2), in the units and frame of `selfOddCost`. -/
theorem self_odd_compare {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {δ : Fin 6 → ℝ} (hd : ∑ i, δ i = 0) :
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let P := fun r => (sphericalHarmonic 6 3).starProjection
      (selfREField e D (selfREArray δ) 16 (V 1) r)
    let n := degreeMass u
    let B := 18 * n 3 +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * n (2 * i + 5)
    (B - 2 * (∑ r, ⟪P r, V 3 r⟫) - (∑' i : ℕ, M (2 * i + 3)) -
      2 * (∑' i : ℕ, C (2 * i + 3))) = selfOddCost e δ P (fun i => V (2 * i + 3)) := by
  intro Ξ M V h D C P n B
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  have hm (j) : M j = ∑ i, ⟪Q (V j i), V j i⟫ := by
    refine Eq.trans ?_ (self_re_pairing hu e f (selfREWeight δ) j j)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (· * ‖harmonicPart u j ξ‖ ^ 2) ((self_re_weight e hd).2.2 ξ)
  have hn (j) : n j = selfOddMass (V j) := (self_rotation_mass hu f j).symm
  unfold B
  simp only [hn, hm]
  rfl

end HarmonicMap
