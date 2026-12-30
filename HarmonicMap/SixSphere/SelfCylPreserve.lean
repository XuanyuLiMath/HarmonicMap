module

public import HarmonicMap.SixSphere.SelfCylExtend
public import HarmonicMap.SixSphere.SelfCylRestrict
public import HarmonicMap.SixSphere.SelfCylInner

/-!
# Preservation of round degree by angular projection

III.2A.1 and III.4E.3 of `main.tex`. The two finite
filtrations and symmetry of the angular projection give the
claim for each round eigenspace separately.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- On the finite expansions, the angular projection is self-adjoint for the round pairing. -/
theorem self_cyl_adjoint {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    (i : ℕ) {φ ψ p q : 𝓛} {U W : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (h' : selfCylProfile e ψ W)
    (hp : selfCylProfile e p (fun z => (sphericalHarmonic 5 i).starProjection (U z)))
    (hq : selfCylProfile e q (fun z => (sphericalHarmonic 5 i).starProjection (W z))) :
    ⟪p, ψ⟫ = ⟪φ, q⟫ := by
  rw [self_cyl_profile_inner hp h', self_cyl_profile_inner h hq]
  exact integral_congr_ae (ae_of_all _ fun _ =>
    Submodule.inner_starProjection_left_eq_right _ _ _)

/-- Each angular projection of a round degree-j harmonic is still in round degree j. -/
theorem self_cyl_preserve {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {j : ℕ} {φ : 𝓛} {U : ℝ → 𝓗}
    (hφ : φ ∈ sphericalHarmonic 6 j) (h : selfCylProfile e φ U)
    (hU : U ∈ selfCylSpan j) (i : ℕ) :
    ∃ p ∈ sphericalHarmonic 6 j,
      selfCylProfile e p (fun z => (sphericalHarmonic 5 i).starProjection (U z)) := by
  obtain ⟨p, hp, hr⟩ := self_cyl_extend e (self_cyl_project i hU).1
  refine ⟨p, self_cyl_round_exact hp ?_, hr⟩
  intro k hk ψ hψ
  obtain ⟨W, hw, hs⟩ := self_cyl_restrict e hψ
  obtain ⟨q, hq, ht⟩ := self_cyl_extend e (self_cyl_project i hw).1
  rw [self_cyl_adjoint i h hs hr ht]
  unfold selfCylRound at hq
  clear ht
  induction hq using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, hv⟩ := hv
    exact sphericalHarmonic_orthogonalFamily 6 (hl.trans_lt hk).ne' ⟨φ, hφ⟩ ⟨v, hv⟩
  | zero => exact inner_zero_right _
  | add v w _ _ hv hw => rw [inner_add_right, hv, hw, add_zero]
  | smul c v _ hv => rw [real_inner_smul_right, hv, mul_zero]

end HarmonicMap
