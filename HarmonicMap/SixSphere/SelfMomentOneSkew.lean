module

public import HarmonicMap.SixSphere.SelfMomentOnePair
public import HarmonicMap.SixSphere.SelfMomentOneEquation
import Mathlib.Tactic.Ring

/-!
# Skew part of the opposite-parity moment identity

III.3E.1, `main.tex` lines 13107–13133. The two placements of the
energy density give equal integrals. Subtracting their expansions
produces the eigenvalue difference on each adjacent pair.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼

/-- The skew identity in (M.1) for arbitrary target directions. -/
theorem self_moment_one_skew {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {a : 𝔼} (ha : ‖a‖ = 1) (p q : 𝔼) :
    let P := fun j (c : 𝔼) => harmonicProj 6 j (fun ξ => ⟪u ξ, c⟫)
    HasSum (fun j => (sphericalEigenvalue 6 j - sphericalEigenvalue 6 (j + 1)) *
      (⟪sphereMul 6 a (P j p), P (j + 1) q⟫ -
        ⟪sphereMul 6 a (P j q), P (j + 1) p⟫)) 0 := by
  intro P
  obtain ⟨hp, hLp, hep⟩ := self_moment_one_equation hu hharm p
  obtain ⟨hq, hLq, heq⟩ := self_moment_one_equation hu hharm q
  have h := (self_moment_one_pair ha hLp hq).sub (self_moment_one_pair ha hp hLq)
  have he : (∫ ξ, ⟪(ξ : 𝔼), a⟫ * (gradNormSq (homExt u) ξ * ⟪u ξ, p⟫) * ⟪u ξ, q⟫ ∂μ) =
      ∫ ξ, ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, p⟫ * (gradNormSq (homExt u) ξ * ⟪u ξ, q⟫) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    ring
  rw [he, sub_self] at h
  refine h.congr_fun fun j => ?_
  have hs : ⟪sphereMul 6 a (P (j + 1) p), P j q⟫ =
      ⟪sphereMul 6 a (P j q), P (j + 1) p⟫ := by
    rw [sphereMul_symm, real_inner_comm]
  unfold P at hs ⊢
  simp only [hep, heq, map_smul, real_inner_smul_left, real_inner_smul_right, hs]
  ring

end HarmonicMap
