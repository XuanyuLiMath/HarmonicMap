module

public import HarmonicMap.SixSphere.SelfHDSplit
public import HarmonicMap.SixSphere.SelfHTTransfer
public import HarmonicMap.SixSphere.SelfModeFormIntegral
public import HarmonicMap.SixSphere.SelfHTTrace
import HarmonicMap.SixSphere.SelfModeProduct

/-!
# High masses and the adjacent integrals

III.5B.2 of `main.tex`. Use the two starting indices of
the angular sums and remove the representatives from the signed pairings.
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
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The same high remainder gives both the (W7) and the (4G.1) costs. -/
theorem self_hd_series {F : 𝔽 → 𝔽} {b : 𝓑} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => F η k) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let y := b - q 0 - q 1 - q 2 - q 3
    let M := fun n => ∑ k, ‖q n k‖ ^ 2
    let m := ∑ k, ‖y k‖ ^ 2
    (∑' i, M (i + 4)) = m ∧ (∑' i, M (i + 3)) = M 3 + m := by
  intro q y M m
  have h : HasSum (fun n => M (n + 4)) m := by
    unfold m M
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simp only [y, Pi.sub_apply, q, harmonicProj_of_ae_eq (hb k).symm]
    exact self_wj_parseval (b k)
  refine ⟨h.tsum_eq, HasSum.tsum_eq ?_⟩
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one]
  change HasSum (fun n => M (n + 4)) (M 3 + m - M 3)
  rwa [add_sub_cancel_left]

/-- The adjacent form written entirely in angular integrals. -/
theorem self_hd_integrals {F D : 𝔽 → 𝔽} {b X : 𝓑}
    (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => F η k) (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D η k)
    (J K d : 𝔽) :
    selfModeProduct J b b = (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * ‖F η‖ ^ 2 ∂σ) ∧
    selfPairI K b b = (∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ * ⟪F η, K⟫ ∂σ) ∧
    selfPairI d X b = (∫ η : 𝕋, ⟪(η : 𝔽), D η⟫ * ⟪F η, d⟫ ∂σ) := by
  refine ⟨?_, self_mode_axis_pair hb hb K, self_mode_axis_pair hX hb d⟩
  simpa only [selfModeProduct, real_inner_self_eq_norm_sq] using (self_mode_product hb hb J).symm

end HarmonicMap
