module

public import HarmonicMap.SixSphere.SelfFEAlgebra
public import HarmonicMap.SixSphere.SelfFEDelta
public import HarmonicMap.SixSphere.SelfFESeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even spectral estimate in the strong angular average

III.5C.1–2 of `main.tex`. Insert both projections and the two derivative
expansions in (FE2). Only the residual needs the derivative bound
with the inverse squared radius.
-/

public section

namespace HarmonicMap

/-- The comparison (FE2) for the spectral data before restoring the potential. -/
theorem self_fe_bound {d m b M S T L D E V N R Δ : ℝ} {F f : ℕ → ℝ} (hd : 0.01 ≤ d)
    (h₂ : F 2 = Real.sqrt 3 / 4 * b) (hf : f 2 = 0) (h : ∀ j, 4 ≤ j → f j = F j)
    (hm : HasSum (fun i => f (2 * i + 4) ^ 2) M)
    (hs : HasSum (fun i => selfZonalH f (2 * i + 4) ^ 2) S)
    (hl : HasSum (fun i => selfWRLambda (2 * i + 4) * f (2 * i + 4) ^ 2) L)
    (hD : L ≤ D)
    (hΔ : HasSum (fun i => selfZonalH F (2 * i + 4) ^ 2) Δ)
    (ht : HasSum (fun i : ℕ => ((2 * (i : ℝ) + 6) * (2 * i + 9) - 28) *
      selfZonalH F (2 * i + 6) ^ 2) T)
    (hn : M = N - (m ^ 2 + 3 / 16 * b ^ 2))
    (hr : Δ = R - (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2))
    (he : T = E - (8 * N + 18 * R - 8 * m ^ 2 -
      18 * (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2)))
    (hv : (selfZonalT 2 * F 2 - selfZonalU 2 * F 4) ^ 2 / 14 +
      (40 / 11 * F 4 - selfZonalU 2 / 6 * F 2 - selfZonalU 4 / 6 * F 6) ^ 2 ≤ V) :
    let v := m + 0.2 * b
    (selfFEValue d + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      6.3536 * E + 1.14 * V - 96.55 * N + 45.53 * (N - R) -
      (-90.7 * m ^ 2 + 7.1 * m * b - 3.36 * b ^ 2) + d * D - 36 * Δ - (4.2 * M + 10 * S) := by
  intro v
  have hm' : 0 ≤ M := by
    rw [← hm.tsum_eq]
    exact tsum_nonneg fun i => sq_nonneg _
  have hs' : 0 ≤ S := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun i => sq_nonneg _
  obtain ⟨hT, hp⟩ := self_fe_collect d h hm hs hl ht
  have h₁ := self_fe_series hd b v f hf hp
  dsimp only at h₁
  rw [show v - 0.2 * b = m by exact add_sub_cancel_right m _] at h₁
  have h₂' := self_fe_delta h₂ hf h hΔ hs
  rw [h₂, ← h 4 le_rfl, ← h 6 (by decide)] at hv
  exact h₁.trans (self_fe_algebra hd hm' hs' hT hD hn hr he h₂' hv)

end HarmonicMap
