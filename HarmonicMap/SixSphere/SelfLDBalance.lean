module

public import HarmonicMap.Defs.SelfLDBalance
public import HarmonicMap.SixSphere.SelfLAZeroLink
public import HarmonicMap.SixSphere.SelfLCLink
public import HarmonicMap.SixSphere.SelfLDLink
import Mathlib.Tactic.Ring

/-!
# Assembling the even sources

III.6A of `main.tex`. Collect the terms in the order of the
eliminations in III.6B. All four signed integrals in (6A.1) and
the two shifted squares are accounted for by identities.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ld_sum {P Q I L H A B U V F R K W Z T E G : ℝ}
    (hp : P = L + H) (hq : Q - I = A + B)
    (hu : 14 * U + 5.5 * V + A + F = R + K + W + Z) (ht : T = B) (Y : ℝ) :
    E - I + G + P + Q + (Y + 14 * U + 5.5 * V + F) =
      Y + L + H + Z + G + R + W + T + E + K := by
  rw [hp, ht, show Q = A + B + I from (sub_eq_iff_eq_add.mp hq)]
  rw [show F = R + K + W + Z - (14 * U + 5.5 * V + A) by rw [← hu, add_sub_cancel_left]]
  ring

/-- All the even interaction terms grouped into the sources of (EV9) and (6A.3). -/
theorem self_ld_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) (l Rm δ hB δ₀ c a₀ d₀ q₀ : ℝ) :
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let a := e (Fin.last 6)
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    selfHKAngular u e f α b v l Rm δ hB δ₀ c +
      selfHKMean u e f a₀ d₀ q₀ l Rm ((54 : ℝ) • S₀) =
      selfLDEven u e f α l Rm δ hB δ₀ c a₀ d₀ q₀ := by
  intro M₀ m S₀ a π₀ b v
  have hp := (self_la_zero_link hu e f α b v).2.2.2
  have hq := (self_lb_link hu e f α b v).2.2.2.2
  have hs := (self_lc_link hu e f α).2.2.2
  have ht := (self_ld_link hu e f α b v).2.2
  exact ld_sum hp hq hs ht _

/-- The full even lower bound after collecting the sources, with its scalar terms unchanged. -/
theorem self_ld_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α x : Fin 7 → ℝ) :
    selfHKBalance u e f α x → selfLDBalance u e f α x := by
  intro h
  dsimp only [selfHKBalance] at h
  rw [self_ld_even hu e f α] at h
  exact h

end HarmonicMap
