module

public import HarmonicMap.SixSphere.SelfModeRealize
import HarmonicMap.SixSphere.SelfWJParseval

/-!
# A smooth representative of the high angular field

III.5B.2 of `main.tex`. Subtract smooth representatives of degrees
zero through three. Orthogonality preserves every higher projection.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem ht_tail_subtract {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {b : Fin 6 → 𝓛} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k)
    {i : ℕ} {x : Fin 6 → 𝓛} (hx : ∀ k, x k ∈ sphericalHarmonic 5 i) :
    ∃ H : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt H) {0}ᶜ ∧
      ∀ k, ⇑(b k - x k) =ᵐ[σ] fun η => H η k := by
  obtain ⟨A, hA, -, ha, -⟩ := self_mode_realize hx
  refine ⟨fun η => B η - A η, hB.sub hA, fun k => ?_⟩
  filter_upwards [Lp.coeFn_sub (b k) (x k), hb k, ha k] with η he h₁ h₂
  rw [he, Pi.sub_apply, h₁, h₂]
  rfl

/-- The tail field is smooth and has exactly the projected coefficients in degrees ≥ 4. -/
theorem self_ht_tail_field {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {b : Fin 6 → 𝓛} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) :
    let X := fun i k => harmonicProj 5 i (fun η : 𝕋 => B η k)
    let R := fun k => b k - X 0 k - X 1 k - X 2 k - X 3 k
    ∃ H : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt H) {0}ᶜ ∧
      (∀ k, ⇑(R k) =ᵐ[σ] fun η => H η k) ∧
      ∀ n k, harmonicProj 5 n (fun η => H η k) = if n < 4 then 0 else X n k := by
  intro X R
  have hx (i k) : X i k ∈ sphericalHarmonic 5 i := harmonicProj_mem _ _ _
  obtain ⟨B₀, h₀, hb₀⟩ := ht_tail_subtract hB hb (hx 0)
  obtain ⟨B₁, h₁, hb₁⟩ := ht_tail_subtract h₀ hb₀ (hx 1)
  obtain ⟨B₂, h₂, hb₂⟩ := ht_tail_subtract h₁ hb₁ (hx 2)
  obtain ⟨H, hH, hR⟩ := ht_tail_subtract h₂ hb₂ (hx 3)
  refine ⟨H, hH, hR, fun n k => ?_⟩
  rw [harmonicProj_of_ae_eq (hR k).symm]
  simp only [X, harmonicProj_of_ae_eq (hb k).symm]
  exact self_wj_residual (b k) n

end HarmonicMap
