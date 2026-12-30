module

public import HarmonicMap.SixSphere.SelfHTTailField
public import HarmonicMap.SixSphere.SelfHTHighMass
public import HarmonicMap.SixSphere.SelfWJParseval
import Mathlib.Tactic.Ring

/-!
# Both high energies from a single series

III.5B.2 of `main.tex`. Use the residual Parseval identity
on the derivative and the angular Dirichlet identity on the field.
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

/-- The spherical tail is the sum of the two energies of the same high remainder. -/
theorem self_hd_energy {F D : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    {x X : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => D η k) (s : ℝ) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let Q := fun i k => harmonicProj 5 i (fun η : 𝕋 => D η k)
    let y := x - q 0 - q 1 - q 2 - q 3
    let Y := X - Q 0 - Q 1 - Q 2 - Q 3
    ∃ H : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt H) {0}ᶜ ∧
      (∀ k, ⇑(y k) =ᵐ[σ] fun η => H η k) ∧
      (∀ n k, harmonicProj 5 n (fun η => H η k) = if n < 4 then 0 else q n k) ∧
      HasSum (fun n => ((∑ k, ‖Q (n + 4) k‖ ^ 2) +
        sphericalEigenvalue 5 (n + 4) * (∑ k, ‖q (n + 4) k‖ ^ 2)) / s)
        (((∑ k, ‖Y k‖ ^ 2) + ∫ η : 𝕋, gradNormSq (homExt H) η ∂σ) / s) := by
  intro q Q y Y
  obtain ⟨H, hH, hy, hp⟩ := self_ht_tail_field hf hx
  refine ⟨H, hH, hy, hp, ?_⟩
  have h₀ (n) (hn : n < 4) (k) : harmonicProj 5 n (fun η => H η k) = 0 := by
    rw [hp, ite_eq_left hn]
  have h₁ (n : ℕ) (k) : harmonicProj 5 (n + 4) (fun η => H η k) = q (n + 4) k := by
    rw [hp, ite_eq_right (by omega : ¬ n + 4 < 4)]
  have hD : HasSum (fun n => ∑ k, ‖Q (n + 4) k‖ ^ 2) (∑ k, ‖Y k‖ ^ 2) := by
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simp only [Y, Pi.sub_apply, Q, harmonicProj_of_ae_eq (hX k).symm]
    exact self_wj_parseval (X k)
  have hE : HasSum (fun n => sphericalEigenvalue 5 (n + 4) * (∑ k, ‖q (n + 4) k‖ ^ 2))
      (∫ η : 𝕋, gradNormSq (homExt H) η ∂σ) := by
    refine (self_ht_high_mass hH h₀).2.congr_fun fun n => ?_
    simp only [h₁, sphericalEigenvalue]
    push_cast
    ring
  simpa only [div_eq_mul_inv] using (hD.add hE).mul_right s⁻¹

end HarmonicMap
