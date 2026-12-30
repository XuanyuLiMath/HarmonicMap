module

public import HarmonicMap.SixSphere.SelfCylBudget
public import HarmonicMap.SixSphere.SelfCylIsolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Energy in one angular degree

III.2A.1 and III.4E.3 of `main.tex`. The remaining energy
is estimated using only scalar summation. No differentiation of
an infinite harmonic expansion is needed.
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

/-- The energy of a single mode is bounded by the energy of its round pieces. -/
theorem self_cyl_selected_energy {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (i : ℕ) {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hp : ∀ j, p j ∈ sphericalHarmonic 6 j)
    (hg : ∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ - p j)
      (fun t => W j t - (sphericalHarmonic 5 i).starProjection (W j t)))
    (ho : ∀ j, ⟪(sphericalHarmonic 6 j).starProjection φ - p j, p j⟫ = 0)
    (hn : ∀ j, ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 =
      ‖p j‖ ^ 2 + ‖(sphericalHarmonic 6 j).starProjection φ - p j‖ ^ 2)
    {V D : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hV : ∀ t ∈ Icc (-1 : ℝ) 1, V t = (sphericalHarmonic 5 i).starProjection (U t))
    (hdv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • D t) t) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t => (‖D t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V t‖ ^ 2) / (1 - t ^ 2)
    let E := fun j => sphericalEigenvalue 6 j * ‖p j‖ ^ 2
    Integrable A ν ∧ Summable E ∧ (∫ t, A t ∂ν) ≤ ∑' j, E j := by
  intro a ν A E
  let K := sphericalHarmonic 5 i
  let P := fun j => (sphericalHarmonic 6 j).starProjection φ
  let g := fun j => P j - p j
  have hm (j : ℕ) : g j ∈ sphericalHarmonic 6 j :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (hp j)
  have ht (j : ℕ) : ⟪g j, (sphericalHarmonic 6 j).starProjection φ - g j⟫ = 0 := by
    change ⟪P j - p j, P j - (P j - p j)⟫ = 0
    rw [sub_sub_cancel]
    exact ho j
  have hz (j : ℕ) (t : ℝ) : K.starProjection (W j t - K.starProjection (W j t)) = 0 := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ _), sub_self]
  have he (j : ℕ) : ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2 = ‖p j‖ ^ 2 :=
    sub_eq_of_eq_add (hn j)
  obtain ⟨hi, hs, -⟩ := self_cyl_budget h i hv hd hV hdv
  have hc (j : ℕ) : 0 ≤ sphericalEigenvalue 6 j := by
    unfold sphericalEigenvalue
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hb (ψ : 𝓛) (Y : ℝ → 𝓗) (hy : selfCylProfile e ψ Y)
      (hY : ∀ t, K.starProjection (Y t) = K.starProjection (U t)) :
      (∫ t, A t ∂ν) ≤
        ∑' j, sphericalEigenvalue 6 j * ‖(sphericalHarmonic 6 j).starProjection ψ‖ ^ 2 :=
    (self_cyl_budget hy i hv hd (fun t ht => (hV t ht).trans (hY t).symm) hdv).2.2
  refine ⟨hi, ?_⟩
  simpa only [he] using self_cyl_isolate h K hm hg ht hz (sphericalEigenvalue 6) hc hs hb

end HarmonicMap
