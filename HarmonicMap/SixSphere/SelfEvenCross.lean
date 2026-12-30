module

public import HarmonicMap.SixSphere.SelfEvenEntryMass
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.LadderPolar
import HarmonicMap.Analysis.L2Parseval

/-!
# Two coordinate multipliers between quadratics

III.3C.3–4, `main.tex` lines 12530–12633. The polarized ladder
identity and commutation determine the two-index pairing in terms
of the normalized rows. No choice of a polynomial extension is needed.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_linear_polar (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 1) (hψ : ψ ∈ sphericalHarmonic 6 1) :
    7 * (∑ k, ⟪dirStep 6 0 (e k) φ, dirStep 6 0 (e k) ψ⟫) = ⟪φ, ψ⟫ := by
  have h {p : 𝓛} (hp : p ∈ sphericalHarmonic 6 1) :
      7 * (∑ k, ‖dirStep 6 0 (e k) p‖ ^ 2) = ‖p‖ ^ 2 := by
    have hi := (sum_normSq_dirStep e 0 hp).1
    norm_num at hi
    exact hi
  have hi := h ((sphericalHarmonic 6 1).add_mem hφ hψ)
  simp only [map_add, norm_add_sq_real, sum_add_distrib, ← mul_sum] at hi
  linarith only [hi, h hφ, h hψ]

/-- Polarized row identity for the two once-lowered quadratics. -/
theorem self_even_entry_cross (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) :
    ⟪dirStep 6 1 (e i) φ, dirStep 6 1 (e j) ψ⟫ =
      2 / 9 * ∑ k, selfEvenEntry e φ i k * selfEvenEntry e ψ j k := by
  rw [← even_linear_polar e (dirStep_mem 1 (e i) φ) (dirStep_mem 1 (e j) ψ), mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_eq_integral_of_aeeq _ _ (self_even_entry e hφ i k).1
    (self_even_entry e hψ j k).1, integral_const, probReal_univ, one_smul,
    div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
  ring

private theorem even_cross_ladder (a b : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2) :
    11 * ⟪sphereMul 6 a φ, sphereMul 6 b ψ⟫ =
      ⟪a, b⟫ * ⟪φ, ψ⟫ + 9 *
        (⟪dirStep 6 1 a φ, dirStep 6 1 b ψ⟫ + ⟪dirStep 6 1 b φ, dirStep 6 1 a ψ⟫) := by
  have h := ladder_split_polar (d := 6) (H := sphericalHarmonic 6) (m := sphereMul 6)
    sphereMul_add sphereMul_smul (fun a ha => sphere_harmonicLadder ha) 1 a b hφ hψ
  have hp : 11 * (⟪dirStep 6 3 a φ, dirStep 6 3 b ψ⟫ + ⟪dirStep 6 3 b φ, dirStep 6 3 a ψ⟫) =
      2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + 7 *
        (⟪dirStep 6 1 a φ, dirStep 6 1 b ψ⟫ + ⟪dirStep 6 1 b φ, dirStep 6 1 a ψ⟫) := by
    norm_num at h
    exact h
  have h₁ := inner_sphereMul_dirStep (l := 1) a b hφ hψ
  have h₂ := inner_sphereMul_dirStep (l := 1) b a hφ hψ
  rw [inner_sphereMul_comm] at h₂
  linarith only [hp, h₁, h₂]

/-- Coordinate products on two degree-two harmonics in a common source basis. -/
theorem self_even_cross (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) :
    11 * ⟪sphereMul 6 (e i) φ, sphereMul 6 (e j) ψ⟫ =
      (if i = j then ⟪φ, ψ⟫ else 0) + 2 *
        ((∑ k, selfEvenEntry e φ i k * selfEvenEntry e ψ j k) +
          ∑ k, selfEvenEntry e φ j k * selfEvenEntry e ψ i k) := by
  rw [even_cross_ladder _ _ hφ hψ, e.inner_eq_ite, self_even_entry_cross e hφ hψ,
    self_even_entry_cross e hφ hψ, ite_mul, one_mul, zero_mul]
  ring

end HarmonicMap
