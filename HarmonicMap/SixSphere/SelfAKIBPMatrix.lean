module

public import HarmonicMap.SixSphere.SelfAKIBP
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Ring

/-!
# The completed derivative square for matrix profiles

III.5A.2 of `main.tex`. Sum the scalar identity over the thirty-six entries.
Each shifted entry remains square integrable across zero.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Entrywise radial integration by parts for the first angular mode in (AK1). -/
theorem self_ak_ibp_matrix (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝕄}
    (hf : ∀ i j, ContinuousOn (fun z => f z i j) (Icc (-1) 1))
    (hD : ∀ i j, ContinuousOn (fun z => D z i j) (Icc (-1) 1)) (h₀ : f 0 = 0)
    (hd : ∀ i j, ∀ z ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => f t i j) (D z i j / (1 - z ^ 2)) z) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let B := fun z => selfWRBc + 1.14 * s z
    let ν := fun z => 0.8875 - 0.30 * (1 - r z) ^ 2
    let L := fun z => s z / z + ν z * z
    let P := fun z => selfWRBc * (ν z * (6 - ν z) + (8 - ν z) * (1 - ν z) * s z) +
      1.14 * s z * (ν z * (8 - ν z) + (10 - ν z) * (1 - ν z) * s z) +
      B z * r z * z ^ 2 * (0.60 * (1 - r z))
    let U := fun z => B z * ‖D z‖ ^ 2
    let V := fun z => P z * ‖f z‖ ^ 2
    let W := fun z => B z * ‖D z - L z • f z‖ ^ 2
    Integrable U ρ ∧ Integrable V ρ ∧ Integrable W ρ ∧
      (∫ z, U z ∂ρ) = (∫ z, W z ∂ρ) + (∫ z, V z ∂ρ) := by
  intro ρ s r B ν L P U V W
  let u := fun (i j : Fin 6) z => B z * D z i j ^ 2
  let v := fun (i j : Fin 6) z => P z * f z i j ^ 2
  let w := fun (i j : Fin 6) z => B z * (D z i j - L z * f z i j) ^ 2
  have h (i j : Fin 6) : Integrable (u i j) ρ ∧ Integrable (v i j) ρ ∧
      Integrable (w i j) ρ ∧
      (∫ z, u i j z ∂ρ) = (∫ z, w i j z ∂ρ) + (∫ z, v i j z ∂ρ) :=
    self_ak_ibp a ha (hf i j) (hD i j) (by simp only [h₀, Matrix.zero_apply]) (hd i j)
  have hc (A : ℝ → ℝ) (g : Fin 6 → Fin 6 → ℝ → ℝ)
      (he : ∀ z, A z = ∑ i, ∑ j, g i j z) (hi : ∀ i j, Integrable (g i j) ρ) :
      Integrable A ρ ∧ (∫ z, A z ∂ρ) = ∑ i, ∑ j, ∫ z, g i j z ∂ρ := by
    have hr (i) : Integrable (fun z => ∑ j, g i j z) ρ :=
      integrable_finsetSum _ fun j _ => hi i j
    rw [show A = fun z => ∑ i, ∑ j, g i j z from funext he]
    refine ⟨integrable_finsetSum _ fun i _ => hr i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hr i]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
  obtain ⟨iU, eU⟩ := hc U u (by
    intro z; simp only [U, u, self_ak_frobenius, Finset.mul_sum])
    (fun i j => (h i j).1)
  obtain ⟨iV, eV⟩ := hc V v (by
    intro z; simp only [V, v, self_ak_frobenius, Finset.mul_sum])
    (fun i j => (h i j).2.1)
  obtain ⟨iW, eW⟩ := hc W w (by
    intro z
    simp only [W, w, self_ak_frobenius, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]) (fun i j => (h i j).2.2.1)
  refine ⟨iU, iV, iW, ?_⟩
  rw [eU, eW, eV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (h i j).2.2.2

end HarmonicMap
