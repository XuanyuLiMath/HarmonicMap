module

public import HarmonicMap.SixSphere.SelfMomentSevenAxes
public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# The first round harmonic on the last axis

III.2A.1 and III.4E.3 of `main.tex`. The frame condition
puts the linear part of the seventh target entirely in angular
degree zero, as used at the beginning of III.4F.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Reflection reverses the linear part of the last target coordinate. -/
theorem self_cyl_first {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let J := harmonicProj 6 1 (fun ξ : 𝕊 => ⟪u ξ, f (Fin.last 6)⟫)
    T J = -J := by
  intro J
  obtain ⟨L, -, hl, -, hJ⟩ := self_moment_seven_axes hu hA
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hmem : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  let k := Fin.last 6
  have he : L k = sphereMul 6 (e k) one := by
    apply Lp.ext
    filter_upwards [hl k, coeFn_sphereMul 6 (e k) one, hone] with ξ h h' h₁
    rw [h, h', h₁, mul_one]
  unfold J
  rw [hJ, he, map_smul, hm, h₀ one hmem, ite_eq_left rfl, neg_one_smul, smul_neg]

/-- Only the zonal term survives in the first round row. -/
theorem self_cyl_linear {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {φ : 𝓛} (ht : T φ = -φ)
    {p : ℕ → 𝓛} (hr : ∑ i ∈ Finset.range (1 + 1), p i = φ)
    (hs : ∀ i, T (p i) = ((-1 : ℝ) ^ (1 + i)) • p i) : p 1 = 0 := by
  have he : φ = p 0 + p 1 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using hr.symm
  have hf : T φ = -p 0 + p 1 := by
    rw [he, map_add, hs 0, hs 1]
    norm_num
  calc
    p 1 = (2 : ℝ)⁻¹ • (φ + T φ) := by rw [hf, he]; module
    _ = 0 := by rw [ht, add_neg_cancel, smul_zero]

end HarmonicMap
