module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfMomentSevenAxes
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.SphereMul

/-!
# First harmonic in the two reflection blocks

III.3E.5, `main.tex` lines 13423–13443. In the matched frame
each first harmonic is a coordinate times a constant. The last
reflection fixes the strong rows and negates the weak row.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The even and odd first harmonics are the strong and weak target projections. -/
theorem self_moment_pair_first {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let J := fun r => harmonicProj 6 1 (fun ξ => ⟪u ξ, f r⟫)
    (∀ r, ⇑(J r) =ᵐ[μ] fun ξ => α r * ⟪(ξ : 𝔼), e r⟫) ∧
      selfRadialEven T J = selfStrongTarget J ∧ selfRadialOdd T J = selfWeakTarget J := by
  intro J
  obtain ⟨L, -, hL, -, hj⟩ := self_moment_seven_axes hu hA
  have hJ (r) : ⇑(J r) =ᵐ[μ] fun ξ => α r * ⟪(ξ : 𝔼), e r⟫ := by
    rw [show J r = α r • L r from hj r]
    filter_upwards [Lp.coeFn_smul (α r) (L r), hL r] with ξ hs hl
    rw [hs, Pi.smul_apply, smul_eq_mul, hl]
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : sphere (0 : 𝔼) 1 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hmem : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have ht (r) : T (J r) = (if Fin.last 6 = r then (-1 : ℝ) else 1) • J r := by
    have he : J r = sphereMul 6 (e r) (α r • one) := by
      apply Lp.ext
      filter_upwards [hJ r, coeFn_sphereMul 6 (e r) (α r • one), Lp.coeFn_smul (α r) one,
        hone] with ξ hv hm' hs hξ
      rw [hv, hm', hs, Pi.smul_apply, smul_eq_mul, hξ, mul_one, mul_comm]
    rw [he, hm, map_smul, h₀ one hmem]
  have half (φ : 𝓛) : (2 : ℝ)⁻¹ • (φ + φ) = φ := by
    rw [← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  refine ⟨hJ, ?_, ?_⟩
  · funext r
    rw [selfRadialEven, selfStrongTarget, ht]
    by_cases hr : r = Fin.last 6
    · rw [ite_eq_left hr, ite_eq_left hr.symm, neg_one_smul, add_neg_cancel, smul_zero]
    · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), one_smul, half]
  · funext r
    rw [selfRadialOdd, selfWeakTarget, ht]
    by_cases hr : r = Fin.last 6
    · rw [ite_eq_left hr, ite_eq_left hr.symm, neg_one_smul, sub_neg_eq_add, half]
    · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), one_smul, sub_self, smul_zero]

end HarmonicMap
