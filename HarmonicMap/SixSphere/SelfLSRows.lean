module

public import HarmonicMap.SixSphere.CubicCoupling

/-!
# Cubic rows for the second functional

III.1.19, `main.tex` lines 8820–8852. Expanding the first harmonic
against the diagonal weight gives the coefficient `-r j`. Since each
cubic row sums to zero, we can add `r i` throughout that row.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The degree-one to degree-three integral in (LS) with the row differences of (LE). -/
theorem self_ls_rows {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (r : Fin 7 → ℝ) :
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    (∫ ξ, ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫ ∂(sphereMeasure 𝔼)) =
      ∑ i, ∑ j, (r i - r j) * cubicEntry u e i j := by
  intro ζ
  let Y := fun i j (ξ : sphere (0 : 𝔼) 1) =>
    ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ ^ 2 * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫
  have hY (i j) : Integrable (fun ξ => (-r j) * Y i j ξ) (sphereMeasure 𝔼) :=
    (eta_integrable (u := u) 3 (firstHarmonic u (e i))
      (c := fun ξ => ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ ^ 2) (by fun_prop)).const_mul _
  have hA (ξ : 𝔼) : firstHarmonic u ξ = ∑ i, ⟪ξ, e i⟫ • firstHarmonic u (e i) := by
    conv_lhs => rw [← e.sum_repr' ξ]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]
  have hae : (fun ξ : sphere (0 : 𝔼) 1 => ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫)
      =ᵐ[sphereMeasure 𝔼] fun ξ => ∑ i, ∑ j, (-r j) * Y i j ξ := by
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    rw [hξ, hA, sum_inner]
    unfold ζ
    rw [sum_mul_sum, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold Y
    rw [real_inner_smul_left, real_inner_comm (firstHarmonic u (e i))]
    ring
  rw [integral_congr_ae hae, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hY i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hY i j)]
  have hentry (j) : (∫ ξ, (-r j) * Y i j ξ ∂(sphereMeasure 𝔼)) =
      (-r j) * cubicEntry u e i j := by rw [integral_const_mul]; rfl
  rw [sum_congr rfl fun j _ => hentry j]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, cubic_entry_sum_zero,
    mul_zero, zero_sub, neg_mul, sum_neg_distrib]

end HarmonicMap
