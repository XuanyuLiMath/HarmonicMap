module

public import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.SelfG12Width
import HarmonicMap.SixSphere.SelfEASplit

/-!
# Width of the centered multiplier

In `main.tex` III.1.23, lines 9667–9691, apply (PL) to the range of
the six centered coefficients and zero. A squared difference is at
most twice the sum of the squares of its two entries.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- The variance bound in (G12) gives the coefficient 0.228 in (J10). -/
theorem self_g_fifteen_width {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) {j : ℕ} (hj : 2 ≤ j) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    |(∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t| ≤
      0.228 * Real.sqrt (D.q j * D.q (j + 2)) := by
  intro y r ζ D
  have hr : (∑ i, r i ^ 2) ≤ 7 * 0.059 := by
    rw [Fin.sum_univ_castSucc]
    simp only [r, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last _).ne,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    exact (self_ea_split (frame_weights hF hs).2.2 (hl.trans (by norm_num))).1.trans_le
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  refine self_polarized_width hu e x ht (fun i => -r i) (by norm_num) ?_ hj
  intro i k
  by_cases h : i = k
  · subst k
    norm_num
  have hpair : r i ^ 2 + r k ^ 2 ≤ ∑ l, r l ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    exact add_le_add le_rfl (single_le_sum (fun l _ => sq_nonneg (r l))
      (mem_erase.mpr ⟨Ne.symm h, mem_univ k⟩))
  linarith only [hpair, hr, sq_nonneg (r i + r k)]

end HarmonicMap
