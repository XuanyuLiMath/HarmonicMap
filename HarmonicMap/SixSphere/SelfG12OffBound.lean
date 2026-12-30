module

public import HarmonicMap.SixSphere.SelfG12OffDiag
import HarmonicMap.Analysis.IntegralCauchySchwarz

/-!
# Combining the two mean pairings in (G12)

In `main.tex` III.1.20, lines 9119–9133, choose the sign of the rotation
term before applying Cauchy–Schwarz. Orthogonality to the mean makes
the squared coefficients add.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem off_bound_point (v r p : 𝔼) (s d : ℝ) (ho : ⟪r, v⟫ = 0) :
    (s * ⟪p, v⟫ + d * ⟪r, p⟫) ^ 2 ≤
      (s ^ 2 * ‖v‖ ^ 2 + d ^ 2 * ‖r‖ ^ 2) * ‖p‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (s • v + d • r) p) 2
  rw [sq_abs, mul_pow, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm p v, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm r v, ho] at h
  simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_zero, add_zero] using h

private theorem off_bound_integral (v : 𝔼) (R p : 𝔼 → 𝔼) (g : 𝔼 → ℝ)
    (hR : Continuous fun ξ : 𝕊 => R ξ) (hp : Continuous fun ξ : 𝕊 => p ξ)
    (hg : Continuous fun ξ : 𝕊 => g ξ) (ho : ∀ ξ, ⟪R ξ, v⟫ = 0)
    (hm : (∫ ξ, ‖R ξ‖ ^ 2 ∂μ) ≤ ‖v‖ ^ 2) (d : ℝ) :
    ((∫ ξ, g ξ * ⟪p ξ, v⟫ ∂μ) + d * (∫ ξ, ⟪R ξ, p ξ⟫ ∂μ)) ^ 2 ≤
      ((∫ ξ, g ξ ^ 2 ∂μ) + d ^ 2) * (‖v‖ ^ 2 * ∫ ξ, ‖p ξ‖ ^ 2 ∂μ) := by
  have i₁ : Integrable (fun ξ : 𝕊 => g ξ * ⟪p ξ, v⟫) μ :=
    integrable_sphere_of_continuous 6 _ (hg.mul (hp.inner continuous_const))
  have i₂ : Integrable (fun ξ : 𝕊 => ⟪R ξ, p ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ (hR.inner hp)
  have i₃ : Integrable (fun ξ : 𝕊 => g ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (hg.pow 2)
  have i₄ : Integrable (fun ξ : 𝕊 => ‖R ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (hR.norm.pow 2)
  have i₅ : Integrable (fun ξ : 𝕊 => ‖p ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (hp.norm.pow 2)
  have h := sq_integral_le_of_sq_le (i₁.add (i₂.const_mul d))
    ((i₃.mul_const (‖v‖ ^ 2)).add (i₄.const_mul (d ^ 2))) i₅
    (fun _ => add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (fun _ => sq_nonneg _)
    (fun ξ => off_bound_point v (R ξ) (p ξ) (g ξ) d (ho ξ))
  simp only [Pi.add_apply] at h
  rw [integral_add i₁ (i₂.const_mul _), integral_const_mul,
    integral_add (i₃.mul_const _) (i₄.const_mul _), integral_mul_const, integral_const_mul] at h
  rw [← mul_assoc, add_mul]
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))
    (integral_nonneg fun _ => sq_nonneg _))

/-- The mean multiplier and the skew rotation share a single Cauchy–Schwarz bound. -/
theorem self_g_twelve_off_bound (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (v : 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    (p : 𝔼 → 𝔼) (hp : Continuous fun ξ : 𝕊 => p ξ)
    (g : 𝔼 → ℝ) (hg : Continuous fun ξ : 𝕊 => g ξ) (c : ℝ) (hc : 0 ≤ c) :
    let R := fun ξ : 𝔼 => Real.sqrt 63 • ∑ h,
      (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    ((∫ ξ, g ξ * ⟪p ξ, v⟫ ∂μ) + c * |∫ ξ, ⟪R ξ, p ξ⟫ ∂μ|) ^ 2 ≤
      ((∫ ξ, g ξ ^ 2 ∂μ) + c ^ 2) * (‖v‖ ^ 2 * ∫ ξ, ‖p ξ‖ ^ 2 ∂μ) := by
  intro R
  have hR : Continuous fun ξ : 𝕊 => R ξ := by
    have he (i) : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    have hcol (h) : Continuous fun ξ : 𝕊 =>
        ∑ i, b i h * ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫ :=
      continuous_finsetSum _ fun i _ => (continuous_const.mul (he i)).mul (he h)
    have hsum : Continuous fun ξ : 𝕊 => ∑ h,
        (∑ i, b i h * ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫) • f h :=
      continuous_finsetSum _ fun h _ => (hcol h).smul continuous_const
    exact (continuous_const (y := Real.sqrt 63)).smul hsum
  have hs (a : ℝ) : ∃ d : ℝ, c * |a| = d * a ∧ c ^ 2 = d ^ 2 := by
    rw [← abs_of_nonneg hc, ← abs_mul, sq_abs]
    rcases le_total 0 (c * a) with h | h
    · exact ⟨c, abs_of_nonneg h, rfl⟩
    · exact ⟨-c, by rw [abs_of_nonpos h, neg_mul], (neg_sq c).symm⟩
  obtain ⟨d, hd, hd'⟩ := hs (∫ ξ, ⟪R ξ, p ξ⟫ ∂μ)
  rw [hd, hd']
  exact off_bound_integral v R p g hR hp hg (self_g_twelve_off_inner e f v hb)
    (self_g_twelve_off_diag e f v hb hb').1 d

end HarmonicMap
