module

public import HarmonicMap.SixSphere.SelfDiagonal
public import HarmonicMap.Defs.ComparisonCore
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SpreadBasic
import HarmonicMap.SixSphere.TestGain
import HarmonicMap.SixSphere.TestLinear

/-!
# Linear gain from the full stress moment

III.1.16, `main.tex` lines 8203–8222. The trace-free correction
allows both conformal sums to be evaluated on the same frame.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The trace and the weighted quadratic moment of the stress correction. -/
theorem self_stress_moments {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 7) (τ : ℝ) :
    let p := (sevenTest τ x).p
    (∀ i, x i * p i = τ * (1 - x i)) ∧ (∑ i, x i * p i) = 0 ∧
    (∑ i, x i * (x i * p i ^ 2)) = 7 * τ ^ 2 * spread x := by
  intro p
  have h (i) : x i * p i = τ * (1 - x i) := by
    have hi := hx i
    change x i * (τ * (1 / x i - 1)) = _
    field_simp
  refine ⟨h, ?_, ?_⟩
  · simp only [h, ← mul_sum, sum_sub_distrib, hsum]
    norm_num
  unfold spread
  rw [← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrArg (fun a : ℝ => a ^ 2) (h i)
  linarith only [hi]

/-- The gain before division by the excess energy and multiplication by β. -/
theorem self_stress_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hx : ∀ i, 0 < x i) {τ : ℝ} (hτ : 0 ≤ τ) :
    let D := sixHarmonics u x
    let L := fun i => x i * (sevenTest τ x).p i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    τ * (7 * D.t + 13 * (D.s * spread x) - 7 * (D.t * D.deltaPhi)
        - 6 * (1 - x 6) * (1 - D.s)) ≤
      -2 * ∑ i, L i * (0.60 * (5.5 + 5 * Y i) + 1.4 * G i) := by
  intro D L Y G
  obtain ⟨hdiag, hS, -⟩ := self_stress_moments hx (frame_weights hF hs).2.2 τ
  have hy : τ * (D.s * spread x - (1 - x 6) * (1 - D.s)) ≤ -∑ i, L i * Y i := by
    refine (correction_gain hu hF hs hτ hdiag).trans_eq ?_
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have he : (∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂μ) = x i * Y i := by
      unfold Y
      simp only [normalizedHarmonic, smul_apply, hA, real_inner_smul_right, mul_pow,
        integral_const_mul, inv_pow, Real.sq_sqrt hs.le, self_axis_sq hF hA]
      field_simp
    rw [he]
    unfold L
    ring
  have hg : (∑ i, L i * G i) = -2.5 * τ * (D.t * D.kE) := by
    obtain ⟨h₁, h₂⟩ := sum_conformal_energy hu hharm hF hs ht
    simp only [L, hdiag, mul_assoc, sub_mul, one_mul, ← mul_sum, sum_sub_distrib]
    unfold G
    rw [h₁, h₂]
    change _ = -2.5 * (τ * ((linkEnergy u - 6) * (sixHarmonics u x).kE))
    ring
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have he : D.t * D.deltaPhi = D.t + spread x - D.t * D.kE := by
    rw [SixHarmonics.deltaPhi, mul_sub, mul_add, mul_one]
    have hm : D.m = spread x / (D.t / D.s) := rfl
    rw [hm]
    field_simp
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hsum : (∑ i, L i * (0.60 * (5.5 + 5 * Y i) + 1.4 * G i)) =
      3.3 * (∑ i, L i) + 3 * (∑ i, L i * Y i) + 1.4 * ∑ i, L i * G i := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  change (∑ i, L i) = 0 at hS
  rw [hsum, hg, hS, he]
  linarith only [hy, mul_nonneg hτ (mul_nonneg (sub_nonneg.mpr hs1) (spread_nonneg x))]

end HarmonicMap
