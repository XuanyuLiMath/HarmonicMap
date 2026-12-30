module

public import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.TestLinear
import HarmonicMap.SixSphere.TestSlopes

/-!
# The degree-one diagonal in the rotation identity

III.3A.2, `main.tex` lines 11922–11960. The second moment gives the
vanishing mean in (RE1). In the fourth moment the centered six-axis
coefficients pair with the singular values to give the residual spread.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem re_axis_moment {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (i : Fin 7) :
    (∫ ξ : 𝕊, ⟪(ξ : 𝔼), e i⟫ ^ 2 * ‖firstHarmonic u ξ‖ ^ 2 ∂μ) =
      firstHarmonicMass u * (7 + 2 * x i) / 63 := by
  let s := firstHarmonicMass u
  have he (ξ : 𝕊) : ⟪(ξ : 𝔼), e i⟫ ^ 2 * ‖firstHarmonic u ξ‖ ^ 2 =
      ∑ j, s * x j * (⟪(ξ : 𝔼), e i⟫ ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2) := by
    have h : ‖firstHarmonic u ξ‖ ^ 2 = s * ∑ j, x j * ⟪e j, (ξ : 𝔼)⟫ ^ 2 := by
      unfold s
      rw [← normSq_normalizedHarmonic_eq hF hs, normalizedHarmonic, smul_apply,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hs.le,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [h, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_comm (e j)]; ring
  have hi (j : Fin 7) : Integrable (fun ξ : 𝕊 =>
      s * x j * (⟪(ξ : 𝔼), e i⟫ ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2)) μ :=
    integrable_sphere_of_continuous 6 _ (by fun_prop)
  have hm (j : Fin 7) :
      s * x j * ((‖e i‖ ^ 2 * ‖e j‖ ^ 2 + 2 * ⟪e j, e i⟫ ^ 2) / 63) =
        s / 63 * x j + if j = i then 2 * s * x i / 63 else 0 := by
    rw [e.norm_eq_one, e.norm_eq_one, e.inner_eq_ite]
    split_ifs with h
    · subst j
      ring
    · ring
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const_mul, integral_inner_sq_mul_inner_sq, hm, sum_add_distrib,
    ← mul_sum, (frame_facts hF hs).2.1, sum_ite_eq', mem_univ, ite_true]
  unfold s
  ring

/-- The trace-free multiplier in (RE1) and its pairing with the first harmonic. -/
theorem self_re_diagonal {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hl : x (Fin.last 6) ≤ 0.10) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    (∫ ξ : 𝕊, Ξ ξ ∂μ) = 0 ∧ -(∫ ξ : 𝕊, Ξ ξ * ‖firstHarmonic u ξ‖ ^ 2 ∂μ) =
      23 * (s - s * ℓ) / 63 + 4 * s * v := by
  intro s ℓ v δ Ξ
  have hx := (frame_facts hF hs).2.1
  have hδ : ∑ i, δ i = 0 := by
    rw [Fin.sum_univ_castSucc] at hx
    simp only [δ, ℓ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hx]
  have hv : ∑ i, δ i ^ 2 = 7 * v := (self_ea_split hx (hl.trans (by norm_num))).1
  have hpair (f : 𝕊 → ℝ) (hf : Continuous f) :
      (∫ ξ : 𝕊, Ξ ξ * f ξ ∂μ) =
        11.5 * ((∫ ξ : 𝕊, ⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 * f ξ ∂μ) -
          1 / 7 * ∫ ξ, f ξ ∂μ) -
        18 * ∑ i : Fin 6, δ i * ∫ ξ : 𝕊, ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2 * f ξ ∂μ := by
    simp only [Ξ, sub_mul, mul_assoc, sum_mul]
    rw [integral_sub (integrable_sphere_of_continuous 6 _ (by fun_prop))
      (integrable_sphere_of_continuous 6 _ (by fun_prop)), integral_const_mul,
      integral_sub (integrable_sphere_of_continuous 6 _ (by fun_prop))
        (integrable_sphere_of_continuous 6 _ (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ =>
        integrable_sphere_of_continuous 6 _ (by fun_prop)]
    simp only [integral_const_mul]
  constructor
  · have hm (i : Fin 7) : (∫ ξ : 𝕊, ⟪(ξ : 𝔼), e i⟫ ^ 2 ∂μ) = 1 / 7 := by
      simp_rw [sq]
      rw [sphere_inner_moment 6, e.inner_eq_one]
      norm_num
    have h := hpair (fun _ => 1) continuous_const
    simpa [hm, ← sum_mul, hδ] using h
  · rw [hpair _ (by fun_prop)]
    have hsum : ∑ i : Fin 6, δ i * (s * (7 + 2 * x i.castSucc) / 63) =
        2 * s / 63 * (7 * v) := by
      have he (i : Fin 6) : δ i * (s * (7 + 2 * x i.castSucc) / 63) =
          s * (7 + 2 * ((7 - ℓ) / 6)) / 63 * δ i + 2 * s / 63 * δ i ^ 2 := by
        unfold δ
        ring
      simp only [he, sum_add_distrib, ← mul_sum, hδ, hv, mul_zero, zero_add]
    simp only [re_axis_moment hF hs]
    rw [← firstHarmonicMass, hsum]
    unfold s ℓ
    ring

end HarmonicMap
