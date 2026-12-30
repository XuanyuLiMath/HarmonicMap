module

public import HarmonicMap.SixSphere.SelfLSSeries
public import HarmonicMap.SixSphere.EvenWeighted

/-!
# Splitting the degree-zero six-axis term

III.1.20, `main.tex` lines 9119–9123. The trace-free quadratic has
zero average, so only its adjacent pair enters the mean estimate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The six-axis series starts at degree two after removing the mixed mean term. -/
theorem self_g_twelve_zero {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂μ
    (∑' i, K (2 * i)) = -(135 / 11) * (Q / D.t) + ∑' i, K (2 * i + 2) := by
  intro y r ζ D M N K Q
  have hsum := (frame_weights hF hs).2.2
  have hr : ∑ i, r i = 0 := by
    have he (i) : r i = x i - y - (if i = Fin.last 6 then x (Fin.last 6) - y else 0) := by
      by_cases h : i = Fin.last 6
      · subst i
        simp [r]
      · simp only [r, ite_eq_right h, sub_zero]
    simp only [he, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, y]
    push_cast
    ring
  have hw : ∑ i, -r i = 0 := by rw [sum_neg_distrib, hr, neg_zero]
  have hζ : (∫ ξ, ζ ξ ∂μ) = 0 := by
    have hi : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        (-r i) * ⟪(ξ : 𝔼), e i⟫ ^ 2) μ :=
      fun i => integrable_sphere_of_continuous 6 _
        (continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2))
    unfold ζ
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have h : ∀ i, ∫ ξ, ⟪(ξ : 𝔼), e i⟫ ^ 2 ∂μ = 1 / 7 := fun i => by
      simp only [sq, sphere_inner_moment, e.inner_eq_one]
      norm_num
    simp_rw [integral_const_mul, h]
    rw [← Finset.sum_mul, hw, zero_mul]
  have hm : M 0 = 0 := by
    have he : (∫ ξ, ζ ξ * ‖harmonicPart u 0 ξ‖ ^ 2 ∂μ) = ∫ ξ, ζ ξ * ‖sphereAverage u‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [harmonicPart_zero hu] with ξ hξ
      rw [hξ]
    simp only [M, ite_eq_right (by decide : (0 : ℕ) ≠ 1), he, integral_mul_const,
      hζ, zero_mul, zero_div]
  have hn : N 0 = Q / D.t := rfl
  have h₀ : K 0 = -(135 / 11) * (Q / D.t) := by
    unfold K
    rw [hm, hn]
    norm_num [cDegree]
    ring
  obtain ⟨hM, hL, hN, hC⟩ := self_ls_sums hu hharm hF hs
  have hk : Summable K :=
    (((hL.sub (hM.mul_left 24)).mul_left (13 / 44)).add
      ((hC.sub (hN.mul_left 22)).mul_left (9 / 22))).congr fun j => by
        dsimp only [K, M, N, ζ, r, y, D]
        ring
  have hi : Function.Injective (fun i : ℕ => 2 * i) := fun _ _ h => by simpa using h
  have he : Summable (fun i => K (2 * i)) := hk.comp_injective hi
  rw [he.tsum_eq_zero_add]
  simp only [mul_zero, h₀, mul_add, mul_one]

end HarmonicMap
