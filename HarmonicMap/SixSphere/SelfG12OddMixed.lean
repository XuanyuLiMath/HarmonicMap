module

public import HarmonicMap.SixSphere.SelfPolarized

/-!
# The combined odd multiplier for (J7)

In `main.tex` III.1.20, lines 8988–9008, the length defect and the
centered six-axis multiplier share a single lower bound. Apply the
odd estimate to their combination before separating the integrals.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem g_twelve_split (u : 𝔼 → 𝔼) (ζ : 𝔼 → ℝ)
    (hc : Continuous fun ξ : 𝕊 => ζ ξ) (j k : ℕ) :
    (∫ ξ, (0.44 * lengthDefect u ξ + 0.40 * ζ ξ) *
      ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫ ∂μ) =
      0.44 * (∫ ξ, lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫ ∂μ) +
      0.40 * (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫ ∂μ) := by
  let f := fun ξ : 𝕊 => ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫
  have hf : Integrable f μ := by
    simp only [f, PiLp.inner_apply]
    exact integrable_finsetSum _ fun α _ => L2.integrable_inner (𝕜 := ℝ)
      (harmonicProj 6 j (fun η => u η α)) (harmonicProj 6 k (fun η => u η α))
  have hi (g : 𝕊 → ℝ) (hg : Continuous g) : Integrable (fun ξ => g ξ * f ξ) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact hf.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ =>
      hC ξ (Set.mem_univ _))
  have hd : Continuous fun ξ : 𝕊 => lengthDefect u ξ :=
    continuous_const.sub
      (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.pow 2)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _ hd).const_mul _) ((hi _ hc).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [f]; ring)

/-- The odd degrees at least five for the mixed weight, in normalized spectral variables. -/
theorem self_g_twelve_odd_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (hl : x (Fin.last 6) ≤ 0.16) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let F := fun j => (sphericalEigenvalue 6 j - 24) *
      (0.44 * D.M j + 0.40 * M j - 0.44 * 0.84 * D.q j + 1.02 * (D.q j - D.M j)) +
      2 * (9 / 13 * (cDegree j - 22)) * (0.44 * D.N j + 0.40 * N j)
    0 ≤ ∑' i : ℕ, F (2 * i + 5) := by
  intro y r ζ D M N F
  let w := fun i => 0.44 * (1 - x i) + 0.40 * (-r i)
  let Z := fun ξ : 𝔼 => 0.44 * lengthDefect u ξ + 0.40 * ζ ξ
  obtain ⟨hx, hmax, hsum⟩ := frame_weights hF hs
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
  have hw : ∑ i, w i = 0 := by
    unfold w
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
      hr, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hb (i) : 0.44 * 0.84 ≤ w i + 0.60 * x i := by
    unfold w r y
    split
    · linarith only [hx i]
    · linarith only [hmax i, hX, hl]
  have hz (ξ : 𝕊) : Z ξ = ∑ i, w i * ⟪(ξ : 𝔼), e i⟫ ^ 2 := by
    unfold Z ζ w
    rw [lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : Continuous fun ξ : 𝕊 => ζ ξ :=
    continuous_finsetSum _ fun _ _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  have hp := div_nonneg (polarized_odd_estimate (ζ := Z) hu hharm hF hs hw hz hb)
    (sub_pos.mpr ht).le
  rw [← tsum_div_const] at hp
  refine hp.trans_eq (tsum_congr fun i => ?_)
  let j := 2 * i + 5
  have hj : 2 * i + 5 ≠ 1 := by omega
  have hm := g_twelve_split u ζ hc j j
  simp only [real_inner_self_eq_norm_sq] at hm
  have hn := g_twelve_split u ζ hc j (j + 2)
  simp only [Z, F, M, N, D, sixHarmonics, sixScalars, ite_eq_right hj, weightedMass,
    weightedPair]
  rw [hm, hn]
  ring

end HarmonicMap
