module

public import P2.Work_e2t

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The degree-0 extension of a linear coordinate is smooth off the origin. -/
theorem contDiffOn_homExt_inner_left (a : 𝔼 6) :
    ContDiffOn ℝ ∞ (homExt fun x => (⟪x, a⟫ : ℝ)) {0}ᶜ := by
  have he : (fun x : 𝔼 6 => (⟪x, a⟫ : ℝ)) = fun x => (innerSL ℝ a) x := by
    funext x; rw [innerSL_apply_apply]; exact real_inner_comm a x
  rw [he]; exact contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn

/-- Linearity of the Dirichlet pairing in the right field over a finite sum. -/
theorem gradInner_homExt_finsum_right {f : (𝔼 6) → ℝ} {N : ℕ} {g : ℕ → (𝔼 6) → ℝ}
    (hg : ∀ i ∈ Finset.range N, ContDiffOn ℝ ∞ (homExt (g i)) {0}ᶜ)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    gradInner (homExt f) (homExt fun x => ∑ i ∈ Finset.range N, g i x) ξ
      = ∑ i ∈ Finset.range N, gradInner (homExt f) (homExt (g i)) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hmem : ({0}ᶜ : Set (𝔼 6)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hne
  have hgd : ∀ i ∈ Finset.range N, DifferentiableAt ℝ (homExt (g i)) ξ := fun i hi =>
    ((hg i hi).contDiffAt hmem).differentiableAt (by norm_num)
  have hsum : (homExt fun x => ∑ i ∈ Finset.range N, g i x)
      = fun x => ∑ i ∈ Finset.range N, homExt (g i) x := rfl
  simp only [gradInner, hsum, fderiv_fun_sum hgd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_apply, inner_sum]

/-- The polynomial test field, as an `L²` combination, pairs with each linear coordinate through
the key Green identity, summed over the degrees. -/
theorem test_pairing {N : ℕ} {P : ℕ → MvPolynomial (Fin 7) ℝ}
    (hP : ∀ i, (P i).IsHomogeneous (2 * i + 1))
    (hP' : ∀ i, (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) (P i))) = 0)
    {ψ : ℕ → 𝓛 6} (hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1))
    (hψP : ∀ i, ψ i =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) (P i))
    {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼 6) :
    (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i)) ξ
        ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N,
          ((2 * (i : ℝ) + 6)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
            - (2 * (i : ℝ) + 1)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫) := by
  have hva := contDiffOn_homExt_inner_left a
  have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => MvPolynomial.eval (fun j => x j) (P i)) ξ) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      ((continuous_sphere_restrict hw.continuousOn).mul
        ((continuousOn_gradInner hva (contDiffOn_homExt_evalPoly 6 (P i))
            isOpen_compl_singleton).comp_continuous continuous_subtype_val
          fun ξ => ne_zero_of_mem_unit_sphere ξ))
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
          (homExt fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i)) ξ
        = ∑ i ∈ Finset.range N, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
            (homExt fun x => MvPolynomial.eval (fun j => x j) (P i)) ξ := fun ξ => by
    rw [gradInner_homExt_finsum_right (fun i _ => contDiffOn_homExt_evalPoly 6 (P i)) ξ.2,
      Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_gradInner_inner hw a (hP i) (hP' i) (hψ i) (hψP i)]
  push_cast; ring

end HarmonicMap
