module

public import P2.Work_etest

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet pairing with a fixed left field depends only on the right field's sphere
values. -/
theorem gradInner_homExt_congr_right {d : ℕ} {w f g : (𝔼 d) → ℝ}
    (h : ∀ ζ ∈ sphere (0 : 𝔼 d) 1, f ζ = g ζ) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt w) (homExt f) ξ = gradInner (homExt w) (homExt g) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hev : homExt f =ᶠ[nhds ξ] homExt g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with x hx
    refine h _ ?_
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  simp only [gradInner, hev.fderiv_eq]

/-- Additivity of the Dirichlet pairing in the right field. -/
theorem gradInner_homExt_add_right {d : ℕ} {w f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt w) (homExt fun x => f x + g x) ξ
      = gradInner (homExt w) (homExt f) ξ + gradInner (homExt w) (homExt g) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hne
  have hfd : DifferentiableAt ℝ (homExt f) ξ := (hf.contDiffAt hmem).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (homExt g) ξ := (hg.contDiffAt hmem).differentiableAt (by norm_num)
  have hsum : (homExt fun x => f x + g x) = fun x => homExt f x + homExt g x := rfl
  simp only [gradInner, hsum, fderiv_fun_add hfd hgd]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [add_apply, RCLike.inner_apply, conj_trivial]; ring

/-- **E2.** The key Green identity: pairing `w` against the Dirichlet density of a linear coordinate
and a harmonic polynomial of degree `l + 1` gives the two neighbouring directional steps. -/
theorem integral_mul_gradInner_inner {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (a : 𝔼 6) {l : ℕ} {P : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0)
    {ψ : 𝓛 6} (hψ : ψ ∈ sphericalHarmonic 6 (l + 1))
    (hψP : ψ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P) :
    ∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => MvPolynomial.eval (fun i => x i) P) ξ ∂(sphereMeasure (𝔼 6))
      = ((l : ℝ) + 6) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 l fun ξ => w ξ), ψ⟫
        - ((l : ℝ) + 1) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ), ψ⟫ := by
  classical
  set μ := sphereMeasure (𝔼 6) with hμ
  set vf : (𝔼 6) → ℝ := fun x => (⟪x, a⟫ : ℝ) with hvf
  set yP : (𝔼 6) → ℝ := fun x => MvPolynomial.eval (fun i => x i) P with hyP
  have hvinner : vf = fun x : 𝔼 6 => (innerSL ℝ a) x := by
    funext x; rw [hvf, innerSL_apply_apply]; exact real_inner_comm a x
  -- smoothness of the fields
  have hvs : ContDiffOn ℝ ∞ (homExt vf) {0}ᶜ := by
    rw [hvinner]; exact contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn
  have hys : ContDiffOn ℝ ∞ (homExt yP) {0}ᶜ := contDiffOn_homExt_evalPoly 6 P
  -- the decomposition `⟨·,a⟩ P = G + ‖·‖² Q`
  obtain ⟨G, Q, hG, hG', hQ, hQ', hGQ⟩ := exists_inner_mul_harmonicPoly a hP hP'
  obtain ⟨gG, hgGd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => MvPolynomial.eval (fun i => x i) G) = f := ⟨_, rfl⟩
  obtain ⟨gQ, hgQd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => MvPolynomial.eval (fun i => x i) Q) = f := ⟨_, rfl⟩
  have hgGs : ContDiffOn ℝ ∞ (homExt gG) {0}ᶜ := hgGd ▸ contDiffOn_homExt_evalPoly 6 G
  sorry

end HarmonicMap
