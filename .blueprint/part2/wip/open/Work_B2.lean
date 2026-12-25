module

public import P2.Work_B
public import HarmonicMap.Sphere.Moments

/-!
# Parity of the harmonic projection (B11)
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d : ℕ}

/-- `homExt (g ∘ neg) = homExt g ∘ neg`. -/
private theorem homExt_comp_neg (g : (𝔼 d) → ℝ) (x : 𝔼 d) :
    homExt (fun ζ => g (-ζ)) x = homExt g (-x) := by
  simp only [homExt, norm_neg, smul_neg]

/-- `fun x => homExt g (-x)` is continuous off the origin. -/
private theorem continuousOn_homExt_neg {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ContinuousOn (fun x : 𝔼 d => homExt g (-x)) {0}ᶜ := by
  have hmaps : Set.MapsTo (fun x : 𝔼 d => -x) {0}ᶜ {0}ᶜ := fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] at hx ⊢; exact hx
  exact hg.continuousOn.comp continuous_neg.continuousOn hmaps

/-- Two degree-`j` fields with the same pairing against every degree-`j` field are equal. -/
private theorem eq_of_inner_eq {j : ℕ} {φ ψ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d j)
    (hψ : ψ ∈ sphericalHarmonic d j) (h : ∀ χ ∈ sphericalHarmonic d j, ⟪χ, φ⟫ = ⟪χ, ψ⟫) :
    φ = ψ := by
  have hd := h (φ - ψ) (Submodule.sub_mem _ hφ hψ)
  have : ⟪φ - ψ, φ - ψ⟫ = 0 := by rw [inner_sub_right]; linarith [hd]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp this)

/-- **B11.** The degree-`j` harmonic projection of `g(-ξ)` is `(-1)^j` times that of `g`. -/
theorem harmonicProj_neg {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicProj d j (fun ξ => g (-ξ)) = (-1 : ℝ) ^ j • harmonicProj d j (fun ξ => g ξ) := by
  have hgm : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g (-ξ)) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d (fun ζ => g (-ζ))
      ((continuousOn_homExt_neg hg).congr fun x _ => homExt_comp_neg g x)
  have hgm' : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have hvne : ∀ ξ : sphere (0 : 𝔼 d) 1, (ξ : 𝔼 d) ∈ {(0 : 𝔼 d)}ᶜ := fun ξ => by
    have h := mem_sphere_zero_iff_norm.mp ξ.2
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0; rw [h0] at h; simp at h
  have hgcont : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => g (-(ξ : 𝔼 d)) := by
    have hc : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => homExt (fun ζ => g (-ζ)) (ξ : 𝔼 d) :=
      ((continuousOn_homExt_neg hg).congr fun x _ => homExt_comp_neg g x).comp_continuous
        continuous_subtype_val hvne
    refine hc.congr fun ξ => ?_
    simp only [homExt, mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  have hgcont' : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d) := by
    have hc : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => homExt g (ξ : 𝔼 d) :=
      hg.continuousOn.comp_continuous continuous_subtype_val hvne
    refine hc.congr fun ξ => ?_
    simp only [homExt, mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  refine eq_of_inner_eq (harmonicProj_mem d j _)
    (Submodule.smul_mem _ _ (harmonicProj_mem d j _)) fun χ hχ => ?_
  obtain ⟨P, hP, -, hPχ⟩ := exists_harmonicPoly_of_mem hχ
  rw [inner_harmonicProj_eq_integral hχ hPχ hgm, inner_smul_right,
    inner_harmonicProj_eq_integral hχ hPχ hgm']
  have hevalneg : ∀ x : 𝔼 d, MvPolynomial.eval (fun i => (-x) i) P
      = (-1 : ℝ) ^ j * MvPolynomial.eval (fun i => x i) P := fun x => by
    have h := hP.eval_smul (-1 : ℝ) (fun i => x i)
    have he : ((-1 : ℝ) • fun i => x i) = (fun i => (-x) i) := by funext i; simp
    rwa [he] at h
  -- `∫ P(ξ) g(-ξ) = ∫ P(-ξ) g(ξ)` by the odd integrand
  have hodd : ∀ x : 𝔼 d,
      (MvPolynomial.eval (fun i => (-x) i) P * g (- -x) - MvPolynomial.eval (fun i => (- -x) i) P
        * g (-x))
      = -(MvPolynomial.eval (fun i => x i) P * g (-x)
        - MvPolynomial.eval (fun i => (-x) i) P * g x) := fun x => by
    simp only [neg_neg]; ring
  have hcP : Continuous fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P := (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have hcPn : Continuous fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P :=
    (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have h0 : (∫ ξ, (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))
        - MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d))) = 0 :=
    sphere_integral_eq_zero_of_odd (f := fun y : 𝔼 d =>
      MvPolynomial.eval (fun i => y i) P * g (-y)
        - MvPolynomial.eval (fun i => (-y) i) P * g y) hodd
  rw [integral_sub (integrable_sphere_of_continuous d
      (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) (hcP.mul hgcont))
    (integrable_sphere_of_continuous d
      (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)) (hcPn.mul hgcont'))] at h0
  have key : (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))
        ∂(sphereMeasure (𝔼 d)))
      = ∫ ξ, MvPolynomial.eval (fun i => (-(ξ : 𝔼 d)) i) P * g (ξ : 𝔼 d)
        ∂(sphereMeasure (𝔼 d)) := by linarith [h0]
  rw [key, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [hevalneg]
  ring

end HarmonicMap
