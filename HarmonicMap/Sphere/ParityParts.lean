module

public import HarmonicMap.Sphere.Isometry
public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Sphere.Measure

/-!
# Parity of the harmonic components on `S^d`

For a map on the sphere, the degree-`j` harmonic component sees only the even (resp. odd) part of
the map when `j` is even (resp. odd), and is unchanged by subtracting a constant and a linear
form when
`j ≥ 2`.  These are the spectral facts behind the even/odd splitting `u = p + z_o` and the
normalization `p ↦ p - ū`, `z_o ↦ z_o - v`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d : ℕ}

/-! ### Smoothness of the pullback by the antipodal map -/

/-- `homExt (g ∘ neg)` is the reflection of `homExt g`. -/
theorem homExt_comp_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : 𝔼 d → F) (x : 𝔼 d) : homExt (fun ξ => g (-ξ)) x = homExt g (-x) := by
  simp only [homExt, norm_neg, smul_neg]

/-- The degree-0 extension of `g ∘ neg` is smooth off the origin when that of `g` is. -/
theorem contDiffOn_homExt_comp_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : 𝔼 d → F} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ContDiffOn ℝ ∞ (homExt (fun ξ => g (-ξ))) {0}ᶜ := by
  have heq : (homExt (fun ξ => g (-ξ))) = (homExt g) ∘ (fun x : 𝔼 d => -x) :=
    funext fun x => homExt_comp_neg g x
  rw [heq]
  refine hg.comp (contDiff_neg.contDiffOn) ?_
  intro x hx hcontra
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx hcontra
  exact hx (by rw [← neg_neg x, hcontra, neg_zero])

/-! ### Degree congruence -/

/-- Two integrable maps with the same integral against every harmonic homogeneous polynomial of
degree `j` have the same degree-`j` harmonic projection. -/
theorem harmonicProj_congr {j : ℕ} {f g : 𝔼 d → ℝ}
    (hf : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) 2 (sphereMeasure (𝔼 d)))
    (hg : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)))
    (h : ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j →
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 →
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * f ξ ∂(sphereMeasure (𝔼 d))
        = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g ξ ∂(sphereMeasure (𝔼 d))) :
    harmonicProj d j (fun ξ => f ξ) = harmonicProj d j (fun ξ => g ξ) := by
  set δ := harmonicProj d j (fun ξ => f ξ) - harmonicProj d j (fun ξ => g ξ) with hδ
  have hδmem : δ ∈ sphericalHarmonic d j :=
    Submodule.sub_mem _ (harmonicProj_mem d j _) (harmonicProj_mem d j _)
  obtain ⟨P, hPhom, hPlap, hPae⟩ := exists_harmonicPoly_of_mem hδmem
  have e1 := inner_harmonicProj_eq_integral hδmem hPae hf
  have e2 := inner_harmonicProj_eq_integral hδmem hPae hg
  have hkey : ⟪δ, δ⟫ = (0 : ℝ) := by
    rw [hδ, inner_sub_right, e1, e2, h P hPhom hPlap, sub_self]
  have : δ = 0 := inner_self_eq_zero.mp hkey
  rw [hδ, sub_eq_zero] at this
  exact this

/-- If every harmonic homogeneous polynomial of degree `j` integrates to zero against `f`, the
degree-`j` harmonic projection of `f` vanishes. -/
theorem harmonicProj_eq_zero_of_integral {j : ℕ} {f : 𝔼 d → ℝ}
    (hf : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) 2 (sphereMeasure (𝔼 d)))
    (h : ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j →
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 →
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * f ξ ∂(sphereMeasure (𝔼 d)) = 0) :
    harmonicProj d j (fun ξ => f ξ) = 0 := by
  set ψ := harmonicProj d j (fun ξ => f ξ) with hψ
  have hψmem : ψ ∈ sphericalHarmonic d j := hψ ▸ harmonicProj_mem d j _
  obtain ⟨P, hPhom, hPlap, hPae⟩ := exists_harmonicPoly_of_mem hψmem
  have e1 := inner_harmonicProj_eq_integral hψmem hPae hf
  have hkey : ⟪ψ, ψ⟫ = (0 : ℝ) := by rw [hψ] at e1 ⊢; rw [e1, h P hPhom hPlap]
  exact inner_self_eq_zero.mp hkey

/-! ### Even and odd parity -/

/-- `eval (fun i => (-x) i) P = (-1)^j eval (fun i => x i) P` for a homogeneous polynomial. -/
private theorem eval_comp_neg {j : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous j)
    (x : 𝔼 d) :
    MvPolynomial.eval (fun i => ((-x : 𝔼 d)) i) P
      = (-1 : ℝ) ^ j * MvPolynomial.eval (fun i => (x : 𝔼 d) i) P := by
  have hfun : (fun i => ((-x : 𝔼 d)) i) = (-1 : ℝ) • (fun i => (x : 𝔼 d) i) := by
    funext i; simp [Pi.smul_apply]
  rw [hfun, hP.eval_smul]

/-- The integral of a harmonic polynomial of degree `j` against `g ∘ neg` picks up the sign
`(-1)^j`. -/
private theorem integral_poly_mul_comp_neg {j : ℕ} {g : 𝔼 d → ℝ}
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous j) :
    ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d))
      = (-1 : ℝ) ^ j
        * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := by
  set F : 𝔼 d → ℝ := fun x => MvPolynomial.eval (fun i => x i) P * g (-x) with hF
  have hci := sphere_integral_comp_isometry (LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) F
  calc ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, F (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := rfl
    _ = ∫ ξ, F ((LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d)) := hci.symm
    _ = ∫ ξ, (-1 : ℝ) ^ j
          * (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        have hneg : (LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) (ξ : 𝔼 d) = -(ξ : 𝔼 d) := rfl
        simp only [hF, hneg, neg_neg]
        rw [eval_comp_neg hP (ξ : 𝔼 d)]; ring
    _ = (-1 : ℝ) ^ j
          * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)
            ∂(sphereMeasure (𝔼 d)) := integral_const_mul _ _

/-- Continuity on the sphere of `ξ ↦ eval P ξ`. -/
private theorem continuous_evalPoly (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P) :=
  continuous_sphere_restrict (contDiffOn_homExt_evalPoly d P).continuousOn

/-- Continuity on the sphere of a map whose degree-0 extension is continuous off the origin. -/
private theorem continuous_restrict_of_contDiffOn {g : 𝔼 d → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d)) :=
  continuous_sphere_restrict hg.continuousOn

/-- The compact-support MemLp from continuity on the sphere. -/
private theorem memLp_of_continuous_sphere {F : sphere (0 : 𝔼 d) 1 → ℝ} (hF : Continuous F) :
    MemLp F 2 (sphereMeasure (𝔼 d)) := by
  have : CompactSpace (sphere (0 : 𝔼 d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The degree-`j` component of the even part `(g(ξ) + g(-ξ))/2`: it is `g`'s component for even `j`
and vanishes for odd `j`. -/
theorem harmonicComponentSq_evenPart {g : 𝔼 d → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicComponentSq d j (fun ξ => 1 / 2 * (g ξ + g (-ξ)))
      = if Even j then harmonicComponentSq d j g else 0 := by
  have hgc := continuous_restrict_of_contDiffOn hg
  have hgnegc : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => g (-(ξ : 𝔼 d))) :=
    continuous_restrict_of_contDiffOn (contDiffOn_homExt_comp_neg hg)
  set ge : 𝔼 d → ℝ := fun ξ => 1 / 2 * (g ξ + g (-ξ)) with hge
  have hgmem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) :=
    memLp_of_continuous_sphere hgc
  have hemem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => ge (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) := by
    have hc : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => ge (ξ : 𝔼 d)) := by
      simp only [hge]; exact continuous_const.mul (hgc.add hgnegc)
    exact memLp_of_continuous_sphere hc
  have hint : ∀ (P : MvPolynomial (Fin (d + 1)) ℝ), P.IsHomogeneous j →
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ge (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))
        = 1 / 2 * (1 + (-1 : ℝ) ^ j)
          * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)
            ∂(sphereMeasure (𝔼 d)) := by
    intro P hP
    have hPc := continuous_evalPoly P
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)) (sphereMeasure (𝔼 d)) :=
      integrable_sphere_of_continuous d _ (hPc.mul hgc)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) (sphereMeasure (𝔼 d)) :=
      integrable_sphere_of_continuous d _ (hPc.mul hgnegc)
    have hexp : ∀ ξ : sphere (0 : 𝔼 d) 1,
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ge (ξ : 𝔼 d)
          = 1 / 2 * (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d))
            + 1 / 2 * (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) := by
      intro ξ; simp only [hge]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_poly_mul_comp_neg hP]
    ring
  split_ifs with hj
  · have hsign : (1 : ℝ) / 2 * (1 + (-1 : ℝ) ^ j) = 1 := by rw [hj.neg_one_pow]; ring
    have hproj : harmonicProj d j (fun ξ => ge (ξ : 𝔼 d))
        = harmonicProj d j (fun ξ => g (ξ : 𝔼 d)) :=
      harmonicProj_congr hemem hgmem fun P hP _ => by rw [hint P hP, hsign, one_mul]
    rw [harmonicComponentSq_eq_normSq, harmonicComponentSq_eq_normSq, hproj]
  · have hsign : (1 : ℝ) / 2 * (1 + (-1 : ℝ) ^ j) = 0 := by
      rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; ring
    have hproj : harmonicProj d j (fun ξ => ge (ξ : 𝔼 d)) = 0 :=
      harmonicProj_eq_zero_of_integral hemem fun P hP _ => by rw [hint P hP, hsign, zero_mul]
    rw [harmonicComponentSq_eq_normSq, hproj, norm_zero]; ring

/-- The degree-`j` component of the odd part `(g(ξ) - g(-ξ))/2`: it vanishes for even `j` and is
`g`'s component for odd `j`. -/
theorem harmonicComponentSq_oddPart {g : 𝔼 d → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ) :
    harmonicComponentSq d j (fun ξ => 1 / 2 * (g ξ - g (-ξ)))
      = if Even j then 0 else harmonicComponentSq d j g := by
  have hgc := continuous_restrict_of_contDiffOn hg
  have hgnegc : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => g (-(ξ : 𝔼 d))) :=
    continuous_restrict_of_contDiffOn (contDiffOn_homExt_comp_neg hg)
  set zo : 𝔼 d → ℝ := fun ξ => 1 / 2 * (g ξ - g (-ξ)) with hzo
  have hgmem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) :=
    memLp_of_continuous_sphere hgc
  have hzmem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => zo (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) := by
    have hc : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => zo (ξ : 𝔼 d)) := by
      simp only [hzo]; exact continuous_const.mul (hgc.sub hgnegc)
    exact memLp_of_continuous_sphere hc
  have hint : ∀ (P : MvPolynomial (Fin (d + 1)) ℝ), P.IsHomogeneous j →
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * zo (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))
        = 1 / 2 * (1 - (-1 : ℝ) ^ j)
          * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)
            ∂(sphereMeasure (𝔼 d)) := by
    intro P hP
    have hPc := continuous_evalPoly P
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)) (sphereMeasure (𝔼 d)) :=
      integrable_sphere_of_continuous d _ (hPc.mul hgc)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) (sphereMeasure (𝔼 d)) :=
      integrable_sphere_of_continuous d _ (hPc.mul hgnegc)
    have hexp : ∀ ξ : sphere (0 : 𝔼 d) 1,
        MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * zo (ξ : 𝔼 d)
          = 1 / 2 * (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d))
            - 1 / 2 * (MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (-(ξ : 𝔼 d))) := by
      intro ξ; simp only [hzo]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_poly_mul_comp_neg hP]
    ring
  split_ifs with hj
  · have hsign : (1 : ℝ) / 2 * (1 - (-1 : ℝ) ^ j) = 0 := by rw [hj.neg_one_pow]; ring
    have hproj : harmonicProj d j (fun ξ => zo (ξ : 𝔼 d)) = 0 :=
      harmonicProj_eq_zero_of_integral hzmem fun P hP _ => by rw [hint P hP, hsign, zero_mul]
    rw [harmonicComponentSq_eq_normSq, hproj, norm_zero]; ring
  · have hsign : (1 : ℝ) / 2 * (1 - (-1 : ℝ) ^ j) = 1 := by
      rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; ring
    have hproj : harmonicProj d j (fun ξ => zo (ξ : 𝔼 d))
        = harmonicProj d j (fun ξ => g (ξ : 𝔼 d)) :=
      harmonicProj_congr hzmem hgmem fun P hP _ => by rw [hint P hP, hsign, one_mul]
    rw [harmonicComponentSq_eq_normSq, harmonicComponentSq_eq_normSq, hproj]

/-! ### Subtracting a constant and a linear form -/

/-- For `j ≥ 2`, subtracting a constant and a linear form does not change the degree-`j` component.
-/
theorem harmonicComponentSq_sub_const_sub_linear {j : ℕ} (hj : 2 ≤ j) {g : 𝔼 d → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (c : ℝ) (a : 𝔼 d) :
    harmonicComponentSq d j (fun ξ => g ξ - c - ⟪ξ, a⟫) = harmonicComponentSq d j g := by
  have hgc := continuous_restrict_of_contDiffOn hg
  set gs : 𝔼 d → ℝ := fun ξ => g ξ - c - ⟪ξ, a⟫ with hgs
  have hgmem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) :=
    memLp_of_continuous_sphere hgc
  have hsmem : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => gs (ξ : 𝔼 d)) 2 (sphereMeasure (𝔼 d)) := by
    have hc : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => gs (ξ : 𝔼 d)) := by
      simp only [hgs]; exact (hgc.sub continuous_const).sub
          (continuous_subtype_val.inner continuous_const)
    exact memLp_of_continuous_sphere hc
  -- the linear form as a harmonic polynomial.
  set Qlin : MvPolynomial (Fin (d + 1)) ℝ := ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i with hQ
  have hQhom : Qlin.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (a i) i
  have hQlap : (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) Qlin)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hQ, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.pderiv_C_mul]
    by_cases h : k = i
    · subst h
      rw [MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_C]
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), mul_zero, map_zero]
  have hQeval : ∀ ξ : 𝔼 d, MvPolynomial.eval (fun i => ξ i) Qlin = ⟪ξ, a⟫ := by
    intro ξ
    rw [hQ, map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, RCLike.inner_apply',
      RCLike.conj_to_real]
    ring
  have hproj : harmonicProj d j (fun ξ => gs (ξ : 𝔼 d))
      = harmonicProj d j (fun ξ => g (ξ : 𝔼 d)) := by
   refine harmonicProj_congr hsmem hgmem fun P hP hPlap => ?_
   have hPc := continuous_evalPoly P
   have ig : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
       MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)) (sphereMeasure (𝔼 d)) :=
     integrable_sphere_of_continuous d _ (hPc.mul hgc)
   have icst : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
       MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * c) (sphereMeasure (𝔼 d)) :=
     integrable_sphere_of_continuous d _ (hPc.mul continuous_const)
   have ilin : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
       MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ⟪(ξ : 𝔼 d), a⟫) (sphereMeasure (𝔼 d)) :=
     integrable_sphere_of_continuous d _ (hPc.mul (continuous_subtype_val.inner continuous_const))
   have iAB : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
       MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)
         - MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * c) (sphereMeasure (𝔼 d)) := ig.sub icst
   have hexp : ∀ ξ : sphere (0 : 𝔼 d) 1,
       MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * gs (ξ : 𝔼 d)
         = MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g (ξ : 𝔼 d)
           - MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * c
           - MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ⟪(ξ : 𝔼 d), a⟫ := by
     intro ξ; simp only [hgs]; ring
   rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_sub iAB ilin,
     integral_sub ig icst]
   have hc0 : ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * c ∂(sphereMeasure (𝔼 d)) = 0 := by
     have hortho := harmonicPoly_integral_orthogonal d (by omega : j ≠ 0)
       P (MvPolynomial.C c) hP hPlap (MvPolynomial.isHomogeneous_C _ _) (by simp)
     simpa using hortho
   have hlin0 : ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ⟪(ξ : 𝔼 d), a⟫
       ∂(sphereMeasure (𝔼 d)) = 0 := by
     have hortho := harmonicPoly_integral_orthogonal d (by omega : j ≠ 1)
         P Qlin hP hPlap hQhom hQlap
     rw [← hortho]
     refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
     simp only [hQeval]
   rw [hc0, hlin0, sub_zero, sub_zero]
  rw [harmonicComponentSq_eq_normSq, harmonicComponentSq_eq_normSq, hproj]

end HarmonicMap
