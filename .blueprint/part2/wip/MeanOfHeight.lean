module

public import P2.Stub_QPartForD
public import P2.Isometry
public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Defs.SixSphere

/-!
# The bound on the mean of a height

`main.tex` lines 2370–2470 (the test with one omitted column, part on the mean `β = ∫ y`).  For a
smooth harmonic link `u : S⁶ → S^k`, a unit vector `b` perpendicular to the range of the first
harmonic and `y = u · b`, the mean `β` is controlled by the second-order part `⟨ξ, T ξ⟩` and the
remainder `h` of the splitting of `y`: `36 s β² ≤ (E - 6(1 - |ū|²)) (3.276 G + 9.896 H)²`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The restriction to the sphere of a scalar field continuous off the origin is continuous. -/
private theorem continuous_restrict_of_contDiffOn {g : (𝔼 6) → ℝ}
    (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set (𝔼 6))) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ :=
  hg.continuousOn.comp_continuous continuous_subtype_val
    fun ξ => Set.mem_compl_singleton_iff.mpr (ne_of_mem_sphere ξ.2 one_ne_zero)

/-- D1: a directional derivative in a unit direction is bounded by the gradient norm. -/
theorem sq_fderiv_le_gradNormSq (φ : (𝔼 6) → ℝ) (x v : 𝔼 6) (hv : ‖v‖ = 1) :
    fderiv ℝ φ x v ^ 2 ≤ gradNormSq φ x := by
  set b := stdOrthonormalBasis ℝ (𝔼 6) with hb
  have hlin : fderiv ℝ φ x v = ∑ i, ⟪b i, v⟫ * fderiv ℝ φ x (b i) := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [hlin, gradNormSq]
  calc (∑ i, ⟪b i, v⟫ * fderiv ℝ φ x (b i)) ^ 2
      ≤ (∑ i, ⟪b i, v⟫ ^ 2) * ∑ i, fderiv ℝ φ x (b i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i, ‖fderiv ℝ φ x (b i)‖ ^ 2 := by
        rw [b.sum_sq_inner_right v, hv, one_pow, one_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- D2 (product rule): the extension of a product differentiates by the product rule on the
sphere. -/
theorem fderiv_homExt_mul {φ ψ : (𝔼 6) → ℝ} (hφ : ContDiffOn ℝ ∞ (homExt φ) ({0}ᶜ : Set (𝔼 6)))
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) ({0}ᶜ : Set (𝔼 6))) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v : 𝔼 6) :
    fderiv ℝ (homExt fun ζ => ψ ζ * φ ζ) ξ v
      = ψ ξ * fderiv ℝ (homExt φ) ξ v + φ ξ * fderiv ℝ (homExt ψ) ξ v := by
  have dψ := hasFDerivAt_homExt_sphere hψ hξ
  have dφ := hasFDerivAt_homExt_sphere hφ hξ
  have vψ := homExt_apply_sphere ψ hξ
  have vφ := homExt_apply_sphere φ hξ
  refine (congrArg (fun T => T v) (dψ.mul dφ).fderiv).trans ?_
  simp only [vψ, vφ, add_apply, smul_apply, smul_eq_mul]

/-- D2 (commutator): the integration-by-parts identity for a pair of scalar fields. -/
theorem integral_mul_commutator {φ ψ : (𝔼 6) → ℝ}
    (hφ : ContDiffOn ℝ ∞ (homExt φ) ({0}ᶜ : Set (𝔼 6)))
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) ({0}ᶜ : Set (𝔼 6))) (v : 𝔼 6) :
    ∫ ξ, ψ ξ * (6 * ⟪(ξ : 𝔼 6), v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, φ ξ * (2 * fderiv ℝ (homExt ψ) ξ v - 6 * ⟪(ξ : 𝔼 6), v⟫ * ψ ξ)
          ∂(sphereMeasure (𝔼 6)) := by
  have hprod : ContDiffOn ℝ ∞ (homExt fun ζ => ψ ζ * φ ζ) ({0}ᶜ : Set (𝔼 6)) := hψ.mul hφ
  have cφ := continuous_sphere_restrict hφ.continuousOn
  have cψ := continuous_sphere_restrict hψ.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cDφ := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hφ v)
  have cDψ := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hψ v)
  have cDpr := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hprod v)
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ψ ξ * (6 * ⟪(ξ : 𝔼 6), v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cψ.mul (((continuous_const.mul cv).mul cφ).sub (continuous_const.mul cDφ)))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      φ ξ * (2 * fderiv ℝ (homExt ψ) ξ v - 6 * ⟪(ξ : 𝔼 6), v⟫ * ψ ξ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cφ.mul ((continuous_const.mul cDψ).sub ((continuous_const.mul cv).mul cψ)))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      12 * (⟪(ξ : 𝔼 6), v⟫ * (ψ ξ * φ ξ))) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (cv.mul (cψ.mul cφ)))
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * fderiv ℝ (homExt fun ζ => ψ ζ * φ ζ) ξ v) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul cDpr)
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have key : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ψ ξ * (6 * ⟪(ξ : 𝔼 6), v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v)
        - φ ξ * (2 * fderiv ℝ (homExt ψ) ξ v - 6 * ⟪(ξ : 𝔼 6), v⟫ * ψ ξ)
      = 12 * (⟪(ξ : 𝔼 6), v⟫ * (ψ ξ * φ ξ))
        - 2 * fderiv ℝ (homExt fun ζ => ψ ζ * φ ζ) ξ v := fun ξ => by
    rw [fderiv_homExt_mul hφ hψ ξ.2 v]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_sub i3 i4,
    integral_const_mul, integral_const_mul, sphere_integral_fderiv_homExt_apply hprod v]
  push_cast; ring

/-- D7: a product bound used to combine the low and high parts of the mean. -/
theorem sq_add_le_of_sq_le {P Q E a b : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : P ^ 2 ≤ E * a ^ 2) (hQ : Q ^ 2 ≤ E * b ^ 2) : (P + Q) ^ 2 ≤ E * (a + b) ^ 2 := by
  have hPQ : (P * Q) ^ 2 ≤ (E * a * b) ^ 2 := by nlinarith [hP, hQ, sq_nonneg (E * a * b)]
  have h1 : P * Q ≤ E * a * b := (abs_le_of_sq_le_sq' hPQ (by positivity)).2
  nlinarith [hP, hQ, h1]

/-- D3: the commutator square is bounded by the energy and the mass. -/
theorem integral_sq_commutator_le {φ : (𝔼 6) → ℝ}
    (hφ : ContDiffOn ℝ ∞ (homExt φ) ({0}ᶜ : Set (𝔼 6))) {v : 𝔼 6} (hv : ‖v‖ = 1) :
    ∫ ξ, (6 * ⟪(ξ : 𝔼 6), v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v) ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ 4 * (∫ ξ, gradNormSq (homExt φ) ξ ∂(sphereMeasure (𝔼 6)))
        + 12 * ∫ ξ, φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  set L : (𝔼 6) → ℝ := fun ζ => (⟪ζ, v⟫ : ℝ) with hLdef
  have hL : ContDiffOn ℝ ∞ (homExt L) ({0}ᶜ : Set (𝔼 6)) :=
    (contDiffOn_homExt_clm (d := 6) (innerSL ℝ v)).congr fun x _ => by
      simp only [homExt, hLdef, innerSL_apply_apply, real_inner_comm v]
  have hφ2 : ContDiffOn ℝ ∞ (homExt fun ζ => φ ζ * φ ζ) ({0}ᶜ : Set (𝔼 6)) := hφ.mul hφ
  have hg : ContDiffOn ℝ ∞ (homExt fun ζ => L ζ * (φ ζ * φ ζ)) ({0}ᶜ : Set (𝔼 6)) :=
    hL.mul hφ2
  -- pointwise derivatives
  have hLder : ∀ ξ : sphere (0 : 𝔼 6) 1,
      fderiv ℝ (homExt L) (ξ : 𝔼 6) v = 1 - ⟪(ξ : 𝔼 6), v⟫ ^ 2 := fun ξ => by
    have h2 := conformalField_clm (d := 6) (innerSL ℝ v) v ξ.2
    have heq : homExt L = homExt (fun ζ : 𝔼 6 => (innerSL ℝ v ζ : ℝ)) := by
      funext x; simp only [homExt, hLdef, innerSL_apply_apply, real_inner_comm v]
    rw [heq, show fderiv ℝ (homExt fun ζ : 𝔼 6 => (innerSL ℝ v ζ : ℝ)) (ξ : 𝔼 6) v
          = conformalField (fun ζ => innerSL ℝ v ζ) v (ξ : 𝔼 6) from rfl, h2]
    simp only [innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, hv]
    rw [real_inner_comm v (ξ : 𝔼 6)]; ring
  have hφ2der : ∀ ξ : sphere (0 : 𝔼 6) 1,
      fderiv ℝ (homExt fun ζ => φ ζ * φ ζ) (ξ : 𝔼 6) v
        = 2 * φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v := fun ξ => by
    rw [fderiv_homExt_mul hφ hφ ξ.2 v]; ring
  have hgder : ∀ ξ : sphere (0 : 𝔼 6) 1,
      fderiv ℝ (homExt fun ζ => L ζ * (φ ζ * φ ζ)) (ξ : 𝔼 6) v
        = 2 * (⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v))
          + (1 - ⟪(ξ : 𝔼 6), v⟫ ^ 2) * φ ξ ^ 2 := fun ξ => by
    rw [fderiv_homExt_mul hφ2 hL ξ.2 v, hφ2der, hLder]
    simp only [hLdef]; ring
  -- continuity for integrability
  have cφ := continuous_sphere_restrict hφ.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cD := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hφ v)
  have cgd := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hg v)
  have cgrad : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt φ) (ξ : 𝔼 6) :=
    (continuousOn_gradNormSq hφ).comp_continuous continuous_subtype_val
      fun ξ => Set.mem_compl_singleton_iff.mpr (ne_of_mem_sphere ξ.2 one_ne_zero)
  -- integrability of the scalar integrands
  have iφ2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => φ ξ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cφ.pow 2)
  have iB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cv.pow 2).mul (cφ.pow 2))
  have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cv.mul (cφ.mul cD))
  have iE : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => fderiv ℝ (homExt φ) (ξ : 𝔼 6) v ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cD.pow 2)
  have iG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt φ) (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cgrad
  -- e1: expand the square
  have e1 : (∫ ξ, (6 * ⟪(ξ : 𝔼 6), v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v) ^ 2
          ∂(sphereMeasure (𝔼 6)))
      = 36 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 24 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) ξ v) ∂(sphereMeasure (𝔼 6)))
        + 4 * (∫ ξ, fderiv ℝ (homExt φ) ξ v ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    have hcomb : (∫ ξ, (36 * (⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2)
          - 24 * (⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) ξ v))
          + 4 * fderiv ℝ (homExt φ) ξ v ^ 2) ∂(sphereMeasure (𝔼 6)))
        = 36 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - 24 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) ξ v) ∂(sphereMeasure (𝔼 6)))
          + 4 * (∫ ξ, fderiv ℝ (homExt φ) ξ v ^ 2 ∂(sphereMeasure (𝔼 6))) := by
      have hf : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          36 * (⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2)
            - 24 * (⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v)))
          (sphereMeasure (𝔼 6)) := (iB.const_mul 36).sub (iC.const_mul 24)
      rw [integral_add hf (iE.const_mul 4),
        integral_sub (iB.const_mul 36) (iC.const_mul 24), integral_const_mul,
        integral_const_mul, integral_const_mul]
    rw [← hcomb]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  -- e2: the divergence identity
  have e2 : 2 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) ξ v) ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 6 * (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    have h2CF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * (⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v)) + φ ξ ^ 2)
        (sphereMeasure (𝔼 6)) := (iC.const_mul 2).add iφ2
    have hd := sphere_integral_fderiv_homExt_apply hg v
    have hsplit : ∀ ξ : sphere (0 : 𝔼 6) 1,
        fderiv ℝ (homExt fun ζ => L ζ * (φ ζ * φ ζ)) (ξ : 𝔼 6) v
          = 2 * (⟪(ξ : 𝔼 6), v⟫ * (φ ξ * fderiv ℝ (homExt φ) (ξ : 𝔼 6) v)) + φ ξ ^ 2
            - ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 := fun ξ => by rw [hgder ξ]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
      integral_sub h2CF iB, integral_add (iC.const_mul 2) iφ2, integral_const_mul] at hd
    rw [hd]
    have hB' : (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (L ξ * (φ ξ * φ ξ)) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hLdef]; ring)
    rw [hB']; norm_num
  -- e3: the energy bound (D1)
  have e3 : (∫ ξ, fderiv ℝ (homExt φ) ξ v ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, gradNormSq (homExt φ) ξ ∂(sphereMeasure (𝔼 6)) :=
    integral_mono iE iG fun ξ => sq_fderiv_le_gradNormSq (homExt φ) (ξ : 𝔼 6) v hv
  -- e4: nonnegativity of the quadratic mass
  have e4 : 0 ≤ ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => by positivity
  linarith [e1, e2, e3, e4]


/-- The derivative of `⟨u, c⟩` splits by the first-harmonic / residual decomposition. -/
theorem fderiv_homExt_inner_const_decomp (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set (𝔼 6)))
    (c : 𝔼 k) (v : 𝔼 6) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    fderiv ℝ (homExt fun ζ => (⟪u ζ, c⟫ : ℝ)) ξ v
      = ⟪firstHarmonic u v, c⟫ - ⟪ξ, v⟫ * ⟪firstHarmonic u ξ, c⟫
        + fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v := by
  -- smoothness of the three pieces
  have hA : ContDiffOn ℝ ∞ (homExt fun ζ => (firstHarmonic u) ζ) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_clm (firstHarmonic u)
  have hAc : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪firstHarmonic u ζ, c⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hA.inner ℝ contDiffOn_const
  have hρc : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_inner_linkResidual hu c
  -- the function `⟨u, c⟩` is the sum of a constant, `⟨A·, c⟩` and `⟨c, ρ·⟩`
  have hfun : (homExt fun ζ => (⟪u ζ, c⟫ : ℝ))
      = fun x => ⟪sphereAverage u, c⟫
        + homExt (fun ζ => (⟪firstHarmonic u ζ, c⟫ : ℝ)) x
        + homExt (fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) x := by
    funext x
    simp only [homExt, linkResidual, inner_sub_right]
    rw [real_inner_comm c (firstHarmonic u (‖x‖⁻¹ • x)), real_inner_comm c (sphereAverage u),
      real_inner_comm c (u (‖x‖⁻¹ • x))]
    ring
  -- differentiate the sum
  have hd : HasFDerivAt (homExt fun ζ => (⟪u ζ, c⟫ : ℝ))
      (0 + fderiv ℝ (homExt fun ζ => (⟪firstHarmonic u ζ, c⟫ : ℝ)) ξ
        + fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ) ξ :=
    (((hasFDerivAt_const (⟪sphereAverage u, c⟫ : ℝ) ξ).add
      (hasFDerivAt_homExt_sphere hAc hξ)).add
      (hasFDerivAt_homExt_sphere hρc hξ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => congrFun hfun x)
  rw [hd.fderiv]
  simp only [add_apply, zero_add]
  -- the `⟨A·, c⟩` term
  have hAterm : fderiv ℝ (homExt fun ζ => (⟪firstHarmonic u ζ, c⟫ : ℝ)) ξ v
      = ⟪firstHarmonic u v, c⟫ - ⟪ξ, v⟫ * ⟪firstHarmonic u ξ, c⟫ := by
    rw [fderiv_homExt_inner hA contDiffOn_const hξ v]
    have hc0 : conformalField (fun _ : 𝔼 6 => c) v ξ = 0 := by
      show fderiv ℝ (homExt fun _ : 𝔼 6 => c) ξ v = 0
      rw [show (homExt fun _ : 𝔼 6 => c) = fun _ => c from rfl, (hasFDerivAt_const c ξ).fderiv,
        zero_apply]
    rw [hc0, inner_zero_right, add_zero, conformalField_clm (firstHarmonic u) v hξ,
      inner_sub_left, real_inner_smul_left]
  rw [hAterm]

/-- D4: the height commutator for a residual pairing, from the symmetry of the Jacobi form. -/
theorem height_commutator_eq (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 k}
    (hb1 : ∀ w, ⟪firstHarmonic u w, b⟫ = 0) (v : 𝔼 6) (c : 𝔼 k) :
    ∫ ξ, ⟪u ξ, b⟫ * (6 * ⟪(ξ : 𝔼 6), v⟫ * ⟪c, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪u ξ, b⟫ * (2 * ⟪firstHarmonic u v, c⟫
          - 8 * ⟪(ξ : 𝔼 6), v⟫ * ⟪firstHarmonic u ξ, c⟫) ∂(sphereMeasure (𝔼 6)) := by
  have hU := hu.contDiffOn
  set L := (innerSL ℝ v).smulRight c with hLdef
  have hy : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hU.inner ℝ contDiffOn_const
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hU.inner ℝ (contDiffOn_homExt_clm L)
  have hρc : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_inner_linkResidual hU c
  -- Jacobi symmetry gives the vanishing of the pairing
  have h0 : (∫ ξ, (⟪u ξ, b⟫ : ℝ) * (((6 : ℕ) + 0) * ⟪u ξ, L ξ⟫ - 2 * ∑ i,
      ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
      ∂(sphereMeasure (𝔼 6))) = 0 := by
    rw [← scalarJacobiBilin_inner_clm (d := 6) hu hharm 0 L hy, scalarJacobiBilin_comm,
      scalarJacobiBilin_const (d := 6) hu hharm 0 b hq, zero_mul]
  -- `v = ∑ vᵢ eᵢ`
  have hv7 : v = ∑ i, v i • (EuclideanSpace.single i 1 : 𝔼 6) := by
    simpa using ((EuclideanSpace.basisFun (Fin 7) ℝ).sum_repr v).symm
  -- the sum is `⟨conformalField u v ξ, c⟩`, decomposed into first harmonic and residual
  have hSig : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ i,
      ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6), L (EuclideanSpace.single i 1)⟫ : ℝ)
      = ⟪firstHarmonic u v, c⟫ - ⟪(ξ : 𝔼 6), v⟫ * ⟪firstHarmonic u ξ, c⟫
        + fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v := fun ξ => by
    have step : ∀ i, (⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
        L (EuclideanSpace.single i 1)⟫ : ℝ)
        = ⟪v i • fderiv ℝ (homExt u) (ξ : 𝔼 6) (EuclideanSpace.single i 1), c⟫ := fun i => by
      simp only [hLdef, conformalField, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, real_inner_smul_left,
        real_inner_smul_right]
    rw [Finset.sum_congr rfl (fun i _ => step i), ← sum_inner,
      show (∑ i, v i • fderiv ℝ (homExt u) (ξ : 𝔼 6) (EuclideanSpace.single i 1))
        = fderiv ℝ (homExt u) (ξ : 𝔼 6) v from by
        conv_rhs => rw [hv7]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul _ (v i) _).symm]
    have hinner := fderiv_homExt_inner hU (f := fun _ => c) contDiffOn_const ξ.2 v
    have hc0 : conformalField (fun _ : 𝔼 6 => c) v (ξ : 𝔼 6) = 0 := by
      show fderiv ℝ (homExt fun _ : 𝔼 6 => c) (ξ : 𝔼 6) v = 0
      rw [show (homExt fun _ : 𝔼 6 => c) = fun _ => c from rfl, (hasFDerivAt_const c _).fderiv,
        zero_apply]
    rw [hc0, inner_zero_right, add_zero,
      show conformalField u v (ξ : 𝔼 6) = fderiv ℝ (homExt u) (ξ : 𝔼 6) v from rfl] at hinner
    rw [← hinner]
    exact fderiv_homExt_inner_const_decomp hU c v ξ.2
  -- the mean term vanishes
  have hzero : (∫ ξ, (⟪u ξ, b⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫ ∂(sphereMeasure (𝔼 6))) = 0 := by
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫)
        = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ * ⟪u ξ, b⟫
        from funext fun ξ => mul_comm _ _,
      sphere_integral_inner_mul_inner hU v b, hb1 v, zero_div]
  -- continuity for integrability
  have cR : ∀ g : (𝔼 6) → ℝ, ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)) →
      Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ := fun g hg =>
    continuous_sphere_restrict hg.continuousOn
  have cy := cR _ hy
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have crho := cR _ hρc
  have cDrho := continuous_restrict_of_contDiffOn (contDiffOn_conformalField hρc v)
  have iL : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ)
      * (6 * ⟪(ξ : 𝔼 6), v⟫ * ⟪c, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cy.mul (((continuous_const.mul cv).mul crho).sub (continuous_const.mul cDrho)))
  have iR : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ)
      * (2 * ⟪firstHarmonic u v, c⟫ - 8 * ⟪(ξ : 𝔼 6), v⟫ * ⟪firstHarmonic u ξ, c⟫))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cy.mul ((continuous_const).sub
      ((continuous_const.mul cv).mul
        ((continuous_sphere_restrict
          (contDiffOn_homExt_clm (firstHarmonic u)).continuousOn).inner continuous_const))))
  have ib0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ)
      * (((6 : ℕ) + 0) * ⟪u ξ, L ξ⟫ - 2 * ∑ i,
        ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫))
      (sphereMeasure (𝔼 6)) := by
    have hcL := cR _ hq
    have hcS : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (∑ i,
        ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6), L (EuclideanSpace.single i 1)⟫ : ℝ) :=
      continuous_finsetSum _ fun i _ =>
        (((contDiffOn_conformalField hU _).continuousOn.comp_continuous continuous_subtype_val
          fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero).inner continuous_const)
    exact integrable_sphere_of_continuous 6 _
      (cy.mul ((continuous_const.mul hcL).sub (continuous_const.mul hcS)))
  have im : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.mul cv)
  -- assemble
  rw [← sub_eq_zero, ← integral_sub iL iR]
  have hptw : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪u ξ, b⟫ : ℝ) * (6 * ⟪(ξ : 𝔼 6), v⟫ * ⟪c, linkResidual u ξ⟫
          - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v)
        - (⟪u ξ, b⟫ : ℝ) * (2 * ⟪firstHarmonic u v, c⟫
            - 8 * ⟪(ξ : 𝔼 6), v⟫ * ⟪firstHarmonic u ξ, c⟫)
      = (⟪u ξ, b⟫ : ℝ) * (((6 : ℕ) + 0) * ⟪u ξ, L ξ⟫ - 2 * ∑ i,
          ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
        - 6 * ⟪sphereAverage u, c⟫ * ((⟪u ξ, b⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫) := fun ξ => by
    have hUL : (⟪u ξ, L ξ⟫ : ℝ) = ⟪(ξ : 𝔼 6), v⟫ * ⟪u ξ, c⟫ := by
      simp only [hLdef, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) v]
    have hUc : (⟪u ξ, c⟫ : ℝ) = ⟪sphereAverage u, c⟫ + ⟪firstHarmonic u ξ, c⟫
        + ⟪c, linkResidual u ξ⟫ := by
      simp only [linkResidual, inner_sub_right]
      rw [real_inner_comm c (sphereAverage u), real_inner_comm c (firstHarmonic u ξ),
        real_inner_comm c (u ξ)]
      ring
    rw [hSig ξ, hUL, hUc]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hptw),
    integral_sub ib0 (im.const_mul (6 * ⟪sphereAverage u, c⟫)), h0, integral_const_mul, hzero]
  ring


/-- D5b: the degree-three mass of a residual pairing is bounded by its excess. -/
theorem residual_component_three_le (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set (𝔼 6))) (c : 𝔼 k) :
    18 * harmonicComponentSq 6 3 (fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ))
      ≤ 8 * residualMass u c + residualExcess u c := by
  set g : (𝔼 6) → ℝ := fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ) with hgdef
  have hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_inner_linkResidual hu c
  have hmom := inner_linkResidual_moments (d := 6) hu c
  have hc0 : harmonicComponentSq 6 0 g = 0 := harmonicComponentSq_zero_eq_zero 6 g hg hmom.1
  have hc1 : harmonicComponentSq 6 1 g = 0 := harmonicComponentSq_one_eq_zero 6 g hg hmom.2
  obtain ⟨hmass, hgrad⟩ := hasSum_degree_tail hg
  have hrm : residualMass u c = ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    simp only [residualMass, hgdef]
  have hre : residualExcess u c = (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)))
      - 2 * 7 * residualMass u c := by
    simp only [residualExcess, hgdef]
    norm_num [show Module.finrank ℝ (𝔼 6) = 7 from by simp]
  have hcomb : HasSum (fun j => (sphericalEigenvalue 6 (j + 2) - 6) * harmonicComponentSq 6 (j + 2) g)
      (8 * residualMass u c + residualExcess u c) := by
    have h := hgrad.sub (hmass.mul_left 6)
    convert h using 2 with j
    · ring
    · rw [hre, hrm, hc0, hc1]; push_cast; ring
  have key := le_hasSum hcomb 1
    (fun j _ => mul_nonneg (by
        have : (14 : ℝ) ≤ sphericalEigenvalue 6 (j + 2) := by
          simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        linarith) (harmonicComponentSq_nonneg 6 (j + 2) g))
  have h18 : sphericalEigenvalue 6 (1 + 2) - 6 = 18 := by simp only [sphericalEigenvalue]; norm_num
  rw [h18] at key
  exact key

/-- D5a: the omitted-frame residual total is bounded by the full residual energy. -/
theorem sum_residual_frame_le (hu : IsSmoothLink 6 k u)
    (_hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {c : Fin 7 → 𝔼 k} (hc : Orthonormal ℝ c) :
    ∑ i, (8 * residualMass u (c i) + residualExcess u (c i))
      ≤ linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) := by
  have hsm := hu.contDiffOn
  have hnn : ∀ b : 𝔼 k, 0 ≤ 8 * residualMass u b + residualExcess u b := fun b =>
    add_nonneg (mul_nonneg (by norm_num) (residualMass_nonneg b)) (residualExcess_nonneg hsm b)
  have hcr : Orthonormal ℝ ((↑) : Set.range c → 𝔼 k) :=
    (orthonormal_subtype_range hc.linearIndependent.injective).mpr hc
  obtain ⟨w, B, hcw, hB⟩ := hcr.exists_orthonormalBasis_extension
  -- total over the extended basis equals the full residual energy
  have htot : ∑ x : ↥w, (8 * residualMass u (B x) + residualExcess u (B x))
      = linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2) := by
    have h1 := sum_residualMass (d := 6) hsm B
    have h2 := sum_residualExcess (d := 6) hsm B
    have h3 := sphere_pythagoras 6 u hsm
    have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
        rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
      simp only [h5]; simp
    rw [h4] at h3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, linkEnergy]
    simp only [linkResidual]
    push_cast
    linarith
  rw [← htot]
  have hBx : ∀ x : ↥w, 8 * residualMass u (B x) + residualExcess u (B x)
      = 8 * residualMass u (x : 𝔼 k) + residualExcess u (x : 𝔼 k) := fun x => by rw [hB]
  rw [Finset.sum_congr rfl (fun x _ => hBx x),
    Finset.sum_coe_sort w (fun x => 8 * residualMass u x + residualExcess u x)]
  have himg : ∑ i, (8 * residualMass u (c i) + residualExcess u (c i))
      = ∑ x ∈ Finset.image c Finset.univ, (8 * residualMass u x + residualExcess u x) := by
    rw [Finset.sum_image fun i _ j _ h => hc.linearIndependent.injective h]
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hnn x)
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have : c i ∈ Set.range c := ⟨i, rfl⟩
  exact hcw this


end HarmonicMap
