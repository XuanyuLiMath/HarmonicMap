module

public import HarmonicMap.Defs.Sphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Spherical harmonics on `S^d`

`main.tex` lines 324–339 ("Round harmonics"). For the normalized sphere measure:

* `sphericalEigenvalue d j = j (j + d - 1)` is the eigenvalue `λ_j` of `-Δ_S` on degree-`j`
  harmonics;
* `sphericalHarmonic d j` is the degree-`j` spherical-harmonic subspace of `L²(S^d)`: the span of
  restrictions of harmonic homogeneous polynomials of degree `j` (constants for `j = 0`, linear
  forms for `j = 1`);
* `harmonicComponentSq d j g = ‖Π_j g‖²`, the `L²` energy of the degree-`j` component of the
  restriction of `g` (defined as `0` when the restriction is not in `L²`).

Stated for general `d`, reused for `d = 4, 5, 6`.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- The spherical eigenvalue `λ_j = j (j + d - 1)` of `-Δ_S` on degree-`j` harmonics. -/
def sphericalEigenvalue (d j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + (d : ℝ) - 1)

/-- The degree-`j` spherical-harmonic subspace of `L²(S^d)`: the span of restrictions of harmonic
homogeneous polynomials of degree `j`. -/
noncomputable def sphericalHarmonic (d j : ℕ) :
    Submodule ℝ (Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :=
  Submodule.span ℝ
    { φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) |
        ∃ P : MvPolynomial (Fin (d + 1)) ℝ,
          P.IsHomogeneous j ∧
          (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 ∧
          φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
            fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P }

/-- Degree-`j` spherical harmonics form a finite-dimensional space. -/
instance sphericalHarmonic.instFiniteDimensional (d j : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonic d j) := by
  classical
  -- The unit sphere of `EuclideanSpace ℝ (Fin (d + 1))` is compact (finite-dimensional ⇒ proper).
  have hcs : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  -- `sphereMeasure` is a finite measure (a normalised scalar multiple of `volume.toSphere`).
  have hfin : IsFiniteMeasure (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    constructor
    simp only [sphereMeasure, smul_apply, smul_eq_mul]
    rcases eq_or_ne
        ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ) ⊤ with hT | hT
    · rw [hT, ENNReal.inv_top, zero_mul]; exact ENNReal.zero_lt_top
    · rcases eq_or_ne
          ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ) 0 with h0 | h0
      · simp [h0]
      · rw [ENNReal.inv_mul_cancel h0 hT]; exact ENNReal.one_lt_top
  -- Restriction of polynomials to the sphere, as an `ℝ`-algebra homomorphism into `C(S^d, ℝ)`.
  set restr : MvPolynomial (Fin (d + 1)) ℝ →ₐ[ℝ]
      C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ) :=
    MvPolynomial.aeval (fun i =>
      (⟨fun ξ => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i, by fun_prop⟩ :
        C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ))) with hrestr
  -- Pointwise value of a restricted polynomial: `(restr P) ξ = eval (ξ ·) P`.
  have hpt : ∀ (P : MvPolynomial (Fin (d + 1)) ℝ)
      (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (restr P) ξ = MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
    intro P ξ
    have h : (ContinuousMap.evalAlgHom ℝ ℝ ξ).comp restr
        = MvPolynomial.aeval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) := by
      rw [hrestr, MvPolynomial.comp_aeval]
      congr 1
    have h2 := DFunLike.congr_fun h P
    simp only [AlgHom.comp_apply, ContinuousMap.evalAlgHom_apply] at h2
    rw [h2, ← MvPolynomial.aeval_eq_eval]
  -- The inclusion `C(S^d, ℝ) → L²` precomposed with restriction, as a linear map.
  set L : MvPolynomial (Fin (d + 1)) ℝ →ₗ[ℝ]
      Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (ContinuousMap.toLp (E := ℝ) 2
          (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ).toLinearMap ∘ₗ restr.toLinearMap
    with hL
  -- The harmonic subspace sits inside the image of the degree-`j` homogeneous polynomials.
  have hle : sphericalHarmonic d j
      ≤ Submodule.map L (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ j) := by
    rw [sphericalHarmonic, Submodule.span_le]
    rintro φ ⟨P, hPhom, -, hae⟩
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨P, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hPhom, MeasureTheory.Lp.ext ?_⟩
    have hcoe : (⇑(L P) : ↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) → ℝ)
        =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] ⇑(restr P) := by
      rw [hL]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, AlgHom.toLinearMap_apply]
      exact ContinuousMap.coeFn_toLp (E := ℝ) (p := 2)
        (μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) (𝕜 := ℝ) (restr P)
    exact hcoe.trans (Filter.EventuallyEq.trans (ae_of_all _ (hpt P)) hae.symm)
  -- The image of the finitely generated (hence finite-dimensional) homogeneous submodule.
  have : FiniteDimensional ℝ
      (Submodule.map L (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ j)) :=
    (Submodule.fg_iff_finiteDimensional _).1
      ((MvPolynomial.homogeneousSubmodule_fg (σ := Fin (d + 1)) (R := ℝ) j).map L)
  exact Submodule.finiteDimensional_of_le hle

/-- `‖Π_j g‖²`: the `L²` energy of the degree-`j` harmonic component of the restriction of `g`
to `S^d` (`0` if the restriction is not square integrable). -/
noncomputable def harmonicComponentSq (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ := by
  classical
  exact
    if h : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) then
      ‖(sphericalHarmonic d j).orthogonalProjectionOnto (h.toLp _)‖ ^ 2
    else 0


/-- Restriction of polynomials to the unit sphere, as an `ℝ`-algebra homomorphism into
`C(S^d, ℝ)`. -/
noncomputable def sphereRestrict (d : ℕ) :
    MvPolynomial (Fin (d + 1)) ℝ →ₐ[ℝ]
      C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ) :=
  MvPolynomial.aeval (fun i =>
    (⟨fun ξ => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i, by fun_prop⟩ :
      C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ)))

end HarmonicMap
