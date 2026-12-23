module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Calculus.LinearHomExt
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Isometry invariance and reflection vanishing for the sphere measure

Tools used throughout Part II for changes of variable by an isometry of the ambient space.

* the chain rule for a degree-0 extension on the unit sphere, `fderiv (homExt f) ξ v
  = fderiv f ξ (v - ⟪ξ, v⟫ ξ)`;
* a linear isometry of the ambient space preserves the normalized sphere measure, giving the
  substitution `∫ f (R ξ) = ∫ f ξ` and the corresponding integrability equivalence;
* an integral vanishes when the integrand changes sign under a coordinate reflection or under the
  antipodal map (the vector-valued form of `sphere_integral_eq_zero_of_odd`);
* almost every point of the sphere has nonzero `i`-th coordinate.

The private measure-preserving lemmas are the isometry specialization already present (privately) in
`Sphere/Moments.lean`; they are reproduced here with the original attribution so that this file does
not depend on that one.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Pointwise

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d : ℕ}

/-! ### The chain rule for a degree-0 extension on the sphere -/

/-- On the unit sphere the derivative of a degree-0 extension is the tangential derivative of the
map: `D(homExt f)(ξ) v = Df(ξ) (v - ⟪ξ, v⟫ ξ)`. -/
theorem fderiv_homExt_of_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : 𝔼 d → F} {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1)
    (hf : DifferentiableAt ℝ f ξ) (v : 𝔼 d) :
    fderiv ℝ (homExt f) ξ v = fderiv ℝ f ξ (v - ⟪ξ, v⟫ • ξ) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  -- `homExt id` is differentiable at `ξ` (the complement of the origin is open).
  have hid_eq : (homExt fun ζ : 𝔼 d => (ContinuousLinearMap.id ℝ (𝔼 d)) ζ)
      = homExt fun ζ : 𝔼 d => ζ := rfl
  have hdiff_id : DifferentiableAt ℝ (homExt fun ζ : 𝔼 d => ζ) ξ := by
    have h := contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ (𝔼 d))
    rw [hid_eq] at h
    exact (h.differentiableOn (by norm_num)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))
  -- Its derivative at `ξ` in direction `v` is `v - ⟪ξ, v⟫ ξ`.
  have hfd_id : fderiv ℝ (homExt fun ζ : 𝔼 d => ζ) ξ v = v - ⟪ξ, v⟫ • ξ := by
    have h := conformalField_clm (ContinuousLinearMap.id ℝ (𝔼 d)) v hξ
    simpa only [conformalField, ContinuousLinearMap.id_apply] using h
  -- `homExt id ξ = ξ`.
  have hid : (homExt fun ζ : 𝔼 d => ζ) ξ = ξ := by
    simp only [homExt, hξn, inv_one, one_smul]
  -- Chain rule for `homExt f = f ∘ homExt id`.
  have h1 : HasFDerivAt f (fderiv ℝ f ξ) ((homExt fun ζ : 𝔼 d => ζ) ξ) := by
    rw [hid]; exact hf.hasFDerivAt
  have hcomp : HasFDerivAt (homExt f)
      ((fderiv ℝ f ξ).comp (fderiv ℝ (homExt fun ζ : 𝔼 d => ζ) ξ)) ξ :=
    h1.comp ξ hdiff_id.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hfd_id]

/-! ### Measure-preserving isometries of the sphere

The following private lemmas are adapted from `LinearIsometryEquiv.map_toSphere` in
TauCetiProject/TauCeti (https://github.com/TauCetiProject/TauCeti) at commit
0cbc0c7478bfe63a61e0380dde483d6e9017c1c2, file
`TauCeti/MeasureTheory/Constructions/HaarToSphere.lean`, Apache-2.0. Authors: The Tau Ceti
contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz. -/

/-- A linear isometry equivalence `R` of `E`, restricted to the unit sphere as a measurable
self-equivalence. -/
private noncomputable def sphereIsoEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (R : E ≃ₗᵢ[ℝ] E) :
    sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toEquiv := Equiv.subtypeEquiv R.toEquiv fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, show R.toEquiv x = R x from rfl,
      LinearIsometryEquiv.norm_map]
  measurable_toFun := R.continuous.measurable.subtype_map fun x hx => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact hx
  measurable_invFun := R.symm.continuous.measurable.subtype_map fun x hx => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact hx

@[simp] private theorem sphereIsoEquiv_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (R : E ≃ₗᵢ[ℝ] E)
    (ξ : sphere (0 : E) 1) : ((sphereIsoEquiv R ξ : sphere (0 : E) 1) : E) = R (ξ : E) := rfl

private theorem volume_iso_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (R : E ≃ₗᵢ[ℝ] E) (X : Set E) :
    (volume : Measure E) (R ⁻¹' X) = (volume : Measure E) X := by
  have hmap : Measure.map R.toMeasurableEquiv (volume : Measure E) = volume := by
    simpa using R.measurePreserving.map_eq
  have happ := R.toMeasurableEquiv.map_apply (μ := (volume : Measure E)) X
  rw [hmap] at happ
  exact happ.symm

private theorem measurePreserving_toSphere_iso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIsoEquiv R) ((volume : Measure E).toSphere)
      ((volume : Measure E).toSphere) := by
  refine ⟨(sphereIsoEquiv R).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (sphereIsoEquiv R).measurable hs,
      Measure.toSphere_apply' volume (hs.preimage (sphereIsoEquiv R).measurable),
      Measure.toSphere_apply' volume hs]
  congr 1
  have hcone : Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' (sphereIsoEquiv R ⁻¹' s))
      = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨r, hr, u, hu, rfl⟩
      exact ⟨r, hr, sphereIsoEquiv R u, hu, by simp [map_smul]⟩
    · rintro ⟨r, hr, v, hv, hx⟩
      have hmem : R.symm (v : E) ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
        exact v.2
      refine ⟨r, hr, ⟨R.symm (v : E), hmem⟩, ?_, ?_⟩
      · have hveq : (sphereIsoEquiv R ⟨R.symm (v : E), hmem⟩ : sphere (0 : E) 1) = v :=
          Subtype.ext (by rw [sphereIsoEquiv_coe, LinearIsometryEquiv.apply_symm_apply])
        rw [hveq]; exact hv
      · have h := congrArg R.symm hx
        rwa [map_smul, LinearIsometryEquiv.symm_apply_apply] at h
  rw [hcone]
  exact volume_iso_preimage R _

private theorem measurePreserving_sphereMeasure_iso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIsoEquiv R) (sphereMeasure E) (sphereMeasure E) := by
  refine ⟨(sphereIsoEquiv R).measurable, ?_⟩
  have hdef : sphereMeasure E
      = ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere := rfl
  rw [hdef, Measure.map_smul _ (sphereIsoEquiv R).measurable.aemeasurable,
      (measurePreserving_toSphere_iso R).map_eq]

/-- Coordinate reflection: the isometry of `EuclideanSpace` that flips the `k`-th coordinate. -/
private noncomputable def reflCoord (d : ℕ) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2
    fun j => if j = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem reflCoord_self (d : ℕ) (k : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) : reflCoord d k x k = -x k := by
  change (if k = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x k) = -x k
  simp

private theorem reflCoord_other (d : ℕ) (k : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) {m : Fin (d + 1)} (h : m ≠ k) :
    reflCoord d k x m = x m := by
  change (if m = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x m) = x m
  simp [h]

/-! ### Substitution and vanishing -/

/-- Change of variables by a linear isometry of the ambient space: `∫ f (R ξ) = ∫ f ξ`. -/
theorem sphere_integral_comp_isometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d) (f : 𝔼 d → G) :
    ∫ ξ, f (R ξ) ∂(sphereMeasure (𝔼 d)) = ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d)) := by
  have h := (measurePreserving_sphereMeasure_iso R).integral_comp'
    (fun ξ : sphere (0 : 𝔼 d) 1 => f (ξ : 𝔼 d))
  simpa only [sphereIsoEquiv_coe] using h

/-- Integrability is invariant under a linear isometry of the ambient space. -/
theorem integrable_comp_isometry_iff (R : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d) (f : 𝔼 d → ℝ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f (R ξ)) (sphereMeasure (𝔼 d))
      ↔ Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) (sphereMeasure (𝔼 d)) := by
  have h := (measurePreserving_sphereMeasure_iso R).integrable_comp_emb
    (sphereIsoEquiv R).measurableEmbedding (g := fun ξ : sphere (0 : 𝔼 d) 1 => f (ξ : 𝔼 d))
  simpa only [Function.comp_def, sphereIsoEquiv_coe] using h

/-- An integral vanishes if the integrand changes sign under the reflection of coordinate `i`. -/
theorem sphere_integral_eq_zero_of_flip (i : Fin (d + 1)) {f : 𝔼 d → ℝ}
    (hf : ∀ x y : 𝔼 d, y i = -x i → (∀ l, l ≠ i → y l = x l) → f y = -f x) :
    ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d)) = 0 := by
  have hcomp := sphere_integral_comp_isometry (reflCoord d i) f
  have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1, f (reflCoord d i (ξ : 𝔼 d)) = -f (ξ : 𝔼 d) := by
    intro ξ
    refine hf (ξ : 𝔼 d) (reflCoord d i (ξ : 𝔼 d)) (reflCoord_self d i (ξ : 𝔼 d)) ?_
    intro l hl; exact reflCoord_other d i (ξ : 𝔼 d) hl
  have h2 : (∫ ξ, f (reflCoord d i (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d)))
      = ∫ ξ, -f (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [integral_neg] at h2
  linarith [hcomp.symm.trans h2]

/-- The vector-valued vanishing of the integral of an odd function on the sphere. -/
theorem sphere_integral_eq_zero_of_odd' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : 𝔼 d → G} (hf : ∀ x, f (-x) = -f x) :
    ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d)) = 0 := by
  have hcomp := sphere_integral_comp_isometry (LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) f
  have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1,
      f ((LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) (ξ : 𝔼 d)) = -f (ξ : 𝔼 d) := by
    intro ξ; rw [show (LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) (ξ : 𝔼 d) = -(ξ : 𝔼 d) from rfl]
    exact hf _
  have h2 : (∫ ξ, f ((LinearIsometryEquiv.neg ℝ (E := 𝔼 d)) (ξ : 𝔼 d)) ∂(sphereMeasure (𝔼 d)))
      = ∫ ξ, -f (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [integral_neg] at h2
  have hself : (∫ ξ, f (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)))
      = -(∫ ξ, f (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))) := hcomp.symm.trans h2
  have h2smul : (2 : ℝ) • (∫ ξ, f (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))) = 0 := by
    rw [two_smul]; nth_rewrite 2 [hself]; rw [add_neg_cancel]
  rcases smul_eq_zero.mp h2smul with h | h
  · norm_num at h
  · exact h

/-! ### Almost every point has nonzero coordinate -/

/-- Almost every point of the sphere has nonzero `i`-th coordinate. -/
theorem ae_coord_ne_zero (i : Fin (d + 1)) :
    ∀ᵐ ξ : sphere (0 : 𝔼 d) 1 ∂(sphereMeasure (𝔼 d)), (ξ : 𝔼 d) i ≠ 0 := by
  -- It suffices that the bad set is null.
  rw [MeasureTheory.ae_iff]
  -- The bad set, as a subset of the sphere subtype.
  set N : Set (sphere (0 : 𝔼 d) 1) := {ξ | ¬ (ξ : 𝔼 d) i ≠ 0} with hN
  -- `N` is measurable: it is the zero set of the continuous `i`-th coordinate.
  have hcont : Continuous (fun ξ : sphere (0 : 𝔼 d) 1 => (ξ : 𝔼 d) i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hNmeas : MeasurableSet N := by
    have : N = (fun ξ : sphere (0 : 𝔼 d) 1 => (ξ : 𝔼 d) i) ⁻¹' {0} := by
      ext ξ; simp only [hN, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, not_not]
    rw [this]; exact hcont.measurable (measurableSet_singleton 0)
  -- The coordinate kernel, a strict submodule.
  set S : Submodule ℝ (𝔼 d) := LinearMap.ker (EuclideanSpace.projₗ i) with hS
  have hStop : S ≠ ⊤ := by
    intro htop
    have : EuclideanSpace.single i (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    rw [hS, LinearMap.mem_ker] at this
    have hval : (EuclideanSpace.projₗ (𝕜 := ℝ) i) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      simp [EuclideanSpace.projₗ, PiLp.projₗ_apply]
    rw [hval] at this; exact one_ne_zero this
  have hSnull : (volume : Measure (𝔼 d)) (S : Set (𝔼 d)) = 0 :=
    Measure.addHaar_submodule volume S hStop
  -- The cone over `N` lies in the kernel.
  have hsub : Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : 𝔼 d) 1 → 𝔼 d) '' N) ⊆ (S : Set (𝔼 d)) := by
    rintro z ⟨r, _, y, ⟨ξ, hξN, rfl⟩, rfl⟩
    have hξ0 : (ξ : 𝔼 d) i = 0 := by
      simpa only [hN, Set.mem_ofPred_eq, not_not] using hξN
    rw [SetLike.mem_coe, hS, LinearMap.mem_ker]
    have : (EuclideanSpace.projₗ (𝕜 := ℝ) i) (r • (ξ : 𝔼 d)) = r * (ξ : 𝔼 d) i := by
      simp [EuclideanSpace.projₗ, PiLp.projₗ_apply]
    rw [this, hξ0, mul_zero]
  -- Hence the cone is null, and so is `toSphere N`.
  have hconeNull : (volume : Measure (𝔼 d))
      (Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : 𝔼 d) 1 → 𝔼 d) '' N)) = 0 :=
    measure_mono_null hsub hSnull
  have htoSphere : (volume : Measure (𝔼 d)).toSphere N = 0 := by
    rw [Measure.toSphere_apply' volume hNmeas, hconeNull, mul_zero]
  -- `sphereMeasure` is a scalar multiple of `toSphere`.
  have hdef : sphereMeasure (𝔼 d)
      = ((volume : Measure (𝔼 d)).toSphere Set.univ)⁻¹ • (volume : Measure (𝔼 d)).toSphere := rfl
  rw [hdef, smul_apply, htoSphere, smul_zero]

end HarmonicMap
