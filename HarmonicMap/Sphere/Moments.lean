module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Sphere.Measure
public import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# First and second moments of the normalized sphere measure

`∫ ⟪ξ, a⟫ = 0` and `∫ ⟪ξ, a⟫ ⟪ξ, b⟫ = ⟪a, b⟫ / (d + 1)` on `S^d` (coordinate-free form of
`∫ ξᵢ = 0`, `∫ ξᵢ ξⱼ = δᵢⱼ / (d + 1)`), from the `O(d + 1)`-invariance of `volume.toSphere`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

@[expose] public section

namespace HarmonicMap

/-- The antipodal map on the unit sphere of `E`, packaged as a measurable equivalence.
It is its own inverse (the sphere's negation is involutive) and continuous in both
directions, so it is a measurable self-equivalence of the sphere. -/
private noncomputable def sphereNegEquiv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] :
    sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toEquiv := Function.Involutive.toPerm Neg.neg fun x => neg_neg x
  measurable_toFun := continuous_neg.measurable
  measurable_invFun := continuous_neg.measurable

@[simp] private theorem sphereNegEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ξ : sphere (0 : E) 1) :
    sphereNegEquiv ξ = -ξ := rfl

/-- The Lebesgue (Haar) measure of a finite-dimensional real inner product space is invariant
under the pointwise negation of a set: `volume (-X) = volume X`, obtained from the fact that
negation is a linear isometry and hence measure-preserving. -/
private theorem volume_neg_set {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (X : Set E) :
    (volume : Measure E) (-X) = (volume : Measure E) X := by
  have hmap : Measure.map (LinearIsometryEquiv.neg ℝ (E := E)).toMeasurableEquiv
      (volume : Measure E) = volume := by
    simpa using (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq
  have happ := (LinearIsometryEquiv.neg ℝ (E := E)).toMeasurableEquiv.map_apply (μ := volume) X
  rw [hmap] at happ
  rw [happ]
  rfl

/-- The antipodal map preserves the (unnormalized) surface measure `volume.toSphere`: it is a
measure-preserving self-map of the sphere.  This is the smooth half of the `O(d + 1)`-invariance
specialized to the central symmetry `ξ ↦ -ξ`. -/
private theorem measurePreserving_toSphere_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    MeasurePreserving (sphereNegEquiv : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1)
      ((volume : Measure E).toSphere) ((volume : Measure E).toSphere) := by
  refine ⟨sphereNegEquiv.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply sphereNegEquiv.measurable hs,
      Measure.toSphere_apply' volume (hs.preimage sphereNegEquiv.measurable),
      Measure.toSphere_apply' volume hs]
  congr 1
  have h1 : ((↑) : sphere (0 : E) 1 → E) '' (sphereNegEquiv ⁻¹' s)
      = -(((↑) : sphere (0 : E) 1 → E) '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_neg, sphereNegEquiv_apply]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨-ξ, hξ, by rw [coe_neg_sphere]⟩
    · rintro ⟨ω, hω, hx⟩
      refine ⟨-ω, ?_, ?_⟩
      · rwa [neg_neg]
      · rw [coe_neg_sphere, hx, neg_neg]
  have h2 : Set.Ioo (0 : ℝ) 1 • (-(((↑) : sphere (0 : E) 1 → E) '' s))
      = -(Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) := by
    ext z
    simp only [Set.mem_smul, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨r, hr, -y, hy, by rw [smul_neg]⟩
    · rintro ⟨r, hr, y, hy, hz⟩
      exact ⟨r, hr, -y, by rwa [neg_neg], by rw [smul_neg, hz, neg_neg]⟩
  rw [h1, h2, volume_neg_set]

/-- The integral of an odd function over `S^d` vanishes. -/
theorem sphere_integral_eq_zero_of_odd {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ∀ x, f (-x) = -f x) :
    ∫ ξ, f ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  have hMP : MeasurePreserving
      (sphereNegEquiv : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ᵐ _)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine ⟨sphereNegEquiv.measurable, ?_⟩
    have hdef : sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        = ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹
            • (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := rfl
    rw [hdef, Measure.map_smul _ sphereNegEquiv.measurable.aemeasurable,
        measurePreserving_toSphere_neg.map_eq]
  have key := hMP.integral_comp' (fun ξ => f (ξ : EuclideanSpace ℝ (Fin (d + 1))))
  simp only [sphereNegEquiv_apply, coe_neg_sphere, hf] at key
  rw [integral_neg] at key
  linarith [key]

/-- First sphere moment: `∫_{S^d} ⟪ξ, a⟫ = 0`. -/
theorem sphere_inner_mean_zero (d : ℕ) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
  sphere_integral_eq_zero_of_odd (f := fun x => (⟪x, a⟫ : ℝ)) fun x => inner_neg_left x a

/-- A linear isometry equivalence `R` of `E`, restricted to the unit sphere as a measurable
self-equivalence: `R` preserves the norm, so it maps the unit sphere to itself, and it and its
inverse are continuous, hence measurable. -/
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

/-- The Lebesgue (Haar) measure of a finite-dimensional real inner product space is invariant
under the preimage by a linear isometry: `volume (R ⁻¹' X) = volume X`, since `R` is
measure-preserving. -/
private theorem volume_iso_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (R : E ≃ₗᵢ[ℝ] E) (X : Set E) :
    (volume : Measure E) (R ⁻¹' X) = (volume : Measure E) X := by
  have hmap : Measure.map R.toMeasurableEquiv (volume : Measure E) = volume := by
    simpa using R.measurePreserving.map_eq
  have happ := R.toMeasurableEquiv.map_apply (μ := (volume : Measure E)) X
  rw [hmap] at happ
  exact happ.symm

/-- The surface measure `volume.toSphere` is preserved by any linear isometry equivalence `R`,
restricted to the sphere.  The cone over `R`-preimage of a set is the `R`-preimage of the cone,
and `volume` is `R`-preimage invariant. (Adapted from `LinearIsometryEquiv.map_toSphere` in
TauCetiProject/TauCeti (https://github.com/TauCetiProject/TauCeti) at commit
0cbc0c7478bfe63a61e0380dde483d6e9017c1c2, file
`TauCeti/MeasureTheory/Constructions/HaarToSphere.lean`, Apache-2.0. Authors: The Tau Ceti
contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz.) -/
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

/-- The normalized sphere measure is preserved by any linear isometry equivalence, restricted to
the sphere. -/
private theorem measurePreserving_sphereMeasure_iso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIsoEquiv R) (sphereMeasure E) (sphereMeasure E) := by
  refine ⟨(sphereIsoEquiv R).measurable, ?_⟩
  have hdef : sphereMeasure E
      = ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere := rfl
  rw [hdef, Measure.map_smul _ (sphereIsoEquiv R).measurable.aemeasurable,
      (measurePreserving_toSphere_iso R).map_eq]

/-- The real inner product on `EuclideanSpace` is the sum of coordinatewise products. -/
private theorem inner_eq_sum (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪x, y⟫ = ∑ j, x j * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply', RCLike.conj_to_real]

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

/-- Coordinate transposition: the isometry of `EuclideanSpace` that swaps coordinates `0` and
`k`. -/
private noncomputable def swapCoord (d : ℕ) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 k)

private theorem swapCoord_apply (d : ℕ) (k : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    swapCoord d k x j = x (Equiv.swap 0 k j) := by
  change x ((Equiv.swap (0 : Fin (d + 1)) k).symm j) = x (Equiv.swap 0 k j)
  rw [Equiv.symm_swap]

/-- Continuity of a coordinate projection on `EuclideanSpace`. -/
private theorem continuous_coord (d : ℕ) (i : Fin (d + 1)) :
    Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i := by
  have h : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i)
      = fun x => ⟪(EuclideanSpace.basisFun (Fin (d + 1)) ℝ i :
          EuclideanSpace ℝ (Fin (d + 1))), x⟫ := by
    funext x; rw [EuclideanSpace.basisFun_inner]
  rw [h]; exact continuous_const.inner continuous_id

/-- A continuous real function on the (compact) unit sphere is integrable for the sphere
measure (a probability measure). -/
private theorem integrable_sphere (d : ℕ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) (hf : Continuous f) :
    Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have : IsFiniteMeasureOnCompacts (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace).mp inferInstance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Off-diagonal second coordinate moment vanishes: `∫ ξᵢ ξⱼ = 0` for `i ≠ j`, by the
reflection `ξᵢ ↦ -ξᵢ`. -/
private theorem moment_offdiag (d : ℕ) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) i * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  have hji : j ≠ i := Ne.symm hij
  have hinv := (measurePreserving_sphereMeasure_iso (reflCoord d i)).integral_comp'
    (fun ξ => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j)
  have hL : ∫ ξ, (↑(sphereIsoEquiv (reflCoord d i) ξ) : EuclideanSpace ℝ (Fin (d + 1))) i
        * (↑(sphereIsoEquiv (reflCoord d i) ξ) : EuclideanSpace ℝ (Fin (d + 1))) j
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) i * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [sphereIsoEquiv_coe]
    rw [reflCoord_self, reflCoord_other d i (ξ : EuclideanSpace ℝ (Fin (d + 1))) hji]; ring
  rw [hL] at hinv
  linarith [hinv]

/-- All diagonal second coordinate moments agree: `∫ ξₖ² = ∫ ξ₀²`, by the transposition of
coordinates `0` and `k`. -/
private theorem moment_diag (d : ℕ) (k : Fin (d + 1)) :
    ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0 * (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hinv := (measurePreserving_sphereMeasure_iso (swapCoord d k)).integral_comp'
    (fun ξ => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k)
  simp only [sphereIsoEquiv_coe, swapCoord_apply, Equiv.swap_apply_right] at hinv
  exact hinv.symm

/-- The trace of the second moment matrix is `1`: `∑ₖ ∫ ξₖ² = ∫ ‖ξ‖² = ∫ 1 = 1`. -/
private theorem moment_trace (d : ℕ) :
    ∑ k, ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 := by
  have hint : ∀ k : Fin (d + 1), Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun k => integrable_sphere d _
    (((continuous_coord d k).comp continuous_subtype_val).mul
      ((continuous_coord d k).comp continuous_subtype_val))
  rw [← integral_finsetSum Finset.univ fun k _ => hint k]
  have hpt : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ∑ k, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k)
      = fun _ => (1 : ℝ) := by
    funext ξ
    have hn : ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by
      rw [← mem_sphere_zero_iff_norm]; exact ξ.2
    have hsq : ∑ k, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k
        = ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hsq, hn]; norm_num
  rw [hpt, integral_const]
  simp

/-- The on-diagonal second coordinate moment: `∫ ξₖ² = 1 / (d + 1)`. -/
private theorem moment_diag_val (d : ℕ) (k : Fin (d + 1)) :
    ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 / ((d : ℝ) + 1) := by
  have htrace := moment_trace d
  rw [Finset.sum_congr rfl fun k _ => moment_diag d k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htrace
  have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have h0 : ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0 * (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 / ((d : ℝ) + 1) := by
    rw [eq_div_iff hne]; push_cast at htrace; linear_combination htrace
  rw [moment_diag d k, h0]

/-- The mixed first-coordinate inner moment: `∫ ξᵢ ⟪ξ, b⟫ = bᵢ / (d + 1)`. -/
private theorem sphere_coord_inner (d : ℕ) (i : Fin (d + 1))
    (b : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) i * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = b i / ((d : ℝ) + 1) := by
  have hexp : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) i * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
        = ∑ j, b j * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i
            * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j) := by
    intro ξ
    rw [inner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hint : ∀ j : Fin (d + 1), Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        b j * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun j => integrable_sphere d _
    (continuous_const.mul (((continuous_coord d i).comp continuous_subtype_val).mul
      ((continuous_coord d j).comp continuous_subtype_val)))
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_finsetSum Finset.univ fun j _ => hint j]
  have hterm : ∀ j : Fin (d + 1), ∫ ξ, b j * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i
      * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j)
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = b j * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) i
        * (ξ : EuclideanSpace ℝ (Fin (d + 1))) j
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun j => integral_const_mul (b j) _
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_eq_single i]
  · rw [moment_diag_val d i]; ring
  · intro j _ hji; rw [moment_offdiag d (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Second sphere moment: `∫_{S^d} ⟪ξ, a⟫ ⟪ξ, b⟫ = ⟪a, b⟫ / (d + 1)`. -/
theorem sphere_inner_moment (d : ℕ) (a b : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪a, b⟫ / ((d : ℝ) + 1) := by
  have hexp : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
        = ∑ i, a i * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫) := by
    intro ξ
    rw [inner_eq_sum (x := (ξ : EuclideanSpace ℝ (Fin (d + 1)))) (y := a), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hint : ∀ i : Fin (d + 1), Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        a i * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i => integrable_sphere d _
    (continuous_const.mul (((continuous_coord d i).comp continuous_subtype_val).mul
      (continuous_subtype_val.inner continuous_const)))
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_finsetSum Finset.univ fun i _ => hint i]
  have hterm : ∀ i : Fin (d + 1), ∫ ξ, a i * ((ξ : EuclideanSpace ℝ (Fin (d + 1))) i
      * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫)
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = a i * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) i
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integral_const_mul (a i) _
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [sphere_coord_inner]
  rw [inner_eq_sum (x := a) (y := b), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

end HarmonicMap
