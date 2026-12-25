module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Sphere.Isometry
public import HarmonicMap.Sphere.Measure

/-!
# First and second moments of the normalized sphere measure

`∫ ⟪ξ, a⟫ = 0` and `∫ ⟪ξ, a⟫ ⟪ξ, b⟫ = ⟪a, b⟫ / (d + 1)` on `S^d` (coordinate-free form of
`∫ ξᵢ = 0`, `∫ ξᵢ ξⱼ = δᵢⱼ / (d + 1)`), from the `O(d + 1)`-invariance of `volume.toSphere`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

@[expose] public section

namespace HarmonicMap

/-- The integral of an odd function over the sphere vanishes. -/
theorem sphere_integral_eq_zero_of_odd {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ∀ x, f (-x) = -f x) :
    ∫ ξ, f ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
  sphere_integral_eq_zero_of_odd' hf
/-- First sphere moment: `∫_{S^d} ⟪ξ, a⟫ = 0`. -/
theorem sphere_inner_mean_zero (d : ℕ) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
  sphere_integral_eq_zero_of_odd (f := fun x => (⟪x, a⟫ : ℝ)) fun x => inner_neg_left x a

/-- The real inner product on `EuclideanSpace` is the sum of coordinatewise products. -/
private theorem inner_eq_sum (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪x, y⟫ = ∑ j, x j * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply', RCLike.conj_to_real]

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
  refine sphere_integral_eq_zero_of_flip i (f := fun x => x i * x j) fun x y hi hl => ?_
  simp only
  rw [hi, hl j hji]; ring

/-- All diagonal second coordinate moments agree: `∫ ξₖ² = ∫ ξ₀²`, by the transposition of
coordinates `0` and `k`. -/
private theorem moment_diag (d : ℕ) (k : Fin (d + 1)) :
    ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) k * (ξ : EuclideanSpace ℝ (Fin (d + 1))) k
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0 * (ξ : EuclideanSpace ℝ (Fin (d + 1))) 0
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hinv := sphere_integral_comp_isometry (swapCoord d k) fun x => x k * x k
  simp only [swapCoord_apply, Equiv.swap_apply_right] at hinv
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
