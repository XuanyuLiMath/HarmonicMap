module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Parseval identities in Hilbert spaces and in `L²`

* For an orthogonal family of complete subspaces whose span is dense, the squared norms of the
  orthogonal projections of `x` sum to `‖x‖²`.
* For `f ∈ L²(μ)` (real valued), `‖toLp f‖² = ∫ ‖f‖² dμ`.

General Hilbert-space infrastructure for the spherical-harmonic Parseval identities.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- `‖toLp f‖² = ∫ ‖f‖²` for a real square-integrable function. -/
theorem norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun a ha => ?_)
  simp only [real_inner_self_eq_norm_sq, ha]

/-- Parseval for an orthogonal family of complete subspaces with dense span: the squared norms of
the orthogonal projections sum to `‖x‖²`. -/
theorem hasSum_norm_sq_orthogonalProjectionOnto
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type*} (F : ι → Submodule 𝕜 E) [∀ i, CompleteSpace (F i)]
    (hortho : OrthogonalFamily 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ))
    (htotal : (⨆ i, F i).topologicalClosure = ⊤) (x : E) :
    HasSum (fun i => ‖(F i).orthogonalProjectionOnto x‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  -- `E` is the internal Hilbert sum of the complete, orthogonal, dense family `F`.
  have hV : IsHilbertSum 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal (F := F) hortho htotal.ge
  -- The `i`-th component of the Hilbert-sum isometry is the orthogonal projection onto `F i`.
  have hcomp : ∀ i, hV.linearIsometryEquiv x i = (F i).orthogonalProjectionOnto x := by
    intro i
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.coe_mem _) ?_).symm
    intro w hw
    -- `w` as the Hilbert-sum image of the elementary vector supported at `i`.
    have hsymm : hV.linearIsometryEquiv.symm (lp.single 2 i (⟨w, hw⟩ : F i)) = w := by
      rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single]; rfl
    -- The `lp`-pairing against that elementary vector reproduces `⟪x, w⟫`.
    have hinner : inner 𝕜 (hV.linearIsometryEquiv x) (lp.single 2 i (⟨w, hw⟩ : F i))
        = inner 𝕜 x w := by
      conv_lhs =>
        rw [← LinearIsometryEquiv.apply_symm_apply hV.linearIsometryEquiv
          (lp.single 2 i (⟨w, hw⟩ : F i))]
      rw [LinearIsometryEquiv.inner_map_map, hsymm]
    rw [inner_sub_left, sub_eq_zero, ← hinner, lp.inner_single_right, Submodule.coe_inner]
  -- Parseval on `lp` of the family: `‖·‖²` of the components sums to `‖image‖² = ‖x‖²`.
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by rw [ENNReal.toReal_ofNat]; norm_num
  have hns := lp.hasSum_norm hp (hV.linearIsometryEquiv x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hcomp, LinearIsometryEquiv.norm_map] at hns
  exact hns


/-- Polarized Parseval for an orthogonal family of complete subspaces with dense span:
`⟪x, y⟫ = ∑ᵢ ⟪Πᵢ x, Πᵢ y⟫`. -/
theorem hasSum_inner_orthogonalProjectionOnto
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type*} (F : ι → Submodule 𝕜 E) [∀ i, CompleteSpace (F i)]
    (hortho : OrthogonalFamily 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ))
    (htotal : (⨆ i, F i).topologicalClosure = ⊤) (x y : E) :
    HasSum (fun i => inner 𝕜 ((F i).orthogonalProjectionOnto x) ((F i).orthogonalProjectionOnto y))
      (inner 𝕜 x y) := by
  classical
  -- `E` is the internal Hilbert sum of the complete, orthogonal, dense family `F`.
  have hV : IsHilbertSum 𝕜 (fun i => F i) (fun i => (F i).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal (F := F) hortho htotal.ge
  -- The `i`-th component of the Hilbert-sum isometry is the orthogonal projection onto `F i`
  -- (identical to the diagonal argument, stated for a general vector `z`).
  have hcomp : ∀ (z : E) (i : ι),
      hV.linearIsometryEquiv z i = (F i).orthogonalProjectionOnto z := by
    intro z i
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.coe_mem _) ?_).symm
    intro w hw
    -- `w` as the Hilbert-sum image of the elementary vector supported at `i`.
    have hsymm : hV.linearIsometryEquiv.symm (lp.single 2 i (⟨w, hw⟩ : F i)) = w := by
      rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single]; rfl
    -- The `lp`-pairing against that elementary vector reproduces `⟪z, w⟫`.
    have hinner : inner 𝕜 (hV.linearIsometryEquiv z) (lp.single 2 i (⟨w, hw⟩ : F i))
        = inner 𝕜 z w := by
      conv_lhs =>
        rw [← LinearIsometryEquiv.apply_symm_apply hV.linearIsometryEquiv
          (lp.single 2 i (⟨w, hw⟩ : F i))]
      rw [LinearIsometryEquiv.inner_map_map, hsymm]
    rw [inner_sub_left, sub_eq_zero, ← hinner, lp.inner_single_right, Submodule.coe_inner]
  -- Polarized Parseval on `lp` of the family: the componentwise inner products sum to
  -- `⟪image x, image y⟫ = ⟪x, y⟫`.
  have hns := lp.hasSum_inner (𝕜 := 𝕜) (hV.linearIsometryEquiv x) (hV.linearIsometryEquiv y)
  rw [LinearIsometryEquiv.inner_map_map hV.linearIsometryEquiv x y] at hns
  simp only [hcomp] at hns
  exact hns


/-- The `L²` inner product of two classes is the integral of the product of any a.e.
representatives. -/
theorem inner_eq_integral_of_aeeq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) {f g : α → ℝ} (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) :
    inner ℝ u v = ∫ a, f a * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with a hau hav
  rw [RCLike.inner_apply', conj_trivial, hau, hav]

end HarmonicMap
