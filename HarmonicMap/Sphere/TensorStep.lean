module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Sphere.VectorArrays
public import HarmonicMap.Analysis.L2Parseval

/-!
# The tensor-step array of a linear map and a family of classes

`main.tex` II.B.3. For a linear map `V : ℝ^{d+1} → ℝ^{k+1}` and a family `G = (G_α)` of scalar
classes in `L²(S^d)`, this file packages the array `t^m_{βα} = Π_m(V_β G_α)` (`tensorStep`), its
contraction `Π_m(V · G)` (`contractStep`) and its exterior part `Π_m((G ∧ V)_p)` (`wedgeStep`),
proves their representation in terms of the differential of a link, their linearity, the
weighted square integral, the three ladder identities of the array, the source form and
the vector ladder of the contraction, and the cross pairing of two arrays of neighbouring
degrees.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d k : ℕ}

/-! ### Representation of the array -/

/-- The `p`-coordinate of `a ∧ b`. -/
theorem bivector_apply (a b : 𝔼 k) (p : Fin (k + 1) × Fin (k + 1)) :
    bivector a b p = (a p.1 * b p.2 - a p.2 * b p.1) / √2 := rfl

/-- `(V ξ)_β = ⟨ξ, Vᵗ ε_β⟩`. -/
theorem clm_apply_eq_inner_adjoint (V : (𝔼 d) →L[ℝ] 𝔼 k) (ξ : 𝔼 d) (β : Fin (k + 1)) :
    (V ξ) β = ⟪ξ, V.adjoint (EuclideanSpace.single β 1)⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]; simp

/-- `Π_m((g ∧ V)_p) = wedgeStep m V G p`. -/
theorem harmonicProj_bivector (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k)
    {g : sphere (0 : 𝔼 d) 1 → 𝔼 k} {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, (fun ξ => g ξ α) =ᵐ[sphereMeasure (𝔼 d)] G α) (p : Fin (k + 1) × Fin (k + 1)) :
    harmonicProj d m (fun ξ => bivector (g ξ) (V ξ) p) = wedgeStep m V G p := by
  have hae : (fun ξ : sphere (0 : 𝔼 d) 1 => bivector (g ξ) (V ξ) p)
      =ᵐ[sphereMeasure (𝔼 d)]
        ((√2)⁻¹ • (sphereMul d (V.adjoint (EuclideanSpace.single p.2 1)) (G p.1)
          - sphereMul d (V.adjoint (EuclideanSpace.single p.1 1)) (G p.2)) : 𝓛 d) := by
    filter_upwards [Lp.coeFn_smul (√2)⁻¹
        (sphereMul d (V.adjoint (EuclideanSpace.single p.2 1)) (G p.1)
          - sphereMul d (V.adjoint (EuclideanSpace.single p.1 1)) (G p.2)),
      Lp.coeFn_sub (sphereMul d (V.adjoint (EuclideanSpace.single p.2 1)) (G p.1))
        (sphereMul d (V.adjoint (EuclideanSpace.single p.1 1)) (G p.2)),
      coeFn_sphereMul d (V.adjoint (EuclideanSpace.single p.2 1)) (G p.1),
      coeFn_sphereMul d (V.adjoint (EuclideanSpace.single p.1 1)) (G p.2),
      hG p.1, hG p.2] with ξ hsm hsub hc1 hc2 hg1 hg2
    simp only [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hc1, hc2, smul_eq_mul,
      bivector_apply, clm_apply_eq_inner_adjoint, hg1, hg2]
    ring
  rw [harmonicProj_of_ae_eq hae, map_smul, map_sub]
  rfl

/-- `Π_m(V · g) = contractStep m V G`. -/
theorem harmonicProj_contract (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k)
    {g : sphere (0 : 𝔼 d) 1 → 𝔼 k} {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, (fun ξ => g ξ α) =ᵐ[sphereMeasure (𝔼 d)] G α) :
    harmonicProj d m (fun ξ => ⟪V ξ, g ξ⟫) = contractStep m V G := by
  have hae : (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪V ξ, g ξ⟫ : ℝ))
      =ᵐ[sphereMeasure (𝔼 d)]
        (∑ α, sphereMul d (V.adjoint (EuclideanSpace.single α 1)) (G α) : 𝓛 d) := by
    have h1 := Lp.coeFn_finsetSum Finset.univ fun α =>
      sphereMul d (V.adjoint (EuclideanSpace.single α 1)) (G α)
    have h2 : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ α,
        sphereMul d (V.adjoint (EuclideanSpace.single α 1)) (G α) ξ
          = ⟪(ξ : 𝔼 d), V.adjoint (EuclideanSpace.single α 1)⟫ * g ξ α :=
      ae_all_iff.mpr fun α => by
        filter_upwards [coeFn_sphereMul d (V.adjoint (EuclideanSpace.single α 1)) (G α), hG α]
          with ξ hc hg
        rw [hc, hg]
    filter_upwards [h1, h2] with ξ h3 h4
    rw [h3, Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RCLike.inner_apply, conj_trivial, clm_apply_eq_inner_adjoint, h4 α]; ring
  rw [harmonicProj_of_ae_eq hae, map_sum, contractStep]
  exact Finset.sum_congr rfl fun α _ => by
    rw [tensorStep, dirStep, ContinuousLinearMap.comp_apply]

/-! ### Linearity -/

/-- The array is additive in the family. -/
theorem tensorStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) :
    tensorStep m V (fun γ => G γ + G' γ) β α = tensorStep m V G β α + tensorStep m V G' β α := by
  simp only [tensorStep, map_add]

/-- The array is homogeneous in the family. -/
theorem tensorStep_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (c : ℝ) (G : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) :
    tensorStep m V (fun γ => c • G γ) β α = c • tensorStep m V G β α := by
  simp only [tensorStep]; rw [map_smul]

/-- The exterior part is additive in the family. -/
theorem wedgeStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) :
    wedgeStep m V (fun γ => G γ + G' γ) p = wedgeStep m V G p + wedgeStep m V G' p := by
  simp only [wedgeStep, tensorStep_add]; module

/-- The exterior part is homogeneous in the family. -/
theorem wedgeStep_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (c : ℝ) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) :
    wedgeStep m V (fun γ => c • G γ) p = c • wedgeStep m V G p := by
  simp only [wedgeStep, tensorStep_smul]; module

/-- The contraction is additive in the family. -/
theorem contractStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d) :
    contractStep m V (fun γ => G γ + G' γ) = contractStep m V G + contractStep m V G' := by
  simp only [contractStep, tensorStep_add, Finset.sum_add_distrib]

/-- The contraction is homogeneous in the family. -/
theorem contractStep_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (c : ℝ) (G : Fin (k + 1) → 𝓛 d) :
    contractStep m V (fun γ => c • G γ) = c • contractStep m V G := by
  simp only [contractStep, tensorStep_smul, Finset.smul_sum]

/-- Linearity of the wedge array in the linear map `V`. -/
theorem wedgeStep_smul_clm (m : ℕ) (c : ℝ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) :
    wedgeStep m (c • V) G p = c • wedgeStep m V G p := by
  have hadj : ∀ β : Fin (k + 1), ((c • V).adjoint) (EuclideanSpace.single β 1)
      = c • (V.adjoint (EuclideanSpace.single β 1)) := fun β => by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, smul_apply,
      real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  have hdir : ∀ (a : 𝔼 d) (φ : 𝓛 d), dirStep d m (c • a) φ = c • dirStep d m a φ := fun a φ => by
    rw [dirStep, dirStep, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sphereMul_smul, map_smul]
  have hv : ∀ β α : Fin (k + 1), tensorStep m (c • V) G β α = c • tensorStep m V G β α :=
    fun β α => by simp only [tensorStep]; rw [hadj β, hdir]
  simp only [wedgeStep, hv]
  module

/-! ### The weighted square integral -/

/-- Integrability of a product of two `L²` classes. -/
theorem integrable_coeFn_mul (φ ψ : 𝓛 d) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => φ ξ * ψ ξ) (sphereMeasure (𝔼 d)) :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) φ ψ).congr
    (Filter.Eventually.of_forall fun ξ => by simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- The weighted square integral over the frame directions. -/
theorem integral_normSq_clm_mul (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d) :
    (∫ ξ, ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ ∂(sphereMeasure (𝔼 d))
        = ∑ β, ∑ α, ⟪sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α),
          sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α)⟫)
      ∧ Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ)
          (sphereMeasure (𝔼 d))
      ∧ (∫ ξ, ∑ α, G α ξ * G' α ξ ∂(sphereMeasure (𝔼 d)) = ∑ α, ⟪G α, G' α⟫) := by
  have hprod : ∀ β α, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α) ξ
        * sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α) ξ) (sphereMeasure (𝔼 d)) :=
    fun β α => integrable_coeFn_mul _ _
  have hco : ∀ (H : Fin (k + 1) → 𝓛 d), ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ (β α : Fin (k + 1)),
      sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (H α) ξ
        = ⟪(ξ : 𝔼 d), V.adjoint (EuclideanSpace.single β 1)⟫ * H α ξ := fun H => by
    rw [ae_all_iff]; intro β; rw [ae_all_iff]; intro α
    filter_upwards [coeFn_sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (H α)] with ξ h
    exact h
  have hpt : (fun ξ : sphere (0 : 𝔼 d) 1 => ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ)
      =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ∑ β, ∑ α,
        sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α) ξ
          * sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α) ξ := by
    filter_upwards [hco G, hco G'] with ξ hξ hξ'
    have hnorm : ‖(V ξ : 𝔼 k)‖ ^ 2
        = ∑ β, ⟪(ξ : 𝔼 d), V.adjoint (EuclideanSpace.single β 1)⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [clm_apply_eq_inner_adjoint, Real.norm_eq_abs, sq_abs]
    simp only [hξ, hξ']
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_congr_ae hpt,
      integral_finsetSum _ fun β _ => integrable_finsetSum _ fun α _ => hprod β α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_finsetSum _ fun α _ => hprod β α]
    exact Finset.sum_congr rfl fun α _ =>
      (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm
  · exact (integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun α _ => hprod β α).congr
      hpt.symm
  · rw [integral_finsetSum _ fun α _ => integrable_coeFn_mul (G α) (G' α)]
    exact Finset.sum_congr rfl fun α _ =>
      (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

/-! ### The array ladder identities -/

/-- The ladder identity for the array norms. -/
theorem tensorStep_ladder (l : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, G α ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 3) * ∑ β, ∑ α, ‖tensorStep (l + 2) V G β α‖ ^ 2
      = (∑ β, ‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2) * (∑ α, ‖G α‖ ^ 2)
        + (2 * (l : ℝ) + d - 1) * ∑ β, ∑ α, ‖tensorStep l V G β α‖ ^ 2 := by
  simp only [tensorStep]
  have hb : ∀ β α, (2 * (l : ℝ) + d + 3)
        * ‖dirStep d (l + 2) (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2
      = ‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2 * ‖G α‖ ^ 2
        + (2 * (l : ℝ) + d - 1)
          * ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 :=
    fun β α => (sphereMul_eq_dirStep_add (V.adjoint (EuclideanSpace.single β 1)) (hG α)).2
  have expand : ∀ β, (2 * (l : ℝ) + d + 3)
        * ∑ α, ‖dirStep d (l + 2) (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2
      = ‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2 * (∑ α, ‖G α‖ ^ 2)
        + (2 * (l : ℝ) + d - 1)
          * ∑ α, ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 := fun β => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => hb β α
  calc (2 * (l : ℝ) + d + 3)
        * ∑ β, ∑ α, ‖dirStep d (l + 2) (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2
      = ∑ β, (2 * (l : ℝ) + d + 3)
          * ∑ α, ‖dirStep d (l + 2) (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 :=
        Finset.mul_sum _ _ _
    _ = ∑ β, (‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2 * (∑ α, ‖G α‖ ^ 2)
          + (2 * (l : ℝ) + d - 1)
            * ∑ α, ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2) :=
        Finset.sum_congr rfl fun β _ => expand β
    _ = (∑ β, ‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2 * (∑ α, ‖G α‖ ^ 2))
          + ∑ β, (2 * (l : ℝ) + d - 1)
            * ∑ α, ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 :=
        Finset.sum_add_distrib
    _ = (∑ β, ‖V.adjoint (EuclideanSpace.single β 1)‖ ^ 2) * (∑ α, ‖G α‖ ^ 2)
          + (2 * (l : ℝ) + d - 1)
            * ∑ β, ∑ α, ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 := by
        refine congr_arg₂ (· + ·) ?_ ?_
        · exact (Finset.sum_mul _ _ _).symm
        · exact (Finset.mul_sum _ _ _).symm

/-- The two array norms add to the mass of the full product. -/
theorem tensorStep_add_eq (l : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, G α ∈ sphericalHarmonic d (l + 1)) :
    (∑ β, ∑ α, ‖tensorStep (l + 2) V G β α‖ ^ 2) + ∑ β, ∑ α, ‖tensorStep l V G β α‖ ^ 2
      = ∑ β, ∑ α, ‖sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 := by
  simp only [tensorStep]
  have hbii : ∀ β α,
      ‖dirStep d (l + 2) (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2
        + ‖dirStep d l (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2
      = ‖sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α)‖ ^ 2 := fun β α => by
    have h := inner_sphereMul_dirStep (V.adjoint (EuclideanSpace.single β 1))
      (V.adjoint (EuclideanSpace.single β 1)) (hG α) (hG α)
    simp only [real_inner_self_eq_norm_sq] at h
    linarith [h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => hbii β α

/-- The coordinates commute: the contraction norms equal the transpose pairings. -/
theorem contractStep_normSq_add (l : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, G α ∈ sphericalHarmonic d (l + 1)) :
    ‖contractStep (l + 2) V G‖ ^ 2 + ‖contractStep l V G‖ ^ 2
      = (∑ β, ∑ α, ⟪tensorStep (l + 2) V G β α, tensorStep (l + 2) V G α β⟫)
        + ∑ β, ∑ α, ⟪tensorStep l V G β α, tensorStep l V G α β⟫ := by
  have hc : ∀ m, ‖contractStep m V G‖ ^ 2
      = ∑ α, ∑ β, ⟪tensorStep m V G α α, tensorStep m V G β β⟫ := fun m => by
    rw [contractStep, ← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun α _ => by rw [inner_sum]
  have hpair : ∀ α β,
      ⟪tensorStep (l + 2) V G α α, tensorStep (l + 2) V G β β⟫
          + ⟪tensorStep l V G α α, tensorStep l V G β β⟫
      = ⟪tensorStep (l + 2) V G β α, tensorStep (l + 2) V G α β⟫
          + ⟪tensorStep l V G β α, tensorStep l V G α β⟫ := fun α β => by
    have h1 := inner_sphereMul_dirStep (V.adjoint (EuclideanSpace.single α 1))
      (V.adjoint (EuclideanSpace.single β 1)) (hG α) (hG β)
    have h2 := inner_sphereMul_dirStep (V.adjoint (EuclideanSpace.single β 1))
      (V.adjoint (EuclideanSpace.single α 1)) (hG α) (hG β)
    have hcomm := inner_sphereMul_comm (V.adjoint (EuclideanSpace.single α 1))
      (V.adjoint (EuclideanSpace.single β 1)) (G α) (G β)
    simp only [tensorStep]
    rw [← h1, hcomm, h2]
  rw [hc (l + 2), hc l, ← Finset.sum_add_distrib]
  have step : ∀ α, (∑ β, ⟪tensorStep (l + 2) V G α α, tensorStep (l + 2) V G β β⟫)
        + ∑ β, ⟪tensorStep l V G α α, tensorStep l V G β β⟫
      = (∑ β, ⟪tensorStep (l + 2) V G β α, tensorStep (l + 2) V G α β⟫)
        + ∑ β, ⟪tensorStep l V G β α, tensorStep l V G α β⟫ := fun α => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => hpair α β
  rw [Finset.sum_congr rfl fun α _ => step α, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (f := fun α β => ⟪tensorStep l V G β α, tensorStep l V G α β⟫)]

/-! ### Source form and vector ladder of the contraction -/

/-- Bilinearity of the inner product in two finite linear combinations (abstract). -/
private theorem inner_sum_smul_sum_smul {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] {ι : Type*} [Fintype ι] (c e : ι → ℝ) (x y : ι → 𝓗) :
    ⟪∑ α, c α • x α, ∑ α', e α' • y α'⟫ = ∑ α, ∑ α', c α * e α' * ⟪x α, y α'⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α' _ => by rw [real_inner_smul_right]; ring

/-- The directional step expands over the coordinate frame. -/
private theorem dirStep_adjoint_expand (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) :
    dirStep d m (V.adjoint (EuclideanSpace.single β 1)) (G α)
      = ∑ i, (V (EuclideanSpace.single i 1)) β • degreeStep d m i (G α) := by
  rw [dirStep_eq_sum (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, dirStep_single, ← clm_apply_eq_inner_adjoint]

/-- A coordinate step of a frame combination expands. -/
private theorem degreeStep_sum_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (a i : Fin (d + 1)) :
    degreeStep d m a (∑ α, (V (EuclideanSpace.single i 1)) α • G α)
      = ∑ α, (V (EuclideanSpace.single i 1)) α • degreeStep d m a (G α) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => map_smul _ _ _

/-- Distributing a constant over a double sum of differences (abstract reals). -/
private theorem mul_sum2_sub {A : Type*} [Fintype A] (c : ℝ) (f g : A → A → ℝ) :
    (∑ i, ∑ b, c * (f i b - g i b)) = c * ((∑ i, ∑ b, f i b) - ∑ i, ∑ b, g i b) := by
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

/-- Reorder a quadruple sum. -/
private theorem sum4_reorder {A B : Type*} [Fintype A] [Fintype B] (F : A → A → B → B → ℝ) :
    (∑ i, ∑ b, ∑ α, ∑ α', F i b α α') = ∑ α, ∑ α', ∑ b, ∑ i, F i b α α' := by
  calc (∑ i, ∑ b, ∑ α, ∑ α', F i b α α')
      = ∑ i, ∑ α, ∑ b, ∑ α', F i b α α' := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    _ = ∑ i, ∑ α, ∑ α', ∑ b, F i b α α' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ α, ∑ i, ∑ α', ∑ b, F i b α α' := by rw [Finset.sum_comm]
    _ = ∑ α, ∑ α', ∑ i, ∑ b, F i b α α' := by
        refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.sum_comm]
    _ = ∑ α, ∑ α', ∑ b, ∑ i, F i b α α' := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
        rw [Finset.sum_comm]

/-- The contraction is a frame sum of coordinate steps. -/
theorem contractStep_eq_sum_degreeStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d) :
    contractStep m V G
      = ∑ a, degreeStep d m a (∑ α, (V (EuclideanSpace.single a 1)) α • G α) := by
  calc contractStep m V G
      = ∑ α, dirStep d m (V.adjoint (EuclideanSpace.single α 1)) (G α) := rfl
    _ = ∑ α, ∑ a, (V (EuclideanSpace.single a 1)) α • degreeStep d m a (G α) :=
        Finset.sum_congr rfl fun α _ => dirStep_adjoint_expand m V G α α
    _ = ∑ a, ∑ α, (V (EuclideanSpace.single a 1)) α • degreeStep d m a (G α) := Finset.sum_comm
    _ = ∑ a, degreeStep d m a (∑ α, (V (EuclideanSpace.single a 1)) α • G α) :=
        Finset.sum_congr rfl fun a _ => (degreeStep_sum_smul m V G a a).symm

/-- The transpose pairing of the array equals that of the source frame. -/
theorem tensorStep_transpose_eq (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d) :
    (∑ β, ∑ α, ⟪tensorStep m V G β α, tensorStep m V G α β⟫)
      = ∑ i, ∑ b, ⟪degreeStep d m b (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
          degreeStep d m i (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫ := by
  have hX : ∀ β α, ⟪tensorStep m V G β α, tensorStep m V G α β⟫
      = ∑ i, ∑ b, (V (EuclideanSpace.single i 1)) β * (V (EuclideanSpace.single b 1)) α
          * ⟪degreeStep d m i (G α), degreeStep d m b (G β)⟫ := fun β α => by
    simp only [tensorStep]
    rw [dirStep_adjoint_expand m V G β α, dirStep_adjoint_expand m V G α β,
      inner_sum_smul_sum_smul]
  have hY : ∀ i b, ⟪degreeStep d m b (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
        degreeStep d m i (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫
      = ∑ α, ∑ α', (V (EuclideanSpace.single i 1)) α * (V (EuclideanSpace.single b 1)) α'
          * ⟪degreeStep d m b (G α), degreeStep d m i (G α')⟫ := fun i b => by
    rw [degreeStep_sum_smul m V G b i, degreeStep_sum_smul m V G i b, inner_sum_smul_sum_smul]
  rw [Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => hX β α,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => hY i b]
  rw [Finset.sum_comm]
  conv_rhs => rw [sum4_reorder]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b_ _ =>
    Finset.sum_congr rfl fun c_ _ => Finset.sum_congr rfl fun e_ _ => ?_
  exact congr_arg₂ (· * ·)
    (mul_comm ((V (EuclideanSpace.single c_ 1)) b_) ((V (EuclideanSpace.single e_ 1)) a)) rfl

/-- The ladder identity for the contractions on degree `l + 1`. -/
theorem contractStep_vector_ladder (l : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) {G : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, G α ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1)
        * (‖contractStep l V G‖ ^ 2 - ∑ β, ∑ α, ⟪tensorStep l V G β α, tensorStep l V G α β⟫)
      = (∑ a, ‖∑ α, (V (EuclideanSpace.single a 1)) α • G α‖ ^ 2)
        + (2 * (l : ℝ) + d - 1) * ‖contractStep l V G‖ ^ 2
        - (2 * (l : ℝ) + d + 3) * ‖contractStep (l + 2) V G‖ ^ 2 := by
  have hφmem : ∀ i, (∑ α, (V (EuclideanSpace.single i 1)) α • G α) ∈ sphericalHarmonic d (l + 1) :=
    fun i => Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (hG α)
  have hvl := vector_ladder (d := d) l hφmem
  have hc1 : (∑ i, degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α))
      = contractStep l V G := (contractStep_eq_sum_degreeStep l V G).symm
  have hc2 : (∑ i, degreeStep d (l + 2) i (∑ α, (V (EuclideanSpace.single i 1)) α • G α))
      = contractStep (l + 2) V G := (contractStep_eq_sum_degreeStep (l + 2) V G).symm
  have e1 : (∑ i, ∑ b, ⟪degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
        degreeStep d l b (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫)
      = ⟪∑ i, degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
          ∑ b, degreeStep d l b (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_; rw [inner_sum]
  have hAeq : (∑ i, ∑ b, ⟪degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
        degreeStep d l b (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫)
      = ‖contractStep l V G‖ ^ 2 :=
    e1.trans ((congrArg₂ (fun x y : 𝓛 d => (⟪x, y⟫ : ℝ)) hc1 hc1).trans
      (real_inner_self_eq_norm_sq _))
  have hBeq : (∑ i, ∑ b, ⟪degreeStep d l b (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
        degreeStep d l i (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫)
      = ∑ β, ∑ α, ⟪tensorStep l V G β α, tensorStep l V G α β⟫ :=
    (tensorStep_transpose_eq l V G).symm
  calc (2 * (l : ℝ) + d + 1)
        * (‖contractStep l V G‖ ^ 2 - ∑ β, ∑ α, ⟪tensorStep l V G β α, tensorStep l V G α β⟫)
      = ∑ i, ∑ b, (2 * (l : ℝ) + d + 1)
          * (⟪degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
                degreeStep d l b (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫
            - ⟪degreeStep d l b (∑ α, (V (EuclideanSpace.single i 1)) α • G α),
                degreeStep d l i (∑ α, (V (EuclideanSpace.single b 1)) α • G α)⟫) := by
        rw [← hAeq, ← hBeq]; exact (mul_sum2_sub _ _ _).symm
    _ = (∑ i, ‖∑ α, (V (EuclideanSpace.single i 1)) α • G α‖ ^ 2)
          + (2 * (l : ℝ) + d - 1)
            * ‖∑ i, degreeStep d l i (∑ α, (V (EuclideanSpace.single i 1)) α • G α)‖ ^ 2
          - (2 * (l : ℝ) + d + 3)
            * ‖∑ i, degreeStep d (l + 2) i (∑ α, (V (EuclideanSpace.single i 1)) α • G α)‖ ^ 2 :=
        hvl
    _ = (∑ a, ‖∑ α, (V (EuclideanSpace.single a 1)) α • G α‖ ^ 2)
          + (2 * (l : ℝ) + d - 1) * ‖contractStep l V G‖ ^ 2
          - (2 * (l : ℝ) + d + 3) * ‖contractStep (l + 2) V G‖ ^ 2 := by
        rw [hc1, hc2]

/-! ### The cross pairing of two arrays of neighbouring degrees -/

/-- The cross pairing of degree `l` and degree `l + 2` arrays splits into the wedge and
the contraction parts. -/
theorem tensorStep_cross (l : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) {G G' : Fin (k + 1) → 𝓛 d}
    (hG : ∀ α, G α ∈ sphericalHarmonic d l) (hG' : ∀ α, G' α ∈ sphericalHarmonic d (l + 2)) :
    (∑ β, ∑ α, ⟪tensorStep (l + 1) V G β α, tensorStep (l + 1) V G' β α⟫)
      = (∑ p, ⟪wedgeStep (l + 1) V G p, wedgeStep (l + 1) V G' p⟫)
        + ⟪contractStep (l + 1) V G, contractStep (l + 1) V G'⟫ := by
  have hcomm : ∀ α β, ⟪tensorStep (l + 1) V G α α, tensorStep (l + 1) V G' β β⟫
      = ⟪tensorStep (l + 1) V G β α, tensorStep (l + 1) V G' α β⟫ := fun α β => by
    simp only [tensorStep]
    rw [inner_dirStep_cross (V.adjoint (EuclideanSpace.single α 1))
        (V.adjoint (EuclideanSpace.single β 1)) (hG α) (hG' β),
      inner_sphereMul_comm,
      ← inner_dirStep_cross (V.adjoint (EuclideanSpace.single β 1))
        (V.adjoint (EuclideanSpace.single α 1)) (hG α) (hG' β)]
  have hcontract : ⟪contractStep (l + 1) V G, contractStep (l + 1) V G'⟫
      = ∑ β, ∑ α, ⟪tensorStep (l + 1) V G β α, tensorStep (l + 1) V G' α β⟫ := by
    rw [show ⟪contractStep (l + 1) V G, contractStep (l + 1) V G'⟫
        = ∑ α, ∑ β, ⟪tensorStep (l + 1) V G α α, tensorStep (l + 1) V G' β β⟫ from by
          rw [contractStep, contractStep, sum_inner]
          exact Finset.sum_congr rfl fun α _ => by rw [inner_sum],
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hcomm α β, Finset.sum_comm]
  have hwedge : (∑ p, ⟪wedgeStep (l + 1) V G p, wedgeStep (l + 1) V G' p⟫)
      = (∑ β, ∑ α, ⟪tensorStep (l + 1) V G β α, tensorStep (l + 1) V G' β α⟫)
        - ∑ β, ∑ α, ⟪tensorStep (l + 1) V G β α, tensorStep (l + 1) V G' α β⟫ := by
    simp only [wedgeStep]
    exact sum_inner_wedge (fun β α => tensorStep (l + 1) V G β α)
      (fun β α => tensorStep (l + 1) V G' β α)
  rw [hwedge, hcontract, sub_add_cancel]

end HarmonicMap
