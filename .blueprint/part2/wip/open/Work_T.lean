module

public import P2.DirStep
public import P2.VectorArrays

/-!
# Tensor-step representation and linearity (Group T, part 1)
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d k : ℕ}

/-- The `p`-coordinate of `a ∧ b`. -/
theorem bivector_apply (a b : 𝔼 k) (p : Fin (k + 1) × Fin (k + 1)) :
    bivector a b p = (a p.1 * b p.2 - a p.2 * b p.1) / √2 := rfl

/-- `(V ξ)_β = ⟨ξ, Vᵗ ε_β⟩`. -/
theorem clm_apply_eq_inner_adjoint (V : (𝔼 d) →L[ℝ] 𝔼 k) (ξ : 𝔼 d) (β : Fin (k + 1)) :
    (V ξ) β = ⟪ξ, V.adjoint (EuclideanSpace.single β 1)⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]; simp

/-- **T1 (wedge part).** `Π_m((g ∧ V)_p) = wedgeStep m V G p`. -/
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

/-- **T1 (contract part).** `Π_m(V · g) = contractStep m V G`. -/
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

/-! ### T6 linearity -/

theorem tensorStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) :
    tensorStep m V (fun γ => G γ + G' γ) β α = tensorStep m V G β α + tensorStep m V G' β α := by
  simp only [tensorStep, map_add]

theorem tensorStep_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (c : ℝ) (G : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) :
    tensorStep m V (fun γ => c • G γ) β α = c • tensorStep m V G β α := by
  show dirStep d m (V.adjoint (EuclideanSpace.single β 1)) (c • G α)
    = c • dirStep d m (V.adjoint (EuclideanSpace.single β 1)) (G α)
  rw [map_smul]

theorem wedgeStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) :
    wedgeStep m V (fun γ => G γ + G' γ) p = wedgeStep m V G p + wedgeStep m V G' p := by
  simp only [wedgeStep, tensorStep_add]; module

theorem wedgeStep_smul (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (c : ℝ) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) :
    wedgeStep m V (fun γ => c • G γ) p = c • wedgeStep m V G p := by
  simp only [wedgeStep, tensorStep_smul]; module

theorem contractStep_add (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d) :
    contractStep m V (fun γ => G γ + G' γ) = contractStep m V G + contractStep m V G' := by
  simp only [contractStep, tensorStep_add, Finset.sum_add_distrib]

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

end HarmonicMap
