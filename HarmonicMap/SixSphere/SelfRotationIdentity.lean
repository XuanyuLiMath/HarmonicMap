module

public import HarmonicMap.SixSphere.SelfRotationBand
public import HarmonicMap.SixSphere.SpectralInputs

/-!
# The rotation identity in III.1.18

Pair the harmonic map equation with two target directions and multiply by
two source coordinates. Subtracting the resulting sums cancels equal degrees
and leaves the eigenvalue gap `λ_{j+2} - λ_j = 4j + 14` of (NE).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

private theorem rotation_laplacian {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (c : 𝔼) (ξ : sphere (0 : 𝔼) 1) :
    -Δ (homExt fun x => ⟪u x, c⟫) (ξ : 𝔼) = gradNormSq (homExt u) ξ * ⟪u ξ, c⟫ := by
  have hξ := mem_sphere_zero_iff_norm.mp ξ.2
  have hξ0 : (ξ : 𝔼) ≠ 0 := fun h => by simp [h] at hξ
  have hmem : (ξ : 𝔼) ∈ ({0}ᶜ : Set 𝔼) := by simpa using hξ0
  have hd : ContDiffAt ℝ 2 (homExt u) (ξ : 𝔼) :=
    (hu.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).of_le (by norm_num)
  have hΔ : Δ (homExt u) (ξ : 𝔼) = -(gradNormSq (homExt u) ξ • u ξ) := by
    rw [eq_neg_iff_add_eq_zero]
    have h := hharm ξ ξ.2
    rwa [show homExt u (ξ : 𝔼) = u ξ by simp only [homExt, hξ, inv_one, one_smul]] at h
  have hcomp : (homExt fun x => ⟪u x, c⟫) = ⇑(innerSL ℝ c) ∘ homExt u := by
    funext x
    exact real_inner_comm c (homExt u x)
  rw [hcomp, hd.laplacian_CLM_comp_left, Function.comp_apply, innerSL_apply_apply,
    hΔ, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_comm]

private theorem rotation_band_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    {α β κ : ℝ} (hgap : β = α + κ) (x y z w : E) :
    κ * (⟪T x, w⟫ - ⟪T z, y⟫) =
      (⟪T x, α • z⟫ + ⟪T x, β • w⟫ + ⟪T y, α • z⟫) -
        (⟪T (α • x), z⟫ + ⟪T (α • x), w⟫ + ⟪T (β • y), z⟫) := by
  have hyz : ⟪T y, z⟫ = ⟪T z, y⟫ := by rw [hs, real_inner_comm]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, hgap, hyz]
  ring

/-- **III.1.18, (NE).** The rotation identity tested against a product of two
linear coordinates. The target directions are arbitrary. -/
theorem self_rotation_identity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (p q : 𝔼) :
    let P := fun (j : ℕ) (c : 𝔼) => harmonicProj 6 j (fun ξ => ⟪u ξ, c⟫)
    let T := sphereMul 6 b ∘L sphereMul 6 a
    HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) *
      (⟪T (P j p), P (j + 2) q⟫ - ⟪T (P j q), P (j + 2) p⟫)) 0 := by
  intro P T
  let g := fun c x : 𝔼 => ⟪u x, c⟫
  let L := fun (c : 𝔼) (ξ : sphere (0 : 𝔼) 1) => -Δ (homExt (g c)) (ξ : 𝔼)
  have hg (c : 𝔼) : ContDiffOn ℝ ∞ (homExt (g c)) {0}ᶜ :=
    ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
  have hG (c : 𝔼) := memLp_sphere_of_continuousOn_homExt 6 (g c) (hg c).continuousOn
  have hL (c : 𝔼) : MemLp (L c) 2 (sphereMeasure 𝔼) := memLp_neg_laplacian (hg c)
  have hD (c : 𝔼) (j : ℕ) : harmonicProj 6 j (L c) = sphericalEigenvalue 6 j • P j c :=
    harmonicProj_neg_laplacian j (hg c)
  have hEq : (∫ ξ, ⟪(ξ : 𝔼), b⟫ * (⟪(ξ : 𝔼), a⟫ * g p ξ) * L q ξ ∂(sphereMeasure 𝔼)) =
      ∫ ξ, ⟪(ξ : 𝔼), b⟫ * (⟪(ξ : 𝔼), a⟫ * L p ξ) * g q ξ ∂(sphereMeasure 𝔼) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [L, g, rotation_laplacian hu hharm]
    ring
  have h := (self_rotation_band ha hb (hG p) (hL q)).sub
    (self_rotation_band ha hb (hL p) (hG q))
  rw [hEq, sub_self] at h
  refine h.congr_fun fun j => ?_
  have hgap : sphericalEigenvalue 6 (j + 2) = sphericalEigenvalue 6 j + (4 * (j : ℝ) + 14) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  simp only [hD]
  exact rotation_band_sub (T := T) (self_rotation_symm a b) hgap
    (P j p) (P (j + 2) p) (P j q) (P (j + 2) q)

end HarmonicMap
