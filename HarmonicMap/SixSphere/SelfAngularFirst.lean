module

public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.Defs.Link
public import HarmonicMap.Sphere.FirstMoment

/-!
# First moments on angular slices

III.2A.1, `main.tex` lines 10466–10499. Transport the matched first
harmonic to the product of the height and angle laws, including both
off-diagonal blocks between the weak and strong axes.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The angular integrals of the six strong coordinates and height against
all seven target components recover the matched diagonal matrix. -/
theorem self_angular_first {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (hc : ∀ ξ i, P ξ i = ⟪ξ, e i.castSucc⟫)
    (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6))
    (hi : ∀ y z, P (B y + (z : ℝ) • e (Fin.last 6)) = y)
    (hz : ∀ y z, ⟪B y + (z : ℝ) • e (Fin.last 6), e (Fin.last 6)⟫ = z) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (ω : 𝕋) => u (B (r z • (ω : 𝔽)) + z • a)
    (∀ (i : Fin 6) (j : Fin 7), (∫ z, ∫ ω : 𝕋, r z * (ω : 𝔽) i *
      ⟪U z ω, f j⟫ ∂σ ∂ν) = if i.castSucc = j then α j / 7 else 0) ∧
    ∀ j : Fin 7, (∫ z, ∫ ω, z * ⟪U z ω, f j⟫ ∂σ ∂ν) =
      if Fin.last 6 = j then α j / 7 else 0 := by
  intro a ν r U
  let F := fun (z : ℝ) (ω : 𝕋) => B (r z • (ω : 𝔽)) + z • a
  have ht (i j : Fin 7) :
      (∫ z, ∫ ω, ⟪F z ω, e i⟫ * ⟪U z ω, f j⟫ ∂σ ∂ν) =
      if i = j then α j / 7 else 0 := by
    have hu' : Continuous fun ξ : 𝕊 => u ξ :=
      continuous_sphere_restrict hu.contDiffOn.continuousOn
    have hf : Integrable (fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ * ⟪u ξ, f j⟫ : ℝ)) μ :=
      integrable_sphere_of_continuous 6 _
        ((continuous_subtype_val.inner continuous_const).mul (hu'.inner continuous_const))
    have he := (self_angular_fubini B a h (e.norm_eq_one _) P hp
      (fun ξ => ⟪ξ, e i⟫ * ⟪u ξ, f j⟫) hf).2
    refine he.symm.trans ?_
    rw [sphere_integral_inner_mul_inner hu.contDiffOn, hA, real_inner_smul_left]
    split
    · next hij =>
        subst i
        rw [real_inner_self_eq_norm_sq, f.norm_eq_one]
        norm_num
    · next hij => rw [f.orthonormal.2 hij, mul_zero, zero_div]
  constructor
  · intro i j
    refine Eq.trans ?_ (ht i.castSucc j)
    have hv (z : ℝ) (ω : 𝕋) : ⟪F z ω, e i.castSucc⟫ = r z * (ω : 𝔽) i := by
      rw [← hc]
      unfold F a
      rw [hi]
      rfl
    simp only [hv]
  · intro j
    refine Eq.trans ?_ (ht (Fin.last 6) j)
    have hv (z : ℝ) (ω : 𝕋) : ⟪F z ω, e (Fin.last 6)⟫ = z := hz _ _
    simp only [hv]

end HarmonicMap
