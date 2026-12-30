module

public import HarmonicMap.SixSphere.SelfAdjacentZero
public import HarmonicMap.SixSphere.SelfAdjacentLength
public import HarmonicMap.SixSphere.SelfAdjacentCombine
import HarmonicMap.SixSphere.SelfAdjacentIntegral
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Sphere.Moments
import HarmonicMap.Calculus.HomExt

/-!
# The adjacent-degree identity for the strong correction

III.2B.3, `main.tex` lines 11090–11151. Write the linear terms under
the angular integral, with Q the strong displacement. The length
identity permits any profile E in the combined integrand, including
the polynomial E_b. The first moment term remains inside the integral.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- (2B.2), for arbitrary strong moments b and v in the same matched frame as (AF). -/
theorem self_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (a' : 𝔼) (h' : ∀ w, ⟪C w, a'⟫ = (0 : ℝ)) (ha' : ‖a'‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ht : ∀ w, T (B w) = C w)
    (b v j : 𝔽) (E : ℝ → 𝔽) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.10 * z ξ ^ 2
    let g := fun ξ : 𝔼 => (⟪ξ, B j⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let S := fun ξ => -75 * 1.69 * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * g ξ * τ ξ)
    let ν := (μ).map (fun ξ : 𝕊 => z ξ)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
    let G := fun t w => (⟪conformalField u a (F t w), C w⟫ : ℝ)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p₀ t x - x) w (e i), e i⟫ : ℝ)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
    let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
    let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
    let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
    let k' := fun t : ℝ => -75 * 1.69 - 2 * (8.67 + 1.02 * t ^ 2)
    let Lin := fun t w => k' t * ⟪Q t w, j⟫ +
      (⟪Q t w, M t • j + P t⟫ + ⟪w, E t⟫ * (g₀ t w - 1))
    let Adj := fun t w => 1 / 2 * ⟪w, J t⟫ * N t w +
      ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
      2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G t w
    let A := fun t w => Lin t w + Adj t w
    (∀ᵐ t ∂ν, Integrable (fun η : 𝕋 => A t η) σ) ∧
      Integrable (fun t => ∫ η : 𝕋, A t η ∂σ) ν ∧
      (∫ ξ : 𝕊, S ξ ∂μ) = ∫ t, ∫ η : 𝕋, A t η ∂σ ∂ν := by
  intro z k g τ p S ν r F U p₀ g₀ G e Tr y Q N M L d D P J
    k' Lin Adj A
  have hi : Integrable (fun ξ : 𝕊 => S ξ) μ := by
    have cu : Continuous (fun ξ : 𝕊 => u ξ) := continuous_sphere_restrict hu.contDiffOn.continuousOn
    have cz : Continuous (fun ξ : 𝕊 => z ξ ^ 2) :=
      (continuous_subtype_val.inner (𝕜 := ℝ) continuous_const).pow 2
    have cg : Continuous (fun ξ : 𝕊 => g ξ) := continuous_subtype_val.inner continuous_const
    have cp : Continuous (fun ξ : 𝕊 => p ξ) := cu.inner continuous_const
    have cτ : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
    have ck : Continuous (fun ξ : 𝕊 => k ξ) := continuous_const.add (continuous_const.mul cz)
    exact integrable_sphere_of_continuous 6 _
      (((continuous_const.mul cp).sub
        ((continuous_const.mul (continuous_const.add (continuous_const.mul cz))).mul cp)).add
        ((((continuous_const.mul ck).mul cp).mul cτ).sub
          (((continuous_const.sub (continuous_const.mul cz)).mul cg).mul cτ)))
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let θ := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
  let y' := fun t w => (⟪U t w, C j⟫ : ℝ)
  let R := fun t (η : 𝕋) => -75 * 1.69 * y' t η - 2 * (8.67 + 1.02 * t ^ 2) * y' t η +
    (M t * y' t η * g₀ t η - L t * θ η * g₀ t η)
  obtain ⟨iR, hR⟩ := self_adjacent_transport hu B C a h ha T hT ht j hi
  have hz := self_adjacent_zero hu hharm B C a h ha B.toContinuousLinearMap.adjoint
    (self_adjacent_frame_inverse B a h ha)
  have iθ : Integrable θ σ := integrable_sphere_of_continuousOn 5
    (fun w => (⟪w, j⟫ : ℝ)) (continuousOn_id.inner (𝕜 := ℝ) continuousOn_const)
  rw [hR]
  refine self_adjacent_integral (R := R) (A := fun t η => A t η)
    (fun t => k' t + M t - L t) iR (hz b 8 1.5) (hz v 8 0) iθ (sphere_inner_mean_zero 5 j) ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht'
  intro η
  have hr : r t ^ 2 + t ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt ht'.le, sub_add_cancel]
  have hU : ‖U t η‖ = 1 := ((self_angular_smooth hu B a h ha _ _ hr).2 η η.2).2.1
  have hN : g₀ t η - 1 + N t η / 2 = 0 :=
    (self_adjacent_length C a' h' ha' (U t η) η hU (mem_sphere_zero_iff_norm.mp η.2)).1
  have he (c : 𝔽) : ⟪p₀ t η, c⟫ = ⟪U t η, C c⟫ :=
    ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap c (U t η)
  have hm := self_adjacent_combine (p₀ t η) η b v j (E t) (M t) (L t) t (g₀ t η)
    (Tr t η) (G t η) (N t η) hN
  simp only [he] at hm
  exact hm

end HarmonicMap
