module

public import HarmonicMap.SixSphere.SelfCylTarget
public import HarmonicMap.Defs.Link
import HarmonicMap.SixSphere.SelfGPCubic
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Calculus.HomExt

/-!
# The two strong quadratic masses

III.5H.1 and III.6A.1 of `main.tex`. The six strong components of the
quadratic in (RE11) split by reflection parity. In the even part the
zonal coefficient can be computed on the original link.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The strong target retains the first six entries of the frame. -/
theorem self_hb_strong_mass (J : Fin 7 → 𝓛) :
    selfOddMass (selfStrongTarget J) = ∑ k : Fin 6, ‖J k.castSucc‖ ^ 2 := by
  rw [selfOddMass, Fin.sum_univ_castSucc (n := 6)]
  simp only [selfStrongTarget, Fin.castSucc_ne_last, ite_false, ite_true]
  simp

/-- The strong quadratic contributions in the coordinate form of the even estimate. -/
theorem self_hb_even_target {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let a := e (Fin.last 6)
    let J := fun i => harmonicProj 6 2 (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let Z := fun k : Fin 6 => (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f k.castSucc⟫ ∂μ) ^ 2
    let U := fun k : Fin 6 => ‖selfRadialOdd T J k.castSucc‖ ^ 2
    let R := fun k : Fin 6 => ‖selfRadialEven T J k.castSucc‖ ^ 2 - Z k
    selfOddMass (selfStrongTarget (selfRadialOdd T J)) = ∑ k, U k ∧
      selfEvenAngularMass e (selfStrongTarget (selfRadialEven T J)) = ∑ k, R k := by
  intro a J Z U R
  refine ⟨self_hb_strong_mass _, ?_⟩
  have h := (self_cyl_target e hT h₀ hM J (fun _ => harmonicProj_mem _ _ _)).2
  refine h.trans (Finset.sum_congr rfl ?_)
  intro k _
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  refine congrArg (fun z : ℝ => ‖selfRadialEven T J k.castSucc‖ ^ 2 - z ^ 2) ?_
  exact self_gp_projected (e.norm_eq_one (Fin.last 6)) 2 (fun ξ => ⟪u ξ, f k.castSucc⟫)
    (memLp_of_continuous_sphere (cu.inner continuous_const))

end HarmonicMap
