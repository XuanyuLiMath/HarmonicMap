module

public import HarmonicMap.SixSphere.SelfCylMeridian
public import HarmonicMap.SixSphere.SelfCylEnergy
public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Link.Hessian
import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Parseval
import Mathlib.Tactic.Linarith

/-!
# Energy Parseval on a latitude

III.2A.1 and III.4F.1 of `main.tex`. For (WH4) we need the full sum, including the
projection of the axial derivative.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem cyl_axial_sum (G : 𝕋 → ℝ) (cg : Continuous G) :
    Integrable (fun η => G η ^ 2) σ ∧
      HasSum (fun i => ‖harmonicProj 5 i G‖ ^ 2) (∫ η, G η ^ 2 ∂σ) := by
  have : CompactSpace 𝕋 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let g : 𝓗 := ContinuousMap.toLp 2 σ ℝ ⟨G, cg⟩
  have he : ⇑g =ᵐ[σ] G := ContinuousMap.coeFn_toLp (p := 2) («μ» := σ) (𝕜 := ℝ) ⟨G, cg⟩
  have hd : HasSum (fun i => ‖harmonicProj 5 i G‖ ^ 2) (‖g‖ ^ 2) := by
    have hp := hasSum_inner_starProjection (d := 5) g g
    simp only [real_inner_self_eq_norm_sq] at hp
    refine hp.congr_fun fun i => ?_
    exact congrArg (fun v : 𝓗 => ‖v‖ ^ 2) (harmonicProj_of_ae_eq (j := i) he.symm)
  have hn : ‖g‖ ^ 2 = ∫ η, g η ^ 2 ∂σ := by
    have hh : ⇑g =ᵐ[σ] ⇑g := Filter.EventuallyEq.rfl
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq g g hh hh]
    simp only [sq]
  have hs : (fun η => g η ^ 2) =ᵐ[σ] fun η => G η ^ 2 :=
    he.mono fun _ h => congrArg (fun t : ℝ => t ^ 2) h
  rw [hn, integral_congr_ae hs] at hd
  exact ⟨(Lp.memLp g).integrable_sq.congr hs, hd⟩

private theorem cyl_sphere_sum (u : 𝔽 → ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    HasSum (fun i => sphericalEigenvalue 5 i * ‖harmonicProj 5 i (fun η : 𝕋 => u η)‖ ^ 2)
      (∫ η : 𝕋, gradNormSq (homExt u) η ∂σ) := by
  refine (sphere_dirichlet_parseval 5 _ hu).congr_fun fun i => ?_
  rw [harmonicComponentSq_eq_normSq]

private theorem cyl_slice_combine (u : 𝔽 → ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (G : 𝕋 → ℝ) (cg : Continuous G) (E : 𝕋 → ℝ) (s : ℝ) (hs : 0 < s)
    (he : ∀ η : 𝕋, gradNormSq (homExt u) η = s * E η - G η ^ 2) :
    HasSum (fun i => (‖harmonicProj 5 i G‖ ^ 2 +
      sphericalEigenvalue 5 i * ‖harmonicProj 5 i (fun η : 𝕋 => u η)‖ ^ 2) / s)
        (∫ η, E η ∂σ) := by
  obtain ⟨ig, hd⟩ := cyl_axial_sum G cg
  have hi := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hu)
  have heq : ((∫ η, G η ^ 2 ∂σ) + (∫ η : 𝕋, gradNormSq (homExt u) η ∂σ)) / s =
      ∫ η, E η ∂σ := by
    rw [div_eq_iff hs.ne', ← integral_add ig hi, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only
    rw [he η, add_sub_cancel]
  rw [← heq]
  exact (hd.add (cyl_sphere_sum u hu)).div_const s

private theorem cyl_axial_continuous (G : ℝ → 𝕋 → ℝ)
    (cg : ContinuousOn (Function.uncurry G) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (z : ℝ) (hz : 0 < 1 - z ^ 2) : Continuous (G z) := by
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have c : Continuous (fun η : 𝕋 => (z, η)) := continuous_const.prodMk continuous_id
  exact cg.comp_continuous c fun η => ⟨hz', mem_univ η⟩

/-- Sum the ordinary energies over the angular index on each interior latitude. -/
theorem self_cyl_slice_series {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ w, B w = ∑ i : Fin 6, (w i : ℝ) • e i.castSucc)
    (h : ∀ w, ⟪B w, e (Fin.last 6)⟫ = (0 : ℝ))
    (z : ℝ) (hz : 0 < 1 - z ^ 2) :
    let a := e (Fin.last 6)
    let F := fun w => B (Real.sqrt (1 - z ^ 2) • w) + z • a
    let V := fun i => harmonicProj 5 i (fun η : 𝕋 => y (F η))
    let D := fun i => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt y) (F η) a)
    HasSum (fun i => (‖D i‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i‖ ^ 2) / (1 - z ^ 2))
      (∫ η : 𝕋, gradNormSq (homExt y) (F η) ∂σ) := by
  intro a F V D
  let r := Real.sqrt (1 - z ^ 2)
  let G := fun η : 𝕋 => fderiv ℝ (homExt y) (F η) a
  have hr : r ^ 2 + z ^ 2 = 1 := by rw [Real.sq_sqrt hz.le, sub_add_cancel]
  have hg := (self_cyl_smooth hy B a h (e.norm_eq_one _) r z hr).1
  let H := fun (t : ℝ) (η : 𝕋) => fderiv ℝ (homExt y)
    (B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a) a
  have hc := (self_cyl_meridian hy B a h (e.norm_eq_one _) 0).1
  have cg : Continuous G := cyl_axial_continuous H hc z hz
  exact cyl_slice_combine (fun w => y (F w)) hg G cg
    (fun η => gradNormSq (homExt y) (F η)) (1 - z ^ 2) hz
    (fun η => self_cyl_energy hy e B hB h r z hr η)

end HarmonicMap
