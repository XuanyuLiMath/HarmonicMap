module

public import HarmonicMap.SixSphere.SelfCylField
import HarmonicMap.SixSphere.SelfCylBessel
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# Mass above the first four angular modes

III.4E.2–3 of `main.tex`. Subtracting the first four angular masses
from Parseval on every latitude recovers the integrated tail from
the corresponding round series.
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
local notation "𝓛" => Lp ℝ 2 μ

private theorem cyl_tail_four {f : ℕ → ℝ} {x : ℝ} (hf : HasSum f x) :
    (∑' i, f (i + 4)) = x - (f 0 + f 1 + f 2 + f 3) := by
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add 4, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_sub_cancel_left]

/-- The angular mass in degrees four and higher is the remaining round mass. -/
theorem self_cyl_tail_mass {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : ℕ → ℕ → 𝓛) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    (∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν)) →
    Integrable (fun t => ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2) ν ∧
      HasSum (fun j => ‖P j‖ ^ 2 - (‖p j 0‖ ^ 2 + ‖p j 1‖ ^ 2 + ‖p j 2‖ ^ 2 + ‖p j 3‖ ^ 2))
        (∫ t, ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2 ∂ν) := by
  intro I a F V ν P hm
  obtain ⟨φ, U, hφ, hU, hv⟩ := self_cyl_field hy e
  obtain ⟨hu, he⟩ := self_cyl_mass hU
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let M := fun i t => ‖V i t‖ ^ 2
  have hi (i : ℕ) : Integrable (M i) ν := self_pair_integrable a ha ((hv i).2.1.norm.pow 2)
  have h₁ : Integrable (fun t => M 0 t + M 1 t) ν := (hi 0).add (hi 1)
  have h₂ : Integrable (fun t => M 0 t + M 1 t + M 2 t) ν := h₁.add (hi 2)
  have h₃ : Integrable (fun t => M 0 t + M 1 t + M 2 t + M 3 t) ν := h₂.add (hi 3)
  have ht : (fun t => ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2) =ᵐ[ν]
      fun t => ‖U t‖ ^ 2 - (M 0 t + M 1 t + M 2 t + M 3 t) := by
    filter_upwards [(self_angular_poles a ha).1] with t hs
    have ht : t ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp hs).le)
    have hV : HasSum (fun i => M i t) (‖U t‖ ^ 2) := by
      have h : HasSum (fun i => ‖(sphericalHarmonic 5 i).starProjection (U t)‖ ^ 2)
          (‖U t‖ ^ 2) := by
        simpa only [real_inner_self_eq_norm_sq] using
          hasSum_inner_starProjection (d := 5) (U t) (U t)
      exact h.congr_fun fun i => congrArg (fun v => ‖v‖ ^ 2) ((hv i).1 t ht)
    exact cyl_tail_four hV
  refine ⟨(hu.sub h₃).congr ht.symm, ?_⟩
  rw [integral_congr_ae ht, integral_sub hu h₃, he, integral_add h₂ (hi 3),
    integral_add h₁ (hi 2), integral_add (hi 0) (hi 1)]
  have hP : HasSum (fun j => ‖P j‖ ^ 2) (‖φ‖ ^ 2) := by
    have hp : P = fun j => (sphericalHarmonic 6 j).starProjection φ :=
      funext fun _ => harmonicProj_of_ae_eq hφ.symm
    rw [hp]
    exact self_cyl_parseval φ
  exact hP.sub ((((hm 0).add (hm 1)).add (hm 2)).add (hm 3))

end HarmonicMap
