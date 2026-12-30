module

public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.SixSphere.SelfAKLinkFamily
import HarmonicMap.SixSphere.SelfAngularL2Mass
import HarmonicMap.Sphere.ParityParts

/-!
# Continuity of the angular masses in (4G.1)

III.4G.4 and III.5B.1 of `main.tex`. Subtract the finitely many lower
degrees from the full mass of the reflected displacement.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- For either reflection sign, every angular tail mass is continuous up to the poles. -/
theorem self_os_pair_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) (m : ℕ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let x := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    ContinuousOn (fun t => ∑' i : ℕ, ∑ k, ‖x (i + m) t k‖ ^ 2) (Icc (-1) 1) := by
  intro B a r Z q F x
  let M := fun i t => ∑ k, ‖x i t k‖ ^ 2
  have cx (i : ℕ) : ContinuousOn (x i) (Icc (-1) 1) := (self_ec_profile hu e f c i).1
  have cm : ContinuousOn (fun t => ∑ i ∈ Finset.range m, M i t) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
      (continuousOn_pi.mp (cx i) k).norm.pow 2
  obtain ⟨cf, hf⟩ := self_ak_link_family hu e f c
  have ct : ContinuousOn (fun t => ∫ η : 𝕋, ‖F t η‖ ^ 2 ∂σ) (Icc (-1) 1) :=
    self_angular_l2_sq hf
  refine (ct.sub cm).congr fun t ht => ?_
  have hm (k : Fin 6) : MemLp (fun η : 𝕋 => F t η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (cf t ht))
  have hs : HasSum (fun i => M i t) (∫ η : 𝕋, ‖F t η‖ ^ 2 ∂σ) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq (F t _)]
    rw [integral_finsetSum _ fun k _ => (hm k).integrable_sq]
    unfold M x
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simpa only [← harmonicProj_of_ae_eq (hm k).coeFn_toLp.symm, real_inner_self_eq_norm_sq,
      norm_sq_toLp_eq_integral (hm k), Real.norm_eq_abs, sq_abs] using
      hasSum_inner_starProjection ((hm k).toLp _) ((hm k).toLp _)
  exact ((hasSum_nat_add_iff' m).mpr hs).tsum_eq

end HarmonicMap
