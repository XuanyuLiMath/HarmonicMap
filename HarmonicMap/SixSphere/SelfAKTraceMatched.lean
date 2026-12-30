module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.Defs.SelfWSStrong
public import HarmonicMap.SixSphere.SelfAKTraceLink
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The matched even trace in (AK2)

III.5A.3 and (4A.4) of `main.tex`. The angular trace deficit
is nonnegative up to the poles. Center its even part and combine
the two integrals in the trace correction.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The normalized trace and the mean angular correlation at every height. -/
theorem self_ak_trace_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let J := fun z => ∫ η, ⟪u (F z η), Ω (η : 𝔽)⟫ ∂σ
    ContinuousOn J (Icc (-1) 1) ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      selfAKTrace (M z) = 1 - J z ∧ J z ≤ 1 := by
  intro B a F M Ω J
  obtain ⟨B', -, hb, h, -⟩ := self_angular_coordinates e
  obtain ⟨L, -, hl, -⟩ := self_angular_coordinates f
  have hB : ⇑B' = B := funext hb
  have hL : ⇑L = Ω := funext hl
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cu := (self_adjacent_continuous hu B' a h ha).1
  have hm := self_ak_trace_link hu B' a h ha (fun i => f i.castSucc)
  rw [hB] at cu hm
  let g := fun z (η : 𝕋) => ⟪u (F z η), Ω (η : 𝔽)⟫
  have cΩ : Continuous Ω := hL ▸ L.continuous
  have cg : ContinuousOn g.uncurry (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)) :=
    cu.inner (𝕜 := ℝ) (cΩ.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  refine ⟨self_aw_mean cg, fun z hz => ?_⟩
  have ig := integrable_sphere_of_continuous 5 _ (self_aw_slice cg hz)
  constructor
  · have he : selfAKTrace (M z) = ∫ η, 1 - g z η ∂σ := by
      refine (hm z hz).1.trans (integral_congr_ae (ae_of_all _ fun η => ?_))
      simp only [g, F, Ω, inner_sum, real_inner_smul_right, mul_comm]
    rw [he, integral_sub (integrable_const _) ig, integral_const, probReal_univ, one_smul]
  · have hr : Real.sqrt (1 - z ^ 2) ^ 2 + z ^ 2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one z).mpr (abs_le.mpr hz))),
        sub_add_cancel]
    have hn (η : 𝕋) : ‖u (F z η)‖ = 1 := by
      unfold F
      rw [← hB]
      exact ((self_angular_smooth hu B' a h ha _ _ hr).2 η η.2).2.1
    have hg : ∀ᵐ η ∂σ, ‖g z η‖ ≤ 1 := by
      refine ae_of_all _ fun η => ?_
      unfold g
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hn, ← hL, L.norm_map, mem_sphere_zero_iff_norm.mp η.2, one_mul]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hg

private theorem ak_trace_combine (a : 𝔼) (ha : ‖a‖ = 1) (p h₀ : ℝ)
    (G H : ℝ → ℝ) (cg : ContinuousOn G (Icc (-1) 1))
    (he : ∀ z ∈ Icc (-1 : ℝ) 1, G z = H z) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    (∫ z, T z * G z ^ 2 ∂ρ) + 2 * 9.8865 * h₀ * (∫ z, r z * z ^ 2 * G z ∂ρ) =
      ∫ z, selfAKTraceTerm (H z) h₀ p (r z) ∂ρ := by
  intro ρ r T
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ct : Continuous T := by unfold T; fun_prop
  have i₁ : Integrable (fun z => T z * G z ^ 2) ρ :=
    self_pair_integrable a ha (ct.continuousOn.mul (cg.pow 2))
  have i₂ : Integrable (fun z => r z * z ^ 2 * G z) ρ :=
    self_pair_integrable a ha ((cr.mul (continuous_id.pow 2)).continuousOn.mul cg)
  rw [← integral_const_mul, ← integral_add i₁ (i₂.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hr : r z ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz.le
  have hmem := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le)
  simp only [T, selfAKTraceTerm, he z hmem, hr, sub_sub_cancel]

/-- The even trace is nonnegative, and its centered potential is exactly (4A.4). -/
theorem self_ak_trace_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    (∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ h z) ∧
      selfWSTrace u e f α =
        (∫ z, selfAKTraceTerm (H z) h₀ p (Real.sqrt (1 - z ^ 2)) ∂ρ) - 39.55 * ε ^ 2 / M₀ := by
  intro B a M₀ m S₀ p F M O ρ ε h₀ h H
  let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
  let J := fun z => ∫ η, ⟪u (F z η), Ω (η : 𝔽)⟫ ∂σ
  obtain ⟨cj, hj⟩ : ContinuousOn J (Icc (-1) 1) ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      selfAKTrace (M z) = 1 - J z ∧ J z ≤ 1 := self_ak_trace_angular hu e f
  have hn : MapsTo (fun z => -z) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have hh (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : h z = 1 - (J z + J (-z)) / 2 := by
    rw [show h z = (selfAKTrace (M z) + selfAKTrace (M (-z))) / 2 by
      simp only [h, O, selfAKTrace, trace_smul, trace_add, smul_eq_mul]
      ring, (hj z hz).1, (hj (-z) (hn hz)).1]
    ring
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [hh z hz]
    linarith only [(hj z hz).2, (hj (-z) (hn hz)).2]
  · let G := fun z => 1 - (J z + J (-z)) / 2 - h₀
    have cj' : ContinuousOn (fun z => J (-z)) (Icc (-1) 1) :=
      cj.comp continuousOn_id.neg hn
    have cg : ContinuousOn G (Icc (-1) 1) :=
      (continuousOn_const.sub ((cj.add cj').div_const 2)).sub continuousOn_const
    exact congrArg (fun t => t - 39.55 * ε ^ 2 / M₀)
      (ak_trace_combine a (e.norm_eq_one _) p h₀ G H cg
        (fun z hz => by unfold G H; rw [hh z hz]))

end HarmonicMap
