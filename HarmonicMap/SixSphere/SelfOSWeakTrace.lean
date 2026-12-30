module

public import HarmonicMap.SixSphere.SelfAKTraceMatched
public import HarmonicMap.SixSphere.SelfAKLinkProfiles
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identification of the two first-mode traces

III.4G.4 and III.5F of `main.tex`. Use the uncentered angular correlation
in the retained cost and the same matrix as in (AK1).
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The odd and even traces of the first mode agree with the scalar weak profiles. -/
theorem self_os_weak_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let J := fun z => ∫ η, ⟪u (F z η), Ω (η : 𝔽)⟫ ∂σ
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let A := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    ∀ z ∈ Icc (-1 : ℝ) 1, selfAKTrace (O z) = (J (-z) - J z) / 2 ∧
      selfAKTrace (A z) = 1 - (J z + J (-z)) / 2 := by
  intro B a F M Ω J O A z hz
  have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have h (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : selfAKTrace (M t) = 1 - J t :=
    ((self_ak_trace_angular hu e f).2 t ht).1
  obtain ⟨_, _, L, -, -, hL⟩ := self_ak_frame_maps
  unfold O A
  rw [← hL, map_smul, map_smul, map_add, map_sub, hL, h z hz, h _ hn,
    smul_eq_mul, smul_eq_mul]
  constructor <;> ring

/-- The last line of (WR4) expressed on the odd trace used in (OH). -/
theorem self_os_weak_term {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p l : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let J := fun z => ∫ η, ⟪u (F z η), Ω (η : 𝔽)⟫ ∂σ
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let W := fun t => (7.90 * p ^ 2 - 1.6 * t ^ 2) * H t ^ 2 - 24.5 * (H t - c * t) ^ 2
    let Hₒ := fun t => (J (-t) - J t) / 2
    let Z₀ := 7 * (∫ t, t * Hₒ t ∂ν)
    let V₁ := ∫ z, (7.90 * p ^ 2 - 1.6 * z ^ 2) * Hₒ z ^ 2 ∂ν
    let N₁ := ∫ z, (Hₒ z - Z₀ * z) ^ 2 ∂ν
    (∫ t, W t ∂ν) - (0.32 + 0.65 * l) * c ^ 2 =
      V₁ - 24.5 * N₁ - (0.26 + 0.65 * l + 0.06) * Z₀ ^ 2 := by
  intro B a F M Ω J O ν H c W Hₒ Z₀ V₁ N₁
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ch : ContinuousOn H (Icc (-1) 1) := by
    have h := (self_ak_link_profiles hu e f (-1)).2.2.1
    simp only [neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  have hh : H =ᵐ[ν] Hₒ := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact (self_os_weak_trace hu e f t ⟨by nlinarith, by nlinarith⟩).1
  have hc : c = Z₀ := by
    unfold c Z₀
    exact congrArg (fun x : ℝ => 7 * x)
      (integral_congr_ae (hh.mono fun t h => congrArg (fun x => t * x) h))
  let V := fun z => (7.90 * p ^ 2 - 1.6 * z ^ 2) * H z ^ 2
  let N := fun z => (H z - c * z) ^ 2
  have iv : Integrable V ν := self_pair_integrable a ha (by unfold V; fun_prop)
  have iN : Integrable N ν := self_pair_integrable a ha (by unfold N; fun_prop)
  have hv : (∫ z, V z ∂ν) = V₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with t ht
    unfold V
    rw [ht]
  have hn : (∫ z, N z ∂ν) = N₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with t ht
    unfold N
    rw [ht, hc]
  change (∫ t, V t - 24.5 * N t ∂ν) - _ = _
  rw [integral_sub iv (iN.const_mul _), integral_const_mul, hv, hn, hc]
  ring

end HarmonicMap
