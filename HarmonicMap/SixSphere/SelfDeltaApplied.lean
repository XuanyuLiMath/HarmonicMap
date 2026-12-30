module

public import HarmonicMap.SixSphere.SelfDeltaSplit
public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfAngularSmooth
import Mathlib.Tactic.Linarith

/-!
# The odd weak residual on the given link

III.4B.4 and III.4C.2, `main.tex` lines 14309–14323 and 14687–14726.
Use the actual cylindrical slices, both radial parities of the
strong trace, and the weak averages of the radial estimates.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The residual from (4B.4) splits into the strong trace-free pairing
and the weak angular pairings of positive degrees in (4C.2). -/
theorem self_delta_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (z : ℝ) (hz : z ^ 2 ≤ 1) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let U := fun (t : ℝ) (η : 𝔽) => u (B (Real.sqrt (1 - t ^ 2) • η) + t • a)
    let p := fun t η => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t η, f i.castSucc⟫ : ℝ))
    let y := fun t η => (⟪U t η, b⟫ : ℝ)
    let F := fun t => ∫ η : 𝕋, ⟪U t η, Ω η⟫ ∂σ
    let Y := fun t => ∫ η : 𝕋, y t η ∂σ
    let H := (F (-z) - F z) / 2
    let Hₑ := 1 - (F z + F (-z)) / 2
    let Δ := H - (Y z + Y (-z)) / 2 * ((Y z - Y (-z)) / 2) - Hₑ * H
    let R := fun (t : ℝ) (η : 𝕋) => p t η - F t • (η : 𝔽)
    let S := ∫ η, ⟪(1 / 2 : ℝ) • (R z η + R (-z) η),
      (1 / 2 : ℝ) • (R z η - R (-z) η)⟫ ∂σ
    let E := fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2
    let O := fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2
    HasSum (fun n : ℕ => ⟪harmonicProj 5 (n + 1) E, harmonicProj 5 (n + 1) O⟫) (Δ - S) := by
  intro B Ω a b U p y F Y H Hₑ Δ R S E O
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨L, P, hL, h', hP, hd, -, -, hn⟩ := self_angular_coordinates f
  have he (t w) : P (U t w) = p t w := PiLp.ext (hP (U t w))
  have hf (t : ℝ) : (∫ η : 𝕋, ⟪p t η, (η : 𝔽)⟫ ∂σ) = F t := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    change ⟪p t η, (η : 𝔽)⟫ = ⟪U t η, Ω η⟫
    rw [← he, ← show ⇑L = Ω from funext hL]
    conv_rhs => rw [hd (U t η)]
    rw [inner_add_left, LinearIsometry.inner_map_map, real_inner_smul_left,
      real_inner_comm (L η), h', mul_zero, add_zero]
  have hs (t : ℝ) (ht : t ^ 2 ≤ 1) :
      (Continuous fun η : 𝕋 => p t η) ∧ (Continuous fun η : 𝕋 => y t η) ∧
      ∀ η : 𝕋, ‖p t η‖ ^ 2 + y t η ^ 2 = 1 := by
    have hr : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr ht), sub_add_cancel]
    have hu' : ContDiffOn ℝ ∞ (homExt (U t)) {0}ᶜ ∧ ∀ η : 𝕋, ‖U t η‖ = 1 := by
      unfold U
      rw [← show ⇑B' = B from funext hB]
      obtain ⟨hc, hv⟩ := self_angular_smooth hu B' a h (e.norm_eq_one _) _ t hr
      exact ⟨hc, fun η => (hv η η.2).2.1⟩
    have cu := continuous_sphere_restrict hu'.1.continuousOn
    refine ⟨?_, cu.inner continuous_const, fun η => ?_⟩
    · simp only [← he]
      exact P.continuous.comp cu
    · unfold y b
      rw [← he, ← hn, hu'.2, one_pow]
  obtain ⟨cp, cy, hp⟩ := hs z hz
  obtain ⟨cq, cw, hq⟩ := hs (-z) (by rwa [neg_sq])
  have hs' := self_delta_split (p z) (p (-z)) (y z) (y (-z)) cp cq cy cw hp hq
  dsimp only at hs'
  rw [hf, hf] at hs'
  exact hs'

end HarmonicMap
