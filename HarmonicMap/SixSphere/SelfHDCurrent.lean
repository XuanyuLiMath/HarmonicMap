module

public import HarmonicMap.SixSphere.SelfHTHighCurrent
public import HarmonicMap.SixSphere.SelfModeRotation
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith

/-!
# Separating the first three current pairings

III.5B.2 of `main.tex`. The current has zero average. Its projections
above degree three depend only on the high projections of the field.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hd_pair {f g : 𝕋 → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ) :
    HasSum (fun n => ⟪harmonicProj 5 n f, harmonicProj 5 n g⟫)
      (∫ η, f η * g η ∂σ) := by
  have h := hasSum_inner_starProjection (hf.toLp _) (hg.toLp _)
  rw [inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hg.coeFn_toLp] at h
  simp only [← harmonicProj_of_ae_eq hf.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hg.coeFn_toLp.symm] at h
  exact h

private theorem hd_current_sum {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    HasSum (fun n => ∑ k : Fin 6, ⟪harmonicProj 5 n (fun η => currentOperator B η k),
      harmonicProj 5 n (fun η => B η k)⟫)
      (∫ η : 𝕋, ⟪B η, currentOperator B η⟫ ∂σ) := by
  have hc (k : Fin 6) : MemLp (fun η : 𝕋 => currentOperator B η k) 2 σ :=
    memLp_of_continuous_sphere
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (self_aw_four_continuous hB))
  have hm (k : Fin 6) : MemLp (fun η : 𝕋 => B η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_sphere_restrict hB.continuousOn))
  have hi (k : Fin 6) : Integrable (fun η : 𝕋 => currentOperator B η k * B η k) σ :=
    (hc k).integrable_mul (hm k)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum univ fun k _ => hi k]
  exact hasSum_sum (s := univ) fun k _ => hd_pair (hc k) (hm k)

/-- The current pairing splits into the three low pairings and the high current. -/
theorem self_hd_current {F H : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    (hp : ∀ n k, harmonicProj 5 n (fun η => H η k) =
      if n < 4 then 0 else harmonicProj 5 n (fun η => F η k)) :
    let q := fun n k => harmonicProj 5 n (fun η => F η k)
    let j := fun n k => harmonicProj 5 n (fun η => currentOperator F η k)
    let C := fun n => ∑ k, ⟪j n k, q n k⟫
    (∫ η : 𝕋, ⟪F η, currentOperator F η⟫ ∂σ) =
      C 1 + C 2 + C 3 + ∫ η : 𝕋, ⟪H η, currentOperator H η⟫ ∂σ := by
  intro q j C
  have h₀ (n) (hn : n < 4) (k) : harmonicProj 5 n (fun η => H η k) = 0 := by
    rw [hp, ite_eq_left hn]
  have h₁ (n : ℕ) (k) : harmonicProj 5 (n + 4) (fun η => H η k) = q (n + 4) k := by
    rw [hp, ite_eq_right (by omega : ¬ n + 4 < 4)]
  have h₂ (n : ℕ) (k) : harmonicProj 5 (n + 4) (fun η => currentOperator H η k) =
      j (n + 4) k := by
    unfold j
    rw [self_mode_rotation (n + 3) hh k, self_mode_rotation (n + 3) hf k]
    dsimp only
    simp only [hp, ite_eq_right (show ¬ n + 3 + 1 < 4 by omega)]
  have he : HasSum (fun n => C (n + 4)) (∫ η : 𝕋, ⟪H η, currentOperator H η⟫ ∂σ) := by
    simpa only [h₁, h₂] using self_ht_high_current hh h₀
  have hc : C 0 = 0 := by simp [C, j, self_mode_rotation_zero hf]
  have hs : HasSum C (∫ η : 𝕋, ⟪F η, currentOperator F η⟫ ∂σ) := hd_current_sum hf
  have e := ((hasSum_nat_add_iff' 4).mpr hs).unique he
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hc] at e
  linarith only [e]

end HarmonicMap
