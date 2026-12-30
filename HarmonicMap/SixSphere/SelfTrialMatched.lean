module

public import HarmonicMap.SixSphere.SelfTrialFrame
public import HarmonicMap.SixSphere.SelfTrialArray
public import HarmonicMap.SixSphere.SelfTrialConstants
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# The seven columns of the matched trial test

III.2A.3–4, `main.tex` lines 10604–10629 and 10753–10818. Use the actual
profile and constants in (2A.4), with the same source and target frames.
The weak amplitude can in particular be the last singular value.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Admissibility, stability and polarization of the trial in (2A.4). -/
theorem self_trial_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : ℝ) :
    ∃ T : 𝔼 →L[ℝ] 𝔼,
      (∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) ∧
      (∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc) ∧
      T (e (Fin.last 6)) = 0 ∧ T.adjoint (f (Fin.last 6)) = 0 ∧
      (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
      (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) ∧
      (∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2) ∧
      (∀ ξ, ⟪T ξ, f (Fin.last 6)⟫ = 0) ∧
      let e₇ := e (Fin.last 6)
      let a : ℝ := 0.68
      let d : ℝ := 1.69
      let m := Real.sqrt 1.1
      let Λ : ℝ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
      let β := α * Λ / (9 / 4 * m)
      let k := fun ξ : 𝔼 => 1 + 0.10 * ⟪ξ, e₇⟫ ^ 2
      let v := fun ξ => k ξ • T ξ
      let b := f (Fin.last 6)
      let Z := fun ξ : 𝔼 => (⟪ξ, e₇⟫ : ℝ) • b
      let A := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α • Z ξ) (a • T)
      let V := arrayColumn (d := 6) u v 0 b
      let P := arrayColumn (d := 6) u u 0 b
      let F := conformalField u e₇
      let W := fun ξ => m • V ξ + (-d / m) • P ξ + β • F ξ
      let h := hShift 6
      let H := shiftedJacobiForm h u
      let B := shiftedJacobiBilin h u
      let S := (∑ i : Fin 6, H (A (f i.castSucc))) + H W
      let R := reducedTrace (d := 6) 6 h u
      let K := reducedBilin (d := 6) 6 h u
      (∀ i : Fin 6, IsLinkVariation u (A (f i.castSucc))) ∧ IsLinkVariation u W ∧
        0 ≤ S ∧ S =
        (R v 0 + a ^ 2 * R 0 T + d ^ 2 * R u 0 + α ^ 2 * R Z 0 +
          2 * a * K v 0 0 T - 2 * d * (K v 0 u 0 + a * K 0 T u 0) +
          2 * α * (K v 0 Z 0 + a * K 0 T Z 0 - d * K u 0 Z 0)) +
        0.10 * H V - d ^ 2 / 11 * H P + β ^ 2 * H F +
        2 * β * (m * B V F - d / m * B P F) := by
  obtain ⟨T, ht, ht', he, hf, he', hf', hn, ho⟩ := self_trial_frame e f
  refine ⟨T, ht, ht', he, hf, he', hf', hn, ho, ?_⟩
  intro e₇ a d m Λ β k v b Z A V P F W h H B S R K
  have cz := contDiffOn_homExt_inner_left e₇
  have ck : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ :=
    contDiffOn_const.add (contDiffOn_const.mul (cz.pow 2))
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := ck.smul (contDiffOn_homExt_clm T)
  have hZ : ContDiffOn ℝ ∞ (homExt Z) {0}ᶜ := cz.smul contDiffOn_const
  have hm : m ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1.1)).ne'
  have hm' : m ^ 2 = 1.1 := Real.sq_sqrt (by norm_num)
  obtain ⟨hi, hW, hS, hA⟩ := self_trial_array hu hv f e₇ T hf a d α m β hm
  refine ⟨hi, hW, hS, hA.trans ?_⟩
  have ht₀ := self_trial_trace hu.toIsSmoothLink hv hZ T h a d α
  dsimp only at ht₀
  rw [ht₀, hm']
  unfold R K H B
  ring

end HarmonicMap
