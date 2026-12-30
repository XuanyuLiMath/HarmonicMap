module

public import HarmonicMap.SixSphere.SelfOATerms
public import HarmonicMap.SixSphere.SelfOACenter
public import HarmonicMap.SixSphere.SelfFITrace
public import HarmonicMap.SixSphere.SelfFIAlignmentRate
public import HarmonicMap.SixSphere.SelfRESpreadCenter
public import HarmonicMap.SixSphere.SelfFIRatio
import HarmonicMap.SixSphere.SelfFIAlignmentIdentity
import HarmonicMap.SixSphere.SelfFIAlignmentScale
import HarmonicMap.SixSphere.SelfFIAlignmentSum
import Mathlib.Tactic.Linarith

/-!
# Simultaneous alignment estimates for the symmetric square

III.7D.3 of `main.tex`. Use the same rate as in (FI3).
Removing a common constant from the residual gives nonnegative
terms whose mean controls the upper endpoint.
-/

open Finset

public section

namespace HarmonicMap

/-- Squared norm and entry bounds with one common rate. -/
theorem self_oa_alignment (a δ : Fin 6 → ℝ) {ℓ v s p : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (ha₀ : ∀ i, 0.75 ≤ a i) (hd : ∀ i, |δ i| < 0.587) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv' : v < 0.059) (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : (∑ i, (a i - (∑ j, a j) / 6) ^ 2) ≤ 0.1255 * p ^ 2)
    (hsn : s * (∑ i, (a i - (∑ j, a j) / 6) ^ 2) ≤ 7 * 0.01716 * p ^ 2)
    (hm : Real.sqrt v ≤ 0.325 * p) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    let c' := 6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6)
    let S₀ := fun i => c' * Real.sqrt s * (a i - S / 6)
    ∃ k : ℝ, 8.4 < k ∧ k < 9 ∧
      (∑ i, (C i - (∑ j, C j) / 6 + k * S₀ i) ^ 2) ≤ (0.44 * p ^ 2) ^ 2 ∧
      ∀ i, C i - (∑ j, C j) / 6 + k * S₀ i ∈ Set.Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2) := by
  intro S T b Di C c' S₀
  let A := S / 6
  let t := fun i => a i - A
  let n := ∑ i, t i ^ 2
  let m₀ := 0.38 - 99 / 128 * 12.9 * v
  let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
  let L := (12 + m₂) * A
  let c₀ := 8 / Real.sqrt 6237
  let k := c₀ / c' * (2 * A * L - m₀)
  let R := fun i => L * (t i ^ 2 - n / 6) + m₂ * (t i * δ i) + 2.660625 * (a i * δ i ^ 2)
  let F := fun i => C i + k * S₀ i
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  have hn₀ : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  have hn' : n ≤ 0.1255 := hn.trans (by linarith only [pow_le_pow_left₀ hp hp' 2])
  obtain ⟨hA, hA'⟩ := self_fi_trace_mean a δ hδ ha ha₀ hl hl' hn'
  obtain ⟨hk, hk', he, hL⟩ := self_fi_alignment_rate hv₀ hv'.le hA.le hA'.le
  refine ⟨k, hk, hk', ?_⟩
  obtain ⟨ht, hS, hD⟩ := self_re_spread_center a δ hδ ha
  have hr := (self_fi_ratio t δ ht (rfl : ∑ i, t i ^ 2 = n) hv hS hD hl hl' hn').2
  have ha' (i) : |a i| ≤ 1.325 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq_abs]
    linarith only [ha i, hl, (abs_lt.mp (hd i)).2]
  have hR := self_fi_alignment_sum a t δ ht hδ (rfl : ∑ i, t i ^ 2 = n) hv hv' ha' hL hp hn hm hr
  have hf (i) : F i = -(c₀ * Real.sqrt s) * R i + c₀ * Real.sqrt s * (m₀ * A + 2 * T) := by
    have hi : δ i = 2 * A * t i + t i ^ 2 - n / 6 := by
      rw [show 2 * A = S / 3 by unfold A; ring]
      exact hD i
    refine (congrArg (· + k * S₀ i) (self_fi_trace_point a δ (v := v) hs i)).trans ?_
    exact self_fi_alignment_identity (T := T) (r := Real.sqrt s)
      (rfl : t i = a i - A) hi (rfl : L = (12 + m₂) * A) he
  have hz := self_fi_alignment_scale F R hs hn₀ hsn hf hR
  have hc := self_fi_alignment_center C t k (c' * Real.sqrt s) ht
  refine ⟨(sum_congr rfl fun i _ => congrArg (· ^ 2) (hc i).symm).trans_le hz, ?_⟩
  let B := fun i => L * t i ^ 2 + m₂ * (t i * δ i) + 2.660625 * (a i * δ i ^ 2)
  have hL₀ : 3 ≤ L := by
    have hA₀ : 1.0625 ≤ A := hA.le
    unfold L m₂
    linarith only [hA₀]
  obtain ⟨hb, hsum⟩ := self_oa_mass a t δ ha₀ (fun i => (le_abs_self _).trans (ha' i))
    hL₀ (abs_le.mp hL).2 hn hv hm
  let d := c₀ * Real.sqrt s * (m₀ * A + 2 * T + L * n / 6)
  have hF (i) : F i = -(c₀ * Real.sqrt s) * B i + d := by
    rw [hf]
    unfold B d R
    ring
  intro i
  have h := self_oa_center F B hs hs' hb hsum hF hz i
  exact (hc i) ▸ h

end HarmonicMap
