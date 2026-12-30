module

public import HarmonicMap.SixSphere.SelfJCLoss
public import HarmonicMap.SixSphere.SelfJCDiagonal
public import HarmonicMap.SixSphere.SelfJCEntries
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith

/-!
# The cost of the strong mean correction

III.2B.2, `main.tex` lines 10985–11088. In the matched frame the two
first-harmonic norms coincide, and the mixed term is diagonal. The
source inequality (JC) follows for every strong vector.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The exact cost subtracted in `self_af_xy` is at most 9.14 times the squared norm
of the source vector, with no normalization or nonvanishing assumption on it. -/
theorem self_jc {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α x : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hx : ∑ i, x i = 7) (hs : 0.938 < firstHarmonicMass u)
    (ht : linkEnergy u - 6 ≤ 0.388 * firstHarmonicMass u)
    (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.010 * firstHarmonicMass u)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hd : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hd' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (1 - firstHarmonicMass u) / firstHarmonicMass u +
      0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) + 0.060 * x (Fin.last 6) < 0.044)
    (T : 𝔼 →L[ℝ] 𝔼) (hf : T.adjoint (f (Fin.last 6)) = 0)
    (hf' : ∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc)
    (c : 𝔼) (hc : ⟪e (Fin.last 6), c⟫ = (0 : ℝ)) :
    let b := f (Fin.last 6)
    let J := fun ξ : 𝔼 => T c - (⟪ξ, c⟫ : ℝ) • u ξ
    let h := hShift 6
    reducedTrace (d := 6) 6 h u J 0 +
        0.10 * shiftedJacobiForm h u (arrayColumn (d := 6) u J 0 b) ≤ 9.14 * ‖c‖ ^ 2 := by
  intro b J h
  let s := firstHarmonicMass u
  let C := 12.23929 + 38.407 * (1 - s) + 0.20028 * s + 0.13215 * s * x (Fin.last 6)
  have hs' : s ≤ 1 := by
    obtain ⟨h₀, -, -, h₁, h₂⟩ := degreeMass_sums hu
    have hi := sum_le_hasSum ({1} : Finset ℕ) (fun j _ => h₂ j) h₀
    simpa only [Finset.sum_singleton, h₁] using hi
  have hm (i : Fin 7) : ⟪f i, T c⟫ = (⟪e i, c⟫ : ℝ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    induction i using Fin.lastCases with
    | last => rw [hf, inner_zero_left, hc]
    | cast i => rw [hf']
  have ho : ⟪T c, b⟫ = (0 : ℝ) := by
    rw [real_inner_comm]
    exact (hm (Fin.last 6)).trans hc
  have hb : ‖b‖ = 1 := f.norm_eq_one _
  have hl₀ : ‖(firstHarmonic u).adjoint b‖ ^ 2 = s * x (Fin.last 6) := by
    unfold b
    rw [hA', norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs, hα']
  obtain ⟨hn, hA₀, hC⟩ := self_jc_diagonal (firstHarmonic u) e f α hA hA' c (T c) hc hm C
    (self_jc_entries hs hs' hx hα hα' hl hl' hd hd' hw)
  have hQ := self_jc_loss hu hharm b c (T c) hb ho hn hA₀ ht hB
  dsimp only at hQ
  rw [hl₀, ← mul_assoc (0.13215 : ℝ) s] at hQ
  exact hQ.trans hC

end HarmonicMap
