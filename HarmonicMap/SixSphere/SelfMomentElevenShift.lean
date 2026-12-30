module

public import HarmonicMap.SixSphere.SelfMomentElevenTensor
public import HarmonicMap.SixSphere.SelfMomentElevenEntries
import HarmonicMap.SixSphere.SelfMomentElevenShiftTest
import HarmonicMap.SixSphere.SelfMomentElevenLower
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Ring

/-!
# Testing the angular-one cubic center

III.3E.6, `main.tex` lines 13543–13563. Combine the axial
lowering identity with the row contraction in the first six
coordinates. No condition on the seventh row of V is needed.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Linear charge on the quadratic from the trace and trace-free cubic shifts. -/
theorem self_moment_eleven_shift (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (Q V : Fin 7 → 𝓛) (U : Fin 6 → 𝓛)
    (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hd : ∀ r, dirStep 6 1 (e (Fin.last 6)) (Q r) = 0) (hz : Q (Fin.last 6) = 0)
    (hU : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (b v B : Fin 6 → ℝ) {o m : ℝ}
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    (ho : |o| ≤ 0.107) (hm : 0 ≤ m) (hb : ∑ i, B i = 0)
    (hB : ∑ i, B i ^ 2 ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (hV : ∀ i : Fin 6, V i.castSucc = ((o + B i) / Real.sqrt 6) • U i) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let X := Real.sqrt (∑ i, b i ^ 2)
    let T := Real.sqrt (∑ i, t i ^ 2)
    |selfMomentPair e (-10) 9 t d Q V| ≤
      (0.069 + 0.038 * m * (10 * T + 4.5 * X)) * Real.sqrt (selfOddMass Q) := by
  intro t d X T
  let E := fun r i j : Fin 6 => selfEvenEntry e (Q r.castSucc) i.castSucc j.castSucc
  let c := (-2 / 99 * Real.sqrt (6237 / 16)) / Real.sqrt (63 / 2)
  have he (r i j : Fin 6) : ⟪sphereMul 6 (e i.castSucc) (Q r.castSucc), U j⟫ =
      c * E r i j := by
    obtain ⟨L, hL, hl, -⟩ := exists_linear_mem (d := 6) (e j.castSucc)
    rw [self_moment_eleven_lower e i j (hQ _) (hd _) hL hl (hU j),
      self_moment_eleven_entry e _ _ _ hl]
    unfold E c
    ring
  obtain ⟨hs, ht, hE⟩ := self_moment_eleven_entries e Q hQ hd hz
  rw [self_moment_eleven_tensor e (-10) 9 c t d (fun i => (o + B i) / Real.sqrt 6)
    E hs Q V U hz hV he, ← hE]
  exact self_moment_eleven_shift_test b v B hn ho hm hb hB E hs ht

end HarmonicMap
