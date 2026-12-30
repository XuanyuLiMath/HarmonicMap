module

public import HarmonicMap.SixSphere.SelfEvenCollect
public import HarmonicMap.SixSphere.SelfEvenDiagonal
public import HarmonicMap.SixSphere.SelfEvenRaise
public import HarmonicMap.SixSphere.SelfEvenFull
public import HarmonicMap.SixSphere.SelfREOne
public import HarmonicMap.SixSphere.SelfOddEnergy
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeParity

/-!
# The retained even tail in the rotated comparison

III.3C.1, `main.tex` lines 12429–12469. Apply the bounds for the
degrees four and six and the entire higher tail to the actual
harmonic projections, in one fixed target frame.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(RE8)**. In addition to the retained energy, the coefficient `K`
remains available on degree four for the next square completion. -/
theorem self_re_eight {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {H : ℝ} (hH : 0.9045 ≤ H) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let n := degreeMass u
    let m := Real.sqrt v
    (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (22.8 * H + 4.95 + 20.5 * m) * n 4 ≤
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
      1.9 * ((12 * H + 10.5) * n 4 + (42 * H + 5.5) * n 6 +
        (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * n (2 * i + 8)) -
        12.51 * Real.sqrt (n 4 * n 6) - 10 * Real.sqrt (n 6 * n 8) -
        0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2)))) -
      (∑' i : ℕ, M (2 * i + 4)) - 2 * (∑' i : ℕ, C (2 * i + 4)) := by
  intro ℓ v δ Ξ M V h D C n m
  obtain ⟨sn, se, -⟩ := degreeMass_sums hu
  obtain ⟨sM, sC, -⟩ := self_re_one hu hharm hF f hs hl hv'
  have h7 := (frame_facts hF hs).2.1
  obtain ⟨hd, -, -, hd', -⟩ := self_re_spread h7 hl hv'
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm' : m ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  have hm₂ : v = m ^ 2 := (Real.sq_sqrt hv).symm
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  have hM (j) : M j = ∑ i, ⟪Q (V j i), V j i⟫ := by
    refine Eq.trans ?_ (self_re_pairing hu e f (selfREWeight δ) j j)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (· * ‖harmonicPart u j ξ‖ ^ 2) ((self_re_weight e hd).2.2 ξ)
  have hN (j) : n j = ∑ i, ‖V j i‖ ^ 2 := (self_rotation_mass hu f j).symm
  have hV (j i) : V j i ∈ sphericalHarmonic 6 j := harmonicProj_mem _ _ _
  refine self_even_collect hm hm' hH (degreeMass_nonneg u) sn.summable se.summable
    sM sC ?_ ?_ ?_
  · rw [hM, hN]
    exact self_even_diagonal e hd hd' (V 4) (hV 4)
  · rw [hN, hN, ← hm₂]
    have hh : h 4 = 16 * (2 * 4 + 7) / 9 := by norm_num [h]
    unfold C
    rw [hh]
    exact self_even_raise e h7 hl hv' (V 4) (V 6) (hV 4) (hV 6)
  · have hi (k : ℕ) : Function.Injective (fun i : ℕ => 2 * i + k) :=
      fun _ _ h => by simpa using h
    refine self_even_limit (fun i => M (2 * i + 6)) (fun i => C (2 * i + 6))
      (fun i => n (2 * i + 6)) m (sM.comp_injective (hi 6)) (sC.comp_injective (hi 6))
      (sn.summable.comp_injective (hi 6)) (se.summable.comp_injective (hi 8)) ?_
    intro k
    simp only [hN, hM]
    exact self_even_full e h7 hl hv' hm hm' hm₂ (fun i => V (2 * i + 6))
      (fun i => hV _) k

end HarmonicMap
