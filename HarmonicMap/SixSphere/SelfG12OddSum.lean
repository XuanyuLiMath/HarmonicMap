module

public import HarmonicMap.SixSphere.SelfG12OddMixed
public import HarmonicMap.SixSphere.SelfG12OddDegree
public import HarmonicMap.SixSphere.SelfG12Parity
public import HarmonicMap.SixSphere.SelfLSSeries
public import HarmonicMap.SixSphere.SelfOddSum
import HarmonicMap.SixSphere.EvenSums

/-!
# Retaining the odd mass in the first localized comparison

III.1.20, `main.tex` lines 8978–9016. Combine the lower bound for the
mixed weight with the excess from the first identity in (S1).
The only occurrence of the mixed odd sum cancels in (GC).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The first line of (S1) retaining the mixed odd series.
The excess coefficient .4166 leaves .400 when combined with
the height lower bound .5166 and the mass identity. -/
theorem self_g_twelve_odd_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (hl : x (Fin.last 6) ≤ 0.16) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let B := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * (0.44 * D.M j + 0.4 * M j)) +
      9 / 22 * ((cDegree j - 22) * (0.44 * D.N j + 0.4 * N j))
    let A := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    let C := 11.7 * (6 / 13 * D.q 3 - D.M 3)
    D.m - 0.3 * D.kE ≤ (∑' i, A (2 * i)) + 5.4 * (∑' i, D.q (2 * i + 3)) +
      0.4166 * D.rOdd + (∑' i, B (2 * i + 5)) - C := by
  intro y r ζ D M N B A C
  let R := fun j => (sphericalEigenvalue 6 j - 24) * D.q j
  let J := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) *
    (0.44 * 0.84 * D.q j - 1.02 * (D.q j - D.M j)))
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu hharm hF hs
  obtain ⟨hM', hL', hN', hC'⟩ := self_ls_sums hu hharm hF hs
  obtain ⟨hq, hlam⟩ := self_spectral_parseval (x := x) hu ht
  have hA : Summable A :=
    ((hL.mul_left 0.4).add (hM.mul_left 2.1)).congr fun j => by unfold A D; ring
  have hB : Summable B := (self_ls_series hM hL hN hC hM' hL' hN' hC' 0.44 0.4).summable
  have hR : Summable R :=
    (hlam.summable.sub (hq.summable.mul_left 18)).congr fun j => by unfold R D; ring
  have hJ : Summable J := by
    have h' : Summable fun j => (sphericalEigenvalue 6 j - 24) * D.M j :=
      (hL.sub (hM.mul_left 24)).congr fun j => by unfold D; ring
    refine (((hR.mul_left (0.44 * 0.84)).sub
      ((hR.sub h').mul_left 1.02)).mul_left (13 / 44)).congr fun j => ?_
    unfold J R
    ring
  have hm : 0 ≤ ∑' i : ℕ, (B (2 * i + 5) - J (2 * i + 5)) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ 13 / 44 by norm_num)
      (self_g_twelve_odd_mixed hu hharm hF hs ht hX hl)
    rw [← tsum_mul_left] at h
    refine h.trans_eq (tsum_congr fun i => ?_)
    dsimp only [B, J, D, M, N, ζ, r, y]
    ring
  have hq0 (j : ℕ) (hj : 5 ≤ j) : 0 ≤ D.q j := by
    rw [sixHarmonics_q (show j ≠ 1 by omega)]
    exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have h (j : ℕ) (hj : 5 ≤ j) : A j ≤ 5.4 * D.q j + 0.4166 * R j + J j := by
    have he := self_g_twelve_odd_degree hj (hq0 j hj) ((degree_coupling hu hF hs ht).2.1 j
      (by omega))
    rw [show (0.4 + 0.5166 - 0.10 - 0.400 : ℝ) = 0.4166 by norm_num] at he
    exact he
  have he : 5.4 * D.q 3 - A 3 = C := by
    unfold A C
    rw [show sphericalEigenvalue 6 3 = 24 by norm_num [sphericalEigenvalue]]
    ring
  have hA₁ : A 1 = 0 := by simp [A, D, sixHarmonics]
  have hc := self_g_twelve_sum hA hq.summable hR hJ hB hA₁ hm h
  rw [he] at hc
  exact (self_spectral_cubic hu hharm hF hs).1.trans_le hc

end HarmonicMap
