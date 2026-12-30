module

public import HarmonicMap.SixSphere.SelfG15High
public import HarmonicMap.SixSphere.SelfHighSum
public import HarmonicMap.SixSphere.SelfLSSeries
public import HarmonicMap.SixSphere.CoreEven
import HarmonicMap.SixSphere.EvenSums

/-!
# Higher even diagonal terms of the localized comparison

III.1.23, `main.tex` lines 9667–9691. Keep both low coefficients
before the two adjacent payments. Subtract 1.44 from each degree for
the costs and the reserve of .885 used in III.1.27.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The higher even coefficients in (J10) after including the six-axis multiplier. -/
theorem self_g_fifteen_high_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.754)
    (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    {H : ℝ} (hH : 0.5166 ≤ H) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let G : ℝ := 0.672741
    let J : ℝ := 1.859112
    let L : ℝ := 0.12996
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let P := fun j => 0.30 * (13 / 44) * ((sphericalEigenvalue 6 j - 24) * M j)
    (12 * H + 6.65) * D.q 4 + (42 * H + 3.9) * D.q 6 +
      (∑' i, (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 1.40) * D.q (2 * i + 8)) ≤
        (∑' i, tail (2 * i + 4)) - G * 0.265 * spread x * D.U +
          (∑' i, P (2 * i + 4)) - 1.44 * D.U := by
  intro y r ζ D M G J L tail P
  have st : Summable fun i : ℕ => tail (2 * i + 4) := by
    simpa only [mul_zero, add_zero] using self_high_summable hu hharm hF hs ht G H L J 0
  have su : Summable fun i : ℕ => D.q (2 * i + 4) :=
    (even_degree_identity (x := x) hu hs ht).2.2.1
  obtain ⟨hM, hL, -, -⟩ := self_ls_sums hu hharm hF hs
  have sp : Summable P :=
    ((hL.sub (hM.mul_left 24)).mul_left (0.30 * (13 / 44))).congr fun j => by
      dsimp only [P, M, ζ, r, y, D]
      ring
  have sp' : Summable fun i : ℕ => P (2 * i + 4) :=
    sp.comp_injective (i := fun i : ℕ => 2 * i + 4) fun _ _ h => by simpa using h
  let f := fun i : ℕ => tail (2 * i + 4) - G * 0.265 * spread x * D.q (2 * i + 4) +
    P (2 * i + 4) - 1.44 * D.q (2 * i + 4)
  have hf := ((st.hasSum.sub (su.hasSum.mul_left (G * 0.265 * spread x))).add
    sp'.hasSum).sub (su.hasSum.mul_left 1.44)
  have sf : Summable f := hf.summable
  let g := fun i : ℕ =>
    (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 1.40) * D.q (2 * i + 8)
  obtain ⟨_, hΛ⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hi : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
  have sq : Summable (fun i => D.q (2 * i + 8)) :=
    (self_spectral_parseval (x := x) hu ht).1.summable.comp_injective hi
  have sg : Summable g :=
    (((hΛ.comp_injective hi).mul_left 0.546).sub
      (sq.mul_left (25 + 1.40))).congr fun i => by
        dsimp only [Function.comp_apply, g, D]
        ring
  have h4 : (12 * H + 6.65) * D.q 4 ≤ f 0 := by
    simpa only [ite_true] using self_g_fifteen_high hu hF hs ht hX h₆ hl hd hH
      (by decide : Even 4) (Or.inl rfl)
  have h6 : (42 * H + 3.9) * D.q 6 ≤ f 1 := by
    simpa only [ite_false, ite_true, show (6 : ℕ) ≠ 4 by decide] using
      self_g_fifteen_high hu hF hs ht hX h₆ hl hd hH (by decide : Even 6) (Or.inr (Or.inl rfl))
  have h8 (i : ℕ) : g i ≤ f (i + 2) := by
    dsimp only [f]
    rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega]
    have h := self_g_fifteen_high hu hF hs ht hX h₆ hl hd hH
      (show Even (2 * i + 8) from ⟨i + 4, by omega⟩) (Or.inr (Or.inr (by omega)))
    simpa only [ite_false, show 2 * i + 8 ≠ 4 by omega, show 2 * i + 8 ≠ 6 by omega] using h
  refine le_trans (b := ∑' i, f i) ?_ hf.tsum_eq.le
  rw [← sf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  exact add_le_add (add_le_add h4 h6) (sg.tsum_le_tsum h8 ((summable_nat_add_iff 2).mpr sf))

end HarmonicMap
