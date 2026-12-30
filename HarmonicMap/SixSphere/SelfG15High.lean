module

public import HarmonicMap.SixSphere.SelfG12Slice
public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.SelfCenteredFourth
import HarmonicMap.SixSphere.ExteriorDegree
import HarmonicMap.SixSphere.DegreeParity

/-!
# Higher even degrees in the localized comparison

III.1.23, `main.tex` lines 9667–9691. The ordinary moment in (HC)
covers the centered moment on the same downward slices. At degree
four retain the concentration gain in (ZD). At the higher degrees
use the general contraction estimate.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem g_fifteen_high_four {X d H q m M C θ : ℝ}
    (hX : X ≤ 1.754) (hd : d ≤ 0.25) (hq : 0 ≤ q)
    (hθ : θ * q = q - 15 / 8 * m) (hg : 0.1445 * q ≤ θ * q)
    (hc : C ≤ (0.20 * X + 5.90 * θ) * q) (hM : -0.397 * (8 / 15 * q - m) ≤ M) :
    let G : ℝ := 0.672741
    let J : ℝ := 1.859112
    let L : ℝ := 0.12996
    (12 * H + 6.65) * q ≤
      (H * (36 - 24) + 0.3 * (36 - 6) + 8 * G + J + L * (36.25 + 100 / 40)) * q -
        (0.4 * 36 + 2.1 - 13 / 44 * 0.44 * (36 - 24) + 8 * G + J +
          L * (36.25 + 12.5 / 40)) * m - 5 * L * C - G * 0.265 * d * q +
        0.30 * (13 / 44) * ((36 - 24) * M) - 1.44 * q := by
  dsimp only
  linarith only [hq, hθ, hg, hc, hM, mul_le_mul_of_nonneg_right hX hq,
    mul_le_mul_of_nonneg_right hd hq]

private theorem g_fifteen_high_regular {j : ℕ} (hj : j = 6 ∨ 8 ≤ j)
    {X d H q m M C : ℝ} (hX : X ≤ 1.754) (hd : d ≤ 0.25) (hH : 0.5166 ≤ H)
    (hq : 0 ≤ q) (hc : C ≤ 17 / 8 * X * q)
    (hT : 0 ≤ 2 * j / (2 * j + 7 : ℝ) * q - m)
    (hM : -0.397 * (2 * j / (2 * j + 7 : ℝ) * q - m) ≤ M) :
    let G : ℝ := 0.672741
    let J : ℝ := 1.859112
    let L : ℝ := 0.12996
    let Y := H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6) +
      8 * G + J + L * (36.25 + 100 / nuDegree j)
    let Z := 0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24)
      + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)
    (if j = 6 then 42 * H + 3.9 else 0.546 * sphericalEigenvalue 6 j - 25 - 1.40) * q ≤
      Y * q - Z * m - 5 * L * C - G * 0.265 * d * q +
        0.30 * (13 / 44) * ((sphericalEigenvalue 6 j - 24) * M) - 1.44 * q := by
  intro G J L Y Z
  let f := 2 * j / (2 * j + 7 : ℝ)
  let W := 0.30 * (13 / 44) * (sphericalEigenvalue 6 j - 24)
  have he : 66 ≤ sphericalEigenvalue 6 j := by
    have hj' : (6 : ℝ) ≤ j := by exact_mod_cast (show 6 ≤ j by omega)
    unfold sphericalEigenvalue
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 6)]
  have hν : 0 ≤ 12.5 / nuDegree j := by unfold nuDegree; positivity
  have hW : 0 ≤ W := by unfold W; linarith only [he]
  have hZ : 0 ≤ Z - 0.397 * W := by
    unfold Z W G J L
    linarith only [he, hν]
  have hm : Z * m - W * M ≤ Z * (f * q) := by
    change 0 ≤ f * q - m at hT
    change -0.397 * (f * q - m) ≤ M at hM
    linarith only [mul_nonneg hZ hT, mul_le_mul_of_nonneg_left hM hW]
  suffices hk : (if j = 6 then 42 * H + 3.9 else 0.546 * sphericalEigenvalue 6 j - 25 - 1.40) ≤
      Y - Z * f - 5 * L * (17 / 8 * X) - G * 0.265 * d - 1.44 by
    unfold W at hm
    unfold L at hk ⊢
    linarith only [mul_le_mul_of_nonneg_right hk hq, hm, hc]
  rcases hj with rfl | hj
  · norm_num [Y, Z, f, G, J, L, sphericalEigenvalue, nuDegree]
    linarith only [hX, hd]
  · rw [ite_eq_right (show j ≠ 6 by omega)]
    have hf : f ≤ 1 := by
      unfold f
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hz := mul_le_of_le_one_right (show 0 ≤ Z by linarith only [hW, hZ]) hf
    have hp : 0 ≤ sphericalEigenvalue 6 j - 24 := by linarith only [he]
    unfold Y Z G J L
    unfold Z G J L at hz
    rw [show 100 / nuDegree j = 8 * (12.5 / nuDegree j) by ring]
    linarith only [hz, hν, he, mul_le_mul_of_nonneg_right hH hp, hX, hd]

/-- **III.1.23, (HC) with the centered moment.** The diagonal coefficient
at a higher even degree, including the common cost on the even mass. -/
theorem self_g_fifteen_high {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.754)
    (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    {H : ℝ} (hH : 0.5166 ≤ H) {j : ℕ} (hev : Even j) (hj : j = 4 ∨ j = 6 ∨ 8 ≤ j) :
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
    (if j = 4 then 12 * H + 6.65 else if j = 6 then 42 * H + 3.9
      else 0.546 * sphericalEigenvalue 6 j - 25 - 1.40) * D.q j ≤
      tail j - G * 0.265 * spread x * D.q j +
        0.30 * (13 / 44) * ((sphericalEigenvalue 6 j - 24) * M j) - 1.44 * D.q j := by
  intro y r ζ D M G J L tail
  have hqj : D.q j = degreeMass u j / D.t := ite_eq_right (by omega)
  have hq : 0 ≤ D.q j := hqj.symm ▸ div_nonneg (degreeMass_nonneg u j) (sub_pos.mpr ht).le
  have hT : 0 ≤ 2 * j / (2 * j + 7 : ℝ) * D.q j - D.M j ∧
      -0.397 * (2 * j / (2 * j + 7 : ℝ) * D.q j - D.M j) ≤ M j := by
    obtain ⟨h₁, h₂, -⟩ := self_g_twelve_slice hu hF hs ht
      (hX.trans (by norm_num)) h₆ hl hd (j := j) (by omega)
    exact ⟨h₁, h₂⟩
  rcases hj with rfl | hj
  · have hc : contractionCost u 4 / D.t ≤ (0.20 * x 0 + 5.90 * D.θ₄) * D.q 4 := by
      rw [hqj, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (contractionCost_four_le hF hs ht) (sub_pos.mpr ht).le
    have hθ : D.θ₄ * D.q 4 = D.q 4 - 15 / 8 * D.M 4 := by
      change D.θ₄ * (degreeMass u 4 / D.t) =
        degreeMass u 4 / D.t - 15 / 8 * (weightedMass u 4 / D.t)
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, (theta_mul u ht x).2]
    have hcon : 3 * x 5 / 11 * D.q 4 ≤ D.θ₄ * D.q 4 := by
      rw [hqj, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (self_centered_fourth hF hs ht) (sub_pos.mpr ht).le
    have hg : 0.1445 * D.q 4 ≤ D.θ₄ * D.q 4 := by
      linarith only [hcon, hq, mul_le_mul_of_nonneg_right h₆ hq]
    have hm := hT.2
    rw [show 2 * ((4 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ) + 7) = 8 / 15 by norm_num] at hm
    unfold tail
    rw [ite_eq_left rfl, show sphericalEigenvalue 6 4 = 36 by norm_num [sphericalEigenvalue],
      show nuDegree 4 = 40 by norm_num [nuDegree]]
    exact g_fifteen_high_four hX hd hq hθ hg hc hm
  · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i + 4 := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 2, by omega⟩
    have hc : contractionCost u j / D.t ≤ 17 / 8 * x 0 * D.q j := by
      rw [hqj, ← mul_div_assoc, hi]
      exact div_le_div_of_nonneg_right (contractionCost_le hF hs i) (sub_pos.mpr ht).le
    rw [ite_eq_right (show j ≠ 4 by omega)]
    exact g_fifteen_high_regular hj hX hd hH hq hc hT.1 hT.2

end HarmonicMap
