module

public import HarmonicMap.SixSphere.SelfPolarized
public import HarmonicMap.SixSphere.SelfEASplit

/-!
# Cancellation of the six-axis stress term

III.1.19, `main.tex` lines 8820–8842 and 8898–8907.
In the diagonal inequality keep the contribution from the seventh
axis separate. On the other axes the signed variation exactly
cancels the stress term in (LS).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem ls_stress_cancel {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    {x : Fin 7 → ℝ} (hx : Antitone x) (h₆ : 0 < x 5) (G : Fin 7 → ℝ)
    (p t y : ℝ) (c : Fin 7 → ℝ)
    (hc : ∀ i : Fin 6, c i.castSucc = -(3 * p / (110 * β * ρ)) *
        (x i.castSucc - y) / x i.castSucc) :
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    (-(2 * β * ρ)) / t * (∑ i : Fin 6, x i.castSucc * c i.castSucc * G i.castSucc) =
      p * (3 / 22 * (2 / (5 * t) * ∑ i, r i * G i)) := by
  intro r
  have hG : (∑ i, r i * G i) = ∑ i : Fin 6, (x i.castSucc - y) * G i.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hne (i : Fin 6) : i.castSucc ≠ Fin.last 6 := (show i.castSucc < Fin.last 6 from i.isLt).ne
    simp only [r, ite_eq_right (hne _), ite_eq_left rfl, zero_mul, add_zero]
  rw [hG]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : 0 < x i.castSucc := h₆.trans_le
    (hx (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
  rw [hc, mul_div_cancel₀ _ hi.ne']
  field_simp
  ring

/-- After the diagonal correction the six-axis cubic functional contributes
the variance term and the two spectral sums of (LS). -/
theorem self_ls_cancel {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (h₆ : 0 < x 5) (hl : x (Fin.last 6) ≤ 1)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (p : ℝ) (c : Fin 7 → ℝ)
    (hc : ∀ i : Fin 6, c i.castSucc = -(3 * p / (110 * β * ρ)) *
      (x i.castSucc - (7 - x (Fin.last 6)) / 6) / x i.castSucc) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let t := linkEnergy u - 6
    let z := t / firstHarmonicMass u
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫ ∂μ
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / t
    p * (9 * (Q / t)) +
      -(2 * β * ρ) / t * (∑ i : Fin 6, x i.castSucc * c i.castSucc * G i.castSucc) =
      p * (13 / 11 * (v / z) + 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * M j) +
        9 / 22 * ∑' j, (cDegree j - 22) * N j) := by
  intro y r v t z ζ G Q M N
  have hv : (∑ i, r i ^ 2) / 7 = v := by
    rw [Fin.sum_univ_castSucc]
    have hne (i : Fin 6) : i.castSucc ≠ Fin.last 6 := (show i.castSucc < Fin.last 6 from i.isLt).ne
    simp only [r, ite_eq_right (hne _), ite_eq_left rfl, zero_pow (by decide : 2 ≠ 0), add_zero]
    apply (div_eq_iff (by norm_num : (7 : ℝ) ≠ 0)).mpr
    rw [mul_comm]
    exact (self_ea_split (frame_weights hF hs).2.2 hl).1
  let K := (∫ ξ, gradNormSq (homExt u) ξ * ζ ξ ∂μ) / t
  have hk : K = 2 / (5 * t) * (∑ i, r i * G i) := (self_six_axis_cubic hu hharm hF hs).2.1
  have h : 9 * (Q / t) = 13 / 11 * (((∑ i, r i ^ 2) / 7) / z) - 3 / 22 * K +
      13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ∑' j, (cDegree j - 22) * N j := (self_six_axis_cubic hu hharm hF hs).2.2
  rw [h, hv, hk, ls_stress_cancel hβ hρ hF.antitone h₆ G p t y c hc]
  ring

end HarmonicMap
