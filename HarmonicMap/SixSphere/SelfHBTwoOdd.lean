module

public import HarmonicMap.SixSphere.SelfHBTwoColumn
public import HarmonicMap.SixSphere.SelfHBTwoCost
public import HarmonicMap.SixSphere.SelfHBTwoOddPrice
public import HarmonicMap.SixSphere.SelfHBTwoOddFull
public import HarmonicMap.SixSphere.SelfHBTwoOddSummable
public import HarmonicMap.SixSphere.SelfHBTwoOddMass
public import HarmonicMap.SixSphere.SelfCylTail
public import HarmonicMap.SixSphere.SelfCylZonalParity
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Odd strong coordinate at even angular degrees

III.5D.2 and III.6A.1 of `main.tex`. The (OC1) cost and the full zonal term
in (FO3) use the same projections as the even angular tail of III.5B.2.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Simultaneous odd spherical estimate in one strong coordinate. -/
theorem self_hb_two_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g a₀ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := -1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun ξ => (y ξ - y (-ξ)) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := fun t => ‖x t k‖ ^ 2
    let J := fun t => (‖X t k‖ ^ 2 + (12 - 24 * s t) * m t) / s t
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let n := fun j => ‖(2 : ℝ)⁻¹ • (P j - T (P j))‖ ^ 2
    let z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
    let R := fun i => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let G := fun (v : ℕ → ℝ) i => R i * v (2 * i + 7)
    let L := fun (v : ℕ → ℝ) => 13.5 * v 3 + 51 * v 5 + ∑' i, G v i
    let V := fun i t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W' := fun i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    let A := fun i t => (‖W' i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / s t
    let E := fun i => ∫ t, A (2 * i + 4) t ∂ν
    Integrable m ν ∧ Integrable J ν ∧ Summable (G n) ∧ Summable (G z) ∧
      (∀ i, Integrable (A i) ν) ∧ Summable E ∧
      (13.5 * g * (∫ t, m t ∂ν) + 1.44 * g * (∫ t, J t ∂ν)) + a₀ * L z +
        a₀ * (∑' i, E i) ≤ a₀ * L n := by
  intro B a r Z q d c F D x X y H ν s m J P n z R G L V W' A E
  have ha' : ‖a‖ = 1 := e.norm_eq_one _
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have sn : Summable (G n) := self_hb_two_odd_summable hy T
  have im : Integrable m ν := self_xo_integrable a ha'
    ((continuousOn_pi.mp (self_ec_profile hu e f c 2).1 k).norm.pow 2)
  obtain ⟨p, -, hp, hz, hr, hs, hm, hi, hh⟩ := self_hb_two_column hu e f k true hT h₀ hM
  obtain ⟨-, -, ij, hJ⟩ := self_hb_two_cost (d := fun t => ‖X t k‖ ^ 2) im 0 0
    (self_angular_poles a ha').1 hi
  have hP := (self_cyl_parity hu (f k.castSucc) a).2.2.2.2
  have hZ := (self_cyl_zonal_parity hu (f k.castSucc) a ha').2
  let v := fun j => ‖p j 2‖ ^ 2
  let w := fun j i => ‖p j (2 * i + 4)‖ ^ 2
  have hb (j) (hj : Odd j) : z j + v j + (∑ i ∈ Finset.range (j + 1), w j i) ≤ n j := by
    have hn := Nat.not_even_iff_odd.mpr hj
    have h₁ : ‖p j 0‖ ^ 2 = z j := (hz j).trans (congrArg (fun x : ℝ => x ^ 2) (hZ j hn))
    have h₂ : (∑ i ∈ Finset.range (j + 1), p j i) = P j :=
      (hr j).1.trans ((hP j).trans (ite_eq_right hn))
    rw [← h₁]
    exact self_hb_two_odd_mass (T := T) (p := p j) hj h₂
      (fun i => (hp j i).2.1) (fun i => (hp j i).2.2) (hr j).2.2
  have hv (j i) : ‖p (2 * j) i‖ ^ 2 = 0 := by
    have h := self_cyl_tail (P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => H ξ))
      (p := p) (fun i => (hr i).2.1) (fun i k => (hp i k).2.2)
    have h₁ := (h (2 * j)).2.2 ((hP _).trans (ite_eq_left (even_two_mul j)))
    simp [h₁.1 i]
  have h₁ : v 1 = 0 := by simp [v, (hp 1 2).2.2 (by decide)]
  have h := self_hb_two_odd_price (m := v) (fun _ => sq_nonneg _) hm h₁ (fun j => hv j 2)
    (hs 2).2.2.1 hh hg ha
  have hE (i) : 0 ≤ E i := by
    apply integral_nonneg_of_ae
    filter_upwards [(self_angular_poles a ha').1] with t ht
    have hi : 0 ≤ sphericalEigenvalue 5 (2 * i + 4) := by
      unfold sphericalEigenvalue
      push_cast
      exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hi (sq_nonneg _))) ht.le
  obtain ⟨sz, se, h'⟩ := self_hb_two_odd_full (v := v) (z := z) (n := n) (m := w)
    (hg.trans ha) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun j i h => by simp [w, (hp j (2 * i + 4)).2.2 h]) (fun j i => hv j (2 * i + 4))
    hE (fun i => (hs (2 * i + 4)).2.2.2) hb sn h
  refine ⟨im, ij, sn, sz, fun i => (hs i).2.1, se, ?_⟩
  change (∫ t, J t ∂ν) = _ at hJ
  rw [hJ]
  exact h'

end HarmonicMap
