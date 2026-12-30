module

public import HarmonicMap.SixSphere.SelfHBOddCoordinate

/-!
# The odd reflection penalty in the strong frame

III.5D.2 and III.6A.1 of `main.tex`. Use the full odd zonal series in (FO3)
and the shifted quadratic of (OC1) once in the strong target.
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

/-- The simultaneous odd mean and quadratic estimate for the original smooth link. -/
theorem self_hb_odd_round {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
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
    let Y := fun t (k : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f k.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun k => (Y t k - Y (-t) k) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let J := fun t => ((∑ k, ‖X t k‖ ^ 2) + (12 - 24 * s t) * M t) / s t
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let O := fun i => selfRadialOdd T (selfStrongTarget (P (2 * i + 3)))
    let o := fun j => WithLp.toLp 2 (fun k => selfZonalCoeff ν (fun t => W t k) j)
    let F₀ := fun i => selfFOWeight (2 * i + 3) * ‖o (2 * i + 3)‖ ^ 2
    let G := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (O (i + 2))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H₀ := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H₀ k (Z t η))
    let W' := fun k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H₀ k)) (Z t η) a)
    let A := fun k i t => (‖W' k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k i t‖ ^ 2) / s t
    let E := fun i => ∑ k, ∫ t, A k i t ∂ν
    Integrable M ν ∧ Integrable J ν ∧ Summable G ∧ Summable F₀ ∧
      (∀ k i, Integrable (A k i) ν) ∧ Summable (fun i => E (2 * i + 4)) ∧
      (13.5 * g * (∫ t, M t ∂ν) + 1.44 * g * (∫ t, J t ∂ν)) + a₀ * (∑' i, F₀ i) +
        a₀ * (∑' i, E (2 * i + 4)) ≤
        a₀ * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) + ∑' i, G i) := by
  intro B a r Z q d c F D x X Y W ν s M J P O o F₀ G y H₀ V W' A E
  let e₀ := fun k i => ∫ t, A k (2 * i + 4) t ∂ν
  let m := fun k t => ‖x t k‖ ^ 2
  let H := fun k t => (‖X t k‖ ^ 2 + (12 - 24 * s t) * m k t) / s t
  let n := fun (k : Fin 6) j => ‖(2 : ℝ)⁻¹ • (P j k.castSucc - T (P j k.castSucc))‖ ^ 2
  let w := fun k i => selfFOWeight (2 * i + 3) * o (2 * i + 3) k ^ 2
  let u' := fun k i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * n k (2 * i + 7)
  have h (k : Fin 6) : Integrable (m k) ν ∧ Integrable (H k) ν ∧
      Summable (u' k) ∧ Summable (w k) ∧ (∀ i, Integrable (A k i) ν) ∧ Summable (e₀ k) ∧
      (13.5 * g * (∫ t, m k t ∂ν) + 1.44 * g * (∫ t, H k t ∂ν)) + a₀ * (∑' i, w k i) +
        a₀ * (∑' i, e₀ k i) ≤
        a₀ * (13.5 * n k 3 + 51 * n k 5 + ∑' i, u' k i) :=
    self_hb_odd_coordinate hu e f k hT h₀ hM hg ha
  have ho (i) : selfOddMass (O i) = ∑ k, n k (2 * i + 3) := by
    rw [selfOddMass, Fin.sum_univ_castSucc]
    simp only [O, selfRadialOdd, selfStrongTarget, Fin.castSucc_ne_last, ite_false,
      ite_true, n]
    simp
  have hs : HasSum G (∑ k, ∑' i, u' k i) := by
    refine (hasSum_sum (s := Finset.univ) fun k _ => (h k).2.2.1.hasSum).congr_fun fun i => ?_
    simp only [G, u', ho, show 2 * (i + 2) + 3 = 2 * i + 7 by omega, Finset.mul_sum]
  have hw : HasSum F₀ (∑ k, ∑' i, w k i) := by
    refine (hasSum_sum (s := Finset.univ) fun k _ => (h k).2.2.2.1.hasSum).congr_fun fun i => ?_
    simp only [F₀, w, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have he : HasSum (fun i => E (2 * i + 4)) (∑ k, ∑' i, e₀ k i) :=
    hasSum_sum (s := Finset.univ) fun k _ => (h k).2.2.2.2.2.1.hasSum
  have hj : J = fun t => ∑ k, H k t := by
    funext t
    simp only [J, H, M, m, ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  have hm : M = fun t => ∑ k, m k t := rfl
  rw [hm, hj]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1,
    integrable_finsetSum _ fun k _ => (h k).2.1, hs.summable, hw.summable,
    fun k => (h k).2.2.2.2.1, he.summable, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1, integral_finsetSum _ fun k _ => (h k).2.1,
    hw.tsum_eq, he.tsum_eq, hs.tsum_eq, ho, ho]
  simpa only [Finset.sum_add_distrib, Finset.mul_sum, mul_add, Nat.reduceMul, Nat.reduceAdd] using
    Finset.sum_le_sum (s := Finset.univ) fun k _ => (h k).2.2.2.2.2.2

end HarmonicMap
