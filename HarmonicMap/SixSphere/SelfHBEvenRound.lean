module

public import HarmonicMap.SixSphere.SelfHBTwoEven
public import HarmonicMap.SixSphere.SelfHBEvenTarget

/-!
# The even round estimate in the strong target

III.5H.1 and III.6A.1 of `main.tex`. Keep the (HT3) cubic mass and higher energy.
The mean, first mode and even quadratic are charged separately.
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

/-- Combined allocation of the even round terms of (RE11) in the strong frame. -/
theorem self_hb_even_round {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g b a₀ δ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) (hb : 0 ≤ b) (hb' : b ≤ a₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 12.48) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := 1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let I := fun t => b * ((12 / s t - 1.52 - δ) * (∑ k, ‖x t k‖ ^ 2) +
      (∑ k, ‖X t k‖ ^ 2) / s t)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H₀ := fun k ξ => (y k ξ + y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H₀ k (Z t η))
    let W' := fun k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H₀ k)) (Z t η) a)
    let A := fun k i t => (‖W' k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k i t‖ ^ 2) / s t
    let E := fun i => ∑ k, ∫ t, A k i t ∂ν
    let Z₂ := fun k => (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * y k ξ ∂μ) ^ 2
    let M := fun k => ∫ t, ‖V k 1 t‖ ^ 2 ∂ν
    let M₃ := fun k => ∫ t, ‖V k 3 t‖ ^ 2 ∂ν
    let U := selfOddMass (selfStrongTarget (selfRadialOdd T (P 2)))
    let R := selfEvenAngularMass e (selfStrongTarget (selfRadialEven T (P 2)))
    let L := fun j => sphericalEigenvalue 6 (2 * j + 4) *
      selfOddMass (selfStrongTarget (P (2 * j + 4)))
    Integrable I ν ∧ (∀ k i, Integrable (A k i) ν) ∧ Summable L ∧
      Summable (fun i => E (i + 4)) ∧
      a₀ * (E 0 - 14 * (∑ k, Z₂ k)) +
        (g * (E 1 - 5.12 * (∑ k, M k)) + 8.88 * (a₀ - g) * (∑ k, M k)) +
        (∫ t, I t ∂ν) + a₀ * (36 * (∑ k, M₃ k) + ∑' i, E (i + 4)) ≤
        a₀ * (∑' j, L j) + 8.88 * a₀ * U + (12.48 - δ) * a₀ * R := by
  intro B a r Z q d c F D x X ν s I P y H₀ V W' A E Z₂ M M₃ U R L
  let u' := fun k : Fin 6 => ‖selfRadialOdd T (P 2) k.castSucc‖ ^ 2
  let v := fun k : Fin 6 => ‖selfRadialEven T (P 2) k.castSucc‖ ^ 2 - Z₂ k
  let G := fun k t => b * ((12 / s t - 1.52 - δ) * ‖x t k‖ ^ 2 + ‖X t k‖ ^ 2 / s t)
  let N := fun (k : Fin 6) j => sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4) k.castSucc‖ ^ 2
  let e₀ := fun k i => ∫ t, A k i t ∂ν
  have h (k : Fin 6) : Integrable (G k) ν ∧ (∀ i, Integrable (A k i) ν) ∧ Summable (N k) ∧
      Summable (fun i => e₀ k (i + 4)) ∧
      a₀ * (e₀ k 0 - 14 * Z₂ k) + (g * (e₀ k 1 - 5.12 * M k) + 8.88 * (a₀ - g) * M k) +
        (∫ t, G k t ∂ν) + a₀ * (36 * M₃ k + ∑' i, e₀ k (i + 4)) ≤
        a₀ * (∑' j, N k j) + 8.88 * a₀ * u' k + (12.48 - δ) * a₀ * v k :=
    self_hb_two_even hu e f k hT h₀ hM hg ha hb hb' hd hd'
  have sl : HasSum L (∑ k, ∑' j, N k j) := by
    refine (hasSum_sum (s := Finset.univ) fun k _ => (h k).2.2.1.hasSum).congr_fun fun j => ?_
    simp only [L, N, self_hb_strong_mass, Finset.mul_sum]
  have se : HasSum (fun i => E (i + 4)) (∑ k, ∑' i, e₀ k (i + 4)) :=
    hasSum_sum (s := Finset.univ) fun k _ => (h k).2.2.2.1.hasSum
  have hh : U = ∑ k, u' k ∧ R = ∑ k, v k := self_hb_even_target hu e f hT h₀ hM
  have hi : I = fun t => ∑ k, G k t := by
    funext t
    simp only [I, G, Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib, mul_add]
  rw [hi]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1, fun k => (h k).2.1,
    sl.summable, se.summable, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1, se.tsum_eq, sl.tsum_eq, hh.1, hh.2]
  simpa only [E, e₀, Finset.sum_add_distrib, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) fun k _ => (h k).2.2.2.2

end HarmonicMap
