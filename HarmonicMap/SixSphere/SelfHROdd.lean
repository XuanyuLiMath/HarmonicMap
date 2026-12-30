module

public import HarmonicMap.SixSphere.SelfHRCoordinate

/-!
# The odd angular energy above the cubic

III.3B.3, III.5B.2 and III.6A.1 of `main.tex`. Sum (RE12) in the strong target. The
first angular projection belongs to the original round row, retaining
the profile needed for every shifted linear coefficient.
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

/-- Reserve the first angular columns while paying the higher odd angular energy. -/
theorem self_hr_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let R := fun i => selfRadialEven T (selfStrongTarget (P (2 * i + 3)))
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    let N := ∑ i, ‖J.starProjection (R 1 i)‖ ^ 2
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H₀ := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H₀ k (Z t η))
    let W' := fun k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H₀ k)) (Z t η) a)
    let A := fun k i t => (‖W' k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k i t‖ ^ 2) / s t
    let E := fun i => ∑ k, ∫ t, A k i t ∂ν
    let B₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (R (i + 2))
    (∀ k i, Integrable (A k i) ν) ∧ Summable B₇ ∧ Summable (fun i => E (2 * i + 5)) ∧
      ∃ q : Fin 6 → ℕ → 𝓛,
        let L := fun j => ∑ k, ‖q k j‖ ^ 2
        let L₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * L (2 * i + 7)
        (∀ k j, Odd j → ∃ U : ℝ → 𝓗, selfCylProfile e (P j k.castSucc) U ∧
          selfCylProfile e (q k j) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) ∧
        (∀ k j, q k j ∈ sphericalHarmonic 6 j) ∧ (∀ k j, q k (2 * j) = 0) ∧
        (∀ k, HasSum (fun j => ‖q k j‖ ^ 2) (∫ t, ‖V k 1 t‖ ^ 2 ∂ν)) ∧ Summable L₇ ∧
        18.8 * L 5 + 0.60 * (∑' i, L₇ i) + 0.60 * (∑' i, E (2 * i + 5)) ≤
          18.8 * (selfOddMass (R 1) - N) + 30 * N + 0.60 * (∑' i, B₇ i) := by
  intro B a r Z ν s P R J N y H₀ V W' A E B₇
  let v := fun (k : Fin 6) j => (2 : ℝ)⁻¹ • (P j k.castSucc + T (P j k.castSucc))
  let n := fun k j => ‖v k j‖ ^ 2
  let b := fun k i => sphericalEigenvalue 6 (2 * i + 7) * n k (2 * i + 7)
  let M := fun k => ‖J.starProjection (v k 5)‖ ^ 2
  let C := fun k i => ∫ t, A k (2 * i + 5) t ∂ν
  have h (k : Fin 6) := self_hr_coordinate hu e f k hT h₀ hM
  let q := fun k => Classical.choose (h k).2.2.2
  let l := fun k j => ‖q k j‖ ^ 2
  let w := fun k i => sphericalEigenvalue 6 (2 * i + 7) * l k (2 * i + 7)
  have hq (k : Fin 6) := Classical.choose_spec (h k).2.2.2
  have hl (k) : Summable (w k) := (hq k).2.2.2.2.1
  have hb (k) : Summable (b k) := (h k).2.1
  have hc (k) : Summable (C k) := (h k).2.2.1
  have hi (k) :
      18.8 * l k 5 + 0.60 * (∑' i, w k i) + 0.60 * (∑' i, C k i) ≤
        18.8 * (n k 5 - M k) + 30 * M k + 0.60 * (∑' i, b k i) := (hq k).2.2.2.2.2
  have hr (i) : selfOddMass (R i) = ∑ k, n k (2 * i + 3) := by
    rw [selfOddMass, Fin.sum_univ_castSucc]
    simp only [R, selfRadialEven, selfStrongTarget, Fin.castSucc_ne_last, ite_false,
      ite_true, n, v]
    simp
  have hN : N = ∑ k, M k := by
    unfold N
    rw [Fin.sum_univ_castSucc]
    simp only [R, selfRadialEven, selfStrongTarget, Fin.castSucc_ne_last, ite_false,
      ite_true, M, v]
    simp
  have hB : HasSum B₇ (∑ k, ∑' i, b k i) := by
    refine (hasSum_sum (s := Finset.univ) fun k _ => (hb k).hasSum).congr_fun fun i => ?_
    simp only [B₇, b, hr, show 2 * (i + 2) + 3 = 2 * i + 7 by omega, Finset.mul_sum]
  have hC : HasSum (fun i => E (2 * i + 5)) (∑ k, ∑' i, C k i) :=
    hasSum_sum (s := Finset.univ) fun k _ => (hc k).hasSum
  refine ⟨fun k => (h k).1, hB.summable, hC.summable, q, ?_⟩
  intro L L₇
  have hL : HasSum L₇ (∑ k, ∑' i, w k i) := by
    refine (hasSum_sum (s := Finset.univ) fun k _ => (hl k).hasSum).congr_fun fun i => ?_
    simp only [L₇, L, w, l, Finset.mul_sum]
  refine ⟨fun k => (hq k).1, fun k => (hq k).2.1, fun k => (hq k).2.2.1,
    fun k => (hq k).2.2.2.1, hL.summable, ?_⟩
  rw [hL.tsum_eq, hC.tsum_eq, hB.tsum_eq, hr, hN]
  simpa only [L, l, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum,
    Nat.reduceMul, Nat.reduceAdd] using Finset.sum_le_sum (s := Finset.univ) fun k _ => hi k

end HarmonicMap
