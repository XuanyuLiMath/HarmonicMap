module

public import HarmonicMap.SixSphere.SelfCylPrices
public import HarmonicMap.SixSphere.SelfCylTailMass
public import HarmonicMap.SixSphere.SelfCylTail
public import HarmonicMap.SixSphere.SelfCylSummable

/-!
# Mass and energy data for the weak round estimates

III.2A.1 and III.4E.3 of `main.tex`. The first four columns
and the sum of all remaining columns account for the whole row.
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

/-- All angular masses in the two comparisons come from the same decomposition. -/
theorem self_cyl_table {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let Z := fun j => (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
    let X := fun i => ∫ t, ‖V i t‖ ^ 2 ∂ν
    let H := fun t => ∑' i : ℕ, ‖V (i + 4) t‖ ^ 2
    ∃ (p : ℕ → ℕ → 𝓛) (q : ℕ → ℝ),
      (∀ j, ∃ W : ℝ → 𝓗, selfCylProfile e (P j) W ∧
        ∀ i, selfCylProfile e (p j i) (fun z => (sphericalHarmonic 5 i).starProjection (W z))) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j) ∧
      (∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (X i)) ∧
      Integrable H ν ∧ HasSum q (∫ t, H t ∂ν) ∧
      Summable (fun j => sphericalEigenvalue 6 j * ‖p j 2‖ ^ 2) ∧
      (∀ j, 0 ≤ q j) ∧
      (∀ j, ‖P j‖ ^ 2 = ‖p j 0‖ ^ 2 + ‖p j 1‖ ^ 2 + ‖p j 2‖ ^ 2 + ‖p j 3‖ ^ 2 + q j) ∧
      (∀ j i, j < i → ‖p j i‖ ^ 2 = 0) ∧ (∀ j, j < 4 → q j = 0) ∧
      (∀ j, P j = 0 → (∀ i, ‖p j i‖ ^ 2 = 0) ∧ q j = 0) ∧
      (∀ j, ‖p j 0‖ ^ 2 = Z j) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j) ∧
      (∀ j i, T (p j i) = ((-1 : ℝ) ^ (j + i)) • p j i) ∧
      (∀ j i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2) ∧
      Summable (fun j => (2.33 * sphericalEigenvalue 6 (2 * j + 7) - 47.78) *
        (‖P (2 * j + 7)‖ ^ 2 - Z (2 * j + 7))) ∧
      (Integrable (fun t => (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V 2 t‖ ^ 2) ν ∧
        (∫ t, (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V 2 t‖ ^ 2 ∂ν) ≤
          ∑' j, (sphericalEigenvalue 6 j - 11.26) * ‖p j 2‖ ^ 2) ∧
      ((∀ ξ, y (-ξ) = -y ξ) →
        Integrable (fun t => (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V 2 t‖ ^ 2) ν ∧
        (∫ t, (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V 2 t‖ ^ 2 ∂ν) ≤
          ∑' j, (2 / 3 * sphericalEigenvalue 6 j - 6) * ‖p j 2‖ ^ 2) := by
  intro I a F V ν P Z X H
  obtain ⟨p, hw, hp, hz, hr, hs, he, ho⟩ := self_cyl_prices hy e hT h₀ hM
  let q := fun j => ‖P j‖ ^ 2 - (‖p j 0‖ ^ 2 + ‖p j 1‖ ^ 2 + ‖p j 2‖ ^ 2 + ‖p j 3‖ ^ 2)
  have hq := self_cyl_tail (P := P) (p := p) (fun j => (hr j).2.1) (fun j i => (hp j i).2.2)
  have hm (i : ℕ) : HasSum (fun j => ‖p j i‖ ^ 2) (X i) := (hs i).1
  obtain ⟨hi, hsum⟩ := self_cyl_tail_mass hy e p hm
  have hZ (j : ℕ) : Z j ≤ ‖P j‖ ^ 2 := by
    refine le_of_eq_of_le (hz j).symm (le_trans ?_ (hr j).2.1.le)
    exact Finset.single_le_sum (f := fun i => ‖p j i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.succ_pos j))
  obtain ⟨hse, hso⟩ := self_cyl_summable hy (z := Z) (fun _ => sq_nonneg _) hZ
  refine ⟨p, q, hw, fun j i => (hp j i).1, hm, hi, hsum, (hs 2).2, fun j => (hq j).1, ?_, ?_,
    fun j => (hq j).2.1, ?_, hz, fun j => (hr j).1, fun j i => (hp j i).2.1,
    fun j => (hr j).2.2, hse, hso, he, ho⟩
  · intro j
    unfold q
    rw [add_comm _ (‖P j‖ ^ 2 - _), sub_add_cancel]
  · intro j i hj
    simp [(hp j i).2.2 hj]
  · intro j hj
    obtain ⟨h, h'⟩ := (hq j).2.2 hj
    exact ⟨fun i => by simp [h i], h'⟩

end HarmonicMap
