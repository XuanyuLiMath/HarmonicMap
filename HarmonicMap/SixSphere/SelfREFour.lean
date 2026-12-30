module

public import HarmonicMap.SixSphere.SelfOddHead
public import HarmonicMap.SixSphere.SelfOddLimit
public import HarmonicMap.SixSphere.SelfOddSeries

/-!
# The even angular estimate on the odd round degrees

III.3B.2, `main.tex` lines 12208–12259. The improved raising
estimate only needs the reflection condition at degree three.
All series converge under finite mass and energy.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- **(RE4)** with the cubic at index zero, before including a source term. -/
theorem self_re_four (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    (V : ℕ → Fin 7 → 𝓛) (hV : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + 3))
    (ho : ∀ r, T (V 0 r) = -V 0 r)
    (hN : Summable (fun i => ∑ r, ‖V i r‖ ^ 2))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * ∑ r, ‖V i r‖ ^ 2)) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
    let N := fun i => ∑ r, ‖V i r‖ ^ 2
    let M := fun i => ∑ r, ⟪Q (V i r), V i r⟫
    let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
      (h i) (V i) r, V (i + 1) r⟫
    (1 - m) * (13.5 * N 0 + 51 * N 1 +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2)) ≤
    (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
      (∑' i, M i) - 2 * (∑' i, C i) := by
  intro ℓ δ Q h N M C
  obtain ⟨sM, sC⟩ := self_odd_series e (selfREWeight δ) (selfREArray δ)
    (fun i => 2 * i + 3) V hN hE
  refine self_odd_limit M C N m sM sC hN hE ?_ ?_
  · have hh : h 0 = 16 * 13 / 9 := by norm_num [h]
    unfold C
    rw [hh]
    exact self_odd_head e hT h₀ hm hs hl hv' hm₀ hm' hv (V 0) (V 1) (hV 0) ho (hV 1)
  · intro n
    exact self_odd_full e hs hl hv' hm₀ hv (fun i => V (i + 1)) (fun i => hV (i + 1)) n

end HarmonicMap
