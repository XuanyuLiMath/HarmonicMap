module

public import HarmonicMap.SixSphere.SelfMCEntries

/-!
# Paired tests on the six rows

III.6B.3 of `main.tex`. Both costs depend only on the
values of the two columns on the height interval.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Pass from angular components to the normalized scalar pairs of (6B.5). -/
theorem self_mc_rows
    (F : (ℝ → ℝ → ℝ → ℝ) → ℝ)
    (hf : ∀ X Y : ℝ → ℝ → ℝ → ℝ, (∀ B V t, 0 ≤ 1 - t ^ 2 → X B V t = Y B V t) →
      F X = F Y)
    (w y z n : ℝ)
    (h h' : ℝ → ℝ) (S N S' N' : ℝ → 𝕄) :
    let X := fun B V t => selfLVColumn B V t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    selfMCRows F w y z n X =
      selfMCPrice w y z n (F (selfLZEntry 1 0 0 0 1 0 2 0 h h'))
      (∑ u, ∑ v, F (selfLZEntry 1 1 12 0 7 1 14 (-2)
        (fun z => S z u v) (fun z => S' z u v)))
      (∑ u, ∑ v, F (selfLZEntry 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4)
        (fun z => S z u v) (fun z => S' z u v)))
      (∑ u, ∑ v, F (selfLZEntry 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3)
        (fun z => S z u v) (fun z => S' z u v)))
      (∑ u, ∑ v, F (selfLZEntry 1 0 4 0 5 0 10 0
        (fun z => N z u v) (fun z => N' z u v)))
      (∑ u, ∑ v, F (selfLZEntry 1 0 (-1) 0 0 0 0 0
        (fun z => N z u v) (fun z => N' z u v))) := by
  intro X
  have h := self_mc_entries h h' S N S' N'
  unfold selfMCRows selfMCMatrix
  congr 1
  · exact hf _ _ fun B V t ht => (h B V t ht 0 0).1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hf _ _ fun B V t ht => (h B V t ht u v).2.1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hf _ _ fun B V t ht => (h B V t ht u v).2.2.1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hf _ _ fun B V t ht => (h B V t ht u v).2.2.2.1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hf _ _ fun B V t ht => (h B V t ht u v).2.2.2.2.1
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hf _ _ fun B V t ht => (h B V t ht u v).2.2.2.2.2

end HarmonicMap
