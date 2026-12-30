module

public import HarmonicMap.Defs.SelfME
public import HarmonicMap.SixSphere.SelfLFColumns
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The scaled low pairing

III.6B.4 of `main.tex`. The same fraction acts on a profile and
its weighted derivative before either column is evaluated.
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

private theorem me_scaled (B V t x y z h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) (a : 𝔽) :
    selfLFColumn B V t (x * h) (y • S) (z • N) (x * h') (y • S') (z • N') a =
      selfMEAct x y z (selfLFTrace B V t h h') (selfLFSym B V t S S')
        (selfLFSkew B V t N N') a := by
  unfold selfMEAct selfLFColumn
  congr 1
  · unfold selfLFTrace
    ring
  · unfold selfLFSym
    module
  · unfold selfLFSkew
    module

/-- The rescaled pairing has the same two input columns as the original one. -/
theorem self_me_form (b v F : 𝔽) (t x y z h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄)
    (hs : Sᵀ = S) (hn : Nᵀ = -N) (hs' : S'ᵀ = S') (hn' : N'ᵀ = -N') :
    selfMEForm b v F t x y z h S N h' S' N' =
      selfMEPair b v F x y z (selfLFTrace 1 0 t h h') (selfLFTrace 0 1 t h h')
        (selfLFSym 1 0 t S S') (selfLFSkew 1 0 t N N') (selfLFSym 0 1 t S S')
        (selfLFSkew 0 1 t N N') := by
  unfold selfMEForm selfMEPair
  rw [self_lf_columns b v F t (x * h) (y • S) (z • N) (x * h') (y • S') (z • N')
    (by rw [transpose_smul, hs])
    (by rw [transpose_smul, hn, smul_neg]) (by rw [transpose_smul, hs'])
    (by rw [transpose_smul, hn', smul_neg]), me_scaled, me_scaled]

end HarmonicMap
