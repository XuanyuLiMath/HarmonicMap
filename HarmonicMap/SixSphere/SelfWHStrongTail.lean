module

public import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfWDTailContinuous
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts

/-!
# Continuity of the strong angular tail

III.4E.2, (AW3) in `main.tex` lines 15225–15244. Subtract the fixed
angular coordinate from each strong component. Parseval gives continuity
of its tail from degree four, and summability allows the six tails to be added.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem wh_strong_sub {y : ℝ → 𝕋 → ℝ} {w : 𝕋 → ℝ}
    (hy : ContinuousOn y.uncurry 𝕂) (hw : Continuous w) (n : ℕ)
    (hp : ContinuousOn (fun z => harmonicProj 5 n (y z)) (Icc (-1) 1)) :
    ContinuousOn (fun z => harmonicProj 5 n (fun η => y z η - w η)) (Icc (-1) 1) := by
  refine (hp.sub (continuousOn_const (c := harmonicProj 5 n w))).congr ?_
  intro z hz
  have hm := memLp_of_continuous_sphere (self_aw_slice hy hz)
  have hn := memLp_of_continuous_sphere hw
  simpa only [Pi.sub_apply, one_mul, neg_one_mul, neg_smul, one_smul, ← sub_eq_add_neg] using
    harmonicProj_linear_combo (j := n) 1 (-1) hm.coeFn_toLp.symm hn.coeFn_toLp.symm

private theorem wh_strong_tails (g : ℝ → Fin 6 → 𝕋 → ℝ)
    (hg : ∀ i, ContinuousOn (Function.uncurry (fun z => g z i)) 𝕂) :
    let D := fun n i z => harmonicProj 5 n (g z i)
    (∀ n i, ContinuousOn (D n i) (Icc (-1) 1)) →
    ContinuousOn (fun z => ∑' j, ∑ i : Fin 6, ‖D (j + 4) i z‖ ^ 2) (Icc (-1) 1) := by
  intro D hd
  have ht (i : Fin 6) : ContinuousOn (fun z => ∑' j, ‖D (j + 4) i z‖ ^ 2)
      (Icc (-1) 1) :=
    self_wd_tail_continuous (y := fun z => g z i) (hg i) (fun n => hd n i) 3
  refine (continuousOn_finsetSum Finset.univ (fun i _ => ht i)).congr ?_
  intro z hz
  have hs (i : Fin 6) : Summable (fun j : ℕ => ‖D (j + 4) i z‖ ^ 2) := by
    have h := memLp_of_continuous_sphere (self_aw_slice (hg i) hz)
    have h₁ : Summable (fun j : ℕ => ‖D (j + 1) i z‖ ^ 2) := by
      simpa only [D, real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
    exact (summable_nat_add_iff 3).mpr h₁
  exact Summable.tsum_finsetSum fun i _ => hs i

/-- Strong displacement projections, their masses and the full tail extend to the poles. -/
theorem self_wh_strong_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let _a' := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i z => harmonicProj 5 n (g z i)
    let M := fun n z => ∑ i : Fin 6, ‖D n i z‖ ^ 2
    (∀ n i, ContinuousOn (D n i) (Icc (-1) 1)) ∧
      (∀ n, ContinuousOn (M n) (Icc (-1) 1)) ∧
      ContinuousOn (fun z => ∑' i, M (i + 4) z) (Icc (-1) 1) := by
  intro B a _a' r U p g D M
  let P := fun (i : Fin 6) z (η : 𝕋) => p z η i
  let w := fun (i : Fin 6) (η : 𝕋) => (η : 𝔽) i
  have cp (i : Fin 6) : ContinuousOn (P i).uncurry 𝕂 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (self_aw_coordinates hu e f).2
  have cw (i : Fin 6) : Continuous (w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have cg (i : Fin 6) : ContinuousOn (Function.uncurry (fun z => g z i)) 𝕂 :=
    (cp i).sub ((cw i).comp continuous_snd).continuousOn
  have hd (n i) : ContinuousOn (D n i) (Icc (-1) 1) :=
    wh_strong_sub (cp i) (cw i) n (self_aw_projection hu e (f i.castSucc) n).1
  exact ⟨hd, fun n => continuousOn_finsetSum _ fun i _ => (hd n i).norm.pow 2,
    wh_strong_tails g cg hd⟩

end HarmonicMap
