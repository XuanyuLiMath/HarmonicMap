module

public import HarmonicMap.SixSphere.SelfSeries

/-!
# Convergence of the higher even terms of the self-map comparison

III.1.7, `main.tex` lines 6090–6119. In the splitting of `self_even_series`
the diagonal terms start at degree four and the adjacent pairs at degree
two. Both sums converge for arbitrary real coefficients.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

private theorem summable_high_weight {f : ℕ → ℝ} (hf : Summable f)
    (hl : Summable fun j => sphericalEigenvalue 6 j * f j) (a b c : ℝ) :
    Summable fun j => (a * sphericalEigenvalue 6 j + b + c / nuDegree j) * f j := by
  have hν : Summable fun j => f j / nuDegree j := by
    refine Summable.of_norm_bounded hf.norm fun j => ?_
    have h : 1 ≤ nuDegree j := by
      unfold nuDegree
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [norm_div, Real.norm_eq_abs (nuDegree j), abs_of_nonneg (zero_le_one.trans h)]
    exact div_le_self (norm_nonneg _) h
  refine (((hl.mul_left a).add (hf.mul_left b)).add (hν.mul_left c)).congr fun j => ?_
  ring

/-- The diagonal tail preceding (HC), before applying a lower bound at each degree. -/
theorem self_high_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (G H L J γ : ℝ) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    Summable fun i : ℕ => tail (2 * i + 4) := by
  intro D Q tail
  obtain ⟨hq, hl⟩ := self_spectral_parseval (x := x) hu ht
  obtain ⟨hM, hLM, -⟩ := self_spectral_summable hu hharm hF hs
  have hLq : Summable fun j => sphericalEigenvalue 6 j * D.q j := by
    refine (hl.summable.add (hq.summable.mul_left 6)).congr fun j => ?_
    dsimp only [D]
    ring
  have sq := summable_high_weight hq.summable hLq (H + 0.3 + γ)
    (-24 * H - 6 * (0.3 + γ) + 8 * G + J + 36.25 * L) (100 * L)
  have sm := summable_high_weight hM hLM (0.4 - 13 / 44 * Q)
    (2.1 + 13 / 44 * Q * 24 + 8 * G + J + 36.25 * L) (12.5 * L)
  have sc := summable_contractionCost hu hharm hF hs ht ((frame_weights hF hs).1 0)
  have he : Function.Injective (fun i : ℕ => 2 * i) := fun _ _ h => by simpa using h
  have st : Summable fun i : ℕ => tail (2 * i) := by
    refine (((sq.sub sm).comp_injective he).sub ((sc.div_const D.t).mul_left (5 * L))).congr
      fun i => ?_
    simp only [tail, Function.comp_apply, D]
    ring
  have hshift : Summable fun i : ℕ => tail (2 * (i + 2)) := (summable_nat_add_iff 2).mpr st
  simpa only [Nat.mul_add, show (2 : ℕ) * 2 = 4 by decide] using hshift

/-- The adjacent (AC) series beginning with the pair of degrees two and four. -/
theorem self_adjacent_summable (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (G L J γ : ℝ) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    Summable fun i : ℕ => A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D Q A
  obtain ⟨-, -, hN, hC⟩ := self_spectral_summable hu hharm hF hs
  have hn := (hC.mul_left (9 / 22 * Q)).sub (hN.mul_left (9 * Q + 16 * G + 52.5 * L + 2 * J))
  have he : Function.Injective (fun i : ℕ => 2 * i + 2) := fun _ _ h => by simpa using h
  refine (hn.comp_injective he).congr fun i => ?_
  simp only [Function.comp_apply, D, A]
  ring

end HarmonicMap
