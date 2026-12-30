module

public import HarmonicMap.SixSphere.SelfLRCost
public import HarmonicMap.SixSphere.SelfLEChange
public import HarmonicMap.SixSphere.SelfLRCompletion

/-!
# The second cubic functional and the rotation error

III.1.19, `main.tex` lines 8820–8905. Combine the changed rows,
the square completion at the common shift and the exact rotation
identity. The factor multiplying the first cubic functional is .44.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem lr_cubic_scalar {t z J P Q E C B p g d A v T a S O : ℝ}
    (hJ : J = 0.44 * P + p * Q - g * E)
    (he : |9 * g / t * E| = O)
    (hc : 9 / t * J - (35 / 22) / (49 * z) * B ≤ C)
    (hb : B + 7 * v * (6 * T - 2 * (0.44 - a) * p - p ^ 2) + 1 / 3 * S =
      49 * d * 0.44 ^ 2 * (1 - A)) :
    0.44 * (9 * P / t) + p * (9 * (Q / t)) - O +
      (35 / 22) * v / (7 * z) * (6 * T - 2 * (0.44 - a) * p - p ^ 2) +
      (35 / 22) / (147 * z) * S ≤ C + 0.308 * (1 - A) * (d / z) := by
  have h := (le_abs_self _).trans_eq he
  rw [hJ] at hc
  linear_combination hc + h + ((35 / 22) / (49 * z)) * hb

/-- The replacement of the cubic part of (GC) at zero γ. The last two
terms on the left are (LR) and the preceding subtraction is (LE). -/
theorem self_lr_cubic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (h₆ : x (Fin.last 6) < x 5)
    (hl : x (Fin.last 6) ≤ 0.16)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) (p : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    let L : ℝ := 0.44
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let z := fun i : Fin 6 => x i.castSucc
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let H := fun i j => z i * z j / ((z i + 2 * z j) * (z j + 2 * z i))
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    let ℓ := x (Fin.last 6)
    let I := fun i => z i * ℓ / ((z i + 2 * ℓ) * (ℓ + 2 * z i))
    let a := L * spreadGain x
    let T := L ^ 2 - (L + p) ^ 2 + 2 * a * p - 2 * g ^ 2 * avg R +
      (3 * (L + p) + 6 * g - 2 * a) ^ 2 / 3 * avg H
    let S := ∑ i, I i * ((3 * L - 2 * a) * (z i - ℓ) + 3 * p * (z i - y)) ^ 2
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 1 i)), P 3 h⟫
    let D := sixHarmonics u x
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫ ∂(sphereMeasure 𝔼)
    L * (9 * weightedPair u 1 / D.t) + p * (9 * (Q / D.t)) -
      g * Real.sqrt (54 * v * avg R) * (|N| / D.t) +
      (35 / 22) * v / (7 * D.z) * (6 * T - 2 * (L - a) * p - p ^ 2) +
      (35 / 22) / (147 * D.z) * S ≤
        11.7 * (6 / 13 * D.q 3 - D.M 3) + 0.308 * (1 - spreadGain x) * (spread x / D.z) := by
  intro L y r v z R H W avg ℓ I a T S w A b P N D ζ Q
  let F := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then
      L + p * (r i - r j) / (x i - x j) else L + p - 2 * g * x j / (x i + x j)
  let E := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then (0 : ℝ)
      else 2 * (x i - x j) * x j / (x i + x j)
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hA'₀ : A = 42 * v * avg R := (self_lr_average hx hsum hl).1
  have he : |9 * g / D.t * ∑ i, ∑ j, E i j * cubicEntry u e i j| =
      g * Real.sqrt (9 / 7 * A) * (|N| / D.t) :=
    self_le_change hu hF hs ht ((hx _).trans_lt h₆) hα hA hA' hg
  rw [show 9 / 7 * A = 54 * v * avg R by rw [hA'₀]; ring] at he
  exact lr_cubic_scalar (self_lr_linear hu hF hs h₆ L p g) he
    (self_lr_completion hu hF hs ht F a) (self_lr_cost hx hsum hF.antitone h₆ hl L p g)

end HarmonicMap
