module

public import HarmonicMap.SixSphere.SelfZFM
public import HarmonicMap.SixSphere.SelfZTrace
public import HarmonicMap.SixSphere.SelfZShift
public import HarmonicMap.SixSphere.SelfGC

/-!
# The stability comparison with signed diagonal variations

III.1.13, `main.tex` lines 7588–7725. Keep the current and exterior
increments explicit. The correction may be signed and its weighted
sum need not vanish.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- (GC) with the diagonal and mean contributions and the optimized
linear harmonic, all using the same trial. -/
theorem self_z_adjusted_gc (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {Df : ℝ} (hDf : 0 < Df) (hlin : IsLinearBound u 6 Df) (c : ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (U : TestCoeffs)
    (hb : U.b = 1 - U.a) (hc : 2.25 * (U.a * U.kZ + U.b) = 5 * U.a)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    let a := U.a
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let C := (a ^ 2 * (31.25 * wedgeMass u + 0.8 * currentDefect u) + h₀ * wedgeDefect u)
      / (D.s * D.t)
    let b := U.b
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let p := 13.5 - 4 * D.t
    let d₀ := 13.5 * D.s / p
    let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
      - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
    let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + U.kZ) / 7
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + (3.5 + 15.75 * U.kZ) • Z)
    let FM := ‖w'‖ ^ 2 / (7 * Df * D.t)
    let MZ := 2 * c * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    let Yᵢ := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let Gᵢ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Bᵢ := fun i => a * (5.5 + 5 * Yᵢ i) + U.ρ * Gᵢ i
    let Qᵢ := fun i => 5.5 + 5 * Yᵢ i + 2.25 * U.kZ ^ 2 * Gᵢ i
    let I := (4.5 * U.kZ - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
    let ZA := 2 * (R * d₀ * S - ∑ i, x i * U.p i * Bᵢ i) -
      (∑ i, x i * U.p i ^ 2 * Qᵢ i) - I + R ^ 2 * D.s * S ^ 2 / p
    let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
    let ZP := P (a • V + W) - P (a • V)
    let gain := MR / (D.s * D.t) + FM + MZ / (D.s * D.t) + (ZA + 26.25 * ZP) / D.t
    let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
    let J := 7 / 11 + 14 / 99 * Θ
    let Q := 0.44 + 2 * γ
    let A₀ := 0.36 + 3 * γ / 11
    let H := β * B + A₀ * spread x / 18
    let G := A₀ + β * T
    let rₑ := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4)
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + H * (rₑ - 10 * D.q 2 - 24 * D.eStar)
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi
      + β * (C + gain)
      + (∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
          + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
             - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
          + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
      ≤ 0.66 + 14 / 11 * γ - (11.7 * (6 / 13 * D.q 3 - D.M 3) -
        (0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) -
          0.308 * (1 - spreadGain x) * D.m)) := by
  intro a D r h₀ b₂ T L g F₀ F₁ B C b V v Y j p d₀ MR w W S R Z w' FM MZ Yᵢ Gᵢ Bᵢ Qᵢ I ZA P
    ZP gain Θ J Q A₀ H G rₑ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hp : 0 < p := by
    change 0 < 13.5 - 4 * (linkEnergy u - 6)
    linarith
  let H₀ := reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) (b • V)
  have hgain : gain ≤ (H₀ - 13.5 ^ 2 * D.s / p) / D.t :=
    self_z_shift (H := H₀) (B := D.B) (Z := ‖w'‖ ^ 2) (Y := Y) (j := j)
      (a := a) (c := c) (r := R) (S := S) (I := I) (P := ZP)
      (J := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
      (L := ∑ i, x i * U.p i * Bᵢ i) (Q := ∑ i, x i * U.p i ^ 2 * Qᵢ i) hs ht0 hp hDf
      (self_z_trace_change hu.toIsSmoothLink hu.harmonic hF hs hA U hc)
      (self_z_mean_linear hu hF hs ht' hDf hlin U hb c)
  have he : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi + C =
      -((H₀ - 13.5 ^ 2 * D.s / p) / D.t) := by
    dsimp only [H₀, b]
    rw [hb]
    exact self_gd_eq hu.toIsSmoothLink hu.harmonic hF hs ht ht' hz a
  have hgd : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi
      + (C + gain) ≤ 0 := by
    rw [← add_assoc, he]
    linarith only [hgain]
  exact self_gc_of_gd_reserve hu hF hs ht hβ hγ (F₀ := F₀) (F₁ := F₁) (B := B) (T := T)
    (C := C + gain) hgd

end HarmonicMap
