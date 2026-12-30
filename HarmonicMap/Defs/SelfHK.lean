module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.Defs.SelfET
public import HarmonicMap.Defs.SelfFE
public import HarmonicMap.Defs.SelfHR
public import HarmonicMap.Defs.SelfFL

/-!
# The even meridional terms and their scalar remainder

III.5H and III.6A.1 of `main.tex`. Group the terms by their actual
dependence on the latitude functions. The shifted angular-one penalty
and the scalar correction of (RE12) are kept separate.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The even linear and quadratic forms, with (EC1) and the first two adjacent pairs. -/
noncomputable def selfHKAngular (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (b v : 𝔽) (l Rm δ hB δ₀ c : ℝ) : ℝ :=
  let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let M₀ := 75 * Real.pi / 256
  let m := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
  let p := 52 * ‖S₀‖ / 6.85
  let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
  let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
  let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
  let h₀ := ε / M₀
  let S := fun t => selfAKSym (O t)
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
  let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
  let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
  let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
  let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
  let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
  let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
  let M := fun z => (51.8925 * r z - 4.7175 * r z ^ 3) • b +
    ((-298.03125) * r z + 27.09375 * r z ^ 3) • v
  let I := fun z D => selfPairLeft 2 z 0 (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
    (selfPairP b v z) (B z) D (T z)
  let Γ := fun z => (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
  let γ := fun z => -Real.sqrt 3 / 600 * selfAKRatio z
  let U := fun z => Γ z • S₀ + γ z • (S z - S₀)
  let C := fun z k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (U z) w k)
  let I₁ := fun z => I z (C z)
  let β := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
  let U₂ := fun z => selfETForm (O z) (E₁ z) S₀ h₀ p l Rm β
    (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
  let F₂ := fun z => selfECForm p (r z) g δ₀ c (B z) (T z)
  let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
  let X := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
  let P := fun i z => selfPairRaw i z (J z) (M z) (selfPairDOne b v z)
    (selfPairD b v z) (selfPairP b v z) (x i z) (x (i + 1) z) (X i z) (X (i + 1) z)
  (∫ z, U₂ z ∂ρ) - (∫ z, I₁ z ∂ρ) + (∫ z, F₂ z ∂ρ) +
    (∫ z, P 0 z ∂ρ) + ∫ z, P 1 z ∂ρ

/-- The high part of the average, the two (SC3) squares and the mixed term of (LI). -/
noncomputable def selfHKMean (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α d q l R : ℝ) (T₀ : 𝕄) : ℝ :=
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let s := fun t : ℝ => 1 - t ^ 2
  let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
  let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
  let m := J (sphereAverage u)
  let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
  let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
  let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
  let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
  let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
  let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
  let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
  let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
  let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
  let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
  let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let p := fun t => F t - P t
  let g := fun t => X t - (21 / 4 * t * s t) • b
  let q₀ := fun t w => J (u (Z t w)) - w
  let U₀ := fun t w => (1 / 2 : ℝ) • (q₀ t w + (1 : ℝ) • q₀ (-t) w)
  let U := fun t => Y t + (1 / Real.sqrt 5) • P t
  let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
  let E := ∫ t, ‖g t‖ ^ 2 / s t ∂ν
  let M := ∫ t, ‖p t‖ ^ 2 ∂ν
  (α - d) * E + (2.2 - q - 15.25 * l * R) * M +
    14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) +
    (∫ t, 2 * Real.sqrt (s t) *
      (∫ η : 𝕋, selfAKTheta T₀ η * ⟪F t, degreePart 5 2 (U₀ t) η⟫ ∂σ) ∂ν)

/-- The scalar remainder before adding the two mean penalties and the correction of (RE12).
Here R and R' denote the two algebraically equal expressions used in (4G.2). -/
noncomputable def selfHKScalar (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (d : ℝ) : ℝ :=
  let l := α (Fin.last 6) ^ 2
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
  let bS := ‖S₀‖
  let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
  let n := e (Fin.last 6)
  let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let b := P B₀
  let v := P (sphereAverage u) + (0.2 : ℝ) • b
  let m₀ := ‖sphereAverage u‖
  let M := fun i => ⟪sphereAverage u, f i⟫
  let D := fun i => ⟪B₀, f i⟫
  let μ₀ := M (Fin.last 6)
  let B := D (Fin.last 6)
  let X := ‖b‖
  let Y := ‖v‖
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let p := 52 * bS / 6.85
  let L := 10 * l
  let V := μ₀ + 0.2 * B
  let R := (0.15 * B ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
  let R' := selfWRSixR B (10 * V)
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R'))
  let J := 62.5 * l / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
    l * (1.7 * X + 56.5 * Y) ^ 2 / 24
  let K := l * R' / (693 * 0.84) * (3.1 * X + 255 * Y) ^ 2
  let W₀ := 10 * V
  let μy := W₀ / 10 - 0.2 * B
  let hy := 0.69 * B - 3.5 * (W₀ / 10)
  let Ky := 0.45 * B + 1.5 * (W₀ / 10)
  let Uv := hy * μy + Ky * B / 14
  let Ub := (21 / 8 * hy * B + Ky * (μy + B)) / 14 - Uv / 5
  let σ₀ := 12 * X ^ 2 + 160 * Y ^ 2
  let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
  let Q := 1 + 7.90 * p ^ 2 + 27 * l
  let A := (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2
  let C₀ := (0.34 + 0.544 * Real.sqrt (R' * L)) * bS ^ 2
  let S := (4.138 + selfFEValue d) * X ^ 2 + 140.147 * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2
  let T := l * (1.14 - 9.15 * l + 4.39 * ε - 17 * Y ^ 2 - 0.31 * R) +
    J - K - (0.60 + 0.152 * R' ^ 2) * ‖j‖ ^ 2 - 0.30 * χ * X ^ 2
  let U := 62.5 * ⟪Ub • b + Uv • v, j⟫
  let Z := σ₀ / (1 + 0.53 * σ₀) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |W₀ / 10|) ^ 2
  (-H) - 40 * ε ^ 2 / M₀ - 1.30 * Q * (ε / M₀) ^ 2 + A - C₀ + S + T +
    (0.005 * B ^ 2 + 17 * V ^ 2 - U - Z) + l * (0.15 + 0.57 * l + 16.5 * m₀ ^ 2)

/-- The lower bound of III.6A.1–2, including the negative cubic shift.
Here (EV15) already bounds the weak mean. The angular-one penalty uses
50.4 at all odd degrees from seven onward, as in III.6B.4. -/
def selfHKBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) : Prop :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
  let p := 52 * ‖S₀‖ / 6.85
  let a := e (Fin.last 6)
  let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let b := π₀ b₀
  let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
  let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
  let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
  let l := α (Fin.last 6) ^ 2
  let δ := α (Fin.last 6) * (β + 95 * y₀)
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let hB := min (min (1 + 0.60 * g)
    (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
    (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
  let d₀ := 0.05 + 0.19 * p ^ 2
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
  let δ₁ := 0.08 * (R + 10 * l)
  let a₀ := g + d₀ + δ₁
  let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
  let T := (54 : ℝ) • S₀
  let s₀ := firstHarmonicMass u
  let ℓ := x (Fin.last 6)
  let w := spread x - (1 - ℓ) ^ 2 / 6
  let m := Real.sqrt w
  let c := max (40 * m - 6.72) 0
  let γ := 12.48 - c
  let t := a₀ / (1 - m)
  let C := selfHRK x s₀
  let M := fun i => ⟪sphereAverage u, f i⟫
  let D := fun i => ⟪b₀, f i⟫
  let Ps := selfREPenalty ℓ w (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment D)
  selfHKAngular u e f α b v l R δ hB d₀ c +
    selfHKMean u e f a₀ d (2.2 * χ) l R T +
    selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
