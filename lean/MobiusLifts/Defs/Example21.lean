/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

open Complex Polynomial

namespace MobiusLifts

namespace Example21

/-- Formula (3.1) of Dalthorp–Pickrell (arXiv v4, Lemma 3):
`(∏_{j=1}^r m_j) / (∏_{j=1}^{r-1} gcd(m_j, m_{j+1}))`. -/
def dpFormula31 : List ℕ → ℚ
  | [] => 1
  | [m] => (m : ℚ)
  | m₁ :: m₂ :: rest =>
      ((m₁ : ℚ) / (Nat.gcd m₁ m₂ : ℚ)) * dpFormula31 (m₂ :: rest)

/-- Parameter `b₁ = 1/2 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB1 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)

/-- Parameter `b₂ = -1/4 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB2 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (-1 / 4 : ℂ) (by norm_num)

/-- Parameter `b₃ = i/2 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB3 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (Complex.I / 2 : ℂ) (by norm_num)

/-- Projected disk automorphism `A(s) = (2s + 1)/(s + 2)` from `b₁ = 1/2`. -/
noncomputable def mapA : DiskAut := DiskAut.dpMap paramB1

/-- Projected disk automorphism `B(s) = (4s - 1)/(4 - s)` from `b₂ = -1/4`. -/
noncomputable def mapB : DiskAut := DiskAut.dpMap paramB2

/-- Projected disk automorphism `C(s) = (2s - i)/(2 + i s)` from `b₃ = i/2`. -/
noncomputable def mapC : DiskAut := DiskAut.dpMap paramB3

/-- Constant `c = 3(1 + i)/√5` of Example 2.1. -/
noncomputable def constC : ℂ :=
  3 * (1 + Complex.I) / (Real.sqrt 5 : ℂ)

/-- Output `u = (2 - i)/√5 ∈ S¹` at `x = 1`. -/
noncomputable def rootU : ℂ :=
  (2 - Complex.I) / (Real.sqrt 5 : ℂ)

/-- Output `v = (1 - 2i)/√5 ∈ S¹` at `x = 1`. -/
noncomputable def rootV : ℂ :=
  (1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)

/-- Complex bivariate form of the `+` factor of equation (2.1):
`(x² + 2) w² + i(2x² + 1) - c x w`. -/
noncomputable def factorPlusC (x w : ℂ) : ℂ :=
  (x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1) - constC * x * w

/-- Complex bivariate form of the `-` factor of equation (2.1):
`(x² + 2) w² + i(2x² + 1) + c x w`. -/
noncomputable def factorMinusC (x w : ℂ) : ℂ :=
  (x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1) + constC * x * w

/-- The `+` quadratic in `ℂ(X)[W]` corresponding to `(X² + 2)W² - c X W + i(2X² + 1)`. -/
noncomputable def quadPlus : Polynomial (RatFunc ℂ) :=
  Polynomial.C (RatFunc.X ^ 2 + 2) * Polynomial.X ^ 2 -
    Polynomial.C (RatFunc.C constC * RatFunc.X) * Polynomial.X +
    Polynomial.C (RatFunc.C Complex.I * (2 * RatFunc.X ^ 2 + 1))

/-- The `-` quadratic in `ℂ(X)[W]` corresponding to `(X² + 2)W² + c X W + i(2X² + 1)`. -/
noncomputable def quadMinus : Polynomial (RatFunc ℂ) :=
  Polynomial.C (RatFunc.X ^ 2 + 2) * Polynomial.X ^ 2 +
    Polynomial.C (RatFunc.C constC * RatFunc.X) * Polynomial.X +
    Polynomial.C (RatFunc.C Complex.I * (2 * RatFunc.X ^ 2 + 1))

/-- Principal Dalthorp–Pickrell (0.1) level-`m` lift of `dpMap b`:
`φ_m(b)(v) = v · exp(-2 i arg(1 + b v^m) / m)` (well-defined on `S¹` since `‖b‖ < 1`
keeps `Re(1 + b v^m) > 0`). -/
noncomputable def dpPrincipalLift (m : ℕ+) (b : Complex.UnitDisc) (v : Circle) : Circle :=
  v * Circle.exp (-2 * Complex.arg (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)) / (m : ℝ))

/-- The singular, intersection, and branch locus of the Example 2.1 curve in `ℂ`:
zeros of `x (x² + 2) (2x² + 1) (5x² + 4) (4x² + 5)`. -/
def branchLocus : Set ℂ :=
  { x : ℂ | x * (x ^ 2 + 2) * (2 * x ^ 2 + 1) * (5 * x ^ 2 + 4) * (4 * x ^ 2 + 5) = 0 }

end Example21

end MobiusLifts
