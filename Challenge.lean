/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License"); see the LICENSE
file at the repository root.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/
module

public import Mathlib

public section

/-!
# Challenge: exact Hausdorff dimensions of Cantor multiplier intersections

Let C denote the middle-thirds Cantor set and, for an integer multiplier M >= 2,
let C(1, M) = { x in C : M * x in C } be the Cantor multiplier intersection.
This Challenge states three unconditional Mathlib `MeasureTheory.dimH` results:

1. `multiplierFour_dimH_eq`:  dimH C(1, 4)  = log_3(phi)  (golden mean shift),
2. `multiplierSeven_dimH_eq`: dimH C(1, 7)  = log_3(phi),
3. `multiplierNineteen_dimH_le`: dimH C(1, 19) <= log_3(25 / 17),

where phi = (1 + sqrt 5) / 2 is the golden ratio. The supporting definitions are
restated here so that this file's transitive closure depends only on Lean core
and Mathlib; `Solution.lean` supplies the proofs.
-/

namespace ErdosDimH

/-- A discrete multiplier in base 3: digits `[t_0, ..., t_{W-1}]` with `t_{W-1} != 0`. -/
structure Multiplier where
  digits : List ℕ
  digits_nonempty : digits ≠ []
  digits_lt : ∀ t ∈ digits, t < 3
  digits_last_ne_zero : digits.getLast digits_nonempty ≠ 0

/-- Little-endian base-3 polynomial evaluation: `sum_k t_k * 3^k`. -/
def evalPoly3 : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 3 * evalPoly3 xs

/-- The integer value of a multiplier, `M.val = evalPoly3 M.digits`. -/
def Multiplier.val (M : Multiplier) : ℕ :=
  evalPoly3 M.digits

/-- Big-endian base-3 evaluation of a digit list. -/
def evalDigits3 : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * 3 ^ xs.length + evalDigits3 xs

/-- Base-3 value of a word over `{0, 1}` (digits doubled). -/
def cylinderBase (w : List ℕ) : ℕ :=
  evalDigits3 (w.map (fun z => 2 * z))

/-- Real cylinder base point of a word over `{0, 1}`. -/
noncomputable def realCylinderBase (w : List ℕ) : ℝ :=
  (cylinderBase w : ℝ) / (3 : ℝ) ^ w.length

/-- The middle-thirds Cantor set, realised as limits of real cylinder prefixes. -/
def RealCantorSet : Set ℝ :=
  { x : ℝ | ∃ (z : ℕ → ℕ), (∀ n, z n ≤ 1) ∧
    ∀ (L : ℕ), |x - realCylinderBase ((List.range L).map z)| ≤ (3 : ℝ) ^ (-(L : ℝ)) }

/-- The Cantor multiplier intersection `C(1, M) = { x in C : M * x in C }`. -/
def CantorMultiplierSet (M : Multiplier) : Set ℝ :=
  { x ∈ RealCantorSet | (M.val : ℝ) * x ∈ RealCantorSet }

/-- Dimension growth function `log(lambda) / log(3)`, i.e. base-3 logarithm. -/
noncomputable def dim_growth (lambda : ℝ) : ℝ :=
  Real.log lambda / Real.log 3

/-- The multiplier `M = 4 = 1 + 1 * 3` (`digits = [1, 1]`). -/
def multiplierFour : Multiplier where
  digits := [1, 1]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- The multiplier `M = 7 = 1 + 2 * 3` (`digits = [1, 2]`). -/
def multiplierSeven : Multiplier where
  digits := [1, 2]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- The multiplier `M = 19 = 1 + 0 * 3 + 2 * 9` (`digits = [1, 0, 2]`). -/
def multiplierNineteen : Multiplier where
  digits := [1, 0, 2]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- Exact Hausdorff dimension of `C(1, 4)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierFour_dimH_eq :
    dimH (CantorMultiplierSet multiplierFour) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  sorry

/-- Exact Hausdorff dimension of `C(1, 7)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierSeven_dimH_eq :
    dimH (CantorMultiplierSet multiplierSeven) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  sorry

/-- Upper bound for `C(1, 19)`: `dimH C(1, 19) <= log_3(25 / 17) ~= 0.351045`. -/
theorem multiplierNineteen_dimH_le :
    dimH (CantorMultiplierSet multiplierNineteen) ≤ ENNReal.ofReal (dim_growth ((25 : ℝ) / 17)) := by
  sorry

end ErdosDimH
