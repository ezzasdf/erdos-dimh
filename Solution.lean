/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License"); see the LICENSE
file at the repository root.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/
module

public import Mathlib
import all ErdosTernary.WP3_Automata.CarryAutomaton
import all ErdosTernary.WP3_Automata.CylinderCover
import all ErdosTernary.WP3_Automata.SpectralAndRepresentationBridges
import all ErdosTernary.WP3_Automata.UnconditionalHausdorffBound
import all ErdosTernary.WP3_Automata.ExactGoldenMeanDimension
import all ErdosTernary.WP3_Automata.ExactSevenDimension

public section

/-!
# Solution: exact Hausdorff dimensions of Cantor multiplier intersections

`Solution.lean` restates the Challenge declarations with the completed proofs.
The supporting definitions below are literal copies of the corresponding
definitions in `Challenge.lean`, so Comparator can match the statements.
The proofs are the author's kernel-checked theorems from the formalization
(`WP3.CarryAutomata.*`), reached through `import all`.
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


/-! ## Bridges to the formalization

The supporting definitions above are literal copies of `Challenge.lean`'s, so
Comparator matches the statements, but they are distinct constants from the
originals in `WP3.CarryAutomata.*`. Cross-module `defeq` cannot identify the
set-level copies (the pinned Mathlib marks `Real.instAdd` `@[no_expose]`,
blocking unfolding through `Real.instSub`), so the bridge lemmas below
transport along propositional equality instead. The proofs are the author's
kernel-checked theorems from the formalization.
-/

private theorem val_four :
    Multiplier.val multiplierFour =
      WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierFour := rfl

private theorem val_seven :
    Multiplier.val multiplierSeven =
      WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierSeven := rfl

private theorem val_nineteen :
    Multiplier.val multiplierNineteen =
      WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierNineteen := rfl

private theorem evalDigits3_eq (w : List ℕ) :
    evalDigits3 w = WP3.CarryAutomata.evalDigits3 w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [evalDigits3, WP3.CarryAutomata.evalDigits3, ih]

private theorem cylinderBase_eq (w : List ℕ) :
    cylinderBase w = WP3.CarryAutomata.cylinderBase w := by
  simp [cylinderBase, WP3.CarryAutomata.cylinderBase, evalDigits3_eq]

private theorem realCylinderBase_eq (w : List ℕ) :
    realCylinderBase w = WP3.CarryAutomata.realCylinderBase w := by
  simp [realCylinderBase, WP3.CarryAutomata.realCylinderBase, cylinderBase_eq]

private theorem RealCantorSet_eq :
    RealCantorSet = WP3.CarryAutomata.RealCantorSet := by
  apply Set.ext
  intro x
  simp [RealCantorSet, WP3.CarryAutomata.RealCantorSet, realCylinderBase_eq]

private theorem CantorMultiplierSet_eq_four :
    CantorMultiplierSet multiplierFour =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierFour := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet,
    Set.mem_sep_iff, RealCantorSet_eq, val_four]

private theorem CantorMultiplierSet_eq_seven :
    CantorMultiplierSet multiplierSeven =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierSeven := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet,
    Set.mem_sep_iff, RealCantorSet_eq, val_seven]

private theorem CantorMultiplierSet_eq_nineteen :
    CantorMultiplierSet multiplierNineteen =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierNineteen := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet,
    Set.mem_sep_iff, RealCantorSet_eq, val_nineteen]

/-- Exact Hausdorff dimension of `C(1, 4)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierFour_dimH_eq :
    dimH (CantorMultiplierSet multiplierFour) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  rw [CantorMultiplierSet_eq_four]
  exact WP3.CarryAutomata.multiplierFour_dimH_eq_goldenRatio

/-- Exact Hausdorff dimension of `C(1, 7)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierSeven_dimH_eq :
    dimH (CantorMultiplierSet multiplierSeven) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  rw [CantorMultiplierSet_eq_seven]
  exact WP3.CarryAutomata.multiplierSeven_dimH_eq_goldenRatio

/-- Upper bound for `C(1, 19)`: `dimH C(1, 19) <= log_3(25 / 17) ~= 0.351045`. -/
theorem multiplierNineteen_dimH_le :
    dimH (CantorMultiplierSet multiplierNineteen) ≤ ENNReal.ofReal (dim_growth ((25 : ℝ) / 17)) := by
  rw [CantorMultiplierSet_eq_nineteen]
  exact WP3.CarryAutomata.multiplierNineteen_dimH_le

end ErdosDimH
