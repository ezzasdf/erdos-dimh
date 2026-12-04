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

namespace ErdosDimH

/-- Big-endian base-3 evaluation of a digit list. -/
def evalDigits3 (w : List ℕ) : ℕ :=
  w.foldl (fun acc d => 3 * acc + d) 0

/-- Base-3 value of a word over `{0, 1}` (digits doubled). -/
def cylinderBase (w : List ℕ) : ℕ :=
  evalDigits3 (w.map (fun z => 2 * z))

/-- Real cylinder base point of a word over `{0, 1}`. -/
noncomputable def realCylinderBase (w : List ℕ) : ℝ :=
  (cylinderBase w : ℝ) / ((3 : ℕ) : ℝ) ^ w.length

/-- The middle-thirds Cantor set, realised as limits of real cylinder prefixes. -/
def RealCantorSet : Set ℝ :=
  { x : ℝ | ∃ (z : ℕ → ℕ), (∀ n, z n ≤ 1) ∧
    ∀ (L : ℕ), |x - realCylinderBase ((List.range L).map z)| ≤ ((3 : ℕ) : ℝ) ^ (-(L : ℝ)) }

/-- The Cantor multiplier intersection `C(1, M) = { x in C : M * x in C }`. -/
def CantorMultiplierSet (M : ℕ) : Set ℝ :=
  { x ∈ RealCantorSet | (M : ℝ) * x ∈ RealCantorSet }

/-- Dimension growth function `log(lambda) / log(3)`, i.e. base-3 logarithm. -/
noncomputable def dim_growth (lambda : ℝ) : ℝ :=
  Real.log lambda / Real.log ((3 : ℕ) : ℝ)

/-! ## Propositional Bridges to `WP3.CarryAutomata` -/

private theorem foldl_evalDigits3_acc (w : List ℕ) (a : ℕ) :
    w.foldl (fun acc d => 3 * acc + d) a = a * 3 ^ w.length + WP3.CarryAutomata.evalDigits3 w := by
  induction w generalizing a with
  | nil => simp [WP3.CarryAutomata.evalDigits3]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, WP3.CarryAutomata.evalDigits3, ih]
    rw [pow_succ]
    ring

private theorem evalDigits3_eq (w : List ℕ) :
    evalDigits3 w = WP3.CarryAutomata.evalDigits3 w := by
  unfold evalDigits3
  simpa using foldl_evalDigits3_acc w 0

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

private theorem dim_growth_eq (lambda : ℝ) :
    dim_growth lambda = WP3.CarryAutomata.dim_growth lambda := by
  simp [dim_growth, WP3.CarryAutomata.dim_growth]

private theorem val_four :
    WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierFour = 4 := by decide

private theorem val_seven :
    WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierSeven = 7 := by decide

private theorem val_nineteen :
    WP3.CarryAutomata.Multiplier.val WP3.CarryAutomata.multiplierNineteen = 19 := by decide

private theorem CantorMultiplierSet_eq_four :
    CantorMultiplierSet 4 =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierFour := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet, RealCantorSet_eq, val_four]

private theorem CantorMultiplierSet_eq_seven :
    CantorMultiplierSet 7 =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierSeven := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet, RealCantorSet_eq, val_seven]

private theorem CantorMultiplierSet_eq_nineteen :
    CantorMultiplierSet 19 =
      WP3.CarryAutomata.CantorMultiplierSet WP3.CarryAutomata.multiplierNineteen := by
  apply Set.ext
  intro x
  simp [CantorMultiplierSet, WP3.CarryAutomata.CantorMultiplierSet, RealCantorSet_eq, val_nineteen]

/-- Exact Hausdorff dimension of `C(1, 4)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierFour_dimH_eq :
    dimH (CantorMultiplierSet 4) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  rw [CantorMultiplierSet_eq_four, dim_growth_eq]
  exact WP3.CarryAutomata.multiplierFour_dimH_eq_goldenRatio

/-- Exact Hausdorff dimension of `C(1, 7)`: `log_3(phi) ~= 0.43801788`. -/
theorem multiplierSeven_dimH_eq :
    dimH (CantorMultiplierSet 7) = ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  rw [CantorMultiplierSet_eq_seven, dim_growth_eq]
  exact WP3.CarryAutomata.multiplierSeven_dimH_eq_goldenRatio

/-- Upper bound for `C(1, 19)`: `dimH C(1, 19) <= log_3(25 / 17) ~= 0.351045`. -/
theorem multiplierNineteen_dimH_le :
    dimH (CantorMultiplierSet 19) ≤
      ENNReal.ofReal (dim_growth (((25 : ℕ) : ℝ) / ((17 : ℕ) : ℝ))) := by
  rw [CantorMultiplierSet_eq_nineteen, dim_growth_eq]
  simpa using WP3.CarryAutomata.multiplierNineteen_dimH_le

end ErdosDimH
