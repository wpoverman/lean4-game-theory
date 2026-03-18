import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import GameTheory.Mixed

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace GameTheory.ZeroSum

/-- Mixed strategies for the row player in a matrix game. -/
abbrev RowStrategy (Row : Type u) := MixedStrategy Row

/-- Mixed strategies for the column player in a matrix game. -/
abbrev ColStrategy (Col : Type v) := MixedStrategy Col

/-- A two-player zero-sum matrix game, recorded by the row player's payoff matrix. -/
structure MatrixGame (Row : Type u) (Col : Type v) where
  payoff : Matrix Row Col ℝ

/-- A saddle point is simultaneously optimal for the row player and optimal for the column player
in the zero-sum sense. -/
def MatrixGame.IsSaddlePoint {Row : Type u} {Col : Type v}
    (G : MatrixGame Row Col) (i : Row) (j : Col) : Prop :=
  (∀ i', G.payoff i' j ≤ G.payoff i j) ∧
    (∀ j', G.payoff i j ≤ G.payoff i j')

noncomputable section

section MatrixGames

variable {Row : Type u} {Col : Type v}
variable [DecidableEq Row] [Fintype Row] [DecidableEq Col] [Fintype Col]

/-- A pure row choice seen as a degenerate mixed strategy. -/
def pureRow (i : Row) : RowStrategy Row := PMF.pure i

/-- A pure column choice seen as a degenerate mixed strategy. -/
def pureCol (j : Col) : ColStrategy Col := PMF.pure j

/-- Expected payoff to the row player under independently mixed row/column strategies. -/
def MatrixGame.expectedPayoff (G : MatrixGame Row Col)
    (x : RowStrategy Row) (y : ColStrategy Col) : ℝ :=
  ∑ i, ∑ j, (x i).toReal * G.payoff i j * (y j).toReal

/-- A pure row strategy evaluated against a mixed column strategy. -/
def MatrixGame.payoffPureRow (G : MatrixGame Row Col) (i : Row) (y : ColStrategy Col) : ℝ :=
  G.expectedPayoff (pureRow i) y

/-- A mixed row strategy evaluated against a pure column strategy. -/
def MatrixGame.payoffPureCol (G : MatrixGame Row Col) (x : RowStrategy Row) (j : Col) : ℝ :=
  G.expectedPayoff x (pureCol j)

omit [DecidableEq Row] [Fintype Row] in
@[simp] theorem pureRow_apply (i i' : Row) :
    pureRow i i' = PMF.pure i i' :=
  rfl

omit [DecidableEq Col] [Fintype Col] in
@[simp] theorem pureCol_apply (j j' : Col) :
    pureCol j j' = PMF.pure j j' :=
  rfl

omit [DecidableEq Row] [DecidableEq Col] in
@[simp] theorem MatrixGame.expectedPayoff_pureRow
    (G : MatrixGame Row Col) (i : Row) (y : ColStrategy Col) :
    G.expectedPayoff (pureRow i) y = ∑ j, G.payoff i j * (y j).toReal := by
  classical
  unfold MatrixGame.expectedPayoff pureRow
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hii
    rw [PMF.pure_apply_of_ne i i' hii]
    simp
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

omit [DecidableEq Row] [DecidableEq Col] in
@[simp] theorem MatrixGame.expectedPayoff_pureCol
    (G : MatrixGame Row Col) (x : RowStrategy Row) (j : Col) :
    G.expectedPayoff x (pureCol j) = ∑ i, (x i).toReal * G.payoff i j := by
  classical
  unfold MatrixGame.expectedPayoff pureCol
  congr with i
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hjj
    rw [PMF.pure_apply_of_ne j j' hjj]
    simp
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

omit [DecidableEq Row] [DecidableEq Col] in
@[simp] theorem MatrixGame.expectedPayoff_pure_pure
    (G : MatrixGame Row Col) (i : Row) (j : Col) :
    G.expectedPayoff (pureRow i) (pureCol j) = G.payoff i j := by
  classical
  rw [G.expectedPayoff_pureRow, Finset.sum_eq_single j]
  · simp
  · intro j' _ hjj
    simp [pureCol, PMF.pure_apply_of_ne j j' hjj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- `i` is a best response for the row player against `y` if it maximizes row payoff. -/
def MatrixGame.IsRowBestResponse (G : MatrixGame Row Col)
    (i : Row) (y : ColStrategy Col) : Prop :=
  ∀ i', G.expectedPayoff (pureRow i') y ≤ G.expectedPayoff (pureRow i) y

/-- `j` is a best response for the column player against `x` if it minimizes row payoff. -/
def MatrixGame.IsColBestResponse (G : MatrixGame Row Col)
    (x : RowStrategy Row) (j : Col) : Prop :=
  ∀ j', G.expectedPayoff x (pureCol j) ≤ G.expectedPayoff x (pureCol j')

omit [DecidableEq Row] [DecidableEq Col] in
theorem MatrixGame.isSaddlePoint_iff_bestResponses
    (G : MatrixGame Row Col) (i : Row) (j : Col) :
    G.IsSaddlePoint i j ↔
      G.IsRowBestResponse i (pureCol j) ∧ G.IsColBestResponse (pureRow i) j := by
  constructor
  · intro h
    constructor
    · intro i'
      rw [G.expectedPayoff_pure_pure (i := i') (j := j), G.expectedPayoff_pure_pure (i := i) (j := j)]
      exact h.1 i'
    · intro j'
      rw [G.expectedPayoff_pure_pure (i := i) (j := j), G.expectedPayoff_pure_pure (i := i) (j := j')]
      exact h.2 j'
  · rintro ⟨hrow, hcol⟩
    constructor
    · intro i'
      rw [← G.expectedPayoff_pure_pure (i := i') (j := j), ← G.expectedPayoff_pure_pure (i := i) (j := j)]
      exact hrow i'
    · intro j'
      rw [← G.expectedPayoff_pure_pure (i := i) (j := j), ← G.expectedPayoff_pure_pure (i := i) (j := j')]
      exact hcol j'

end MatrixGames

end

end GameTheory.ZeroSum
