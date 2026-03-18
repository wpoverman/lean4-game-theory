import Mathlib.Data.Finset.Max
import Mathlib.Order.SaddlePoint
import GameTheory.ZeroSum.Matrix

set_option autoImplicit false

universe u v

namespace GameTheory.ZeroSum

private theorem univNonempty (α : Type*) [Fintype α] [Nonempty α] :
    (Finset.univ : Finset α).Nonempty := by
  simp

section SaddlePoints

variable {Row : Type u} {Col : Type v}

/-- Our zero-sum saddle-point notion matches mathlib's order-theoretic saddle-point notion
after swapping row and column coordinates to fit the minimax convention used there. -/
theorem MatrixGame.isSaddlePoint_iff_isSaddlePointOn
    (G : MatrixGame Row Col) (i : Row) (j : Col) :
    G.IsSaddlePoint i j ↔
      IsSaddlePointOn (Set.univ : Set Col) (Set.univ : Set Row)
        (fun j' i' => G.payoff i' j') j i := by
  constructor
  · intro h j' _ i' _
    exact le_trans (h.1 i') (h.2 j')
  · intro h
    constructor
    · intro i'
      simpa using h j (by simp) i' (by simp)
    · intro j'
      simpa using h j' (by simp) i (by simp)

end SaddlePoints

section FinitePureMinimax

variable {Row : Type u} {Col : Type v}
variable [Fintype Row] [Nonempty Row] [Fintype Col] [Nonempty Col]

/-- The row player's pure maximin value in a finite matrix game. -/
def MatrixGame.maximinValue (G : MatrixGame Row Col) : ℝ :=
  Finset.univ.sup' (univNonempty Row) fun i =>
    Finset.univ.inf' (univNonempty Col) fun j =>
      G.payoff i j

/-- The row player's pure minimax value in a finite matrix game. -/
def MatrixGame.minimaxValue (G : MatrixGame Row Col) : ℝ :=
  Finset.univ.inf' (univNonempty Col) fun j =>
    Finset.univ.sup' (univNonempty Row) fun i =>
      G.payoff i j

/-- Pure maximin is always bounded above by pure minimax. -/
theorem MatrixGame.maximinValue_le_minimaxValue (G : MatrixGame Row Col) :
    G.maximinValue ≤ G.minimaxValue := by
  unfold MatrixGame.maximinValue MatrixGame.minimaxValue
  refine Finset.sup'_le (univNonempty Row) _ ?_
  intro i hi
  refine Finset.le_inf' (univNonempty Col) _ ?_
  intro j hj
  exact le_trans
    (Finset.inf'_le (fun j => G.payoff i j) hj)
    (Finset.le_sup' (fun i => G.payoff i j) hi)

/-- At a saddle point, the pure maximin and minimax values both equal the saddle payoff. -/
theorem MatrixGame.values_eq_payoff_of_isSaddlePoint
    (G : MatrixGame Row Col) {i : Row} {j : Col} (h : G.IsSaddlePoint i j) :
    G.maximinValue = G.payoff i j ∧ G.minimaxValue = G.payoff i j := by
  constructor
  · apply le_antisymm
    · unfold MatrixGame.maximinValue
      refine Finset.sup'_le (univNonempty Row) _ ?_
      intro i' hi'
      exact le_trans
        (Finset.inf'_le (fun j' => G.payoff i' j') (by simp))
        (h.1 i')
    · unfold MatrixGame.maximinValue
      refine le_trans ?_ (Finset.le_sup'_of_le
        (f := fun i' => Finset.univ.inf' (univNonempty Col) fun j' => G.payoff i' j')
        (b := i) (by simp) le_rfl)
      refine Finset.le_inf' (univNonempty Col) _ ?_
      intro j' hj'
      exact h.2 j'
  · apply le_antisymm
    · unfold MatrixGame.minimaxValue
      refine le_trans (Finset.inf'_le
        (f := fun j' => Finset.univ.sup' (univNonempty Row) fun i' => G.payoff i' j')
        (b := j) (by simp)) ?_
      refine Finset.sup'_le (univNonempty Row) _ ?_
      intro i' hi'
      exact h.1 i'
    · unfold MatrixGame.minimaxValue
      refine Finset.le_inf' (univNonempty Col) _ ?_
      intro j' hj'
      exact le_trans
        (h.2 j')
        (Finset.le_sup'_of_le (f := fun i' => G.payoff i' j') (b := i) (by simp) le_rfl)

/-- A saddle point realizes the pure maximin value. -/
theorem MatrixGame.maximinValue_eq_payoff_of_isSaddlePoint
    (G : MatrixGame Row Col) {i : Row} {j : Col} (h : G.IsSaddlePoint i j) :
    G.maximinValue = G.payoff i j :=
  (G.values_eq_payoff_of_isSaddlePoint h).1

/-- A saddle point realizes the pure minimax value. -/
theorem MatrixGame.minimaxValue_eq_payoff_of_isSaddlePoint
    (G : MatrixGame Row Col) {i : Row} {j : Col} (h : G.IsSaddlePoint i j) :
    G.minimaxValue = G.payoff i j :=
  (G.values_eq_payoff_of_isSaddlePoint h).2

/-- Any saddle point forces pure maximin and minimax to coincide. -/
theorem MatrixGame.maximinValue_eq_minimaxValue_of_isSaddlePoint
    (G : MatrixGame Row Col) {i : Row} {j : Col} (h : G.IsSaddlePoint i j) :
    G.maximinValue = G.minimaxValue := by
  rw [G.maximinValue_eq_payoff_of_isSaddlePoint h, G.minimaxValue_eq_payoff_of_isSaddlePoint h]

end FinitePureMinimax

end GameTheory.ZeroSum
