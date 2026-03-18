import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import GameTheory.ZeroSum.Matrix

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators

universe u v

namespace GameTheory.ZeroSum

private theorem sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a, (p a).toReal) = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  rw [ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), tsum_fintype, ENNReal.toReal_one] at h
  simpa using h

private theorem toReal_pos_of_mem_support {α : Type*} [Fintype α] (p : PMF α) {a : α}
    (ha : a ∈ p.support) : 0 < (p a).toReal := by
  exact ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)

section MatrixGames

variable {Row : Type u} {Col : Type v}
variable [DecidableEq Row] [Fintype Row] [DecidableEq Col] [Fintype Col]

/-- A mixed row strategy is a best response to a mixed column strategy if no mixed deviation pays
more. -/
def MatrixGame.IsMixedRowBestResponse (G : MatrixGame Row Col)
    (x : RowStrategy Row) (y : ColStrategy Col) : Prop :=
  ∀ x', G.expectedPayoff x' y ≤ G.expectedPayoff x y

/-- A mixed column strategy is a best response to a mixed row strategy if no mixed deviation lowers
the row player's payoff further. -/
def MatrixGame.IsMixedColBestResponse (G : MatrixGame Row Col)
    (x : RowStrategy Row) (y : ColStrategy Col) : Prop :=
  ∀ y', G.expectedPayoff x y ≤ G.expectedPayoff x y'

/-- A mixed saddle point is a pair of mutually optimal mixed strategies in the zero-sum sense. -/
def MatrixGame.IsMixedSaddlePoint (G : MatrixGame Row Col)
    (x : RowStrategy Row) (y : ColStrategy Col) : Prop :=
  G.IsMixedRowBestResponse x y ∧ G.IsMixedColBestResponse x y

@[simp] theorem MatrixGame.expectedPayoff_eq_sum_pureRow
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.expectedPayoff x y = ∑ i, (x i).toReal * G.expectedPayoff (pureRow i) y := by
  simp_rw [MatrixGame.expectedPayoff_pureRow, MatrixGame.expectedPayoff, Finset.mul_sum, mul_assoc]

@[simp] theorem MatrixGame.expectedPayoff_eq_sum_pureCol
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.expectedPayoff x y = ∑ j, G.expectedPayoff x (pureCol j) * (y j).toReal := by
  rw [MatrixGame.expectedPayoff, Finset.sum_comm]
  congr with j
  rw [G.expectedPayoff_pureCol]
  symm
  simpa [mul_assoc] using
    (Finset.sum_mul (s := Finset.univ) (f := fun i => (x i).toReal * G.payoff i j) ((y j).toReal))

/-- To upper-bound a mixed row deviation, it is enough to upper-bound every pure row deviation. -/
theorem MatrixGame.expectedPayoff_le_of_forall_pureRow
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) {v : ℝ}
    (h : ∀ i, G.expectedPayoff (pureRow i) y ≤ v) :
    G.expectedPayoff x y ≤ v := by
  rw [G.expectedPayoff_eq_sum_pureRow]
  calc
    ∑ i, (x i).toReal * G.expectedPayoff (pureRow i) y
      ≤ ∑ i, (x i).toReal * v := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg
    _ = v := by
      rw [← Finset.sum_mul]
      simp [sum_toReal_eq_one]

/-- To lower-bound a mixed column deviation, it is enough to lower-bound every pure column
deviation. -/
theorem MatrixGame.le_expectedPayoff_of_forall_pureCol
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) {v : ℝ}
    (h : ∀ j, v ≤ G.expectedPayoff x (pureCol j)) :
    v ≤ G.expectedPayoff x y := by
  rw [G.expectedPayoff_eq_sum_pureCol]
  calc
    v = v * 1 := by ring
    _ = ∑ j, v * (y j).toReal := by
          rw [← Finset.mul_sum, sum_toReal_eq_one, mul_one]
    _ ≤ ∑ j, G.expectedPayoff x (pureCol j) * (y j).toReal := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact mul_le_mul_of_nonneg_right (h j) ENNReal.toReal_nonneg

/-- Against a fixed mixed column strategy, it is enough to check pure row deviations. -/
theorem MatrixGame.isMixedRowBestResponse_iff_forall_pure
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.IsMixedRowBestResponse x y ↔
      ∀ i, G.expectedPayoff (pureRow i) y ≤ G.expectedPayoff x y := by
  constructor
  · intro h i
    exact h (pureRow i)
  · intro h x'
    exact G.expectedPayoff_le_of_forall_pureRow x' y h

/-- Against a fixed mixed row strategy, it is enough to check pure column deviations. -/
theorem MatrixGame.isMixedColBestResponse_iff_forall_pure
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.IsMixedColBestResponse x y ↔
      ∀ j, G.expectedPayoff x y ≤ G.expectedPayoff x (pureCol j) := by
  constructor
  · intro h j
    exact h (pureCol j)
  · intro h y'
    exact G.le_expectedPayoff_of_forall_pureCol x y' h

/-- A mixed saddle point can be checked against pure deviations only. -/
theorem MatrixGame.isMixedSaddlePoint_iff_pureDeviations
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.IsMixedSaddlePoint x y ↔
      (∀ i, G.expectedPayoff (pureRow i) y ≤ G.expectedPayoff x y) ∧
        (∀ j, G.expectedPayoff x y ≤ G.expectedPayoff x (pureCol j)) := by
  rw [MatrixGame.IsMixedSaddlePoint, G.isMixedRowBestResponse_iff_forall_pure,
    G.isMixedColBestResponse_iff_forall_pure]

/-- A pure saddle point is exactly a mixed saddle point supported on pure strategies. -/
theorem MatrixGame.isSaddlePoint_iff_isMixedSaddlePoint_pure
    (G : MatrixGame Row Col) (i : Row) (j : Col) :
    G.IsSaddlePoint i j ↔ G.IsMixedSaddlePoint (pureRow i) (pureCol j) := by
  rw [G.isSaddlePoint_iff_bestResponses, G.isMixedSaddlePoint_iff_pureDeviations,
    MatrixGame.IsRowBestResponse, MatrixGame.IsColBestResponse]

/-- Any pure row strategy in the support of a mixed row best response earns the common best-response
payoff against the opponent's mixed strategy. -/
theorem MatrixGame.expectedPayoff_pureRow_eq_of_mem_support_isMixedRowBestResponse
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedRowBestResponse x y) {i : Row} (hi : i ∈ x.support) :
    G.expectedPayoff (pureRow i) y = G.expectedPayoff x y := by
  have hle : G.expectedPayoff (pureRow i) y ≤ G.expectedPayoff x y :=
    (G.isMixedRowBestResponse_iff_forall_pure (x := x) (y := y)).1 hxy i
  by_contra hne
  have hlt : G.expectedPayoff (pureRow i) y < G.expectedPayoff x y :=
    lt_of_le_of_ne hle hne
  have hxi : 0 < (x i).toReal := toReal_pos_of_mem_support x hi
  have hsumlt :
      ∑ k, (x k).toReal * G.expectedPayoff (pureRow k) y
        < ∑ k, (x k).toReal * G.expectedPayoff x y := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro k hk
      exact mul_le_mul_of_nonneg_left
        ((G.isMixedRowBestResponse_iff_forall_pure (x := x) (y := y)).1 hxy k)
        ENNReal.toReal_nonneg
    · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hxi⟩
  have hconst : ∑ k, (x k).toReal * G.expectedPayoff x y = G.expectedPayoff x y := by
    rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  have : G.expectedPayoff x y < G.expectedPayoff x y := by
    calc
      G.expectedPayoff x y = ∑ k, (x k).toReal * G.expectedPayoff (pureRow k) y :=
        G.expectedPayoff_eq_sum_pureRow x y
      _ < ∑ k, (x k).toReal * G.expectedPayoff x y := hsumlt
      _ = G.expectedPayoff x y := hconst
  exact lt_irrefl _ this

/-- Any pure column strategy in the support of a mixed column best response attains the common
best-response payoff against the opponent's mixed strategy. -/
theorem MatrixGame.expectedPayoff_pureCol_eq_of_mem_support_isMixedColBestResponse
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedColBestResponse x y) {j : Col} (hj : j ∈ y.support) :
    G.expectedPayoff x (pureCol j) = G.expectedPayoff x y := by
  have hle : G.expectedPayoff x y ≤ G.expectedPayoff x (pureCol j) :=
    (G.isMixedColBestResponse_iff_forall_pure (x := x) (y := y)).1 hxy j
  by_contra hne
  have hlt : G.expectedPayoff x y < G.expectedPayoff x (pureCol j) :=
    lt_of_le_of_ne hle (fun h => hne h.symm)
  have hyj : 0 < (y j).toReal := toReal_pos_of_mem_support y hj
  have hsumlt :
      ∑ k, G.expectedPayoff x y * (y k).toReal
        < ∑ k, G.expectedPayoff x (pureCol k) * (y k).toReal := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro k hk
      exact mul_le_mul_of_nonneg_right
        ((G.isMixedColBestResponse_iff_forall_pure (x := x) (y := y)).1 hxy k)
        ENNReal.toReal_nonneg
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right hlt hyj⟩
  have hconst : ∑ k, G.expectedPayoff x y * (y k).toReal = G.expectedPayoff x y := by
    rw [← Finset.mul_sum, sum_toReal_eq_one, mul_one]
  have : G.expectedPayoff x y < G.expectedPayoff x y := by
    calc
      G.expectedPayoff x y = ∑ k, G.expectedPayoff x y * (y k).toReal := hconst.symm
      _ < ∑ k, G.expectedPayoff x (pureCol k) * (y k).toReal := hsumlt
      _ = G.expectedPayoff x y := (G.expectedPayoff_eq_sum_pureCol x y).symm
  exact lt_irrefl _ this

/-- At a mixed saddle point, every supported pure row action is payoff-equalized. -/
theorem MatrixGame.expectedPayoff_pureRow_eq_of_mem_support_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) {i : Row} (hi : i ∈ x.support) :
    G.expectedPayoff (pureRow i) y = G.expectedPayoff x y :=
  G.expectedPayoff_pureRow_eq_of_mem_support_isMixedRowBestResponse hxy.1 hi

/-- At a mixed saddle point, every supported pure column action is payoff-equalized. -/
theorem MatrixGame.expectedPayoff_pureCol_eq_of_mem_support_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) {j : Col} (hj : j ∈ y.support) :
    G.expectedPayoff x (pureCol j) = G.expectedPayoff x y :=
  G.expectedPayoff_pureCol_eq_of_mem_support_isMixedColBestResponse hxy.2 hj

section Existence

variable [Nonempty Row] [Nonempty Col]

/-- Finite zero-sum matrix games admit a pure best response to any mixed column strategy. -/
theorem MatrixGame.exists_rowBestResponse
    (G : MatrixGame Row Col) (y : ColStrategy Col) :
    ∃ i, G.IsRowBestResponse i y := by
  let s : Finset ℝ := Finset.univ.image fun i : Row => G.expectedPayoff (pureRow i) y
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty Row›
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  refine ⟨i, ?_⟩
  intro i'
  have hmax : G.expectedPayoff (pureRow i') y ≤ s.max' hs :=
    Finset.le_max' s _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', rfl⟩)
  rw [hi]
  exact hmax

/-- Finite zero-sum matrix games admit a pure best response to any mixed row strategy. -/
theorem MatrixGame.exists_colBestResponse
    (G : MatrixGame Row Col) (x : RowStrategy Row) :
    ∃ j, G.IsColBestResponse x j := by
  let s : Finset ℝ := Finset.univ.image fun j : Col => G.expectedPayoff x (pureCol j)
  have hs : s.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty Col›
    exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  refine ⟨j, ?_⟩
  intro j'
  have hmin : s.min' hs ≤ G.expectedPayoff x (pureCol j') :=
    Finset.min'_le s _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩)
  rw [hj]
  exact hmin

/-- Hence finite zero-sum matrix games admit a mixed row best response, and a pure one suffices. -/
theorem MatrixGame.exists_mixedRowBestResponse
    (G : MatrixGame Row Col) (y : ColStrategy Col) :
    ∃ x, G.IsMixedRowBestResponse x y := by
  obtain ⟨i, hi⟩ := G.exists_rowBestResponse y
  exact ⟨pureRow i, (G.isMixedRowBestResponse_iff_forall_pure (x := pureRow i) (y := y)).2 hi⟩

/-- Hence finite zero-sum matrix games admit a mixed column best response, and a pure one suffices. -/
theorem MatrixGame.exists_mixedColBestResponse
    (G : MatrixGame Row Col) (x : RowStrategy Row) :
    ∃ y, G.IsMixedColBestResponse x y := by
  obtain ⟨j, hj⟩ := G.exists_colBestResponse x
  exact ⟨pureCol j, (G.isMixedColBestResponse_iff_forall_pure (x := x) (y := pureCol j)).2 hj⟩

end Existence

end MatrixGames

end GameTheory.ZeroSum
