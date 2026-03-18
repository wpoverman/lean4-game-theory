import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Order.SaddlePoint
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Module.FiniteDimension
import GameTheory.ZeroSum.Mixed

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace GameTheory.ZeroSum

private theorem sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a, (p a).toReal) = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  rw [ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), tsum_fintype, ENNReal.toReal_one] at h
  simpa using h

section MatrixGames

variable {Row : Type u} {Col : Type v}
variable [DecidableEq Row] [Fintype Row] [DecidableEq Col] [Fintype Col]

/-- View a finite mixed strategy as a point of the standard simplex. -/
noncomputable def MixedStrategy.toStdSimplex {α : Type*} [Fintype α]
    (x : MixedStrategy α) : stdSimplex ℝ α :=
  ⟨fun a => (x a).toReal, by
    constructor
    · intro a
      exact ENNReal.toReal_nonneg
    · exact sum_toReal_eq_one x⟩

/-- Build a finite mixed strategy from a point of the standard simplex. -/
noncomputable def MixedStrategy.ofStdSimplex {α : Type*} [Fintype α]
    (x : stdSimplex ℝ α) : MixedStrategy α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (x a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · have hsum : ∑ i, x i = 1 := x.2.2
      rw [hsum]
      simp
    · intro a ha
      exact x.2.1 a

@[simp] theorem MixedStrategy.ofStdSimplex_apply_toReal {α : Type*} [Fintype α]
    (x : stdSimplex ℝ α) (a : α) :
    ((MixedStrategy.ofStdSimplex x) a).toReal = x a := by
  simp [MixedStrategy.ofStdSimplex]

/-- Mixed saddle points are exactly saddle points of the row-payoff map on the full mixed strategy
spaces, phrased with mathlib's abstract saddle-point API. -/
theorem MatrixGame.isMixedSaddlePoint_iff_isSaddlePointOn_univ
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col} :
    G.IsMixedSaddlePoint x y ↔
      IsSaddlePointOn (X := (Set.univ : Set (ColStrategy Col)))
        (Y := (Set.univ : Set (RowStrategy Row)))
        (fun y x => G.expectedPayoff x y) y x := by
  constructor
  · rintro ⟨hx, hy⟩ y' - x' -
    exact (hx x').trans (hy y')
  · intro h
    refine ⟨?_, ?_⟩
    · intro x'
      exact h y (by simp) x' (by simp)
    · intro y'
      exact h y' (by simp) x (by simp)

/-- The payoffs that the row player can guarantee against all pure column replies. -/
def MatrixGame.mixedLowerValues (G : MatrixGame Row Col) : Set ℝ :=
  {v | ∃ x : RowStrategy Row, ∀ j, v ≤ G.expectedPayoff x (pureCol j)}

/-- The payoffs that the column player can force against all pure row replies. -/
def MatrixGame.mixedUpperValues (G : MatrixGame Row Col) : Set ℝ :=
  {v | ∃ y : ColStrategy Col, ∀ i, G.expectedPayoff (pureRow i) y ≤ v}

/-- Any mixed lower-value candidate is bounded above by any mixed upper-value candidate. -/
theorem MatrixGame.le_of_mem_mixedLowerValues_mem_mixedUpperValues
    (G : MatrixGame Row Col) {v w : ℝ}
    (hv : v ∈ G.mixedLowerValues) (hw : w ∈ G.mixedUpperValues) :
    v ≤ w := by
  rcases hv with ⟨x, hx⟩
  rcases hw with ⟨y, hy⟩
  exact (G.le_expectedPayoff_of_forall_pureCol x y hx).trans
    (G.expectedPayoff_le_of_forall_pureRow x y hy)

section Nonempty

variable [Nonempty Row] [Nonempty Col]

/-- Row payoff against a fixed pure column action, viewed on the row simplex. -/
noncomputable def MatrixGame.rowPayoffOnSimplex (G : MatrixGame Row Col) (j : Col) :
    stdSimplex ℝ Row → ℝ :=
  fun x => ∑ i, x.1 i * G.payoff i j

/-- Row payoff against a fixed pure row action, viewed on the column simplex. -/
noncomputable def MatrixGame.colPayoffOnSimplex (G : MatrixGame Row Col) (i : Row) :
    stdSimplex ℝ Col → ℝ :=
  fun y => ∑ j, G.payoff i j * y.1 j

@[simp] theorem MatrixGame.rowPayoffOnSimplex_eq_expectedPayoff
    (G : MatrixGame Row Col) (j : Col) (x : stdSimplex ℝ Row) :
    G.rowPayoffOnSimplex j x = G.expectedPayoff (MixedStrategy.ofStdSimplex x) (pureCol j) := by
  rw [MatrixGame.rowPayoffOnSimplex, MatrixGame.expectedPayoff_pureCol]
  apply Finset.sum_congr rfl
  intro i hi
  rw [MixedStrategy.ofStdSimplex_apply_toReal]
  change x.1 i * G.payoff i j = x.1 i * G.payoff i j
  rfl

@[simp] theorem MatrixGame.colPayoffOnSimplex_eq_expectedPayoff
    (G : MatrixGame Row Col) (i : Row) (y : stdSimplex ℝ Col) :
    G.colPayoffOnSimplex i y = G.expectedPayoff (pureRow i) (MixedStrategy.ofStdSimplex y) := by
  rw [MatrixGame.colPayoffOnSimplex, MatrixGame.expectedPayoff_pureRow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MixedStrategy.ofStdSimplex_apply_toReal]
  change G.payoff i j * y.1 j = G.payoff i j * y.1 j
  rfl

@[simp] theorem MatrixGame.rowPayoffOnSimplex_toStdSimplex
    (G : MatrixGame Row Col) (j : Col) (x : RowStrategy Row) :
    G.rowPayoffOnSimplex j (MixedStrategy.toStdSimplex x) = G.expectedPayoff x (pureCol j) := by
  rw [MatrixGame.rowPayoffOnSimplex, MatrixGame.expectedPayoff_pureCol]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

@[simp] theorem MatrixGame.colPayoffOnSimplex_toStdSimplex
    (G : MatrixGame Row Col) (i : Row) (y : ColStrategy Col) :
    G.colPayoffOnSimplex i (MixedStrategy.toStdSimplex y) = G.expectedPayoff (pureRow i) y := by
  rw [MatrixGame.colPayoffOnSimplex, MatrixGame.expectedPayoff_pureRow]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- The row player's worst pure-column payoff for a simplex point. -/
noncomputable def MatrixGame.rowWorstPayoff (G : MatrixGame Row Col) :
    stdSimplex ℝ Row → ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => G.rowPayoffOnSimplex j

/-- The row player's best pure-row payoff against a column simplex point. -/
noncomputable def MatrixGame.colBestPayoff (G : MatrixGame Row Col) :
    stdSimplex ℝ Col → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => G.colPayoffOnSimplex i

theorem MatrixGame.continuous_rowPayoffOnSimplex
    (G : MatrixGame Row Col) (j : Col) :
    Continuous (G.rowPayoffOnSimplex j) := by
  unfold MatrixGame.rowPayoffOnSimplex
  refine continuous_finset_sum _ ?_
  intro i hi
  exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

theorem MatrixGame.continuous_colPayoffOnSimplex
    (G : MatrixGame Row Col) (i : Row) :
    Continuous (G.colPayoffOnSimplex i) := by
  unfold MatrixGame.colPayoffOnSimplex
  refine continuous_finset_sum _ ?_
  intro j hj
  exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)

theorem MatrixGame.continuous_rowWorstPayoff
    (G : MatrixGame Row Col) :
    Continuous G.rowWorstPayoff := by
  unfold MatrixGame.rowWorstPayoff
  exact Continuous.finset_inf' Finset.univ_nonempty fun j hj =>
    G.continuous_rowPayoffOnSimplex j

theorem MatrixGame.continuous_colBestPayoff
    (G : MatrixGame Row Col) :
    Continuous G.colBestPayoff := by
  unfold MatrixGame.colBestPayoff
  exact Continuous.finset_sup' Finset.univ_nonempty fun i hi =>
    G.continuous_colPayoffOnSimplex i

/-- The mixed maximin value of a finite zero-sum matrix game. -/
noncomputable def MatrixGame.mixedLowerValue (G : MatrixGame Row Col) : ℝ :=
  sSup G.mixedLowerValues

/-- The mixed minimax value of a finite zero-sum matrix game. -/
noncomputable def MatrixGame.mixedUpperValue (G : MatrixGame Row Col) : ℝ :=
  sInf G.mixedUpperValues

/-- A mixed row strategy is maximin-optimal if it guarantees the mixed lower value against every
pure column reply. -/
def MatrixGame.IsMixedMaximinStrategy (G : MatrixGame Row Col) (x : RowStrategy Row) : Prop :=
  ∀ j, G.mixedLowerValue ≤ G.expectedPayoff x (pureCol j)

/-- A mixed column strategy is minimax-optimal if it forces the mixed upper value against every
pure row reply. -/
def MatrixGame.IsMixedMinimaxStrategy (G : MatrixGame Row Col) (y : ColStrategy Col) : Prop :=
  ∀ i, G.expectedPayoff (pureRow i) y ≤ G.mixedUpperValue

/-- A mixed row strategy is `ε`-maximin if it guarantees the lower value up to an additive `ε`
loss against every pure column reply. -/
def MatrixGame.IsMixedMaximinStrategyWithin
    (G : MatrixGame Row Col) (ε : ℝ) (x : RowStrategy Row) : Prop :=
  ∀ j, G.mixedLowerValue - ε ≤ G.expectedPayoff x (pureCol j)

/-- A mixed column strategy is `ε`-minimax if it forces the upper value up to an additive `ε`
loss against every pure row reply. -/
def MatrixGame.IsMixedMinimaxStrategyWithin
    (G : MatrixGame Row Col) (ε : ℝ) (y : ColStrategy Col) : Prop :=
  ∀ i, G.expectedPayoff (pureRow i) y ≤ G.mixedUpperValue + ε

/-- The lower-value set is nonempty because the column player has a mixed best response to any
chosen row strategy. -/
theorem MatrixGame.mixedLowerValues_nonempty (G : MatrixGame Row Col) :
    G.mixedLowerValues.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty Row›
  obtain ⟨y, hy⟩ := G.exists_mixedColBestResponse (pureRow i)
  refine ⟨G.expectedPayoff (pureRow i) y, ?_⟩
  refine ⟨pureRow i, ?_⟩
  exact (G.isMixedColBestResponse_iff_forall_pure (x := pureRow i) (y := y)).1 hy

/-- The upper-value set is nonempty because the row player has a mixed best response to any chosen
column strategy. -/
theorem MatrixGame.mixedUpperValues_nonempty (G : MatrixGame Row Col) :
    G.mixedUpperValues.Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty Col›
  obtain ⟨x, hx⟩ := G.exists_mixedRowBestResponse (pureCol j)
  refine ⟨G.expectedPayoff x (pureCol j), ?_⟩
  refine ⟨pureCol j, ?_⟩
  exact (G.isMixedRowBestResponse_iff_forall_pure (x := x) (y := pureCol j)).1 hx

/-- Weak mixed minimax inequality. -/
theorem MatrixGame.mixedLowerValue_le_mixedUpperValue (G : MatrixGame Row Col) :
    G.mixedLowerValue ≤ G.mixedUpperValue := by
  unfold MatrixGame.mixedLowerValue MatrixGame.mixedUpperValue
  refine le_csInf (G.mixedUpperValues_nonempty) ?_
  intro w hw
  exact csSup_le (G.mixedLowerValues_nonempty) fun v hv =>
    G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hw

/-- A maximin-optimal mixed row strategy secures at least the lower value against any mixed column
strategy. -/
theorem MatrixGame.mixedLowerValue_le_expectedPayoff_of_isMixedMaximinStrategy
    (G : MatrixGame Row Col) {x : RowStrategy Row}
    (hx : G.IsMixedMaximinStrategy x) (y : ColStrategy Col) :
    G.mixedLowerValue ≤ G.expectedPayoff x y :=
  G.le_expectedPayoff_of_forall_pureCol x y (show ∀ j, G.mixedLowerValue ≤ G.expectedPayoff x (pureCol j) from hx)

/-- A minimax-optimal mixed column strategy holds any mixed row strategy to at most the upper value.
-/
theorem MatrixGame.expectedPayoff_le_mixedUpperValue_of_isMixedMinimaxStrategy
    (G : MatrixGame Row Col) (x : RowStrategy Row) {y : ColStrategy Col}
    (hy : G.IsMixedMinimaxStrategy y) :
    G.expectedPayoff x y ≤ G.mixedUpperValue :=
  G.expectedPayoff_le_of_forall_pureRow x y
    (show ∀ i, G.expectedPayoff (pureRow i) y ≤ G.mixedUpperValue from hy)

/-- An `ε`-maximin strategy secures the lower value up to `ε` against any mixed column strategy. -/
theorem MatrixGame.mixedLowerValue_sub_le_expectedPayoff_of_isMixedMaximinStrategyWithin
    (G : MatrixGame Row Col) {ε : ℝ} {x : RowStrategy Row}
    (hx : G.IsMixedMaximinStrategyWithin ε x) (y : ColStrategy Col) :
    G.mixedLowerValue - ε ≤ G.expectedPayoff x y :=
  G.le_expectedPayoff_of_forall_pureCol x y
    (show ∀ j, G.mixedLowerValue - ε ≤ G.expectedPayoff x (pureCol j) from hx)

/-- An `ε`-minimax strategy holds any mixed row strategy to within `ε` of the upper value. -/
theorem MatrixGame.expectedPayoff_le_mixedUpperValue_add_of_isMixedMinimaxStrategyWithin
    (G : MatrixGame Row Col) {ε : ℝ} (x : RowStrategy Row) {y : ColStrategy Col}
    (hy : G.IsMixedMinimaxStrategyWithin ε y) :
    G.expectedPayoff x y ≤ G.mixedUpperValue + ε :=
  G.expectedPayoff_le_of_forall_pureRow x y
    (show ∀ i, G.expectedPayoff (pureRow i) y ≤ G.mixedUpperValue + ε from hy)

/-- For every positive `ε`, there exists an `ε`-maximin mixed row strategy. -/
theorem MatrixGame.exists_isMixedMaximinStrategyWithin
    (G : MatrixGame Row Col) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, G.IsMixedMaximinStrategyWithin ε x := by
  obtain ⟨v, hv, hvlt⟩ :=
    exists_lt_of_lt_csSup (s := G.mixedLowerValues) (G.mixedLowerValues_nonempty)
      (sub_lt_self G.mixedLowerValue hε)
  rcases hv with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  intro j
  exact (le_of_lt hvlt).trans (hx j)

/-- For every positive `ε`, there exists an `ε`-minimax mixed column strategy. -/
theorem MatrixGame.exists_isMixedMinimaxStrategyWithin
    (G : MatrixGame Row Col) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, G.IsMixedMinimaxStrategyWithin ε y := by
  obtain ⟨v, hv, hvlt⟩ :=
    exists_lt_of_csInf_lt (s := G.mixedUpperValues) (G.mixedUpperValues_nonempty)
      (lt_add_of_pos_right G.mixedUpperValue hε)
  rcases hv with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  intro i
  exact (hy i).trans (le_of_lt hvlt)

/-- Hence for every positive `ε`, some mixed profile has payoff within `ε` of the lower and upper
values simultaneously. -/
theorem MatrixGame.exists_mixedProfile_payoff_between_values
    (G : MatrixGame Row Col) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y,
      G.mixedLowerValue - ε ≤ G.expectedPayoff x y ∧
      G.expectedPayoff x y ≤ G.mixedUpperValue + ε := by
  obtain ⟨x, hx⟩ := G.exists_isMixedMaximinStrategyWithin hε
  obtain ⟨y, hy⟩ := G.exists_isMixedMinimaxStrategyWithin hε
  exact ⟨x, y,
    G.mixedLowerValue_sub_le_expectedPayoff_of_isMixedMaximinStrategyWithin hx y,
    G.expectedPayoff_le_mixedUpperValue_add_of_isMixedMinimaxStrategyWithin x hy⟩

/-- The mixed lower value is attained by some point of the row simplex. -/
theorem MatrixGame.exists_rowWorstPayoff_eq_mixedLowerValue
    (G : MatrixGame Row Col) :
    ∃ x : stdSimplex ℝ Row, G.rowWorstPayoff x = G.mixedLowerValue := by
  obtain ⟨i⟩ := ‹Nonempty Row›
  let x₀ : stdSimplex ℝ Row := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
  obtain ⟨x, -, hxmax⟩ :=
    isCompact_univ.exists_isMaxOn (s := (Set.univ : Set (stdSimplex ℝ Row)))
      ⟨x₀, by simp [x₀]⟩ G.continuous_rowWorstPayoff.continuousOn
  have hxmax' : ∀ z : stdSimplex ℝ Row, G.rowWorstPayoff z ≤ G.rowWorstPayoff x :=
    (isMaxOn_univ_iff.mp hxmax)
  have hmemLower : G.rowWorstPayoff x ∈ G.mixedLowerValues := by
    refine ⟨MixedStrategy.ofStdSimplex x, ?_⟩
    intro j
    rw [← G.rowPayoffOnSimplex_eq_expectedPayoff j x]
    unfold MatrixGame.rowWorstPayoff
    rw [Finset.inf'_apply]
    exact Finset.inf'_le (s := Finset.univ) (f := fun j => G.rowPayoffOnSimplex j x)
      (Finset.mem_univ j)
  have hrow_le : G.rowWorstPayoff x ≤ G.mixedLowerValue := by
    unfold MatrixGame.mixedLowerValue
    rcases G.mixedUpperValues_nonempty with ⟨w, hw⟩
    exact le_csSup ⟨w, fun v hv => G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hw⟩ hmemLower
  have hlower_le : G.mixedLowerValue ≤ G.rowWorstPayoff x := by
    unfold MatrixGame.mixedLowerValue
    refine csSup_le (G.mixedLowerValues_nonempty) ?_
    intro v hv
    rcases hv with ⟨y, hy⟩
    have hv_le : v ≤ G.rowWorstPayoff (MixedStrategy.toStdSimplex y) := by
      unfold MatrixGame.rowWorstPayoff
      rw [Finset.inf'_apply]
      refine Finset.le_inf' (s := Finset.univ) (H := Finset.univ_nonempty)
        (f := fun j => G.rowPayoffOnSimplex j (MixedStrategy.toStdSimplex y)) ?_
      intro j hj
      change v ≤ G.rowPayoffOnSimplex j (MixedStrategy.toStdSimplex y)
      rw [G.rowPayoffOnSimplex_toStdSimplex]
      exact hy j
    exact hv_le.trans (hxmax' (MixedStrategy.toStdSimplex y))
  exact ⟨x, le_antisymm hrow_le hlower_le⟩

/-- The mixed upper value is attained by some point of the column simplex. -/
theorem MatrixGame.exists_colBestPayoff_eq_mixedUpperValue
    (G : MatrixGame Row Col) :
    ∃ y : stdSimplex ℝ Col, G.colBestPayoff y = G.mixedUpperValue := by
  obtain ⟨j⟩ := ‹Nonempty Col›
  let y₀ : stdSimplex ℝ Col := ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩
  obtain ⟨y, -, hymin⟩ :=
    isCompact_univ.exists_isMinOn (s := (Set.univ : Set (stdSimplex ℝ Col)))
      ⟨y₀, by simp [y₀]⟩ G.continuous_colBestPayoff.continuousOn
  have hymin' : ∀ z : stdSimplex ℝ Col, G.colBestPayoff y ≤ G.colBestPayoff z :=
    (isMinOn_univ_iff.mp hymin)
  have hmemUpper : G.colBestPayoff y ∈ G.mixedUpperValues := by
    refine ⟨MixedStrategy.ofStdSimplex y, ?_⟩
    intro i
    rw [← G.colPayoffOnSimplex_eq_expectedPayoff i y]
    unfold MatrixGame.colBestPayoff
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (s := Finset.univ) (f := fun i => G.colPayoffOnSimplex i y)
      (Finset.mem_univ i)
  have hupper_le : G.mixedUpperValue ≤ G.colBestPayoff y := by
    unfold MatrixGame.mixedUpperValue
    rcases G.mixedLowerValues_nonempty with ⟨v, hv⟩
    exact csInf_le ⟨v, fun w hw => G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hw⟩ hmemUpper
  have hcol_le : G.colBestPayoff y ≤ G.mixedUpperValue := by
    unfold MatrixGame.mixedUpperValue
    refine le_csInf (G.mixedUpperValues_nonempty) ?_
    intro v hv
    rcases hv with ⟨x, hx⟩
    have hcol_le_v : G.colBestPayoff (MixedStrategy.toStdSimplex x) ≤ v := by
      unfold MatrixGame.colBestPayoff
      rw [Finset.sup'_apply]
      refine Finset.sup'_le (s := Finset.univ) (H := Finset.univ_nonempty)
        (f := fun i => G.colPayoffOnSimplex i (MixedStrategy.toStdSimplex x)) ?_
      intro i hi
      change G.colPayoffOnSimplex i (MixedStrategy.toStdSimplex x) ≤ v
      rw [G.colPayoffOnSimplex_toStdSimplex]
      exact hx i
    exact (hymin' (MixedStrategy.toStdSimplex x)).trans hcol_le_v
  exact ⟨y, le_antisymm hcol_le hupper_le⟩

/-- Exact mixed maximin strategies exist in every finite zero-sum matrix game. -/
theorem MatrixGame.exists_isMixedMaximinStrategy
    (G : MatrixGame Row Col) :
    ∃ x, G.IsMixedMaximinStrategy x := by
  obtain ⟨x, hx⟩ := G.exists_rowWorstPayoff_eq_mixedLowerValue
  refine ⟨MixedStrategy.ofStdSimplex x, ?_⟩
  intro j
  rw [← hx]
  rw [← G.rowPayoffOnSimplex_eq_expectedPayoff j x]
  unfold MatrixGame.rowWorstPayoff
  rw [Finset.inf'_apply]
  exact Finset.inf'_le (s := Finset.univ) (f := fun j => G.rowPayoffOnSimplex j x)
    (Finset.mem_univ j)

/-- Exact mixed minimax strategies exist in every finite zero-sum matrix game. -/
theorem MatrixGame.exists_isMixedMinimaxStrategy
    (G : MatrixGame Row Col) :
    ∃ y, G.IsMixedMinimaxStrategy y := by
  obtain ⟨y, hy⟩ := G.exists_colBestPayoff_eq_mixedUpperValue
  refine ⟨MixedStrategy.ofStdSimplex y, ?_⟩
  intro i
  rw [← hy]
  rw [← G.colPayoffOnSimplex_eq_expectedPayoff i y]
  unfold MatrixGame.colBestPayoff
  rw [Finset.sup'_apply]
  exact Finset.le_sup' (s := Finset.univ) (f := fun i => G.colPayoffOnSimplex i y)
    (Finset.mem_univ i)

private noncomputable def MatrixGame.rowPayoffLinear (G : MatrixGame Row Col) :
    (Row → ℝ) →L[ℝ] (Col → ℝ) :=
  { toLinearMap :=
      { toFun := fun x j => ∑ i, x i * G.payoff i j
        map_add' := by
          intro x y
          ext j
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro a x
          ext j
          simp [mul_assoc, Finset.mul_sum] }
    cont := by
      exact
        ({ toFun := fun x j => ∑ i, x i * G.payoff i j
           map_add' := by
             intro x y
             ext j
             simp [add_mul, Finset.sum_add_distrib]
           map_smul' := by
             intro a x
             ext j
             simp [mul_assoc, Finset.mul_sum] } :
          (Row → ℝ) →ₗ[ℝ] (Col → ℝ)).continuous_of_finiteDimensional }

private theorem MatrixGame.rowPayoffLinear_apply
    (G : MatrixGame Row Col) (x : Row → ℝ) (j : Col) :
    G.rowPayoffLinear x j = ∑ i, x i * G.payoff i j := by
  rfl

private theorem MatrixGame.rowPayoffLinear_single
    (G : MatrixGame Row Col) (i : Row) :
    G.rowPayoffLinear (Pi.single i 1) = fun j => G.payoff i j := by
  ext j
  rw [G.rowPayoffLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hii
    simp [Pi.single_eq_of_ne hii]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private def MatrixGame.upperOrthant (_ : MatrixGame Row Col) (α : ℝ) : Set (Col → ℝ) :=
  {u | ∀ j, α ≤ u j}

private theorem MatrixGame.isClosed_upperOrthant
    (G : MatrixGame Row Col) (α : ℝ) :
    IsClosed (G.upperOrthant α) := by
  have hset : G.upperOrthant α = ⋂ j : Col, {u : Col → ℝ | α ≤ u j} := by
    ext u
    simp [MatrixGame.upperOrthant]
  rw [hset]
  refine isClosed_iInter ?_
  intro j
  exact isClosed_Ici.preimage (continuous_apply j)

private theorem MatrixGame.convex_upperOrthant
    (G : MatrixGame Row Col) (α : ℝ) :
    Convex ℝ (G.upperOrthant α) := by
  intro x hx y hy a b ha hb hab j
  calc
    α = (a + b) * α := by rw [hab, one_mul]
    _ = a * α + b * α := by ring
    _ ≤ a * x j + b * y j := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = (a • x + b • y) j := by simp

/-- Any value strictly above the mixed lower value is already a mixed upper-value candidate. -/
theorem MatrixGame.mem_mixedUpperValues_of_lt_mixedLowerValue
    (G : MatrixGame Row Col) {α : ℝ} (hα : G.mixedLowerValue < α) :
    α ∈ G.mixedUpperValues := by
  let S : Set (Col → ℝ) := G.rowPayoffLinear '' (stdSimplex ℝ Row : Set (Row → ℝ))
  let T : Set (Col → ℝ) := G.upperOrthant α
  have hScompact : IsCompact S := by
    simpa [S] using
      (isCompact_stdSimplex ℝ Row).image G.rowPayoffLinear.continuous
  have hSconvex : Convex ℝ S := by
    simpa [S] using
      (convex_stdSimplex ℝ Row).linear_image G.rowPayoffLinear.toLinearMap
  have hTclosed : IsClosed T := by
    simpa [T] using G.isClosed_upperOrthant α
  have hTconvex : Convex ℝ T := by
    simpa [T] using G.convex_upperOrthant α
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro u huS huT
    rcases huS with ⟨x, hx, rfl⟩
    have hmemLower : α ∈ G.mixedLowerValues := by
      refine ⟨MixedStrategy.ofStdSimplex ⟨x, hx⟩, ?_⟩
      intro j
      have hcoord : α ≤ G.rowPayoffOnSimplex j ⟨x, hx⟩ := by
        have hcoord' : α ≤ G.rowPayoffLinear x j := huT j
        change α ≤ ∑ i, x i * G.payoff i j at hcoord'
        simpa [MatrixGame.rowPayoffOnSimplex] using hcoord'
      rw [← G.rowPayoffOnSimplex_eq_expectedPayoff j ⟨x, hx⟩]
      exact hcoord
    exact (not_le_of_gt hα) (by
      unfold MatrixGame.mixedLowerValue
      rcases G.mixedUpperValues_nonempty with ⟨w, hw⟩
      exact le_csSup ⟨w, fun v hv => G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hw⟩
        hmemLower)
  obtain ⟨f, u, v, hSsep, huv, hTsep⟩ :=
    geometric_hahn_banach_compact_closed hSconvex hScompact hTconvex hTclosed hdisj
  have hconst_mem : (fun _ : Col => α) ∈ T := by
    intro j
    exact le_rfl
  let e : Col → Col → ℝ := fun j => Pi.single (M := fun _ => ℝ) j (1 : ℝ)
  let w : Col → ℝ := fun j => f (e j)
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    by_contra hwj
    have hwj' : w j < 0 := lt_of_not_ge hwj
    let r : ℝ := (v - f (fun _ : Col => α)) / w j + 1
    have hr_nonneg : 0 ≤ r := by
      have hnum : v - f (fun _ : Col => α) ≤ 0 :=
        sub_nonpos.mpr (le_of_lt (hTsep _ hconst_mem))
      have hden : w j ≤ 0 := le_of_lt hwj'
      exact add_nonneg (div_nonneg_of_nonpos hnum hden) zero_le_one
    let t : Col → ℝ := fun k => α + r * e j k
    have ht_mem : t ∈ T := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        simpa [t, e] using hr_nonneg
      · have hjk : j ≠ k := by simpa [eq_comm] using hkj
        have hejk : e j k = 0 := by
          simp [e, hjk]
        rw [show t k = α + r * e j k by rfl, hejk]
        linarith
    have hwj_ne : w j ≠ 0 := by linarith
    have ht_eval_lt : f t < v := by
      have ht_eq : t = (fun _ : Col => α) + r • e j := by
        ext k
        simp [t, e]
      have hcalc : f t = v + w j := by
        rw [ht_eq, map_add, map_smul]
        change f (fun _ : Col => α) + r * f (e j) = v + w j
        rw [show f (e j) = w j by rfl]
        have hdiv :
            ((v - f (fun _ : Col => α)) / w j) * w j = v - f (fun _ : Col => α) := by
          rw [div_mul_eq_mul_div, mul_div_cancel_right₀ _ hwj_ne]
        dsimp [r]
        rw [add_mul, one_mul, hdiv]
        ring
      rw [hcalc]
      linarith
    exact (not_lt_of_gt (hTsep _ ht_mem)) ht_eval_lt
  let s : ℝ := ∑ j, w j
  have hs_pos : 0 < s := by
    have hs_nonneg : 0 ≤ s := by
      exact Finset.sum_nonneg fun j _ => hw_nonneg j
    by_contra hs
    have hs_eq : s = 0 := le_antisymm (not_lt.mp hs) hs_nonneg
    have hw_zero : ∀ j, w j = 0 := by
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw_nonneg k)).1 hs_eq j (Finset.mem_univ j)
    have hf_expand : ∀ z : Col → ℝ, f z = ∑ j, z j * w j := by
      intro z
      rw [pi_eq_sum_univ z, map_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [map_smul]
      have hsingle : (fun j_1 : Col => if j = j_1 then (1 : ℝ) else 0) = e j := by
        ext k
        simp [e, Pi.single_apply, eq_comm]
      rw [hsingle]
      simp [w, smul_eq_mul]
    obtain ⟨i⟩ := ‹Nonempty Row›
    have hS_mem : G.rowPayoffLinear (Pi.single i 1) ∈ S := by
      exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, rfl⟩
    have hT_mem : (fun _ : Col => α) ∈ T := by
      exact hconst_mem
    have hrow_zero : f (G.rowPayoffLinear (Pi.single i 1)) = 0 := by
      rw [hf_expand, G.rowPayoffLinear_single]
      simp [hw_zero]
    have hconst_zero : f (fun _ : Col => α) = 0 := by
      rw [hf_expand]
      simp [hw_zero]
    have hu_pos : 0 < u := by
      simpa [hrow_zero] using hSsep _ hS_mem
    have hv_neg : v < 0 := by
      simpa [hconst_zero] using hTsep _ hT_mem
    linarith
  let ySimplex : stdSimplex ℝ Col := ⟨fun j => w j / s, by
    constructor
    · intro j
      exact div_nonneg (hw_nonneg j) hs_pos.le
    · calc
        ∑ j, w j / s = (∑ j, w j) / s := by
          simp [div_eq_mul_inv, Finset.sum_mul]
        _ = 1 := by
          simp [s, hs_pos.ne']⟩
  let y : ColStrategy Col := MixedStrategy.ofStdSimplex ySimplex
  have hf_expand : ∀ z : Col → ℝ, f z = ∑ j, z j * w j := by
    intro z
    rw [pi_eq_sum_univ z, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [map_smul]
    have hsingle : (fun j_1 : Col => if j = j_1 then (1 : ℝ) else 0) = e j := by
      ext k
      simp [e, Pi.single_apply, eq_comm]
    rw [hsingle]
    simp [w, smul_eq_mul]
  have hconst_eval : f (fun _ : Col => α) = α * s := by
    rw [hf_expand]
    simp [s, Finset.mul_sum]
  refine ⟨y, ?_⟩
  intro i
  have hS_mem : G.rowPayoffLinear (Pi.single i 1) ∈ S := by
    exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, rfl⟩
  have hT_mem : (fun _ : Col => α) ∈ T := by
    exact hconst_mem
  have hsep_i : f (G.rowPayoffLinear (Pi.single i 1)) < f (fun _ : Col => α) := by
    exact (hSsep _ hS_mem).trans <| huv.trans <| hTsep _ hT_mem
  have hpay_repr :
      G.expectedPayoff (pureRow i) y = (∑ j, G.payoff i j * w j) / s := by
    rw [G.expectedPayoff_pureRow]
    calc
      ∑ j, G.payoff i j * ((y j).toReal) = ∑ j, G.payoff i j * ySimplex j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [y]
      _ = ∑ j, G.payoff i j * (w j / s) := by
        rfl
      _ = (∑ j, G.payoff i j * w j) / s := by
        simp [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hnum_lt : (∑ j, G.payoff i j * w j) < α * s := by
    have hnum_lt' : (∑ j, G.payoff i j * w j) < ∑ j, α * w j := by
      simpa [G.rowPayoffLinear_single, hf_expand] using hsep_i
    simpa [s, Finset.mul_sum] using hnum_lt'
  exact (le_of_lt <| by
    rw [hpay_repr]
    exact (div_lt_iff₀ hs_pos).2 hnum_lt)

/-- Any value strictly above the mixed lower value dominates the mixed upper value. -/
theorem MatrixGame.mixedUpperValue_le_of_lt_mixedLowerValue
    (G : MatrixGame Row Col) {α : ℝ} (hα : G.mixedLowerValue < α) :
    G.mixedUpperValue ≤ α := by
  unfold MatrixGame.mixedUpperValue
  rcases G.mixedLowerValues_nonempty with ⟨v, hv⟩
  exact csInf_le
    ⟨v, fun w hw => G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hw⟩
    (G.mem_mixedUpperValues_of_lt_mixedLowerValue hα)

/-- The mixed maximin and mixed minimax values coincide in every finite zero-sum matrix game. -/
theorem MatrixGame.mixedUpperValue_le_mixedLowerValue
    (G : MatrixGame Row Col) :
    G.mixedUpperValue ≤ G.mixedLowerValue := by
  by_contra h
  let α : ℝ := (G.mixedLowerValue + G.mixedUpperValue) / 2
  have hα₁ : G.mixedLowerValue < α := by
    dsimp [α]
    linarith
  have hα₂ : α < G.mixedUpperValue := by
    dsimp [α]
    linarith
  have hupper : G.mixedUpperValue ≤ α := G.mixedUpperValue_le_of_lt_mixedLowerValue hα₁
  exact (not_le_of_gt hα₂) hupper

/-- The finite mixed-strategy minimax theorem. -/
theorem MatrixGame.mixedLowerValue_eq_mixedUpperValue
    (G : MatrixGame Row Col) :
    G.mixedLowerValue = G.mixedUpperValue := by
  exact le_antisymm G.mixedLowerValue_le_mixedUpperValue G.mixedUpperValue_le_mixedLowerValue

/-- The payoff at a mixed saddle point belongs to the mixed lower-value set. -/
theorem MatrixGame.expectedPayoff_mem_mixedLowerValues_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.expectedPayoff x y ∈ G.mixedLowerValues := by
  refine ⟨x, ?_⟩
  exact (G.isMixedSaddlePoint_iff_pureDeviations x y).1 hxy |>.2

/-- The payoff at a mixed saddle point belongs to the mixed upper-value set. -/
theorem MatrixGame.expectedPayoff_mem_mixedUpperValues_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.expectedPayoff x y ∈ G.mixedUpperValues := by
  refine ⟨y, ?_⟩
  exact (G.isMixedSaddlePoint_iff_pureDeviations x y).1 hxy |>.1

/-- A mixed saddle point realizes the mixed maximin value. -/
theorem MatrixGame.mixedLowerValue_eq_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.mixedLowerValue = G.expectedPayoff x y := by
  have hmemLower := G.expectedPayoff_mem_mixedLowerValues_of_isMixedSaddlePoint hxy
  have hmemUpper := G.expectedPayoff_mem_mixedUpperValues_of_isMixedSaddlePoint hxy
  unfold MatrixGame.mixedLowerValue
  apply le_antisymm
  · exact csSup_le (G.mixedLowerValues_nonempty) fun v hv =>
      G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hmemUpper
  · exact le_csSup ⟨G.expectedPayoff x y, fun v hv =>
      G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hv hmemUpper⟩ hmemLower

/-- A mixed saddle point realizes the mixed minimax value. -/
theorem MatrixGame.mixedUpperValue_eq_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.mixedUpperValue = G.expectedPayoff x y := by
  have hmemLower := G.expectedPayoff_mem_mixedLowerValues_of_isMixedSaddlePoint hxy
  have hmemUpper := G.expectedPayoff_mem_mixedUpperValues_of_isMixedSaddlePoint hxy
  unfold MatrixGame.mixedUpperValue
  apply le_antisymm
  · exact csInf_le ⟨G.expectedPayoff x y, fun w hw =>
      G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hmemLower hw⟩ hmemUpper
  · exact le_csInf (G.mixedUpperValues_nonempty) fun w hw =>
      G.le_of_mem_mixedLowerValues_mem_mixedUpperValues hmemLower hw

/-- Hence any mixed saddle point forces mixed maximin and minimax to coincide. -/
theorem MatrixGame.mixedLowerValue_eq_mixedUpperValue_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.mixedLowerValue = G.mixedUpperValue := by
  rw [G.mixedLowerValue_eq_of_isMixedSaddlePoint hxy, G.mixedUpperValue_eq_of_isMixedSaddlePoint hxy]

/-- Any mixed saddle point uses a maximin-optimal row strategy. -/
theorem MatrixGame.isMixedMaximinStrategy_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.IsMixedMaximinStrategy x := by
  intro j
  calc
    G.mixedLowerValue = G.expectedPayoff x y := G.mixedLowerValue_eq_of_isMixedSaddlePoint hxy
    _ ≤ G.expectedPayoff x (pureCol j) := (G.isMixedSaddlePoint_iff_pureDeviations x y).1 hxy |>.2 j

/-- Any mixed saddle point uses a minimax-optimal column strategy. -/
theorem MatrixGame.isMixedMinimaxStrategy_of_isMixedSaddlePoint
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hxy : G.IsMixedSaddlePoint x y) :
    G.IsMixedMinimaxStrategy y := by
  intro i
  calc
    G.expectedPayoff (pureRow i) y ≤ G.expectedPayoff x y :=
      (G.isMixedSaddlePoint_iff_pureDeviations x y).1 hxy |>.1 i
    _ = G.mixedUpperValue := (G.mixedUpperValue_eq_of_isMixedSaddlePoint hxy).symm

/-- If a maximin-optimal row strategy and a minimax-optimal column strategy meet at the common
value, they form a mixed saddle point. -/
theorem MatrixGame.isMixedSaddlePoint_of_isMixedMaximinStrategy_of_isMixedMinimaxStrategy
    (G : MatrixGame Row Col) {x : RowStrategy Row} {y : ColStrategy Col}
    (hx : G.IsMixedMaximinStrategy x) (hy : G.IsMixedMinimaxStrategy y)
    (hval : G.mixedLowerValue = G.mixedUpperValue) :
    G.IsMixedSaddlePoint x y := by
  rw [G.isMixedSaddlePoint_iff_pureDeviations]
  constructor
  · intro i
    calc
      G.expectedPayoff (pureRow i) y ≤ G.mixedUpperValue := hy i
      _ = G.mixedLowerValue := hval.symm
      _ ≤ G.expectedPayoff x y := G.mixedLowerValue_le_expectedPayoff_of_isMixedMaximinStrategy hx y
  · intro j
    calc
      G.expectedPayoff x y ≤ G.mixedUpperValue :=
        G.expectedPayoff_le_mixedUpperValue_of_isMixedMinimaxStrategy x hy
      _ = G.mixedLowerValue := hval.symm
      _ ≤ G.expectedPayoff x (pureCol j) := hx j

/-- Characterization of mixed saddle points by optimality of the two strategies and value
coincidence. -/
theorem MatrixGame.isMixedSaddlePoint_iff_isMixedMaximinStrategy_and_isMixedMinimaxStrategy
    (G : MatrixGame Row Col) (x : RowStrategy Row) (y : ColStrategy Col) :
    G.IsMixedSaddlePoint x y ↔
      G.IsMixedMaximinStrategy x ∧
        G.IsMixedMinimaxStrategy y ∧
        G.mixedLowerValue = G.mixedUpperValue := by
  constructor
  · intro hxy
    exact ⟨G.isMixedMaximinStrategy_of_isMixedSaddlePoint hxy,
      G.isMixedMinimaxStrategy_of_isMixedSaddlePoint hxy,
      G.mixedLowerValue_eq_mixedUpperValue_of_isMixedSaddlePoint hxy⟩
  · rintro ⟨hx, hy, hval⟩
    exact G.isMixedSaddlePoint_of_isMixedMaximinStrategy_of_isMixedMinimaxStrategy hx hy hval

/-- Every finite zero-sum matrix game admits a mixed saddle point. -/
theorem MatrixGame.exists_isMixedSaddlePoint
    (G : MatrixGame Row Col) :
    ∃ x y, G.IsMixedSaddlePoint x y := by
  obtain ⟨x, hx⟩ := G.exists_isMixedMaximinStrategy
  obtain ⟨y, hy⟩ := G.exists_isMixedMinimaxStrategy
  exact ⟨x, y,
    G.isMixedSaddlePoint_of_isMixedMaximinStrategy_of_isMixedMinimaxStrategy
      hx hy G.mixedLowerValue_eq_mixedUpperValue⟩

/-- Hence every finite zero-sum matrix game has a mixed saddle point realizing the common value. -/
theorem MatrixGame.exists_isMixedSaddlePoint_eq_mixedLowerValue
    (G : MatrixGame Row Col) :
    ∃ x y, G.IsMixedSaddlePoint x y ∧ G.expectedPayoff x y = G.mixedLowerValue := by
  obtain ⟨x, y, hxy⟩ := G.exists_isMixedSaddlePoint
  exact ⟨x, y, hxy, (G.mixedLowerValue_eq_of_isMixedSaddlePoint hxy).symm⟩

end Nonempty

end MatrixGames

end GameTheory.ZeroSum
