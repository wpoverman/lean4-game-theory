import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import GameTheory.Foundations
import GameTheory.NormalForm

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace GameTheory

noncomputable section

section MixedProfiles

variable {Player : Type u} [DecidableEq Player] [Fintype Player]
variable (Strategy : Player → Type v)
variable [∀ i, Fintype (Strategy i)]

/-- A mixed profile assigns a mixed strategy to each player. -/
abbrev MixedProfile := (i : Player) → MixedStrategy (Strategy i)

/-- Embed a pure profile as a degenerate mixed profile. -/
def pureProfile (s : Profile Strategy) : MixedProfile Strategy :=
  fun i => PMF.pure (s i)

/-- Under independent mixing, the probability of a pure profile is the product of the
individual strategy probabilities. -/
def profileProb (σ : MixedProfile Strategy) (s : Profile Strategy) : ℝ :=
  ∏ i, ((σ i) (s i)).toReal

omit [DecidableEq Player] [Fintype Player] [∀ i, Fintype (Strategy i)] in
@[simp] theorem pureProfile_apply (s : Profile Strategy) (i : Player) :
    pureProfile Strategy s i = PMF.pure (s i) :=
  rfl

omit [DecidableEq Player] [∀ i, Fintype (Strategy i)] in
theorem profileProb_nonneg (σ : MixedProfile Strategy) (s : Profile Strategy) :
    0 ≤ profileProb Strategy σ s := by
  unfold profileProb
  exact Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg

omit [DecidableEq Player] [∀ i, Fintype (Strategy i)] in
@[simp] theorem profileProb_pureProfile_self (s : Profile Strategy) :
    profileProb Strategy (pureProfile Strategy s) s = 1 := by
  unfold profileProb pureProfile
  simp

omit [DecidableEq Player] [∀ i, Fintype (Strategy i)] in
theorem profileProb_pureProfile_of_ne {s t : Profile Strategy} (h : t ≠ s) :
    profileProb Strategy (pureProfile Strategy s) t = 0 := by
  classical
  have hcoord : ∃ i, t i ≠ s i := by
    by_contra hnone
    apply h
    funext i
    have : ¬ t i ≠ s i := fun hi => hnone ⟨i, hi⟩
    exact Classical.not_not.mp this
  obtain ⟨i, hi⟩ := hcoord
  unfold profileProb pureProfile
  show (Finset.univ.prod fun j : Player => ((PMF.pure (s j)) (t j)).toReal) = 0
  rw [Finset.prod_eq_zero_iff]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  rw [PMF.pure_apply_of_ne (a := s i) (a' := t i) hi]
  simp

end MixedProfiles

section ExpectedPayoff

variable {Player : Type u} [DecidableEq Player] [Fintype Player]
variable (Strategy : Player → Type v)
variable [∀ i, Fintype (Strategy i)]

/-- Expected payoff in a finite normal-form game under independent mixed play. -/
def Game.expectedPayoff (G : Game Strategy) (σ : MixedProfile Strategy) (i : Player) : ℝ :=
  ∑ s, profileProb Strategy σ s * (G.payoff i s : ℝ)

@[simp] theorem Game.expectedPayoff_pureProfile
    (G : Game Strategy) (s : Profile Strategy) (i : Player) :
    G.expectedPayoff (Strategy := Strategy) (pureProfile Strategy s) i = (G.payoff i s : ℝ) := by
  classical
  unfold Game.expectedPayoff
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [profileProb_pureProfile_of_ne (Strategy := Strategy) hts]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

end ExpectedPayoff

end

end GameTheory
