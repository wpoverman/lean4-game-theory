import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option autoImplicit false

universe u

namespace GameTheory

/-- Finite lotteries are represented by mathlib's probability mass functions. -/
abbrev Lottery (α : Type u) := PMF α

/-- Mixed strategies over a finite pure strategy type are represented by PMFs. -/
abbrev MixedStrategy (α : Type u) := PMF α

/-- The standard simplex is a convenient ambient space for finite mixed strategies. -/
abbrev MixedStrategySpace (α : Type u) [Fintype α] : Set (α → ℝ) := stdSimplex ℝ α

end GameTheory
