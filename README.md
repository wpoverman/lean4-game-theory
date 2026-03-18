# GameTheory

`GameTheory` is a Lean 4 library for formal game theory, built on top of `mathlib`.
The project is organized as a modern formal companion to von Neumann and Morgenstern's
*Theory of Games and Economic Behavior*: not a page-by-page transcription, but a reusable
API for the mathematics behind finite strategic games, mixed strategies, zero-sum theory,
and eventually utility and cooperative game theory.

## Current scope

The library currently includes:

- finite normal-form games and pure profiles
- pure Nash equilibrium
- ordinal and exact potential games
- mixed strategies and expected payoffs for finite games
- two-player zero-sum matrix games
- pure and mixed saddle points
- the finite mixed minimax theorem

## Highlighted results

Some of the main theorem endpoints currently formalized are:

- `GameTheory.FiniteGame.exists_pureNash_of_ordinalPotential`
- `GameTheory.FiniteGame.exists_pureNash_of_exactPotential`
- `GameTheory.Game.expectedPayoff_pureProfile`
- `GameTheory.ZeroSum.MatrixGame.maximinValue_eq_minimaxValue_of_isSaddlePoint`
- `GameTheory.ZeroSum.MatrixGame.isMixedSaddlePoint_iff_pureDeviations`
- `GameTheory.ZeroSum.MatrixGame.mixedLowerValue_eq_mixedUpperValue`
- `GameTheory.ZeroSum.MatrixGame.exists_isMixedSaddlePoint`
- `GameTheory.ZeroSum.MatrixGame.exists_isMixedSaddlePoint_eq_mixedLowerValue`

## Repository layout

- `GameTheory.Foundations`: mathlib-backed aliases for lotteries, mixed strategies, and ambient spaces
- `GameTheory.Profile`: pure profiles and unilateral deviations
- `GameTheory.NormalForm`: normal-form games and finite games
- `GameTheory.Mixed`: mixed profiles and expected payoffs for finite games
- `GameTheory.ZeroSum.Matrix`: matrix games, mixed payoffs, and saddle points
- `GameTheory.ZeroSum.Mixed`: mixed best responses and mixed saddle-point infrastructure
- `GameTheory.ZeroSum.Minimax`: pure maximin/minimax values
- `GameTheory.ZeroSum.MixedMinimax`: mixed values, strategy existence, and the finite mixed minimax theorem
- `GameTheory.Equilibrium.Pure`: pure Nash equilibrium
- `GameTheory.Potential`: potential games and pure equilibrium existence
- `GameTheory.Combinatorics.Max`: finite argmax helper lemmas

## Getting started

With `elan` and `lake` installed:

```bash
lake update
lake build
```

To import the whole library in a Lean file:

```lean
import GameTheory
```

All public development now lives under the `GameTheory` namespace.

To build just the mixed minimax development:

```bash
lake build GameTheory.ZeroSum.MixedMinimax
```

## Project direction

The long-term plan is to grow this into a broader Lean game-theory library with:

- utility theory and expected-utility representation
- mixed equilibrium theory for finite non-zero-sum games
- cooperative and coalition game APIs
- additional examples drawn from the classical literature

See [ROADMAP.md](ROADMAP.md) for the implementation plan.

## Development

Continuous integration is configured through GitHub Actions in `.github/workflows/lean_action_ci.yml`.
For local development notes, see [CONTRIBUTING.md](CONTRIBUTING.md).
