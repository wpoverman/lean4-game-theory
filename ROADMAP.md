# GameTheory Roadmap

This project aims to formalize as much of von Neumann and Morgenstern's *Theory of Games and Economic Behavior* as is practical in Lean 4, using `mathlib` as the mathematical backbone.

## Working principle

We are not trying to preserve the book's original notation line by line. The goal is a modern formal reconstruction:

- keep the mathematical content
- use Lean-native abstractions and mathlib APIs
- separate reusable theory from book-specific examples
- prioritize finite, explicit, theorem-rich milestones first

## Phases

### Phase 0: Foundations

Status:
- done in initial form

Deliverables:
- package wired to `mathlib`
- basic normal-form game API
- pure profiles, deviations, pure Nash equilibrium
- potential games and the existence of pure equilibria in finite ordinal/exact potential games

Files:
- `GameTheory.Foundations`
- `GameTheory.Profile`
- `GameTheory.NormalForm`
- `GameTheory.Equilibrium.Pure`
- `GameTheory.Potential`

### Phase 1: Finite strategic games

Goal:
- cover the core finite normal-form concepts cleanly before adding analysis-heavy machinery

Targets:
- best responses
- strict/weak dominance
- iterated elimination
- Pareto efficiency
- finite improvement paths
- exact/ordinal/weighted potential games
- canonical finite examples

Likely output:
- `GameTheory.Dominance`
- `GameTheory.BestResponse`
- `GameTheory.Examples`

### Phase 2: Mixed strategies and zero-sum matrix games

Goal:
- build the modern formal layer corresponding to the book's zero-sum two-person core

Status:
- done in initial form

Targets:
- mixed strategies as `PMF` and as points in `stdSimplex`
- expected payoffs for finite games
- matrix games
- maximin and minimax values
- saddle points
- equalization strategies
- mixed saddle-point existence
- finite mixed minimax equality
- worked examples such as matching pennies

Likely output:
- `GameTheory.Mixed`
- `GameTheory.ZeroSum.Matrix`
- `GameTheory.ZeroSum.Mixed`
- `GameTheory.ZeroSum.Minimax`
- `GameTheory.ZeroSum.MixedMinimax`

### Phase 3: Utility theory

Goal:
- formalize the von Neumann-Morgenstern expected-utility side of Chapter I in a reusable way

Targets:
- preference relations on lotteries
- independence and continuity axioms
- expected utility representation on finite lotteries
- affine uniqueness of utility representations
- simple decision-theory examples

Likely output:
- `GameTheory.Utility.Preference`
- `GameTheory.Utility.Expected`

### Phase 4: General finite n-player games

Goal:
- move from zero-sum structure to general strategic interaction

Targets:
- finite mixed-strategy profiles
- expected payoff lifting from pure to mixed games
- Nash equilibrium for finite games
- dominance and equilibrium refinements in the finite setting

Likely output:
- `GameTheory.MixedProfile`
- `GameTheory.Equilibrium.Mixed`

### Phase 5: Cooperative and coalition structure

Goal:
- capture the cooperative-game layer that occupies a large part of the book's later chapters

Targets:
- coalitions and characteristic functions
- simple games and majority games
- imputations
- domination and solution sets
- decomposition/composition of games where feasible

Likely output:
- `GameTheory.Cooperative.CharacteristicFunction`
- `GameTheory.Cooperative.SimpleGame`
- `GameTheory.Cooperative.Solution`

### Phase 6: Continuous and convex-analytic extensions

Goal:
- add the heavy analysis needed for more modern formulations beyond the finite book core

Targets:
- compact convex strategy spaces
- continuity and quasiconvexity hypotheses
- fixed-point based equilibrium existence
- links to Brouwer/Kakutani-style arguments when mathlib support is sufficient

Likely output:
- `GameTheory.Analytic`

## Book mapping

The book's chapter structure gives a useful outline:

- Chapter I: utility, rational behavior, solution concepts
- Chapter II: general formal description of games
- Chapters III-IV: zero-sum two-person games and examples
- Chapters V-VIII: zero-sum multiplayer and coalition behavior
- Chapter IX: composition and decomposition
- Chapter X: simple games
- Chapter XI: general non-zero-sum games
- Chapter XII: extensions of domination and solution

Implementation strategy:

- Chapters I-IV are the best early targets
- Chapters V-XII are feasible, but will require a larger cooperative-game API and more design work
- some arguments should be recast using modern convexity/probability language instead of the book's original presentation

## Near-term milestone

The next milestone should be:

1. add utility-theory primitives for finite lotteries
2. formalize preference relations and VNM-style axioms
3. prove an expected-utility representation theorem in a clean finite setting
4. add worked examples connecting the utility layer back to the game API

That would give the repository both sides of the early book core: zero-sum play and expected utility.
