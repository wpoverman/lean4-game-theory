# Contributing

## Local setup

This project uses Lean 4, `lake`, and `mathlib`.

1. Install Lean via `elan`.
2. Clone the repository.
3. Run:

```bash
lake update
lake build
```

## Useful commands

Build the whole project:

```bash
lake build
```

Build a single module while working:

```bash
lake build GameTheory.ZeroSum.MixedMinimax
```

Run the executable smoke test:

```bash
lake exe gametheory
```

## Project conventions

- Put the main public API under the `GameTheory` namespace.
- Prefer reusable definitions and theorem statements over book-specific notation.
- Keep module docs and the roadmap in sync when major theorem milestones land.

## Before opening a pull request

- make sure `lake build` succeeds
- update `README.md` if the public-facing scope changed
- update `ROADMAP.md` if a project phase or milestone changed
