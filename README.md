# Formalizing Stuff

A Lean 4 and Mathlib workspace for formalizing mathematical results.

## Build

Install [Lean with Elan](https://lean-lang.org/install/). The `lean-toolchain`
file selects the project's Lean version automatically.

```sh
lake exe cache get
lake build
```

## Formalizations

[Caldeira–Leggett formulation of linearized gravity](papers/2612.14761/README.md) (arXiv:2612.14761v2) · [Proof dependency map](papers/2612.14761/README.md#proof-dependency-map) · [Open obligations](papers/2612.14761/Dependencies.md)

## Start a formalization

Start each result or related group of results from `main` in its own branch.
Replace `result-name` with a short description of the result.

```sh
git switch main
git pull --ff-only
git switch -c formalize/result-name
```

Add the proof in `FormalizingStuff/ResultName.lean` and import it from
`FormalizingStuff.lean` so `lake build` checks it. Record the source and relevant
theorem numbers or assumptions in the module docstring. Once you have a commit,
push it with `git push -u origin formalize/result-name`. GitHub runs the Lean
build on formalization branches and on pull requests into `main`.
