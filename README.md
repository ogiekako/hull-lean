# Minimizing the Convex Hull of a Polygon Packing

[![Lean verification](https://github.com/ogiekako/hull-lean/actions/workflows/check.yml/badge.svg)](https://github.com/ogiekako/hull-lean/actions/workflows/check.yml)

[Paper on Hexagon](https://hexagonmath.org/2612.01984v1) · [Full verification of the version cited in Appendix A](https://github.com/ogiekako/hull-lean/actions/runs/49223708394)

Lean 4 companion to the classification theorem of Tonan Kamata, Keigo Oka and Yushi Uno.

The entry point is [Hull.classification](Per/PerTM.lean). It assumes the reduction from ETR to packing convex polygons into the unit square by rigid motions (Abrahamsen, Miltzow and Seiferth, https://arxiv.org/abs/2004.07558). The reduction from affine length sum is proved in this development.

[Classification.lean](Classification.lean) quantifies over area and perimeter, translations and rigid motions, and convex and simple polygons. Translational perimeter uses the PosSLP transcript model. The paper explains the equivalence with adaptive oracle access. The other entries use ETR. Vertex bounds and strong hardness are outside the formal statement.

| Allowed motions | Area | Perimeter |
| --- | --- | --- |
| Translations | ∃ℝ-complete | NP^PosSLP-complete |
| Rotations and translations | ∃ℝ-complete | ∃ℝ-complete |

Each entry holds for convex pieces and for arbitrary simple polygons. Coordinates and the threshold are rational. Placements use real parameters, allow boundary contact and exclude reflections.

## Proof guide

- [Geometric predicates](Hull.lean) and [membership in ∃ℝ](Upper.lean)
- [Square packing to the four rigid-motion problems](PerimeterReduction.lean)
- [Translational area hardness](Cham/AreaTM.lean)
- [Oracle transcripts](CircuitLower.lean), [Boolean compilation](GuessALSTM.lean) and [perimeter hardness](Per/PerTM.lean)
- [Translational perimeter verifier](PerimeterGuess.lean) and [complex basis pursuit](CBPOracle.lean)

## Reproduce

Install Git and elan. From a clean checkout run `bash check.sh`. This fetches [conn-lean](https://github.com/ogiekako/conn-lean) at the revision in conn-revision, checks its Lean toolchain, fetches the mathlib cache and builds dependencies. The script checks 529 main modules and 9 auxiliary modules with warnings as errors, replays two import groups separately with leanchecker and reports the axioms of the final theorem. The separate Core group checks auxiliary results. Logs are in .build.

## Continuous integration

- [Lean verification](https://github.com/ogiekako/hull-lean/actions/workflows/check.yml) runs on pushes and pull requests. Lake checks the cached dependency build. Hull modules are reused only on an exact cache hit for the sources, check script and pins. Every run checks the type and axiom list of `Hull.classification`.
- [Full Lean verification](https://github.com/ogiekako/hull-lean/actions/workflows/full.yml) runs manually or when a release is published. It builds conn-lean and Hull on a fresh runner without restoring their build caches, fetches the pinned mathlib cache and replays both groups with `leanchecker --fresh` before the axiom audit. Use `bash check.sh` in a clean checkout to reproduce it.

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The square-packing reduction is an explicit hypothesis of the theorem.

## Third-party code

See [ArtGallery](ArtGallery/README.md) and [NPComplete](NPComplete/README.md) for upstream revisions and changes. Their Apache-2.0 licenses are included in those directories.
