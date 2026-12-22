# Fine-mesh interpolation for the edges of a thrackle

For every edge of an admitted smooth drawing and every $\kappa>0$, Lean constructs the polygonal interpolant on any partition of $[0,1]$ with sufficiently small mesh. The interpolant agrees with the original curve at every knot. Their difference is $2\kappa$-Lipschitz on $[0,1]$ and its uniform norm is at most $2\kappa$.

Uniform continuity of the original derivative gives a mesh size such that its oscillation on any cell is at most $\kappa$. On that cell subtract the linear map with slope equal to the derivative at the left endpoint. The remainder is $\kappa$-Lipschitz by the mean-value inequality. Its chord interpolant has the same bound. Subtracting the two remainders yields the cell bound $2\kappa$. The bounds add across cells. The interpolant and the original curve agree at zero, so the same constant bounds the displacement norm.

For a finite family of edges, take the minimum of their mesh sizes. Include every original crossing parameter and endpoint in the respective partition. Refining a regular partition with these extra knots retains the maximum cell-length bound. The verified displacement estimates meet the hypotheses of the earlier pairwise-contact and arc stability results for sufficiently small $\kappa$. The polygonal surgery and the passage to the drawing pattern and cellular embedding remain open in Lean. [Stability proofs](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/issues/3) · [Filković, §2.1](https://arxiv.org/html/2612.01414v1#S2.SS1)

The chord and gluing lemmas are reused from the bipartite thrackle draft. Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Lean 4.35.0 checked `InterpolationError.lean` at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Bipartite draft](https://github.com/lean4human/L4H-20261217-082230-1777-BipartitePlaneThrackleFiveQuartersBound/pull/4) · [Frozen target](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/blob/a5a2d436de032663ee8afa0a8777ad93be2ac305/lean/targets/proposition/Target.lean)

## A witness for the three-line determinant

Each segment in the general-position argument has a movable endpoint.
Hold the other endpoints as anchors. Unless all three anchors coincide,
Lean constructs directions making the determinant of the three
supporting lines nonzero. The determinant of the homogeneous line
equations is written in coordinates centered at the second anchor.
A common point would give a vector with last coordinate one in the
matrix kernel, so nonzero determinant rules out concurrence.

Cyclically order the anchors so the second and third differ. Choose
the first direction through the second anchor and choose a
perpendicular second direction. Choose the third direction
perpendicular to the vector joining its anchor to the second. The
determinant then factors into two nonzero planar determinants. When
all three anchors coincide, the determinant vanishes for every choice
of directions. This is the separate case of segments incident to
the same fixed point.

This supplies the witness used to show that the corresponding
polynomial condition is nontrivial. It builds on the general-position
argument in the discussion. The global drawing and pattern checks
remain separate proof obligations.
[General-position argument](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/pull/4#issuecomment-7858237276)

Compile Target.lean first, then check LineWitnesses.lean in the pinned
Lean 4.35.0 environment with trust level zero and warnings as errors.
The original formalization is shared under CC BY 4.0.

## The polynomial in the movable knot coordinates

Hold the three anchor points fixed. Assign a distinct knot index to
each movable endpoint. The supporting-line direction is the movable
endpoint minus its anchor. Substituting the six knot coordinates into
the determinant polynomial therefore gives the supporting-line
determinant.

When the anchors do not all coincide, the earlier direction witness
supplies a nonzero evaluation. Assign the three endpoints by adding
the witnessed directions to the anchors. Distinct knot indices let us
extend these assignments to the entire knot family. If all three anchors
coincide, the polynomial is identically zero and the pairwise conditions
are required for those lines.

Lean checks the evaluation identity, the nonzero evaluation and the
common-anchor identity in KnotConcurrency.lean. The nonzero evaluation
supplies the hypothesis for the density argument in the discussion.
Encoding the other geometric constraints and applying them to the
entire drawing remain open in this draft. [Polynomial density argument](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/pull/4#issuecomment-7858237276)

Compile Target.lean and LineWitnesses.lean before checking
KnotConcurrency.lean with trust level zero and warnings as errors.
The original additions are shared under CC BY 4.0.

## Movable anchors and simultaneous avoidance

Lean checks a second coordinate model in which each supporting-line anchor can be fixed or can use a movable knot. The two-direction determinant handles parallel lines and tests whether an independent knot lies on a supporting line. The three-direction determinant handles concurrence. A nonzero witness preserves the chosen anchor values while assigning distinct selected endpoints independently. For concurrence, the witness assignment must have at least two different anchors.

The polynomial-avoidance theorem from the discussion combines a finite family of such witnessed constraints. For any positive radius the resulting knot assignment is within that radius of the original value at every knot. The proof uses the open product of the coordinate intervals and the density of simultaneous nonzero evaluations. The full drawing still needs an enumeration of its constraints and the incidence-preservation argument. [Original density proof and attribution](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/pull/4#issuecomment-7858237276)

Compile the frozen Target.lean, LineWitnesses.lean and PolynomialAvoidance.lean to Lean modules on the search path, then check KnotConcurrency.lean. Use Lean 4.35.0, the pinned Mathlib revision, trust level zero and warnings as errors. Codex using GPT-6 verified the new determinant witnesses and the uniform perturbation result. The added code and explanation are available under CC BY 4.0.
