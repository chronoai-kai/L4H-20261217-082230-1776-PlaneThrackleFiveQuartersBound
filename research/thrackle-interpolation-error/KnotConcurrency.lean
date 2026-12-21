-- SPDX-License-Identifier: CC-BY-4.0
import LineWitnesses
import Mathlib.Algebra.MvPolynomial.Eval

namespace ThrackleGeneralPosition

private abbrev KnotPolynomial (I : Type) := MvPolynomial (I × Bool) ℝ

private noncomputable def knotPoint (i : I) : KnotPolynomial I × KnotPolynomial I :=
  (MvPolynomial.X (i, false), MvPolynomial.X (i, true))

private noncomputable def fixedPoint (p : Point) : KnotPolynomial I × KnotPolynomial I :=
  (MvPolynomial.C p.1, MvPolynomial.C p.2)

private def coordinates (knots : I → Point) (coordinate : I × Bool) : ℝ :=
  if coordinate.2 then (knots coordinate.1).2 else (knots coordinate.1).1

/-- The three supporting-line directions run from fixed anchors to three
selected movable knots. -/
noncomputable def concurrencyPolynomial (a b c : Point) (slot : Fin 3 → I) : KnotPolynomial I :=
  let a' := fixedPoint (I := I) a
  let b' := fixedPoint (I := I) b
  let c' := fixedPoint (I := I) c
  concurrentDet a' b' c'
    (knotPoint (slot 0) - a') (knotPoint (slot 1) - b') (knotPoint (slot 2) - c')

theorem eval_concurrencyPolynomial (a b c : Point) (slot : Fin 3 → I) (knots : I → Point) :
    MvPolynomial.eval (coordinates knots) (concurrencyPolynomial a b c slot) =
      concurrentDet a b c (knots (slot 0) - a) (knots (slot 1) - b) (knots (slot 2) - c) := by
  simp [concurrencyPolynomial, concurrentDet, cross, knotPoint, fixedPoint, coordinates]

/-- Distinct movable knots can be assigned independently, so the direction
witness gives a nonzero evaluation of the actual knot polynomial. -/
theorem concurrencyPolynomial_witness (a b c : Point) (slot : Fin 3 → I)
    (independent : Function.Injective slot) (distinct : ¬ (a = b ∧ b = c)) :
    ∃ y : I × Bool → ℝ, MvPolynomial.eval y (concurrencyPolynomial a b c slot) ≠ 0 := by
  obtain ⟨u, v, w, _, _, _, nonzero⟩ :=
    exists_nonzero_concurrentDet_of_distinct_anchors a b c distinct
  let endpoints : Fin 3 → Point := ![a + u, b + v, c + w]
  let knots : I → Point := Function.extend slot endpoints (fun _ => 0)
  refine ⟨coordinates knots, ?_⟩
  rw [eval_concurrencyPolynomial]
  have chosen (i : Fin 3) : knots (slot i) = endpoints i :=
    independent.extend_apply endpoints (fun _ => 0) i
  simpa [chosen, endpoints] using nonzero

/-- If the three segments are anchored at the same point, this polynomial
vanishes identically. That case requires the pairwise conditions instead. -/
theorem concurrencyPolynomial_common_anchor (a : Point) (slot : Fin 3 → I) :
    concurrencyPolynomial a a a slot = 0 := by
  simp [concurrencyPolynomial, concurrentDet, cross]

end ThrackleGeneralPosition

#print axioms ThrackleGeneralPosition.eval_concurrencyPolynomial
#print axioms ThrackleGeneralPosition.concurrencyPolynomial_witness
#print axioms ThrackleGeneralPosition.concurrencyPolynomial_common_anchor
