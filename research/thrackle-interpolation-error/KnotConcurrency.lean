-- SPDX-License-Identifier: CC-BY-4.0
import LineWitnesses
import PolynomialAvoidance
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

namespace ThrackleGeneralPosition

open Set

/-- An endpoint is fixed or uses a named movable knot. -/
inductive Endpoint (I : Type)
  | fixed (p : Point)
  | movable (slot : I)

def Endpoint.value (knots : I → Point) : Endpoint I → Point
  | .fixed p => p
  | .movable i => knots i

private noncomputable def Endpoint.polynomial : Endpoint I → KnotPolynomial I × KnotPolynomial I
  | .fixed p => fixedPoint p
  | .movable i => knotPoint i

private theorem value_extend_of_not_selected {I A : Type} (slot : A → I)
    (target : A → Point) (start : I → Point) (a : Endpoint I)
    (notSelected : ∀ j, a ≠ .movable (slot j)) :
    a.value (Function.extend slot target start) = a.value start := by
  cases a with
  | fixed _ => rfl
  | movable i =>
    change Function.extend slot target start i = start i
    apply Function.extend_apply'
    rintro ⟨j, same⟩
    exact notSelected j (by rw [same])

/-- Two segments, or one line and one test knot when the anchors coincide. -/
noncomputable def directionDetPolynomial (a b : Endpoint I) (i j : I) : KnotPolynomial I :=
  cross (knotPoint i - a.polynomial) (knotPoint j - b.polynomial)

theorem eval_directionDetPolynomial (a b : Endpoint I) (i j : I) (knots : I → Point) :
    MvPolynomial.eval (coordinates knots) (directionDetPolynomial a b i j) =
      cross (knots i - a.value knots) (knots j - b.value knots) := by
  cases a <;> cases b <;>
    simp [directionDetPolynomial, cross, Endpoint.polynomial, Endpoint.value, knotPoint,
      fixedPoint, coordinates]

/-- Distinct selected knots suffice for a nonzero determinant provided the
anchors do not use those coordinates. Anchors may use other movable knots. -/
theorem directionDetPolynomial_witness (a b : Endpoint I) (slot : Fin 2 → I)
    (independent : Function.Injective slot)
    (independentA : ∀ i, a ≠ .movable (slot i))
    (independentB : ∀ i, b ≠ .movable (slot i))
    (start : I → Point) :
    ∃ y, MvPolynomial.eval y (directionDetPolynomial a b (slot 0) (slot 1)) ≠ 0 := by
  let v : Fin 2 → Point := ![a.value start + ((1, 0) : Point), b.value start + ((0, 1) : Point)]
  let knots := Function.extend slot v start
  refine ⟨coordinates knots, ?_⟩
  rw [eval_directionDetPolynomial, value_extend_of_not_selected slot v start a independentA,
    value_extend_of_not_selected slot v start b independentB]
  have chosen (i : Fin 2) : knots (slot i) = v i := independent.extend_apply v start i
  norm_num [chosen, v, cross]

/-- The same concurrency determinant with anchors allowed to depend on
coordinates other than the three selected knots. -/
noncomputable def endpointConcurrencyPolynomial (a b c : Endpoint I) (slot : Fin 3 → I) :
    KnotPolynomial I :=
  concurrentDet a.polynomial b.polynomial c.polynomial
    (knotPoint (slot 0) - a.polynomial) (knotPoint (slot 1) - b.polynomial)
    (knotPoint (slot 2) - c.polynomial)

theorem eval_endpointConcurrencyPolynomial (a b c : Endpoint I) (slot : Fin 3 → I)
    (knots : I → Point) :
    MvPolynomial.eval (coordinates knots) (endpointConcurrencyPolynomial a b c slot) =
      concurrentDet (a.value knots) (b.value knots) (c.value knots)
        (knots (slot 0) - a.value knots) (knots (slot 1) - b.value knots)
        (knots (slot 2) - c.value knots) := by
  cases a <;> cases b <;> cases c <;>
    simp [endpointConcurrencyPolynomial, concurrentDet, cross, Endpoint.polynomial, Endpoint.value,
      knotPoint, fixedPoint, coordinates]

theorem endpointConcurrencyPolynomial_witness (a b c : Endpoint I) (slot : Fin 3 → I)
    (independent : Function.Injective slot)
    (independentA : ∀ i, a ≠ .movable (slot i))
    (independentB : ∀ i, b ≠ .movable (slot i))
    (independentC : ∀ i, c ≠ .movable (slot i))
    (start : I → Point) (distinct : ¬ (a.value start = b.value start ∧ b.value start = c.value start)) :
    ∃ y, MvPolynomial.eval y (endpointConcurrencyPolynomial a b c slot) ≠ 0 := by
  obtain ⟨u, v, w, _, _, _, nonzero⟩ :=
    exists_nonzero_concurrentDet_of_distinct_anchors (a.value start) (b.value start) (c.value start)
      distinct
  let target : Fin 3 → Point := ![a.value start + u, b.value start + v, c.value start + w]
  let knots := Function.extend slot target start
  refine ⟨coordinates knots, ?_⟩
  rw [eval_endpointConcurrencyPolynomial, value_extend_of_not_selected slot target start a independentA,
    value_extend_of_not_selected slot target start b independentB,
    value_extend_of_not_selected slot target start c independentC]
  have chosen (i : Fin 3) : knots (slot i) = target i := independent.extend_apply target start i
  simpa [chosen, target] using nonzero

/-- A finite drawing can meet every witnessed polynomial constraint with one
arbitrarily small change of all its movable knot positions. -/
theorem exists_knots_near_avoiding {I J : Type} [Finite I]
    (family : J → KnotPolynomial I) (conditions : Finset J)
    (witness : ∀ j ∈ conditions, ∃ y : I × Bool → ℝ, MvPolynomial.eval y (family j) ≠ 0)
    (start : I → Point) {ε : ℝ} (positive : 0 < ε) :
    ∃ knots : I → Point, (∀ i, dist (knots i) (start i) < ε) ∧
      (∀ j ∈ conditions, MvPolynomial.eval (coordinates knots) (family j) ≠ 0) := by
  let U : Set (I × Bool → ℝ) :=
    ⋂ i : I × Bool, (fun q : I × Bool → ℝ => q i) ⁻¹' Metric.ball (coordinates start i) ε
  have openU : IsOpen U :=
    isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (continuous_apply i)
  have start_in : coordinates start ∈ U := Set.mem_iInter.mpr fun i => Metric.mem_ball_self positive
  have good := ThrackleGenericKnots.dense_avoid_finite family conditions witness
  obtain ⟨y, hy, avoids⟩ := (dense_iff_inter_open.mp good) U openU ⟨_, start_in⟩
  let knots : I → Point := fun i => (y (i, false), y (i, true))
  have coords : coordinates knots = y := by
    funext i
    obtain ⟨i, b⟩ := i
    cases b <;> rfl
  refine ⟨knots, ?_, by simpa only [coords, Set.mem_ofPred_eq] using avoids⟩
  intro i
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨Set.mem_iInter.mp hy (i, false), Set.mem_iInter.mp hy (i, true)⟩

end ThrackleGeneralPosition

#print axioms ThrackleGeneralPosition.directionDetPolynomial_witness
#print axioms ThrackleGeneralPosition.endpointConcurrencyPolynomial_witness
#print axioms ThrackleGeneralPosition.exists_knots_near_avoiding
