-- SPDX-License-Identifier: CC-BY-4.0
-- Polynomial avoidance proved by auricautolive-cell and contributors using Codex.
-- https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/pull/4#issuecomment-7858237276
import Target
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable

namespace ThrackleGenericKnots

private theorem dense_polynomial_nonzero {p : Polynomial ℝ} (nonzero : p ≠ 0) :
    Dense {t : ℝ | p.eval t ≠ 0} := by
  let roots : Set ℝ := {t | Polynomial.IsRoot p t}
  have rootFinite : roots.Finite := Polynomial.finite_setOfPred_isRoot nonzero
  have hd : Dense (⋂ t ∈ roots, ({t} : Set ℝ)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton) rootFinite.countable
      (fun t _ => dense_compl_singleton t)
  convert hd using 1
  ext t
  simp [roots, Polynomial.IsRoot.def, eq_comm]
  constructor
  · intro hn i hi eq
    subst i
    exact hn hi
  · intro hn h
    exact hn t h rfl

/-- A real multivariate polynomial which is nonzero at some assignment is nonzero
arbitrarily close to any assignment. -/
theorem dense_nonzero {I : Type} (p : MvPolynomial I ℝ)
    (witness : ∃ y : I → ℝ, MvPolynomial.eval y p ≠ 0) :
    Dense {x : I → ℝ | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨y, hy⟩ := witness
  rw [dense_iff_inter_open]
  intro U openU nonemptyU
  obtain ⟨x, hx⟩ := nonemptyU
  let path (t : ℝ) (i : I) := x i + t * (y i - x i)
  let coord (i : I) : Polynomial ℝ :=
    Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  let line : Polynomial ℝ := p.eval₂ Polynomial.C coord
  have evalLine (t : ℝ) : line.eval t = MvPolynomial.eval (path t) p := by
    change (Polynomial.evalRingHom t) (p.eval₂ Polynomial.C coord) = _
    rw [MvPolynomial.hom_eval₂]
    have constEq : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext r
      simp
    rw [constEq]
    change MvPolynomial.eval (fun i => (coord i).eval t) p = _
    congr
    funext i
    simp [coord, path]
  have one : path 1 = y := by
    funext i
    simp [path]
  have lineNonzero : line ≠ 0 := by
    intro eq
    have atOne := evalLine 1
    rw [eq, Polynomial.eval_zero, one] at atOne
    exact hy atOne.symm
  have pathContinuous : Continuous path := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  have zero : path 0 = x := by funext i; simp [path]
  obtain ⟨t, ht, hnonzero⟩ := (dense_iff_inter_open.mp (dense_polynomial_nonzero lineNonzero))
    (path ⁻¹' U) (openU.preimage pathContinuous) ⟨0, by simpa only [Set.mem_preimage, zero]⟩
  exact ⟨path t, ht, fun eq => hnonzero ((evalLine t).trans eq)⟩

/-- An open neighborhood of the interior knot coordinates contains an assignment
avoiding every prescribed degeneracy polynomial with a nonzero witness. -/
theorem dense_avoid_finite {I J : Type} (polynomials : J → MvPolynomial I ℝ)
    (conditions : Finset J)
    (witness : ∀ j ∈ conditions, ∃ y : I → ℝ, MvPolynomial.eval y (polynomials j) ≠ 0) :
    Dense {x : I → ℝ | ∀ j ∈ conditions, MvPolynomial.eval x (polynomials j) ≠ 0} := by
  classical
  induction conditions using Finset.induction_on with
  | empty => simp
  | insert j conditions hNotMem ih =>
    let good : Set (I → ℝ) := {x | MvPolynomial.eval x (polynomials j) ≠ 0}
    have openGood : IsOpen good :=
      (isClosed_eq (MvPolynomial.continuous_eval (p := polynomials j)) continuous_const).isOpen_compl
    have denseGood : Dense good := dense_nonzero _ (witness j (Finset.mem_insert_self _ _))
    have denseRest := ih (fun k hk => witness k (Finset.mem_insert_of_mem hk))
    convert denseGood.inter_of_isOpen_left denseRest openGood using 1
    ext x
    simp [good]

end ThrackleGenericKnots

#print axioms ThrackleGenericKnots.dense_avoid_finite
