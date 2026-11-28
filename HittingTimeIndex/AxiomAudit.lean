/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import HittingTimeIndex.Basic
public import HittingTimeIndex.StarMin
public import HittingTimeIndex.MergeAlgebra
public import HittingTimeIndex.PendantMerge
public import HittingTimeIndex.PathMax
public import HittingTimeIndex.PathClosedForm
/-!
# Axiom Audit for the Hitting Time Index Formalization

Running `lake env lean HittingTimeIndex/AxiomAudit.lean` verifies that every main theorem depends
exclusively on Lean 4's three standard foundational axioms
`{propext, Classical.choice, Quot.sound}` — with zero `sorryAx`, zero custom axioms, and zero
`Lean.ofReduceBool` / `Lean.trustCompiler`.
-/


@[expose] public section

#print axioms HittingTimeIndex.IsMarkovHittingTime.unique
#print axioms HittingTimeIndex.existsUnique_isMarkovHittingTime_of_isTree
#print axioms HittingTimeIndex.hittingTime_tree_eq
#print axioms HittingTimeIndex.hittingTimeIndex_eq_wiener_add_transmissionGini
#print axioms HittingTimeIndex.hittingTimeIndex_starGraph
#print axioms HittingTimeIndex.hittingTimeIndex_ge_star
#print axioms HittingTimeIndex.hittingTimeIndex_eq_star_iff
#print axioms HittingTimeIndex.mergeDiscrepancy_ge_neg_universal
#print axioms HittingTimeIndex.totalMergeDeltaHT_pos
#print axioms HittingTimeIndex.hittingTimeIndex_le_path
#print axioms HittingTimeIndex.hittingTimeIndex_eq_path_iff
#print axioms HittingTimeIndex.tree_hittingTimeIndex_extremality
#print axioms HittingTimeIndex.six_mul_wienerIndex_pathGraph
#print axioms HittingTimeIndex.transmissionGini_pathGraph_add_two
#print axioms HittingTimeIndex.hittingTimeIndex_pathGraph_even
#print axioms HittingTimeIndex.hittingTimeIndex_pathGraph_odd
