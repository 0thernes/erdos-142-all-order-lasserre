-- SPDX-License-Identifier: Apache-2.0
module
public import Solution
public import AdversarialTests

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0

Prints the exact axiom footprint of every master theorem and adversarial check.
Every declaration MUST depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms AllOrderLasserre.lasserre_group_all_order_unconditional
#print axioms AllOrderLasserre.lasserre_interval_all_order_unconditional
#print axioms AllOrderLasserre.lasserre_capset_all_order_unconditional
#print axioms AllOrderLasserre.lasserre_localizing_all_order_unconditional
#print axioms AllOrderLasserre.sharpened_constants_certified
#print axioms AllOrderLasserreSolution.solve_1_group_all_order
#print axioms AllOrderLasserreSolution.solve_2_interval_all_order
#print axioms AllOrderLasserreSolution.solve_3_capset_all_order
#print axioms AllOrderLasserreSolution.solve_4_localizing_all_order
#print axioms AllOrderLasserreSolution.solve_5_sharpened_constants
#print axioms AllOrderLasserreAdversarial.adv_semantics_hasKAP
#print axioms AllOrderLasserreAdversarial.adv_all_ones_rejected_on_3ap
#print axioms AllOrderLasserreAdversarial.adv_zero_functional_rejected
#print axioms AllOrderLasserreAdversarial.nonvac_interval_r1_k3_N3
#print axioms AllOrderLasserreAdversarial.nonvac_higher_orders_and_boundary_N0
#print axioms AllOrderLasserreAdversarial.nonvac_capset_F3sq_and_localizing
