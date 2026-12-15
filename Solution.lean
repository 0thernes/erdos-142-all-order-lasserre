-- SPDX-License-Identifier: Apache-2.0
module
public import Challenge
public import AllOrderLasserre

/-!
# Palomar Solution Module (`Solution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0

Proves all 5 Palomar targets from `Challenge.lean` with zero `sorry`, zero `admit`,
zero custom axioms, and zero Mathlib dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AllOrderLasserreSolution

open AllOrderLasserre AllOrderLasserreChallenge

theorem solve_1_group_all_order : Target_1_GroupAllOrder :=
  fun hqp hq hr V hV => lasserre_group_all_order_unconditional hqp hq hr V hV

theorem solve_2_interval_all_order : Target_2_IntervalAllOrder :=
  fun hr hk => lasserre_interval_all_order_unconditional hr hk

theorem solve_3_capset_all_order : Target_3_CapSetAllOrder :=
  fun hr => lasserre_capset_all_order_unconditional hr

theorem solve_4_localizing_all_order : Target_4_LocalizingAllOrder :=
  fun hr hk => lasserre_localizing_all_order_unconditional hr hk

theorem solve_5_sharpened_constants : Target_5_SharpenedConstants :=
  ⟨fun _ hr => c_sharp_pos hr, sharpened_constants_certified⟩

end AllOrderLasserreSolution
