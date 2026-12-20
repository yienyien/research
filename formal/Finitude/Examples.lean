/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Examples: the definitions behave as expected on concrete cases.
-/
import Finitude.Container

namespace Finitude

open JVal in
/-- E2: `[1, 2, 3]` becomes `[1, 3]` by removing a leaf. -/
example : Step (arr [sc (.num 1), sc (.num 2), sc (.num 3)] : JVal Empty)
    (arr [sc (.num 1), sc (.num 3)]) :=
  .inv (Op.addA (l₁ := [sc (.num 1)]) (l₂ := [sc (.num 3)]) (Leaf.sc (.num 2)))

open JVal in
/-- E4: `{0: {1: 7}}` becomes `{1: 7}` by unwrapping (keys are integers). -/
example : Step (obj (single 0 (obj (single 1 (sc (.num 7))))) : JVal Empty)
    (obj (single 1 (sc (.num 7)))) :=
  .inv (Op.wrapO 0 _)

open JVal in
/-- E5: `[□₀, □₁, □₂]` becomes `[□₀, [□₁, □₂]]` by grouping a segment. -/
example : Step (arr [var 0, var 1, var 2] : JVal Nat) (arr [var 0, arr [var 1, var 2]]) :=
  .op (Op.grpA [var 0] [var 1, var 2] [])

/-- The object `{0: □₀, 1: □₁}`. -/
def twoFields : JVal Nat :=
  .obj (fun k => if k = 0 then some (.var 0) else if k = 1 then some (.var 1) else none)

/-- **Merging is impossible.** No sequence of operations, whatever its length, leads from
`{0: □₀, 1: □₁}` to `[□₀, □₁]`: two contents joined by an object cannot end up joined by an
array. This is why merging into one array of scalars two arrays of scalars carried by two
properties is not a bounded edit (`merge_infinite`). -/
theorem no_merge (n : Nat) : ¬ Steps n twoFields (.arr [.var 0, .var 1]) := by
  intro h
  have h1 : Lca 0 1 .objR twoFields :=
    .objH (k₁ := 0) (k₂ := 1) (by decide) (by simp) (by simp) .var .var
  have h2 := (h.lca 0 1 .objR).mp h1
  cases h2 with
  | inArr hm hl =>
    simp at hm
    rcases hm with rfl | rfl <;> cases hl

end Finitude
