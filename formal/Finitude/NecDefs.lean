/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Definitions specific to the proof of necessity.
-/
import Finitude.Statement
import Finitude.Subst
import Finitude.Skeleton

namespace Finitude

/-- An element of a top-level array: the hole of the array and the rank of the element. -/
abbrev EH := Hole × Nat

/-- A document seen as a value with holes (which contains none). -/
def lift {ι : Type} (d : Doc) : JVal ι := bind (fun e : Empty => e.elim) d

open Classical in
/-- `plug ρ P C`: the value `C` where every hole of the list `P` is replaced by its value `ρ i`. -/
noncomputable def plug {ι : Type} (ρ : ι → Doc) (P : List ι) (C : JVal ι) : JVal ι :=
  bind (fun i => if i ∈ P then lift (ρ i) else .var i) C

/-- `Sibs hs v`: one array of `v` has all the holes of the list `hs` as elements. -/
inductive Sibs {ι : Type} (hs : List ι) : JVal ι → Prop
  | here {xs : List (JVal ι)} : (∀ h, h ∈ hs → JVal.var h ∈ xs) → Sibs hs (.arr xs)
  | inArr {xs : List (JVal ι)} {x : JVal ι} : x ∈ xs → Sibs hs x → Sibs hs (.arr xs)
  | inObj {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} :
      f k = some x → Sibs hs x → Sibs hs (.obj f)

/-- `SubTy t T`: `t` is a subschema of `T`. -/
inductive SubTy : Ty → Ty → Prop
  | refl (t : Ty) : SubTy t t
  | arr {t' t : Ty} {m : Nat} {M : Option Nat} : SubTy t' t → SubTy t' (.arr t m M)
  | obj {t' t : Ty} {k : Key} {r : Bool} {ps : List (Key × Ty × Bool)} :
      (k, t, r) ∈ ps → SubTy t' t → SubTy t' (.obj ps)
  | unL {t' a b : Ty} : SubTy t' a → SubTy t' (.un a b)
  | unR {t' a b : Ty} : SubTy t' b → SubTy t' (.un a b)

/-- Repetition of a block. -/
def rep : Nat → List Doc → List Doc
  | 0, _ => []
  | n + 1, B => B ++ rep n B

open Classical in
/-- In the final value, the chosen element of each array becomes a hole again; the other elements
take back their value. -/
noncomputable def selη (sel : Hole → Prop) (a : Hole → Nat) (ρ : EH → Doc) : EH → JVal Hole :=
  fun h => if sel h.1 ∧ h.2 = a h.1 then .var h.1 else lift (ρ h)

end Finitude
