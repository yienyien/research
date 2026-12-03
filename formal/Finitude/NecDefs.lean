/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Définitions propres à la preuve de la nécessité.
-/
import Finitude.Statement
import Finitude.Subst
import Finitude.Skeleton

namespace Finitude

/-- Un élément d'un tableau de premier niveau : le trou du tableau et le rang de l'élément. -/
abbrev EH := Hole × Nat

/-- Un document vu comme une valeur à trous (qui n'en contient aucun). -/
def lift {ι : Type} (d : Doc) : JVal ι := bind (fun e : Empty => e.elim) d

open Classical in
/-- `plug ρ P C` : la valeur `C` où chaque trou de la liste `P` est remplacé par sa valeur `ρ i`. -/
noncomputable def plug {ι : Type} (ρ : ι → Doc) (P : List ι) (C : JVal ι) : JVal ι :=
  bind (fun i => if i ∈ P then lift (ρ i) else .var i) C

/-- `Sibs hs v` : un même tableau de `v` a pour éléments tous les trous de la liste `hs`. -/
inductive Sibs {ι : Type} (hs : List ι) : JVal ι → Prop
  | here {xs : List (JVal ι)} : (∀ h, h ∈ hs → JVal.var h ∈ xs) → Sibs hs (.arr xs)
  | inArr {xs : List (JVal ι)} {x : JVal ι} : x ∈ xs → Sibs hs x → Sibs hs (.arr xs)
  | inObj {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} :
      f k = some x → Sibs hs x → Sibs hs (.obj f)

/-- `SubTy t T` : `t` est un sous-schéma de `T`. -/
inductive SubTy : Ty → Ty → Prop
  | refl (t : Ty) : SubTy t t
  | arr {t' t : Ty} {m : Nat} {M : Option Nat} : SubTy t' t → SubTy t' (.arr t m M)
  | obj {t' t : Ty} {k : Key} {r : Bool} {ps : List (Key × Ty × Bool)} :
      (k, t, r) ∈ ps → SubTy t' t → SubTy t' (.obj ps)
  | unL {t' a b : Ty} : SubTy t' a → SubTy t' (.un a b)
  | unR {t' a b : Ty} : SubTy t' b → SubTy t' (.un a b)

/-- Répétition d'un bloc. -/
def rep : Nat → List Doc → List Doc
  | 0, _ => []
  | n + 1, B => B ++ rep n B

open Classical in
/-- Dans la valeur finale, l'élément choisi de chaque tableau redevient un trou ; les autres éléments
reprennent leur valeur. -/
noncomputable def selη (sel : Hole → Prop) (a : Hole → Nat) (ρ : EH → Doc) : EH → JVal Hole :=
  fun h => if sel h.1 ∧ h.2 = a h.1 then .var h.1 else lift (ρ h)

end Finitude
