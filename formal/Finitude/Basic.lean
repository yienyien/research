/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Modèle d'édition JSON : valeurs, opérations élémentaires, suites d'opérations.
Présentation informelle : `notes/etat-de-l-art-distances-edition-arbres.md`, section 9.1.
-/

namespace Finitude

/-- Clés des objets. Ce sont des noms abstraits : seuls comptent le fait qu'il y en a une infinité
et que l'on sait décider si deux clés sont égales. On prend les entiers naturels. -/
abbrev Key := Nat

/-- Scalaires JSON. -/
inductive Scalar where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

/-- Valeurs JSON avec trous. Un trou `var i` tient la place d'une sous-valeur que les opérations
ne regardent pas. Un document ordinaire est un `JVal Empty` : il n'a aucun trou.
Un objet est une fonction partielle des clés vers les valeurs : ses propriétés ne sont pas ordonnées
et ses clés sont distinctes par construction. -/
inductive JVal (ι : Type) where
  | var (i : ι)
  | sc (c : Scalar)
  | arr (xs : List (JVal ι))
  | obj (f : Key → Option (JVal ι))

variable {ι : Type}

/-- L'objet sans propriété. -/
def emptyObj : Key → Option (JVal ι) := fun _ => none

/-- `upd f k o` : l'objet `f` où la clé `k` reçoit `o` (`none` retire la propriété). -/
def upd (f : Key → Option (JVal ι)) (k : Key) (o : Option (JVal ι)) : Key → Option (JVal ι) :=
  fun x => if x = k then o else f x

/-- L'objet à une seule propriété `k : v`. -/
def single (k : Key) (v : JVal ι) : Key → Option (JVal ι) :=
  fun x => if x = k then some v else none

/-- `group f q k` : l'objet `f` dont les propriétés de clé vérifiant `q` sont regroupées
dans un nouvel objet placé sous la clé `k`. -/
def group (f : Key → Option (JVal ι)) (q : Key → Bool) (k : Key) : Key → Option (JVal ι) :=
  fun x => if x = k then some (.obj (fun y => if q y then f y else none))
           else if q x then none else f x

/-- Feuilles : un scalaire, le tableau vide, l'objet vide. -/
inductive Leaf : JVal ι → Prop
  | sc (c : Scalar) : Leaf (.sc c)
  | arr : Leaf (.arr [])
  | obj : Leaf (.obj emptyObj)

/-- Les opérations élémentaires appliquées à la racine d'une valeur, chacune dans un seul sens.
Le sens inverse est fourni par `Step.inv`. -/
inductive Op : JVal ι → JVal ι → Prop
  /-- E1 : changer un scalaire. -/
  | chg {c c' : Scalar} : c ≠ c' → Op (.sc c) (.sc c')
  /-- E2 : ajouter une feuille dans un tableau, à une position quelconque. -/
  | addA {l₁ l₂ : List (JVal ι)} {x : JVal ι} : Leaf x → Op (.arr (l₁ ++ l₂)) (.arr (l₁ ++ x :: l₂))
  /-- E2 : ajouter une propriété feuille dans un objet qui n'a pas la clé. -/
  | addO {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} :
      f k = none → Leaf x → Op (.obj f) (.obj (upd f k (some x)))
  /-- E3 : renommer la clé `k` en `k'`, absente de l'objet. -/
  | ren {f : Key → Option (JVal ι)} {k k' : Key} {x : JVal ι} :
      f k = some x → f k' = none → Op (.obj f) (.obj (upd (upd f k none) k' (some x)))
  /-- E4 : emballer une valeur dans un tableau. -/
  | wrapA (x : JVal ι) : Op x (.arr [x])
  /-- E4 : emballer une valeur dans un objet à une propriété. -/
  | wrapO (k : Key) (x : JVal ι) : Op x (.obj (single k x))
  /-- E5 : regrouper un segment contigu d'un tableau dans un sous-tableau. -/
  | grpA (l₁ seg l₂ : List (JVal ι)) : Op (.arr (l₁ ++ seg ++ l₂)) (.arr (l₁ ++ .arr seg :: l₂))
  /-- E5 : regrouper des propriétés d'un objet sous une clé `k` qui n'est pas celle d'une
  propriété restante. -/
  | grpO {f : Key → Option (JVal ι)} (q : Key → Bool) (k : Key) :
      (q k = true ∨ f k = none) → Op (.obj f) (.obj (group f q k))

/-- Une opération élémentaire, dans un sens ou dans l'autre, appliquée à une sous-valeur
située à une profondeur quelconque. -/
inductive Step : JVal ι → JVal ι → Prop
  | op {u v : JVal ι} : Op u v → Step u v
  | inv {u v : JVal ι} : Op v u → Step u v
  | inArr {l₁ l₂ : List (JVal ι)} {x y : JVal ι} :
      Step x y → Step (.arr (l₁ ++ x :: l₂)) (.arr (l₁ ++ y :: l₂))
  | inObj {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι} :
      f k = some x → Step x y → Step (.obj f) (.obj (upd f k (some y)))

/-- `Steps n u v` : une suite de `n` opérations mène de `u` à `v`. -/
inductive Steps : Nat → JVal ι → JVal ι → Prop
  | refl (u : JVal ι) : Steps 0 u u
  | cons {n : Nat} {u v w : JVal ι} : Step u v → Steps n v w → Steps (n + 1) u w

/-- `Within K u v` : la distance de `u` à `v` est au plus `K`. -/
def Within (K : Nat) (u v : JVal ι) : Prop := ∃ n, n ≤ K ∧ Steps n u v

/-! ### Chaque opération a un inverse de même coût -/

theorem upd_upd_self {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι} (h : f k = some x) :
    upd (upd f k (some y)) k (some x) = f := by
  funext a
  by_cases ha : a = k
  · subst ha; simp [upd, h]
  · simp [upd, ha]

theorem Step.symm {u v : JVal ι} (h : Step u v) : Step v u := by
  induction h with
  | op h => exact .inv h
  | inv h => exact .op h
  | inArr _ ih => exact .inArr ih
  | @inObj f k x y hk _ ih =>
    have h1 : upd f k (some y) k = some y := by simp [upd]
    have h2 := Step.inObj (f := upd f k (some y)) (k := k) h1 ih
    rw [upd_upd_self hk] at h2
    exact h2

theorem Steps.snoc {n : Nat} {u v w : JVal ι} (h : Steps n u v) (s : Step v w) : Steps (n + 1) u w := by
  induction h with
  | refl u => exact .cons s (.refl _)
  | cons s' _ ih => exact .cons s' (ih s)

theorem Steps.symm {n : Nat} {u v : JVal ι} (h : Steps n u v) : Steps n v u := by
  induction h with
  | refl u => exact .refl u
  | cons s _ ih => exact ih.snoc s.symm

theorem Steps.trans {n m : Nat} {u v w : JVal ι} (h₁ : Steps n u v) (h₂ : Steps m v w) :
    Steps (n + m) u w := by
  induction h₁ with
  | refl u => simpa using h₂
  | @cons n u v' w' s _ ih =>
    have := Steps.cons s (ih h₂)
    simpa [Nat.add_right_comm] using this

end Finitude
