/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Formes finies.

Une forme (`Sh`) est une valeur finie dont les propriétés d'objet sont données par une liste, sans
clés. Elle sert d'intermédiaire de calcul : les raisonnements combinatoires se font sur des listes,
et la relation `Rep` relie une forme aux valeurs qui la réalisent, quelles que soient leurs clés.
-/
import Finitude.Lca

namespace Finitude

variable {ι : Type}

/-- Formes finies. Les enfants d'un objet forment une liste dont l'ordre n'a pas de sens. -/
inductive Sh (ι : Type) where
  | var (i : ι)
  | sc (c : Scalar)
  | arr (cs : List (Sh ι))
  | obj (cs : List (Sh ι))

namespace Sh

mutual
/-- Les trous d'une forme, dans l'ordre du document. -/
def holes : Sh ι → List ι
  | .var i => [i]
  | .sc _ => []
  | .arr cs => holesL cs
  | .obj cs => holesL cs
/-- Les trous d'une liste de formes. -/
def holesL : List (Sh ι) → List ι
  | [] => []
  | c :: cs => holes c ++ holesL cs
end

mutual
/-- Nombre de nœuds d'une forme, trous compris. -/
def size : Sh ι → Nat
  | .var _ => 1
  | .sc _ => 1
  | .arr cs => 1 + sizeL cs
  | .obj cs => 1 + sizeL cs
def sizeL : List (Sh ι) → Nat
  | [] => 0
  | c :: cs => size c + sizeL cs
end

mutual
/-- Nombre total de propriétés d'objets dans une forme. -/
def props : Sh ι → Nat
  | .var _ => 0
  | .sc _ => 0
  | .arr cs => propsL cs
  | .obj cs => cs.length + propsL cs
def propsL : List (Sh ι) → Nat
  | [] => 0
  | c :: cs => props c + propsL cs
end

/-- La forme est un tableau. -/
def isArr : Sh ι → Bool
  | .arr _ => true
  | _ => false

/-- La forme est un objet. -/
def isObj : Sh ι → Bool
  | .obj _ => true
  | _ => false

end Sh

/-- `LcaS i j r s` : la relation `Lca` lue sur une forme. Deux enfants d'un objet sont deux éléments
de la liste à des positions différentes, dans un ordre quelconque. -/
inductive LcaS (i j : ι) : Rel → Sh ι → Prop
  | arrH {cs : List (Sh ι)} {x y : Sh ι} :
      List.Sublist [x, y] cs → i ∈ x.holes → j ∈ y.holes → LcaS i j .arrR (.arr cs)
  | objH {cs : List (Sh ι)} {x y : Sh ι} :
      (List.Sublist [x, y] cs ∨ List.Sublist [y, x] cs) → i ∈ x.holes → j ∈ y.holes →
      LcaS i j .objR (.obj cs)
  | inArr {cs : List (Sh ι)} {x : Sh ι} {r : Rel} : x ∈ cs → LcaS i j r x → LcaS i j r (.arr cs)
  | inObj {cs : List (Sh ι)} {x : Sh ι} {r : Rel} : x ∈ cs → LcaS i j r x → LcaS i j r (.obj cs)

/-- Forme normale : seuls restent les trous et les conteneurs qui en réunissent au moins deux ;
un tableau n'a pas d'enfant tableau, un objet n'a pas d'enfant objet. -/
inductive Nrm : Sh ι → Prop
  | var (i : ι) : Nrm (.var i)
  | arr {cs : List (Sh ι)} :
      2 ≤ cs.length → (∀ c, c ∈ cs → Nrm c) → (∀ c, c ∈ cs → c.isArr = false) → Nrm (.arr cs)
  | obj {cs : List (Sh ι)} :
      2 ≤ cs.length → (∀ c, c ∈ cs → Nrm c) → (∀ c, c ∈ cs → c.isObj = false) → Nrm (.obj cs)

mutual
/-- Égalité de deux formes à l'ordre près des enfants des objets. -/
inductive PEq : Sh ι → Sh ι → Prop
  | var (i : ι) : PEq (.var i) (.var i)
  | sc (c : Scalar) : PEq (.sc c) (.sc c)
  | arr {cs ds : List (Sh ι)} : PEqL cs ds → PEq (.arr cs) (.arr ds)
  | obj {cs ds : List (Sh ι)} : PEqP cs ds → PEq (.obj cs) (.obj ds)
/-- Égalité élément par élément. -/
inductive PEqL : List (Sh ι) → List (Sh ι) → Prop
  | nil : PEqL [] []
  | cons {c d : Sh ι} {cs ds : List (Sh ι)} : PEq c d → PEqL cs ds → PEqL (c :: cs) (d :: ds)
/-- Égalité à permutation près. -/
inductive PEqP : List (Sh ι) → List (Sh ι) → Prop
  | nil : PEqP [] []
  | pick {c d : Sh ι} {cs ds₁ ds₂ : List (Sh ι)} :
      PEq c d → PEqP cs (ds₁ ++ ds₂) → PEqP (c :: cs) (ds₁ ++ d :: ds₂)
end

mutual
/-- `Rep s v` : la valeur `v` réalise la forme `s`. Pour un objet, la liste `ks` donne les clés des
enfants, dans l'ordre de la liste des enfants ; toute autre clé est absente. -/
inductive Rep : Sh ι → JVal ι → Prop
  | var (i : ι) : Rep (.var i) (.var i)
  | sc (c : Scalar) : Rep (.sc c) (.sc c)
  | arr {cs : List (Sh ι)} {xs : List (JVal ι)} : RepL cs xs → Rep (.arr cs) (.arr xs)
  | obj {cs : List (Sh ι)} {f : Key → Option (JVal ι)} (ks : List Key) :
      ks.Nodup → RepK cs ks f → (∀ k, k ∉ ks → f k = none) → Rep (.obj cs) (.obj f)
/-- Réalisation élément par élément. -/
inductive RepL : List (Sh ι) → List (JVal ι) → Prop
  | nil : RepL [] []
  | cons {c : Sh ι} {x : JVal ι} {cs : List (Sh ι)} {xs : List (JVal ι)} :
      Rep c x → RepL cs xs → RepL (c :: cs) (x :: xs)
/-- Réalisation des enfants d'un objet aux clés données. -/
inductive RepK : List (Sh ι) → List Key → (Key → Option (JVal ι)) → Prop
  | nil {f : Key → Option (JVal ι)} : RepK [] [] f
  | cons {c : Sh ι} {x : JVal ι} {cs : List (Sh ι)} {k : Key} {ks : List Key}
      {f : Key → Option (JVal ι)} :
      f k = some x → Rep c x → RepK cs ks f → RepK (c :: cs) (k :: ks) f
end

end Finitude
