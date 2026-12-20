/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Finite shapes.

A shape (`Sh`) is a finite value whose object properties are given by a list, without keys. It
serves as an intermediate for computation: combinatorial reasoning is done on lists, and the
relation `Rep` relates a shape to the values that realise it, whatever their keys.
-/
import Finitude.Lca

namespace Finitude

variable {ι : Type}

/-- Finite shapes. The children of an object form a list whose order is meaningless. -/
inductive Sh (ι : Type) where
  | var (i : ι)
  | sc (c : Scalar)
  | arr (cs : List (Sh ι))
  | obj (cs : List (Sh ι))

namespace Sh

mutual
/-- The holes of a shape, in document order. -/
def holes : Sh ι → List ι
  | .var i => [i]
  | .sc _ => []
  | .arr cs => holesL cs
  | .obj cs => holesL cs
/-- The holes of a list of shapes. -/
def holesL : List (Sh ι) → List ι
  | [] => []
  | c :: cs => holes c ++ holesL cs
end

mutual
/-- Number of nodes of a shape, holes included. -/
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
/-- Total number of object properties in a shape. -/
def props : Sh ι → Nat
  | .var _ => 0
  | .sc _ => 0
  | .arr cs => propsL cs
  | .obj cs => cs.length + propsL cs
def propsL : List (Sh ι) → Nat
  | [] => 0
  | c :: cs => props c + propsL cs
end

/-- The shape is an array. -/
def isArr : Sh ι → Bool
  | .arr _ => true
  | _ => false

/-- The shape is an object. -/
def isObj : Sh ι → Bool
  | .obj _ => true
  | _ => false

end Sh

/-- `LcaS i j r s`: the relation `Lca` read on a shape. Two children of an object are two elements
of the list at different positions, in any order. -/
inductive LcaS (i j : ι) : Rel → Sh ι → Prop
  | arrH {cs : List (Sh ι)} {x y : Sh ι} :
      List.Sublist [x, y] cs → i ∈ x.holes → j ∈ y.holes → LcaS i j .arrR (.arr cs)
  | objH {cs : List (Sh ι)} {x y : Sh ι} :
      (List.Sublist [x, y] cs ∨ List.Sublist [y, x] cs) → i ∈ x.holes → j ∈ y.holes →
      LcaS i j .objR (.obj cs)
  | inArr {cs : List (Sh ι)} {x : Sh ι} {r : Rel} : x ∈ cs → LcaS i j r x → LcaS i j r (.arr cs)
  | inObj {cs : List (Sh ι)} {x : Sh ι} {r : Rel} : x ∈ cs → LcaS i j r x → LcaS i j r (.obj cs)

/-- Normal form: only holes and the containers that join at least two of them remain;
an array has no array child, an object has no object child. -/
inductive Nrm : Sh ι → Prop
  | var (i : ι) : Nrm (.var i)
  | arr {cs : List (Sh ι)} :
      2 ≤ cs.length → (∀ c, c ∈ cs → Nrm c) → (∀ c, c ∈ cs → c.isArr = false) → Nrm (.arr cs)
  | obj {cs : List (Sh ι)} :
      2 ≤ cs.length → (∀ c, c ∈ cs → Nrm c) → (∀ c, c ∈ cs → c.isObj = false) → Nrm (.obj cs)

mutual
/-- Equality of two shapes up to the order of the children of objects. -/
inductive PEq : Sh ι → Sh ι → Prop
  | var (i : ι) : PEq (.var i) (.var i)
  | sc (c : Scalar) : PEq (.sc c) (.sc c)
  | arr {cs ds : List (Sh ι)} : PEqL cs ds → PEq (.arr cs) (.arr ds)
  | obj {cs ds : List (Sh ι)} : PEqP cs ds → PEq (.obj cs) (.obj ds)
/-- Element-wise equality. -/
inductive PEqL : List (Sh ι) → List (Sh ι) → Prop
  | nil : PEqL [] []
  | cons {c d : Sh ι} {cs ds : List (Sh ι)} : PEq c d → PEqL cs ds → PEqL (c :: cs) (d :: ds)
/-- Equality up to permutation. -/
inductive PEqP : List (Sh ι) → List (Sh ι) → Prop
  | nil : PEqP [] []
  | pick {c d : Sh ι} {cs ds₁ ds₂ : List (Sh ι)} :
      PEq c d → PEqP cs (ds₁ ++ ds₂) → PEqP (c :: cs) (ds₁ ++ d :: ds₂)
end

mutual
/-- `Rep s v`: value `v` realises shape `s`. For an object, the list `ks` gives the keys of the
children, in the order of the list of children; every other key is absent. -/
inductive Rep : Sh ι → JVal ι → Prop
  | var (i : ι) : Rep (.var i) (.var i)
  | sc (c : Scalar) : Rep (.sc c) (.sc c)
  | arr {cs : List (Sh ι)} {xs : List (JVal ι)} : RepL cs xs → Rep (.arr cs) (.arr xs)
  | obj {cs : List (Sh ι)} {f : Key → Option (JVal ι)} (ks : List Key) :
      ks.Nodup → RepK cs ks f → (∀ k, k ∉ ks → f k = none) → Rep (.obj cs) (.obj f)
/-- Element-wise realisation. -/
inductive RepL : List (Sh ι) → List (JVal ι) → Prop
  | nil : RepL [] []
  | cons {c : Sh ι} {x : JVal ι} {cs : List (Sh ι)} {xs : List (JVal ι)} :
      Rep c x → RepL cs xs → RepL (c :: cs) (x :: xs)
/-- Realisation of the children of an object at the given keys. -/
inductive RepK : List (Sh ι) → List Key → (Key → Option (JVal ι)) → Prop
  | nil {f : Key → Option (JVal ι)} : RepK [] [] f
  | cons {c : Sh ι} {x : JVal ι} {cs : List (Sh ι)} {k : Key} {ks : List Key}
      {f : Key → Option (JVal ι)} :
      f k = some x → Rep c x → RepK cs ks f → RepK (c :: cs) (k :: ks) f
end

end Finitude
