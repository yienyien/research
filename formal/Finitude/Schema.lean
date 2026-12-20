/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Schemas of the fragment J₁, membership of a document in a schema, finiteness of the distance.
Informal definitions: `notes/preuve-finitude.md` (in French), section 1.4.
-/
import Finitude.Basic

namespace Finitude

/-- Schemas of the fragment J₁: no recursion, closed objects. -/
inductive Ty where
  /-- Scalar type: a set of scalars. -/
  | sc (s : Scalar → Prop)
  /-- Array of elements of type `t`, of length at least `m` and, if `M = some n`, at most `n`.
  With `M = none` the array is unbounded. -/
  | arr (t : Ty) (m : Nat) (M : Option Nat)
  /-- Closed object: the list of its allowed properties, with their type; `true` marks a
  required property. -/
  | obj (ps : List (Key × Ty × Bool))
  /-- Union of two schemas. -/
  | un (a b : Ty)

/-- Well-formed schema: non-empty scalar types, consistent bounds, distinct object keys. -/
inductive Ty.WF : Ty → Prop
  | sc {s : Scalar → Prop} : (∃ c, s c) → WF (.sc s)
  | arr {t : Ty} {m : Nat} {M : Option Nat} : WF t → (∀ n, M = some n → m ≤ n) → WF (.arr t m M)
  | obj {ps : List (Key × Ty × Bool)} :
      (ps.map (·.1)).Nodup → (∀ k t r, (k, t, r) ∈ ps → WF t) → WF (.obj ps)
  | un {a b : Ty} : WF a → WF b → WF (.un a b)

/-- A document is a value without holes. -/
abbrev Doc := JVal Empty

/-- `Mem v t`: document `v` is valid for schema `t`. -/
inductive Mem : Doc → Ty → Prop
  | sc {s : Scalar → Prop} {c : Scalar} : s c → Mem (.sc c) (.sc s)
  | arr {t : Ty} {m : Nat} {M : Option Nat} {xs : List Doc} :
      m ≤ xs.length → (∀ n, M = some n → xs.length ≤ n) → (∀ x, x ∈ xs → Mem x t) →
      Mem (.arr xs) (.arr t m M)
  | obj {ps : List (Key × Ty × Bool)} {f : Key → Option Doc} :
      (∀ k v, f k = some v → ∃ t r, (k, t, r) ∈ ps) →
      (∀ k v t r, f k = some v → (k, t, r) ∈ ps → Mem v t) →
      (∀ k t, (k, t, true) ∈ ps → ∃ v, f k = some v) →
      Mem (.obj f) (.obj ps)
  | unL {a b : Ty} {v : Doc} : Mem v a → Mem v (.un a b)
  | unR {a b : Ty} {v : Doc} : Mem v b → Mem v (.un a b)

/-- `FiniteDist R T`: the distance from `R` to `T` is finite. There is a bound `K` such that every
document of `R` is at distance at most `K` from a document of `T`. -/
def FiniteDist (R T : Ty) : Prop :=
  ∃ K, ∀ u, Mem u R → ∃ v, Mem v T ∧ Within K u v

end Finitude
