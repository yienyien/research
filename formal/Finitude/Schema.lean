/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Schémas du fragment J₁, appartenance d'un document à un schéma, finitude de la distance.
Présentation informelle : `notes/etat-de-l-art-distances-edition-arbres.md`, section 9.3.
-/
import Finitude.Basic

namespace Finitude

/-- Schémas du fragment J₁ : pas de récursion, objets fermés. -/
inductive Ty where
  /-- Type scalaire : un ensemble de scalaires. -/
  | sc (s : Scalar → Prop)
  /-- Tableau d'éléments de type `t`, de longueur au moins `m` et, si `M = some n`, au plus `n`.
  Avec `M = none` le tableau est non borné. -/
  | arr (t : Ty) (m : Nat) (M : Option Nat)
  /-- Objet fermé : la liste de ses propriétés permises, avec leur type ; `true` marque une
  propriété requise. -/
  | obj (ps : List (Key × Ty × Bool))
  /-- Union de deux schémas. -/
  | un (a b : Ty)

/-- Schéma bien formé : types scalaires non vides, bornes cohérentes, clés d'objet distinctes. -/
inductive Ty.WF : Ty → Prop
  | sc {s : Scalar → Prop} : (∃ c, s c) → WF (.sc s)
  | arr {t : Ty} {m : Nat} {M : Option Nat} : WF t → (∀ n, M = some n → m ≤ n) → WF (.arr t m M)
  | obj {ps : List (Key × Ty × Bool)} :
      (ps.map (·.1)).Nodup → (∀ k t r, (k, t, r) ∈ ps → WF t) → WF (.obj ps)
  | un {a b : Ty} : WF a → WF b → WF (.un a b)

/-- Un document est une valeur sans trou. -/
abbrev Doc := JVal Empty

/-- `Mem v t` : le document `v` est valide pour le schéma `t`. -/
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

/-- `FiniteDist R T` : la distance de `R` à `T` est finie. Il existe une borne `K` telle que tout
document de `R` est à distance au plus `K` d'un document de `T`. -/
def FiniteDist (R T : Ty) : Prop :=
  ∃ K, ∀ u, Mem u R → ∃ v, Mem v T ∧ Within K u v

end Finitude
