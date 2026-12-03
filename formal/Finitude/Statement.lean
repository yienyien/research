/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Énoncé du théorème de finitude.

L'énoncé exprime la condition de finitude (`CondC`) avec des trous. Un trou tient
la place d'une suite d'éléments de longueur quelconque :
* dans un squelette de `R`, chaque tableau non borné de premier niveau est remplacé par un trou ;
* dans un document receveur de `T`, un trou est posé à un emplacement, parmi les éléments
  d'un tableau.
La condition demande, pour chaque squelette de `R`, un receveur de `T` qui a les mêmes trous,
réunis par des conteneurs de même nature et dans le même ordre.

Le théorème lui-même est énoncé dans `Finitude.Main`. Comparaison avec la condition (C) de la preuve
informelle : `notes/preuve-finitude.md`, section 8.2.
-/
import Finitude.Schema
import Finitude.Container

namespace Finitude

/-! ### Remplissage des trous -/

variable {ι κ : Type}

mutual
/-- `fill σ v` : la valeur `v` où chaque trou `i` reçoit la suite d'éléments `σ i`.
Un trou placé parmi les éléments d'un tableau y déverse sa suite ; ailleurs, il vaut le tableau
de sa suite. -/
def fill (σ : ι → List (JVal κ)) : JVal ι → JVal κ
  | .var i => .arr (σ i)
  | .sc c => .sc c
  | .arr xs => .arr (fillL σ xs)
  | .obj f => .obj (fun k => fillO σ (f k))
/-- Remplissage des éléments d'un tableau. -/
def fillL (σ : ι → List (JVal κ)) : List (JVal ι) → List (JVal κ)
  | [] => []
  | .var i :: xs => σ i ++ fillL σ xs
  | x :: xs => fill σ x :: fillL σ xs
/-- Remplissage de la valeur d'une propriété. -/
def fillO (σ : ι → List (JVal κ)) : Option (JVal ι) → Option (JVal κ)
  | none => none
  | some v => some (fill σ v)
end

/-! ### Squelettes d'un schéma -/

/-- Étape d'un chemin : une clé d'objet ou une position dans un tableau. -/
inductive PStep where
  | key (k : Key)
  | idx (n : Nat)

/-- Chemin depuis la racine. -/
abbrev Path := List PStep

/-- Un trou de squelette : sa position, le type des éléments de la suite qu'il représente et la
longueur minimale de cette suite. La position rend distincts les trous d'un même squelette.
La longueur minimale ne sert que dans les preuves : `Recv` ne la regarde pas, et un receveur doit
accepter toute suite, même plus courte. -/
structure Hole where
  path : Path
  ty : Ty
  min : Nat

/-- `Skel t p S` : `S` est un squelette du schéma `t`, placé au chemin `p`. C'est un document de `t`
dont chaque tableau non borné de premier niveau est remplacé par un trou. -/
inductive Skel : Ty → Path → JVal Hole → Prop
  | sc {s : Scalar → Prop} {c : Scalar} {p : Path} : s c → Skel (.sc s) p (.sc c)
  | hole {t : Ty} {m : Nat} {p : Path} : Skel (.arr t m none) p (.var ⟨p, t, m⟩)
  | arr {t : Ty} {m n : Nat} {p : Path} {xs : List (JVal Hole)} :
      m ≤ xs.length → xs.length ≤ n →
      (∀ a x, xs[a]? = some x → Skel t (p ++ [.idx a]) x) →
      Skel (.arr t m (some n)) p (.arr xs)
  | obj {ps : List (Key × Ty × Bool)} {p : Path} {f : Key → Option (JVal Hole)} :
      (∀ k x, f k = some x → ∃ t r, (k, t, r) ∈ ps) →
      (∀ k x t r, f k = some x → (k, t, r) ∈ ps → Skel t (p ++ [.key k]) x) →
      (∀ k t, (k, t, true) ∈ ps → ∃ x, f k = some x) →
      Skel (.obj ps) p (.obj f)
  | unL {a b : Ty} {p : Path} {S : JVal Hole} : Skel a p S → Skel (.un a b) p S
  | unR {a b : Ty} {p : Path} {S : JVal Hole} : Skel b p S → Skel (.un a b) p S

/-! ### Condition (C) -/

/-- `Recv T V` : `V` est un receveur de `T`. Quelles que soient les suites versées dans ses trous,
pourvu que leurs éléments aient le type annoncé par le trou, le résultat est un document de `T`. -/
def Recv (T : Ty) (V : JVal Hole) : Prop :=
  ∀ σ : Hole → List Doc, (∀ i x, x ∈ σ i → Mem x i.ty) → Mem (fill σ V) T

/-- **Condition (C).** Chaque squelette de `R` a un receveur de `T` de même forme. -/
def CondC (R T : Ty) : Prop :=
  ∀ S, Skel R [] S → ∃ V, SameShape S V ∧ Recv T V

end Finitude
