/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Statement of the finiteness theorem.

The statement expresses the finiteness condition (`CondC`) with holes. A hole stands for a
sequence of elements of any length:
* in a skeleton of `R`, every top-level unbounded array is replaced by a hole;
* in a receiver document of `T`, a hole sits at a slot, among the elements of an array.
The condition asks, for every skeleton of `R`, for a receiver of `T` with the same holes, joined
by containers of the same kind and in the same order.

The theorem itself is stated in `Finitude.Main`. Comparison with condition (C) of the informal
proof: `notes/preuve-finitude.md` (in French), section 8.2.
-/
import Finitude.Schema
import Finitude.Container

namespace Finitude

/-! ### Filling the holes -/

variable {ι κ : Type}

mutual
/-- `fill σ v`: the value `v` where each hole `i` receives the sequence of elements `σ i`.
A hole placed among the elements of an array pours its sequence there; elsewhere, it stands for the
array of its sequence. -/
def fill (σ : ι → List (JVal κ)) : JVal ι → JVal κ
  | .var i => .arr (σ i)
  | .sc c => .sc c
  | .arr xs => .arr (fillL σ xs)
  | .obj f => .obj (fun k => fillO σ (f k))
/-- Filling the elements of an array. -/
def fillL (σ : ι → List (JVal κ)) : List (JVal ι) → List (JVal κ)
  | [] => []
  | .var i :: xs => σ i ++ fillL σ xs
  | x :: xs => fill σ x :: fillL σ xs
/-- Filling the value of a property. -/
def fillO (σ : ι → List (JVal κ)) : Option (JVal ι) → Option (JVal κ)
  | none => none
  | some v => some (fill σ v)
end

/-! ### Skeletons of a schema -/

/-- Step of a path: an object key or a position in an array. -/
inductive PStep where
  | key (k : Key)
  | idx (n : Nat)

/-- Path from the root. -/
abbrev Path := List PStep

/-- A skeleton hole: its position, the type of the elements of the sequence it stands for, and
the minimal length of that sequence. The position makes the holes of one skeleton distinct.
The minimal length is used only in the proofs: `Recv` ignores it, and a receiver must accept any
sequence, even a shorter one. -/
structure Hole where
  path : Path
  ty : Ty
  min : Nat

/-- `Skel t p S`: `S` is a skeleton of schema `t`, placed at path `p`. It is a document of `t`
in which every top-level unbounded array is replaced by a hole. -/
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

/-- `Recv T V`: `V` is a receiver of `T`. Whatever sequences are poured into its holes, provided
their elements have the type announced by the hole, the result is a document of `T`. -/
def Recv (T : Ty) (V : JVal Hole) : Prop :=
  ∀ σ : Hole → List Doc, (∀ i x, x ∈ σ i → Mem x i.ty) → Mem (fill σ V) T

/-- **Condition (C).** Every skeleton of `R` has a receiver of `T` of the same shape. -/
def CondC (R T : Ty) : Prop :=
  ∀ S, Skel R [] S → ∃ V, SameShape S V ∧ Recv T V

end Finitude
