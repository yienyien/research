/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
JSON edit model: values, elementary operations, sequences of operations.
Informal definitions: `notes/preuve-finitude.md` (in French), section 1.
-/

namespace Finitude

/-- Object keys. They are abstract names: all that matters is that there are infinitely many of
them and that equality of keys is decidable. We take the natural numbers. -/
abbrev Key := Nat

/-- JSON scalars. -/
inductive Scalar where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

/-- JSON values with holes. A hole `var i` stands for a subvalue that operations do not inspect.
An ordinary document is a `JVal Empty`: it has no hole.
An object is a partial function from keys to values: its properties are unordered and its keys are
distinct by construction. -/
inductive JVal (ι : Type) where
  | var (i : ι)
  | sc (c : Scalar)
  | arr (xs : List (JVal ι))
  | obj (f : Key → Option (JVal ι))

variable {ι : Type}

/-- The object without properties. -/
def emptyObj : Key → Option (JVal ι) := fun _ => none

/-- `upd f k o`: the object `f` where key `k` receives `o` (`none` removes the property). -/
def upd (f : Key → Option (JVal ι)) (k : Key) (o : Option (JVal ι)) : Key → Option (JVal ι) :=
  fun x => if x = k then o else f x

/-- The object with a single property `k : v`. -/
def single (k : Key) (v : JVal ι) : Key → Option (JVal ι) :=
  fun x => if x = k then some v else none

/-- `group f q k`: the object `f` whose properties with a key satisfying `q` are grouped
into a new object placed under key `k`. -/
def group (f : Key → Option (JVal ι)) (q : Key → Bool) (k : Key) : Key → Option (JVal ι) :=
  fun x => if x = k then some (.obj (fun y => if q y then f y else none))
           else if q x then none else f x

/-- Leaves: a scalar, the empty array, the empty object. -/
inductive Leaf : JVal ι → Prop
  | sc (c : Scalar) : Leaf (.sc c)
  | arr : Leaf (.arr [])
  | obj : Leaf (.obj emptyObj)

/-- The elementary operations applied at the root of a value, each in one direction only.
The inverse direction is provided by `Step.inv`. -/
inductive Op : JVal ι → JVal ι → Prop
  /-- E1: change a scalar. -/
  | chg {c c' : Scalar} : c ≠ c' → Op (.sc c) (.sc c')
  /-- E2: add a leaf to an array, at any position. -/
  | addA {l₁ l₂ : List (JVal ι)} {x : JVal ι} : Leaf x → Op (.arr (l₁ ++ l₂)) (.arr (l₁ ++ x :: l₂))
  /-- E2: add a leaf property to an object that does not have the key. -/
  | addO {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} :
      f k = none → Leaf x → Op (.obj f) (.obj (upd f k (some x)))
  /-- E3: rename key `k` into `k'`, absent from the object. -/
  | ren {f : Key → Option (JVal ι)} {k k' : Key} {x : JVal ι} :
      f k = some x → f k' = none → Op (.obj f) (.obj (upd (upd f k none) k' (some x)))
  /-- E4: wrap a value into an array. -/
  | wrapA (x : JVal ι) : Op x (.arr [x])
  /-- E4: wrap a value into an object with one property. -/
  | wrapO (k : Key) (x : JVal ι) : Op x (.obj (single k x))
  /-- E5: group a contiguous segment of an array into a subarray. -/
  | grpA (l₁ seg l₂ : List (JVal ι)) : Op (.arr (l₁ ++ seg ++ l₂)) (.arr (l₁ ++ .arr seg :: l₂))
  /-- E5: group properties of an object under a key `k` that is not the key of a remaining
  property. -/
  | grpO {f : Key → Option (JVal ι)} (q : Key → Bool) (k : Key) :
      (q k = true ∨ f k = none) → Op (.obj f) (.obj (group f q k))

/-- An elementary operation, in either direction, applied to a subvalue at any depth. -/
inductive Step : JVal ι → JVal ι → Prop
  | op {u v : JVal ι} : Op u v → Step u v
  | inv {u v : JVal ι} : Op v u → Step u v
  | inArr {l₁ l₂ : List (JVal ι)} {x y : JVal ι} :
      Step x y → Step (.arr (l₁ ++ x :: l₂)) (.arr (l₁ ++ y :: l₂))
  | inObj {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι} :
      f k = some x → Step x y → Step (.obj f) (.obj (upd f k (some y)))

/-- `Steps n u v`: a sequence of `n` operations leads from `u` to `v`. -/
inductive Steps : Nat → JVal ι → JVal ι → Prop
  | refl (u : JVal ι) : Steps 0 u u
  | cons {n : Nat} {u v w : JVal ι} : Step u v → Steps n v w → Steps (n + 1) u w

/-- `Within K u v`: the distance from `u` to `v` is at most `K`. -/
def Within (K : Nat) (u v : JVal ι) : Prop := ∃ n, n ≤ K ∧ Steps n u v

/-! ### Every operation has an inverse of the same cost -/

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
