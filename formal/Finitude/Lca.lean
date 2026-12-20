/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Common-container lemma (Lemma 1 of `notes/preuve-finitude.md`, in French).

The tracked nodes are the holes. An operation neither creates nor deletes any hole (`Step.occ`),
and, for every pair of holes, it preserves the kind of their lowest common ancestor and the order
of their branches when it is an array (`Step.lca`).
-/
import Finitude.Basic

namespace Finitude

variable {ι : Type}

/-- `Occ i v`: hole `i` occurs in `v`. -/
inductive Occ (i : ι) : JVal ι → Prop
  | var : Occ i (.var i)
  | arr {xs : List (JVal ι)} {x : JVal ι} : x ∈ xs → Occ i x → Occ i (.arr xs)
  | obj {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} : f k = some x → Occ i x → Occ i (.obj f)

/-- Kind of the lowest common ancestor of two holes `i` and `j`: an object, or an array
in which the branch of `i` precedes that of `j`. -/
inductive Rel where
  | objR
  | arrR
  deriving DecidableEq

/-- `Lca i j r v`: in `v`, an occurrence of hole `i` and an occurrence of hole `j` have as lowest
common ancestor an object (`r = objR`), or an array in which the branch of `i` precedes that of `j`
(`r = arrR`). -/
inductive Lca (i j : ι) : Rel → JVal ι → Prop
  | arrH {xs : List (JVal ι)} {x y : JVal ι} :
      List.Sublist [x, y] xs → Occ i x → Occ j y → Lca i j .arrR (.arr xs)
  | objH {f : Key → Option (JVal ι)} {k₁ k₂ : Key} {x y : JVal ι} :
      k₁ ≠ k₂ → f k₁ = some x → f k₂ = some y → Occ i x → Occ j y → Lca i j .objR (.obj f)
  | inArr {xs : List (JVal ι)} {x : JVal ι} {r : Rel} : x ∈ xs → Lca i j r x → Lca i j r (.arr xs)
  | inObj {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} {r : Rel} :
      f k = some x → Lca i j r x → Lca i j r (.obj f)

/-- `SameShape S V`: `S` and `V` have the same holes, and two holes are joined in them by
containers of the same kind, in the same order when these are arrays. -/
def SameShape (S V : JVal ι) : Prop :=
  (∀ i, Occ i S ↔ Occ i V) ∧ (∀ i j r, Lca i j r S ↔ Lca i j r V)

/-! ### Lemmas on lists -/

section Lists
variable {α : Type}

theorem sub_insert (l₁ l₂ : List α) (x : α) : List.Sublist (l₁ ++ l₂) (l₁ ++ x :: l₂) :=
  (List.sublist_cons_self x l₂).append_left l₁

theorem sub2_of_mem {p q : α} {a b : List α} (hp : p ∈ a) (hq : q ∈ b) :
    List.Sublist [p, q] (a ++ b) := by
  have h1 : List.Sublist [p] a := List.singleton_sublist.mpr hp
  have h2 : List.Sublist [q] b := List.singleton_sublist.mpr hq
  exact h1.append h2

/-- Two elements taken in this order in `a ++ b` are both in `a`, or the first in `a` and the
second in `b`, or both in `b`. -/
theorem sub2_append {p q : α} {a b : List α} (h : List.Sublist [p, q] (a ++ b)) :
    List.Sublist [p, q] a ∨ (p ∈ a ∧ q ∈ b) ∨ List.Sublist [p, q] b := by
  obtain ⟨s₁, s₂, he, h₁, h₂⟩ := List.sublist_append_iff.mp h
  match s₁, he, h₁ with
  | [], he, _ =>
    simp at he; subst he; exact .inr (.inr h₂)
  | [x], he, h₁ =>
    simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr (.inl ⟨List.singleton_sublist.mp h₁, List.singleton_sublist.mp h₂⟩)
  | [x, y], he, h₁ =>
    simp at he
    obtain ⟨rfl, rfl, _⟩ := he
    exact .inl h₁
  | _ :: _ :: _ :: _, he, _ =>
    simp at he

/-- Two elements taken in this order in `l₁ ++ x :: l₂` avoid `x`, or the first is `x`,
or the second is `x`. -/
theorem sub2_cases {p q x : α} {l₁ l₂ : List α} (h : List.Sublist [p, q] (l₁ ++ x :: l₂)) :
    List.Sublist [p, q] (l₁ ++ l₂) ∨ (p = x ∧ q ∈ l₂) ∨ (q = x ∧ p ∈ l₁) := by
  rcases sub2_append h with h | ⟨hp, hq⟩ | h
  · exact .inl (List.sublist_append_of_sublist_left h)
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact .inr (.inr ⟨rfl, hp⟩)
    · exact .inl (sub2_of_mem hp hq)
  · rcases List.sublist_cons_iff.mp h with h | ⟨r, he, hr⟩
    · exact .inl (List.sublist_append_of_sublist_right h)
    · simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inl ⟨rfl, List.singleton_sublist.mp hr⟩)

theorem sub2_head {y q : α} (l₁ : List α) {l₂ : List α} (hq : q ∈ l₂) :
    List.Sublist [y, q] (l₁ ++ y :: l₂) := by
  have : List.Sublist [y, q] (y :: l₂) :=
    List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hq)
  exact List.sublist_append_of_sublist_right this

theorem sub2_last {p y : α} {l₁ : List α} (l₂ : List α) (hp : p ∈ l₁) :
    List.Sublist [p, y] (l₁ ++ y :: l₂) :=
  sub2_of_mem hp (List.mem_cons_self)

end Lists

/-! ### A leaf contains no hole -/

theorem Leaf.not_occ {x : JVal ι} (h : Leaf x) (i : ι) : ¬ Occ i x := by
  intro ho
  cases h with
  | sc c => cases ho
  | arr => cases ho with | arr hm _ => simp at hm
  | obj => cases ho with | obj hk _ => simp [emptyObj] at hk

theorem Lca.occ_left {i j : ι} {r : Rel} {v : JVal ι} (h : Lca i j r v) : Occ i v := by
  induction h with
  | arrH hs hi _ => exact .arr (hs.subset (by simp)) hi
  | objH _ h₁ _ hi _ => exact .obj h₁ hi
  | inArr hm _ ih => exact .arr hm ih
  | inObj hk _ ih => exact .obj hk ih

theorem Lca.occ_right {i j : ι} {r : Rel} {v : JVal ι} (h : Lca i j r v) : Occ j v := by
  induction h with
  | arrH hs _ hj => exact .arr (hs.subset (by simp)) hj
  | objH _ _ h₂ _ hj => exact .obj h₂ hj
  | inArr hm _ ih => exact .arr hm ih
  | inObj hk _ ih => exact .obj hk ih

theorem Leaf.not_lca {x : JVal ι} (h : Leaf x) (i j : ι) (r : Rel) : ¬ Lca i j r x :=
  fun hl => h.not_occ i hl.occ_left

/-! ### Changing keys in an object -/

/-- If every property of `f` that contains a hole is found again in `g`, then every hole of
the object `f` is a hole of the object `g`. -/
theorem Occ.obj_reindex {i : ι} {f g : Key → Option (JVal ι)} (φ : Key → Key)
    (hφ : ∀ k x, f k = some x → Occ i x → g (φ k) = some x) :
    Occ i (.obj f) → Occ i (.obj g) := by
  intro h
  cases h with
  | obj hk ho => exact .obj (hφ _ _ hk ho) ho

/-- If the properties of `f` that contain `i` or `j` are found again in `g` under distinct keys,
then the relation between `i` and `j` carries over from the object `f` to the object `g`. -/
theorem Lca.obj_reindex {i j : ι} {r : Rel} {f g : Key → Option (JVal ι)} (φ : Key → Key)
    (hφ : ∀ k x, f k = some x → (Occ i x ∨ Occ j x) → g (φ k) = some x)
    (hinj : ∀ k₁ k₂ x y, f k₁ = some x → f k₂ = some y → (Occ i x ∨ Occ j x) → (Occ i y ∨ Occ j y) →
      φ k₁ = φ k₂ → k₁ = k₂) :
    Lca i j r (.obj f) → Lca i j r (.obj g) := by
  intro h
  cases h with
  | objH hne h₁ h₂ hi hj =>
    refine .objH ?_ (hφ _ _ h₁ (.inl hi)) (hφ _ _ h₂ (.inr hj)) hi hj
    intro he
    exact hne (hinj _ _ _ _ h₁ h₂ (.inl hi) (.inr hj) he)
  | inObj hk hl => exact .inObj (hφ _ _ hk (.inl hl.occ_left)) hl

end Finitude
