/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Outils sur les suites d'opérations : composition, symétrie, application à l'intérieur d'un tableau
ou d'un objet.
-/
import Finitude.Basic

namespace Finitude

variable {ι : Type}

theorem Within.refl (u : JVal ι) : Within 0 u u := ⟨0, Nat.le_refl 0, .refl u⟩

theorem Within.step {u v : JVal ι} (h : Step u v) : Within 1 u v :=
  ⟨1, Nat.le_refl 1, .cons h (.refl v)⟩

theorem Within.mono {a b : Nat} {u v : JVal ι} (hab : a ≤ b) (h : Within a u v) : Within b u v := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, Nat.le_trans hn hab, hs⟩

theorem Within.symm {a : Nat} {u v : JVal ι} (h : Within a u v) : Within a v u := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, hs.symm⟩

theorem Within.trans {a b : Nat} {u v w : JVal ι} (h₁ : Within a u v) (h₂ : Within b v w) :
    Within (a + b) u w := by
  obtain ⟨n, hn, hs⟩ := h₁
  obtain ⟨m, hm, ht⟩ := h₂
  exact ⟨n + m, Nat.add_le_add hn hm, hs.trans ht⟩

theorem Within.of_eq {u v : JVal ι} (h : u = v) : Within 0 u v := by
  subst h; exact .refl u

/-- Une suite d'opérations sur un élément d'un tableau est une suite d'opérations sur le tableau. -/
theorem Steps.inArr {n : Nat} {x y : JVal ι} (h : Steps n x y) (l₁ l₂ : List (JVal ι)) :
    Steps n (.arr (l₁ ++ x :: l₂)) (.arr (l₁ ++ y :: l₂)) := by
  induction h with
  | refl u => exact .refl _
  | cons s _ ih => exact .cons (.inArr s) ih

theorem Within.inArr {a : Nat} {x y : JVal ι} (h : Within a x y) (l₁ l₂ : List (JVal ι)) :
    Within a (.arr (l₁ ++ x :: l₂)) (.arr (l₁ ++ y :: l₂)) := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, hs.inArr l₁ l₂⟩

theorem upd_same {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} (h : f k = some x) :
    upd f k (some x) = f := by
  funext a
  by_cases ha : a = k
  · subst ha; simp [upd, h]
  · simp [upd, ha]

theorem upd_upd {f : Key → Option (JVal ι)} {k : Key} {o o' : Option (JVal ι)} :
    upd (upd f k o) k o' = upd f k o' := by
  funext a
  by_cases ha : a = k <;> simp [upd, ha]

/-- Une suite d'opérations sur la valeur d'une propriété est une suite d'opérations sur l'objet. -/
theorem Steps.inObj {n : Nat} {x y : JVal ι} (h : Steps n x y) :
    ∀ {f : Key → Option (JVal ι)} {k : Key}, f k = some x →
      Steps n (.obj f) (.obj (upd f k (some y))) := by
  induction h with
  | refl u =>
    intro f k hk
    rw [upd_same hk]
    exact .refl _
  | @cons n u v w s _ ih =>
    intro f k hk
    have h1 : Step (.obj f) (.obj (upd f k (some v))) := .inObj hk s
    have h2 := ih (f := upd f k (some v)) (k := k) (by simp [upd])
    rw [upd_upd] at h2
    exact .cons h1 h2

theorem Within.inObj {a : Nat} {x y : JVal ι} (h : Within a x y) {f : Key → Option (JVal ι)}
    {k : Key} (hk : f k = some x) : Within a (.obj f) (.obj (upd f k (some y))) := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, hs.inObj hk⟩

end Finitude
