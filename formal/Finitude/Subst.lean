/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Substitution : remplacer chaque trou par une valeur. Les opérations ne regardent pas les trous,
donc une suite d'opérations sur une valeur à trous reste une suite d'opérations, de même longueur,
une fois les trous remplacés (`Steps.bind`).
-/
import Finitude.Basic

namespace Finitude

variable {ι κ : Type}

mutual
/-- `bind τ v` : la valeur `v` où chaque trou `i` est remplacé par la valeur `τ i`. -/
def bind (τ : ι → JVal κ) : JVal ι → JVal κ
  | .var i => τ i
  | .sc c => .sc c
  | .arr xs => .arr (bindL τ xs)
  | .obj f => .obj (fun k => bindO τ (f k))
/-- Substitution dans les éléments d'un tableau. -/
def bindL (τ : ι → JVal κ) : List (JVal ι) → List (JVal κ)
  | [] => []
  | x :: xs => bind τ x :: bindL τ xs
/-- Substitution dans la valeur d'une propriété. -/
def bindO (τ : ι → JVal κ) : Option (JVal ι) → Option (JVal κ)
  | none => none
  | some v => some (bind τ v)
end

@[simp] theorem bind_var (τ : ι → JVal κ) (i : ι) : bind τ (.var i) = τ i := by simp [bind]
@[simp] theorem bind_sc (τ : ι → JVal κ) (c : Scalar) : bind τ (.sc c) = .sc c := by simp [bind]
@[simp] theorem bind_arr (τ : ι → JVal κ) (xs : List (JVal ι)) :
    bind τ (.arr xs) = .arr (bindL τ xs) := by simp [bind]
@[simp] theorem bind_obj (τ : ι → JVal κ) (f : Key → Option (JVal ι)) :
    bind τ (.obj f) = .obj (fun k => bindO τ (f k)) := by simp [bind]
@[simp] theorem bindL_nil (τ : ι → JVal κ) : bindL τ [] = [] := by simp [bindL]
@[simp] theorem bindL_cons (τ : ι → JVal κ) (x : JVal ι) (xs : List (JVal ι)) :
    bindL τ (x :: xs) = bind τ x :: bindL τ xs := by simp [bindL]
@[simp] theorem bindO_none (τ : ι → JVal κ) : bindO τ none = none := by simp [bindO]
@[simp] theorem bindO_some (τ : ι → JVal κ) (v : JVal ι) : bindO τ (some v) = some (bind τ v) := by
  simp [bindO]

@[simp] theorem bindL_append (τ : ι → JVal κ) (l₁ l₂ : List (JVal ι)) :
    bindL τ (l₁ ++ l₂) = bindL τ l₁ ++ bindL τ l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem bindO_eq_none {τ : ι → JVal κ} {o : Option (JVal ι)} (h : o = none) : bindO τ o = none := by
  subst h; simp

theorem bindO_eq_some {τ : ι → JVal κ} {o : Option (JVal ι)} {v : JVal ι} (h : o = some v) :
    bindO τ o = some (bind τ v) := by
  subst h; simp

theorem bindO_upd (τ : ι → JVal κ) (f : Key → Option (JVal ι)) (k : Key) (o : Option (JVal ι)) :
    (fun a => bindO τ (upd f k o a)) = upd (fun a => bindO τ (f a)) k (bindO τ o) := by
  funext a
  by_cases h : a = k <;> simp [upd, h]

theorem bindO_single (τ : ι → JVal κ) (k : Key) (x : JVal ι) :
    (fun a => bindO τ (single k x a)) = single k (bind τ x) := by
  funext a
  by_cases h : a = k <;> simp [single, h]

theorem bindO_group (τ : ι → JVal κ) (f : Key → Option (JVal ι)) (q : Key → Bool) (k : Key) :
    (fun a => bindO τ (group f q k a)) = group (fun a => bindO τ (f a)) q k := by
  funext a
  by_cases h : a = k
  · subst h
    simp only [group, ite_true, bindO_some, bind_obj]
    congr 2
    funext y
    by_cases hy : q y = true <;> simp [hy]
  · by_cases hq : q a = true <;> simp [group, h, hq]

theorem Leaf.bind {x : JVal ι} (h : Leaf x) (τ : ι → JVal κ) : Leaf (bind τ x) := by
  cases h with
  | sc c => simpa using Leaf.sc c
  | arr => simpa using Leaf.arr
  | obj =>
    have : (fun k => bindO τ ((emptyObj : Key → Option (JVal ι)) k)) = emptyObj := by
      funext k; simp [emptyObj]
    simpa [this] using (Leaf.obj : Leaf (.obj (emptyObj : Key → Option (JVal κ))))

theorem Op.bind {u v : JVal ι} (h : Op u v) (τ : ι → JVal κ) : Op (bind τ u) (bind τ v) := by
  cases h with
  | chg hc => simpa using Op.chg hc
  | @addA l₁ l₂ x hx => simpa using Op.addA (l₁ := bindL τ l₁) (l₂ := bindL τ l₂) (hx.bind τ)
  | @addO f k x hk hx =>
    have := Op.addO (f := fun a => bindO τ (f a)) (k := k) (bindO_eq_none hk) (hx.bind τ)
    simpa [bindO_upd] using this
  | @ren f k k' x hk hk' =>
    have := Op.ren (f := fun a => bindO τ (f a)) (k := k) (k' := k')
      (bindO_eq_some hk) (bindO_eq_none hk')
    simpa [bindO_upd] using this
  | wrapA x => simpa using Op.wrapA (Finitude.bind τ u)
  | wrapO k x => simpa [bindO_single] using Op.wrapO k (Finitude.bind τ u)
  | grpA l₁ seg l₂ => simpa using Op.grpA (bindL τ l₁) (bindL τ seg) (bindL τ l₂)
  | @grpO f q k hq =>
    have hq' : q k = true ∨ (fun a => bindO τ (f a)) k = none := by
      rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (bindO_eq_none hq)
    have := Op.grpO (f := fun a => bindO τ (f a)) q k hq'
    simpa [bindO_group] using this

/-- Une opération reste une opération une fois les trous remplacés. -/
theorem Step.bind {u v : JVal ι} (h : Step u v) (τ : ι → JVal κ) : Step (bind τ u) (bind τ v) := by
  induction h with
  | op h => exact .op (h.bind τ)
  | inv h => exact .inv (h.bind τ)
  | @inArr l₁ l₂ x y _ ih => simpa using Step.inArr (l₁ := bindL τ l₁) (l₂ := bindL τ l₂) ih
  | @inObj f k x y hk _ ih =>
    have := Step.inObj (f := fun a => bindO τ (f a)) (k := k) (bindO_eq_some hk) ih
    simpa [bindO_upd] using this

/-- Une suite d'opérations reste une suite d'opérations, de même longueur, une fois les trous
remplacés. -/
theorem Steps.bind {n : Nat} {u v : JVal ι} (h : Steps n u v) (τ : ι → JVal κ) :
    Steps n (bind τ u) (bind τ v) := by
  induction h with
  | refl u => exact .refl _
  | cons s _ ih => exact .cons (s.bind τ) ih

theorem Within.bind {K : Nat} {u v : JVal ι} (h : Within K u v) (τ : ι → JVal κ) :
    Within K (bind τ u) (bind τ v) := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, hs.bind τ⟩

end Finitude
