/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Séparations : une suite de `n` opérations sépare au plus `2 * n` paires d'éléments voisins d'un
même tableau. On en tire une longue plage d'éléments restés dans un même tableau.
-/
import Finitude.NecDefs
import Finitude.Container
namespace Finitude
namespace SiblingsAux
variable {ι : Type}

theorem sibs_occ {hs : List ι} {v : JVal ι} (h : Sibs hs v) {i : ι} (hi : i ∈ hs) : Occ i v := by
  induction h with
  | here hx => exact .arr (hx i hi) .var
  | inArr hm _ ih => exact .arr hm ih
  | inObj hk _ ih => exact .obj hk ih

theorem sibs_var {hs : List ι} {i : ι} : ¬ Sibs hs (.var i) := by
  intro h; cases h

theorem sibs_sc {hs : List ι} {c : Scalar} : ¬ Sibs hs (.sc c) := by
  intro h; cases h

theorem sub2_of_ne {α : Type} {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b →
    List.Sublist [a, b] l ∨ List.Sublist [b, a] l
  | [], ha, _, _ => by simp at ha
  | c :: t, ha, hb, hne => by
    rcases List.mem_cons.mp ha with rfl | ha1
    · rcases List.mem_cons.mp hb with rfl | hb1
      · exact absurd rfl hne
      · exact .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hb1))
    · rcases List.mem_cons.mp hb with rfl | hb1
      · exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr ha1))
      · rcases sub2_of_ne ha1 hb1 hne with h | h
        · exact .inl (h.cons _)
        · exact .inr (h.cons _)

theorem lca_arr_two {i : ι} {xs : List (JVal ι)} {e e' : JVal ι} (he : e ∈ xs) (he' : e' ∈ xs)
    (hne : e ≠ e') (o : Occ i e) (o' : Occ i e') : Lca i i .arrR (.arr xs) := by
  rcases sub2_of_ne he he' hne with h | h
  · exact .arrH h o o'
  · exact .arrH h o' o

theorem sibs_extend {x y : ι} {rest : List ι} {C : JVal ι} (h1 : Sibs [x, y] C)
    (h2 : Sibs (y :: rest) C) (hlin : ∀ r, ¬ Lca y y r C) : Sibs (x :: y :: rest) C := by
  revert h2 hlin
  induction h1 with
  | @here xs hx =>
    intro h2 hlin
    cases h2 with
    | here hy =>
      refine .here ?_
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact hx _ (by simp)
      · exact hy h hh
    | @inArr _ e hm hs =>
      exfalso
      have hyv : JVal.var y ∈ xs := hx y (by simp)
      have o : Occ y e := sibs_occ hs (by simp)
      have hne : JVal.var y ≠ e := by
        rintro rfl; exact sibs_var hs
      exact hlin _ (lca_arr_two hyv hm hne .var o)
  | @inArr xs e hm hs ih =>
    intro h2 hlin
    cases h2 with
    | here hy =>
      exfalso
      have hyv : JVal.var y ∈ xs := hy y (by simp)
      have o : Occ y e := sibs_occ hs (by simp)
      have hne : e ≠ JVal.var y := by
        rintro rfl; exact sibs_var hs
      exact hlin _ (lca_arr_two hm hyv hne o .var)
    | @inArr _ e' hm' hs' =>
      by_cases hee : e = e'
      · subst hee
        exact .inArr hm (ih hs' (fun r hl => hlin r (.inArr hm hl)))
      · exfalso
        have o : Occ y e := sibs_occ hs (by simp)
        have o' : Occ y e' := sibs_occ hs' (by simp)
        exact hlin _ (lca_arr_two hm hm' hee o o')
  | @inObj f k e hk hs ih =>
    intro h2 hlin
    cases h2 with
    | @inObj _ k' e' hk' hs' =>
      by_cases hkk : k = k'
      · subst hkk
        have : e = e' := by rw [hk] at hk'; exact Option.some.inj hk'
        subst this
        exact .inObj hk (ih hs' (fun r hl => hlin r (.inObj hk hl)))
      · exfalso
        have o : Occ y e := sibs_occ hs (by simp)
        have o' : Occ y e' := sibs_occ hs' (by simp)
        exact hlin _ (.objH hkk hk hk' o o')

/-- liste des trous de la plage -/
def win (g : Nat → ι) : Nat → Nat → List ι
  | _, 0 => []
  | a, m + 1 => g a :: win g (a + 1) m

theorem map_range_eq_win (g : Nat → ι) : ∀ (m a : Nat),
    (List.range m).map (fun d => g (a + d)) = win g a m
  | 0, a => by simp [win]
  | m + 1, a => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have ih := map_range_eq_win g m (a + 1)
    have : ((fun d => g (a + d)) ∘ Nat.succ) = fun d => g (a + 1 + d) := by
      funext d; simp [Function.comp]; congr 1; omega
    rw [this, ih]; simp [win]

theorem sibs_win {C : JVal ι} (g : Nat → ι) : ∀ (m a : Nat),
    (∀ b, a ≤ b → b < a + m + 2 → ∀ r, ¬ Lca (g b) (g b) r C) →
    (∀ b, a ≤ b → b + 1 < a + m + 2 → Sibs [g b, g (b + 1)] C) →
    Sibs (win g a (m + 2)) C
  | 0, a, _, hsib => by simpa [win] using hsib a (Nat.le_refl _) (by omega)
  | m + 1, a, hlin, hsib => by
    have ih := sibs_win (C := C) g m (a + 1)
      (fun b h1 h2 => hlin b (by omega) (by omega))
      (fun b h1 h2 => hsib b (by omega) (by omega))
    have h1 := hsib a (Nat.le_refl _) (by omega)
    exact sibs_extend (rest := win g (a + 2) (m + 1)) h1 (by simpa [win] using ih)
      (hlin (a + 1) (by omega) (by omega))

theorem pigeon : ∀ (m : Nat) (l : List Nat), l.length < m → ∃ c, c < m ∧ c ∉ l
  | 0, l, h => by omega
  | m + 1, l, h => by
    by_cases hm : m ∈ l
    · have hlen := List.length_erase_of_mem hm
      have hpos : 0 < l.length := List.length_pos_of_mem hm
      obtain ⟨c, hc, hcl⟩ := pigeon m (l.erase m) (by omega)
      refine ⟨c, by omega, fun hcl' => hcl ?_⟩
      exact (List.mem_erase_of_ne (by omega)).mpr hcl'
    · exact ⟨m, by omega, hm⟩

theorem leaf_ne_var {x : JVal ι} (h : Leaf x) (k : ι) : x ≠ .var k := by
  rintro rfl; cases h

theorem upd_ne {f : Key → Option (JVal ι)} {k a : Key} {o : Option (JVal ι)} (h : a ≠ k) :
    upd f k o a = f a := by simp [upd, h]

theorem upd_eq {f : Key → Option (JVal ι)} {k : Key} {o : Option (JVal ι)} :
    upd f k o k = o := by simp [upd]

/-! ### Opérations qui conservent les voisins -/

theorem fwd_addA {hs : List ι} {l₁ l₂ : List (JVal ι)} {x : JVal ι}
    (h : Sibs hs (.arr (l₁ ++ l₂))) : Sibs hs (.arr (l₁ ++ x :: l₂)) := by
  cases h with
  | here hh => exact .here fun k hk => (sub_insert l₁ l₂ x).subset (hh k hk)
  | inArr hm hs => exact .inArr ((sub_insert l₁ l₂ x).subset hm) hs

theorem inv_addA {hs : List ι} {p : ι} (hp : p ∈ hs) {l₁ l₂ : List (JVal ι)} {x : JVal ι}
    (hl : Leaf x) (h : Sibs hs (.arr (l₁ ++ x :: l₂))) : Sibs hs (.arr (l₁ ++ l₂)) := by
  cases h with
  | here hh =>
    refine .here fun k hk => ?_
    have := hh k hk
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact Or.inl h
    · exact absurd h.symm (leaf_ne_var hl k) 
    · exact Or.inr h
  | @inArr _ e hm hs =>
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact .inArr (by simp [hm]) hs
    · exact absurd (sibs_occ hs hp) (hl.not_occ p)
    · exact .inArr (by simp [hm]) hs

theorem fwd_addO {hs : List ι} {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι}
    (hk : f k = none) (h : Sibs hs (.obj f)) : Sibs hs (.obj (upd f k (some x))) := by
  cases h with
  | @inObj _ j e hj hs =>
    have hjk : j ≠ k := by rintro rfl; rw [hk] at hj; cases hj
    exact .inObj (by rw [upd_ne hjk]; exact hj) hs

theorem inv_addO {hs : List ι} {p : ι} (hp : p ∈ hs) {f : Key → Option (JVal ι)} {k : Key}
    {x : JVal ι} (hl : Leaf x) (h : Sibs hs (.obj (upd f k (some x)))) : Sibs hs (.obj f) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk : j = k
    · subst hjk
      rw [upd_eq] at hj
      have : x = e := Option.some.inj hj
      subst this
      exact absurd (sibs_occ hs hp) (hl.not_occ p)
    · rw [upd_ne hjk] at hj
      exact .inObj hj hs

theorem fwd_ren {hs : List ι} {f : Key → Option (JVal ι)} {k k' : Key} {x : JVal ι}
    (hk : f k = some x) (hk' : f k' = none) (h : Sibs hs (.obj f)) :
    Sibs hs (.obj (upd (upd f k none) k' (some x))) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk : j = k
    · subst hjk
      have : x = e := by rw [hk] at hj; exact Option.some.inj hj
      subst this
      exact .inObj (by rw [upd_eq]) hs
    · have hjk' : j ≠ k' := by rintro rfl; rw [hk'] at hj; cases hj
      refine Sibs.inObj (k := j) ?_ hs
      rw [upd_ne hjk', upd_ne hjk]; exact hj

theorem inv_ren {hs : List ι} {f : Key → Option (JVal ι)} {k k' : Key} {x : JVal ι}
    (hk : f k = some x) (h : Sibs hs (.obj (upd (upd f k none) k' (some x)))) :
    Sibs hs (.obj f) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk' : j = k'
    · subst hjk'
      rw [upd_eq] at hj
      have : x = e := Option.some.inj hj
      subst this
      exact .inObj hk hs
    · rw [upd_ne hjk'] at hj
      have hjk : j ≠ k := by rintro rfl; rw [upd_eq] at hj; cases hj
      rw [upd_ne hjk] at hj
      exact .inObj hj hs

theorem fwd_wrapA {hs : List ι} {x : JVal ι} (h : Sibs hs x) : Sibs hs (.arr [x]) :=
  .inArr (by simp) h

theorem inv_wrapA {p q : ι} (hpq : p ≠ q) {x : JVal ι} (h : Sibs [p, q] (.arr [x])) :
    Sibs [p, q] x := by
  cases h with
  | here hh =>
    have h1 := hh p (by simp)
    have h2 := hh q (by simp)
    simp only [List.mem_singleton] at h1 h2
    exact absurd (JVal.var.inj (h1.trans h2.symm)) hpq
  | @inArr _ e hm hs =>
    simp only [List.mem_singleton] at hm
    subst hm; exact hs

theorem fwd_wrapO {hs : List ι} {k : Key} {x : JVal ι} (h : Sibs hs x) :
    Sibs hs (.obj (single k x)) :=
  .inObj (k := k) (by simp [single]) h

theorem inv_wrapO {hs : List ι} {k : Key} {x : JVal ι} (h : Sibs hs (.obj (single k x))) :
    Sibs hs x := by
  cases h with
  | @inObj _ j e hj hs =>
    simp only [single] at hj
    split at hj
    · have : x = e := Option.some.inj hj
      subst this; exact hs
    · cases hj

theorem fwd_grpO {hs : List ι} {f : Key → Option (JVal ι)} {q : Key → Bool} {k : Key}
    (hk : q k = true ∨ f k = none) (h : Sibs hs (.obj f)) : Sibs hs (.obj (group f q k)) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk : j = k
    · subst hjk
      have hq : q j = true := by
        rcases hk with hk | hk
        · exact hk
        · rw [hk] at hj; cases hj
      refine Sibs.inObj (k := j) (x := JVal.obj fun y => if q y = true then f y else none) (by simp [group]) (.inObj (k := j) ?_ hs)
      simp [hq, hj]
    · by_cases hq : q j = true
      · refine Sibs.inObj (k := k) (x := JVal.obj fun y => if q y = true then f y else none) (by simp [group]) (.inObj (k := j) ?_ hs)
        simp [hq, hj]
      · refine Sibs.inObj (k := j) ?_ hs
        simp [group, hjk, hq, hj]

theorem inv_grpO {hs : List ι} {f : Key → Option (JVal ι)} {q : Key → Bool} {k : Key}
    (h : Sibs hs (.obj (group f q k))) : Sibs hs (.obj f) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk : j = k
    · subst hjk
      simp only [group, ite_true] at hj
      have : JVal.obj (fun y => if q y = true then f y else none) = e := Option.some.inj hj
      subst this
      cases hs with
      | @inObj _ y e' hy hs' =>
        by_cases hq : q y = true
        · simp only [hq, ite_true] at hy
          exact .inObj hy hs'
        · simp [hq] at hy
    · by_cases hq : q j = true
      · simp [group, hjk, hq] at hj
      · simp [group, hjk, hq] at hj
        exact .inObj hj hs

theorem inv_grpA {hs : List ι} {l₁ seg l₂ : List (JVal ι)}
    (h : Sibs hs (.arr (l₁ ++ .arr seg :: l₂))) : Sibs hs (.arr (l₁ ++ seg ++ l₂)) := by
  cases h with
  | here hh =>
    refine .here fun k hk => ?_
    have := hh k hk
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact Or.inl (Or.inl h)
    · exact absurd h (by simp)
    · exact Or.inr h
  | @inArr _ e hm hs =>
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact .inArr (by simp [hm]) hs
    · cases hs with
      | here hh =>
        refine .here fun k hk => ?_
        have := hh k hk
        simp only [List.mem_append]
        exact Or.inl (Or.inr this)
      | @inArr _ e' hm' hs' =>
        exact .inArr (by simp [hm']) hs'
    · exact .inArr (by simp [hm]) hs

theorem inArr_pres {p q : ι} {l₁ l₂ : List (JVal ι)} {x y : JVal ι}
    (hp : x ≠ .var p) (hq : x ≠ .var q) (hxy : Sibs [p, q] x → Sibs [p, q] y)
    (h : Sibs [p, q] (.arr (l₁ ++ x :: l₂))) : Sibs [p, q] (.arr (l₁ ++ y :: l₂)) := by
  cases h with
  | here hh =>
    refine .here fun k hk => ?_
    have := hh k hk
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact Or.inl h
    · exfalso
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hp h.symm
      · have := List.mem_singleton.mp hk
        subst this
        exact hq h.symm
    · exact Or.inr (Or.inr h)
  | @inArr _ e hm hs =>
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact .inArr (by simp [hm]) hs
    · exact .inArr (by simp) (hxy hs)
    · exact .inArr (by simp [hm]) hs

theorem inObj_pres {hs : List ι} {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι}
    (hk : f k = some x) (hxy : Sibs hs x → Sibs hs y) (h : Sibs hs (.obj f)) :
    Sibs hs (.obj (upd f k (some y))) := by
  cases h with
  | @inObj _ j e hj hs =>
    by_cases hjk : j = k
    · subst hjk
      have : x = e := by rw [hk] at hj; exact Option.some.inj hj
      subst this
      exact Sibs.inObj (k := j) (by rw [upd_eq]) (hxy hs)
    · exact Sibs.inObj (k := j) (by rw [upd_ne hjk]; exact hj) hs

theorem grpA_cases {p q : ι} {l₁ seg l₂ : List (JVal ι)}
    (h : Sibs [p, q] (.arr (l₁ ++ seg ++ l₂))) :
    Sibs [p, q] (.arr (l₁ ++ .arr seg :: l₂)) ∨ (JVal.var p ∈ seg ∧ JVal.var q ∈ l₁) ∨
      (JVal.var p ∈ seg ∧ JVal.var q ∈ l₂) ∨ (JVal.var p ∈ l₁ ∧ JVal.var q ∈ seg) ∨
      (JVal.var p ∈ l₂ ∧ JVal.var q ∈ seg) := by
  have mem_out : ∀ z, (z ∈ l₁ ∨ z ∈ l₂) → z ∈ l₁ ++ JVal.arr seg :: l₂ := by
    intro z hz
    simp only [List.mem_append, List.mem_cons]
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  cases h with
  | here hh =>
    have hp := hh p (by simp)
    have hq := hh q (by simp)
    simp only [List.mem_append] at hp hq
    have out : (JVal.var p ∈ l₁ ∨ JVal.var p ∈ l₂) → (JVal.var q ∈ l₁ ∨ JVal.var q ∈ l₂) →
        Sibs [p, q] (.arr (l₁ ++ .arr seg :: l₂)) := by
      intro hp' hq'
      refine .here fun k hk => ?_
      rcases List.mem_cons.mp hk with rfl | hk
      · exact mem_out _ hp'
      · have := List.mem_singleton.mp hk
        subst this
        exact mem_out _ hq'
    have inn : JVal.var p ∈ seg → JVal.var q ∈ seg →
        Sibs [p, q] (.arr (l₁ ++ .arr seg :: l₂)) := by
      intro hp' hq'
      refine Sibs.inArr (x := .arr seg) (by simp) (.here fun k hk => ?_)
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hp'
      · have := List.mem_singleton.mp hk
        subst this
        exact hq'
    rcases hp with (hp | hp) | hp <;> rcases hq with (hq | hq) | hq
    · exact .inl (out (.inl hp) (.inl hq))
    · exact .inr (.inr (.inr (.inl ⟨hp, hq⟩)))
    · exact .inl (out (.inl hp) (.inr hq))
    · exact .inr (.inl ⟨hp, hq⟩)
    · exact .inl (inn hp hq)
    · exact .inr (.inr (.inl ⟨hp, hq⟩))
    · exact .inl (out (.inr hp) (.inl hq))
    · exact .inr (.inr (.inr (.inr ⟨hp, hq⟩)))
    · exact .inl (out (.inr hp) (.inr hq))
  | @inArr _ e hm hs =>
    simp only [List.mem_append] at hm
    refine .inl ?_
    rcases hm with (hm | hm) | hm
    · exact .inArr (by simp [hm]) hs
    · exact .inArr (by simp) (.inArr hm hs)
    · exact .inArr (by simp [hm]) hs

theorem sub_l1_seg {x y : JVal ι} {l₁ seg l₂ : List (JVal ι)} (hx : x ∈ l₁) (hy : y ∈ seg) :
    List.Sublist [x, y] (l₁ ++ seg ++ l₂) :=
  List.sublist_append_of_sublist_left (sub2_of_mem hx hy)

theorem sub_l1_l2 {x y : JVal ι} {l₁ seg l₂ : List (JVal ι)} (hx : x ∈ l₁) (hy : y ∈ l₂) :
    List.Sublist [x, y] (l₁ ++ seg ++ l₂) :=
  sub2_of_mem (List.mem_append_left _ hx) hy

theorem sub_seg_l2 {x y : JVal ι} {l₁ seg l₂ : List (JVal ι)} (hx : x ∈ seg) (hy : y ∈ l₂) :
    List.Sublist [x, y] (l₁ ++ seg ++ l₂) :=
  sub2_of_mem (List.mem_append_right _ hx) hy

theorem uniq_aux {g : Nat → ι} {G : Nat → Prop} {u : JVal ι}
    (hlin : ∀ a, G a → ∀ r, ¬ Lca (g a) (g a) r u)
    (hord : ∀ a b, G a → G b → a < b → ¬ Lca (g b) (g a) .arrR u)
    {a b : Nat} (ha' : G (a + 1)) (hb : G b) (hab : a < b) (hl : Lca (g b) (g (a + 1)) .arrR u) :
    False := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hab) with h | h
  · exact hord (a + 1) b ha' hb h hl
  · subst h; exact hlin (a + 1) ha' .arrR hl

theorem atMost_two {B B1 B2 : Nat → Prop} (hB : ∀ a, B a → B1 a ∨ B2 a)
    (h1 : ∀ a b, B1 a → B1 b → a = b) (h2 : ∀ a b, B2 a → B2 b → a = b) :
    ∃ l : List Nat, l.length ≤ 2 ∧ ∀ a, B a → a ∈ l := by
  classical
  have one : ∀ {B' : Nat → Prop}, (∀ a b, B' a → B' b → a = b) →
      ∃ l : List Nat, l.length ≤ 1 ∧ ∀ a, B' a → a ∈ l := by
    intro B' h
    by_cases hb : ∃ a, B' a
    · obtain ⟨a, ha⟩ := hb
      exact ⟨[a], by simp, fun b hb => by simp [h b a hb ha]⟩
    · exact ⟨[], by simp, fun b hb' => absurd ⟨b, hb'⟩ hb⟩
  obtain ⟨l1, hl1, hc1⟩ := one h1
  obtain ⟨l2, hl2, hc2⟩ := one h2
  refine ⟨l1 ++ l2, by simp; omega, fun a ha => ?_⟩
  rcases hB a ha with h | h
  · exact List.mem_append_left _ (hc1 a h)
  · exact List.mem_append_right _ (hc2 a h)

theorem bound_two {G : Nat → Prop} {Pu Pv B1 B2 : Nat → Prop}
    (hB : ∀ a, G a → G (a + 1) → Pu a → ¬ Pv a → B1 a ∨ B2 a)
    (h1 : ∀ a b, B1 a → B1 b → a = b) (h2 : ∀ a b, B2 a → B2 b → a = b) :
    ∃ l : List Nat, l.length ≤ 2 ∧ ∀ a, G a → G (a + 1) → a ∉ l → Pu a → Pv a := by
  classical
  obtain ⟨l, hl, hc⟩ := atMost_two (B := fun a => G a ∧ G (a + 1) ∧ Pu a ∧ ¬ Pv a)
    (B1 := B1) (B2 := B2) (fun a ⟨ha, ha', hu, hv⟩ => hB a ha ha' hu hv) h1 h2
  refine ⟨l, hl, fun a ha ha' hal hu => ?_⟩
  refine Classical.byContradiction fun hv => ?_
  exact hal (hc a ⟨ha, ha', hu, hv⟩)

theorem step_sibs (g : Nat → ι) (G : Nat → Prop)
    (hinj : ∀ a b, G a → G b → g a = g b → a = b) {u v : JVal ι} (hst : Step u v) :
    (∀ a, G a → ∀ r, ¬ Lca (g a) (g a) r u) →
    (∀ a b, G a → G b → a < b → ¬ Lca (g b) (g a) .arrR u) →
    ∃ bad : List Nat, bad.length ≤ 2 ∧ ∀ a, G a → G (a + 1) → a ∉ bad →
      Sibs [g a, g (a + 1)] u → Sibs [g a, g (a + 1)] v := by
  have hne : ∀ a, G a → G (a + 1) → g a ≠ g (a + 1) := fun a ha ha' h => by
    have := hinj _ _ ha ha' h; omega
  induction hst with
  | op h =>
    intro hlin hord
    cases h with
    | chg _ => exact ⟨[], by simp, fun a _ _ _ hs => (sibs_sc hs).elim⟩
    | addA hl => exact ⟨[], by simp, fun a _ _ _ hs => fwd_addA hs⟩
    | addO hk hl => exact ⟨[], by simp, fun a _ _ _ hs => fwd_addO hk hs⟩
    | ren hk hk' => exact ⟨[], by simp, fun a _ _ _ hs => fwd_ren hk hk' hs⟩
    | wrapA x => exact ⟨[], by simp, fun a _ _ _ hs => fwd_wrapA hs⟩
    | wrapO k x => exact ⟨[], by simp, fun a _ _ _ hs => fwd_wrapO hs⟩
    | grpO q k hk => exact ⟨[], by simp, fun a _ _ _ hs => fwd_grpO hk hs⟩
    | grpA l₁ seg l₂ =>
      refine bound_two (G := G)
        (Pu := fun a => Sibs [g a, g (a + 1)] (.arr (l₁ ++ seg ++ l₂)))
        (Pv := fun a => Sibs [g a, g (a + 1)] (.arr (l₁ ++ .arr seg :: l₂)))
        (B1 := fun a => G a ∧ G (a + 1) ∧ JVal.var (g a) ∈ seg ∧ JVal.var (g (a + 1)) ∈ l₂)
        (B2 := fun a => G a ∧ G (a + 1) ∧ JVal.var (g a) ∈ l₁ ∧ JVal.var (g (a + 1)) ∈ seg)
        ?_ ?_ ?_
      · intro a ha ha' hs hv
        rcases grpA_cases hs with h | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact absurd h hv
        · exact (hord a (a + 1) ha ha' (Nat.lt_succ_self a)
            (.arrH (sub_l1_seg hq hp) .var .var)).elim
        · exact Or.inl ⟨ha, ha', hp, hq⟩
        · exact Or.inr ⟨ha, ha', hp, hq⟩
        · exact (hord a (a + 1) ha ha' (Nat.lt_succ_self a)
            (.arrH (sub_seg_l2 hq hp) .var .var)).elim
      · rintro a b ⟨ha, ha', hpa, hqa⟩ ⟨hb, hb', hpb, hqb⟩
        refine Classical.byContradiction fun hne' => ?_
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · exact uniq_aux hlin hord ha' hb h (.arrH (sub_seg_l2 hpb hqa) .var .var)
        · exact uniq_aux hlin hord hb' ha h (.arrH (sub_seg_l2 hpa hqb) .var .var)
      · rintro a b ⟨ha, ha', hpa, hqa⟩ ⟨hb, hb', hpb, hqb⟩
        refine Classical.byContradiction fun hne' => ?_
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · exact uniq_aux hlin hord ha' hb h (.arrH (sub_l1_seg hpb hqa) .var .var)
        · exact uniq_aux hlin hord hb' ha h (.arrH (sub_l1_seg hpa hqb) .var .var)
  | inv h =>
    intro hlin hord
    cases h with
    | chg _ => exact ⟨[], by simp, fun a _ _ _ hs => (sibs_sc hs).elim⟩
    | addA hl => exact ⟨[], by simp, fun a _ _ _ hs => inv_addA (p := g a) (by simp) hl hs⟩
    | addO hk hl => exact ⟨[], by simp, fun a _ _ _ hs => inv_addO (p := g a) (by simp) hl hs⟩
    | ren hk hk' => exact ⟨[], by simp, fun a _ _ _ hs => inv_ren hk hs⟩
    | wrapA x => exact ⟨[], by simp, fun a ha ha' _ hs => inv_wrapA (hne a ha ha') hs⟩
    | wrapO k x => exact ⟨[], by simp, fun a _ _ _ hs => inv_wrapO hs⟩
    | grpO q k hk => exact ⟨[], by simp, fun a _ _ _ hs => inv_grpO hs⟩
    | grpA l₁ seg l₂ => exact ⟨[], by simp, fun a _ _ _ hs => inv_grpA hs⟩
  | @inArr l₁ l₂ x y hst ih =>
    intro hlin hord
    by_cases hx : ∃ i, x = .var i
    · obtain ⟨i, rfl⟩ := hx
      refine bound_two (G := G)
        (Pu := fun a => Sibs [g a, g (a + 1)] (.arr (l₁ ++ .var i :: l₂)))
        (Pv := fun a => Sibs [g a, g (a + 1)] (.arr (l₁ ++ y :: l₂)))
        (B1 := fun a => G a ∧ G (a + 1) ∧ g a = i)
        (B2 := fun a => G a ∧ G (a + 1) ∧ g (a + 1) = i) ?_ ?_ ?_
      · intro a ha ha' hs hv
        by_cases h1 : g a = i
        · exact Or.inl ⟨ha, ha', h1⟩
        by_cases h2 : g (a + 1) = i
        · exact Or.inr ⟨ha, ha', h2⟩
        exact (hv (inArr_pres (fun h => h1 (JVal.var.inj h).symm)
          (fun h => h2 (JVal.var.inj h).symm) (fun hs' => (sibs_var hs').elim) hs)).elim
      · rintro a b ⟨ha, ha', h1⟩ ⟨hb, hb', h2⟩
        exact hinj a b ha hb (h1.trans h2.symm)
      · rintro a b ⟨ha, ha', h1⟩ ⟨hb, hb', h2⟩
        have := hinj _ _ ha' hb' (h1.trans h2.symm)
        omega
    · obtain ⟨bad, hl, hb⟩ := ih
        (fun a ha r hl => hlin a ha r (.inArr (by simp) hl))
        (fun a b ha hb hab hl => hord a b ha hb hab (.inArr (by simp) hl))
      exact ⟨bad, hl, fun a ha ha' hab hs =>
        inArr_pres (fun h => hx ⟨_, h⟩) (fun h => hx ⟨_, h⟩) (hb a ha ha' hab) hs⟩
  | @inObj f k x y hk hst ih =>
    intro hlin hord
    obtain ⟨bad, hl, hb⟩ := ih
      (fun a ha r hl => hlin a ha r (.inObj hk hl))
      (fun a b ha hb hab hl => hord a b ha hb hab (.inObj hk hl))
    exact ⟨bad, hl, fun a ha ha' hab hs => inObj_pres hk (hb a ha ha' hab) hs⟩

/-- Plusieurs étapes : la liste de départ `bad₀` est étendue de `2` indices par opération. -/
theorem steps_sibs (g : Nat → ι) (G : Nat → Prop)
    (hinj : ∀ a b, G a → G b → g a = g b → a = b) {n : Nat} {u w : JVal ι} (hs : Steps n u w) :
    ∀ (bad₀ : List Nat),
    (∀ a, G a → ∀ r, ¬ Lca (g a) (g a) r u) →
    (∀ a b, G a → G b → a < b → ¬ Lca (g b) (g a) .arrR u) →
    (∀ a, G a → G (a + 1) → a ∉ bad₀ → Sibs [g a, g (a + 1)] u) →
    ∃ bad : List Nat, bad.length ≤ bad₀.length + 2 * n ∧
      ∀ a, G a → G (a + 1) → a ∉ bad → Sibs [g a, g (a + 1)] w := by
  induction hs with
  | refl u => intro bad₀ _ _ hsib; exact ⟨bad₀, by simp, hsib⟩
  | @cons n u v w s _ ih =>
    intro bad₀ hlin hord hsib
    obtain ⟨b₁, hb₁, hp⟩ := step_sibs g G hinj s hlin hord
    obtain ⟨bad, hl, hb⟩ := ih (bad₀ ++ b₁)
      (fun a ha r hl => hlin a ha r ((s.lca _ _ r).mpr hl))
      (fun a b ha hb hab hl => hord a b ha hb hab ((s.lca _ _ .arrR).mpr hl))
      (fun a ha ha' hn => by
        simp only [List.mem_append, not_or] at hn
        exact hp a ha ha' hn.2 (hsib a ha ha' hn.1))
    refine ⟨bad, ?_, hb⟩
    simp only [List.length_append] at hl
    omega

end SiblingsAux

/-- Les trous `g a`, pour `a` dans `G`, sont rangés dans l'ordre de leurs indices et deux voisins sont
éléments d'un même tableau. Après `n` opérations, tous les voisins le sont encore, sauf ceux d'une
liste d'au plus `2 * n` indices. -/
theorem sib_run {ι : Type} {n : Nat} {C₀ C' : JVal ι} (hs : Steps n C₀ C')
    (g : Nat → ι) (G : Nat → Prop)
    (hlin : ∀ a, G a → ∀ r, ¬ Lca (g a) (g a) r C₀)
    (hord : ∀ a b, G a → G b → a < b →
      Lca (g a) (g b) .arrR C₀ ∧ ¬ Lca (g b) (g a) .arrR C₀)
    (hsib : ∀ a, G a → G (a + 1) → Sibs [g a, g (a + 1)] C₀) :
    ∃ bad : List Nat, bad.length ≤ 2 * n ∧
      ∀ a, G a → G (a + 1) → a ∉ bad → Sibs [g a, g (a + 1)] C' := by
  have hinj : ∀ a b, G a → G b → g a = g b → a = b := by
    intro a b ha hb h
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · have := (hord a b ha hb hab).1
      rw [← h] at this
      exact hlin a ha _ this
    · have := (hord b a hb ha hab).1
      rw [h] at this
      exact hlin b hb _ this
  obtain ⟨bad, hl, hb⟩ := SiblingsAux.steps_sibs g G hinj hs [] hlin
    (fun a b ha hb hab => (hord a b ha hb hab).2) (fun a ha ha' _ => hsib a ha ha')
  exact ⟨bad, by simpa using hl, hb⟩


theorem sibs_window {ι : Type} {C : JVal ι} (g : Nat → ι) (a₀ ℓ : Nat) (hℓ : 2 ≤ ℓ)
    (hlin : ∀ a, a₀ ≤ a → a < a₀ + ℓ → ∀ r, ¬ Lca (g a) (g a) r C)
    (hsib : ∀ a, a₀ ≤ a → a + 1 < a₀ + ℓ → Sibs [g a, g (a + 1)] C) :
    Sibs ((List.range ℓ).map (fun d => g (a₀ + d))) C := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [SiblingsAux.map_range_eq_win]
  exact SiblingsAux.sibs_win g m a₀ (fun b h1 h2 => hlin b h1 (by omega))
    (fun b h1 h2 => hsib b h1 (by omega))

theorem clean_window (bad : List Nat) (ℓ L : Nat) (_hℓ : 1 ≤ ℓ) (hL : (bad.length + 1) * ℓ ≤ L) :
    ∃ a₀, a₀ + ℓ ≤ L ∧ ∀ a, a₀ ≤ a → a < a₀ + ℓ → a ∉ bad := by
  obtain ⟨c, hc, hcl⟩ := SiblingsAux.pigeon (bad.length + 1) (bad.map (· / ℓ)) (by simp)
  refine ⟨c * ℓ, ?_, fun a h1 h2 ha => hcl ?_⟩
  · calc c * ℓ + ℓ = (c + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (bad.length + 1) * ℓ := Nat.mul_le_mul_right _ hc
      _ ≤ L := hL
  · refine List.mem_map.mpr ⟨a, ha, ?_⟩
    apply Nat.div_eq_of_lt_le
    · exact h1
    · calc a < c * ℓ + ℓ := h2
        _ = (c + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]

end Finitude
