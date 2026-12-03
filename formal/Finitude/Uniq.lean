/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Unicité de la forme normale : deux formes normales qui ont les mêmes trous et les mêmes relations
entre trous sont égales à l'ordre près des enfants des objets.
-/
import Finitude.Shape

namespace Finitude

variable {ι : Type}

/-! ### Trous d'une liste de formes -/

theorem holesL_cons (c : Sh ι) (cs : List (Sh ι)) : Sh.holesL (c :: cs) = c.holes ++ Sh.holesL cs := rfl

theorem holesL_append (l₁ l₂ : List (Sh ι)) :
    Sh.holesL (l₁ ++ l₂) = Sh.holesL l₁ ++ Sh.holesL l₂ := by
  induction l₁ with
  | nil => rfl
  | cons c l ih => simp [holesL_cons, ih]

theorem mem_holesL {i : ι} {cs : List (Sh ι)} :
    i ∈ Sh.holesL cs ↔ ∃ c ∈ cs, i ∈ c.holes := by
  induction cs with
  | nil => simp [Sh.holesL]
  | cons c cs ih => simp [holesL_cons, ih]

theorem holes_sub {c : Sh ι} {cs : List (Sh ι)} (h : c ∈ cs) :
    List.Sublist c.holes (Sh.holesL cs) := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem holes_sub2 {x y : Sh ι} {cs : List (Sh ι)} (h : List.Sublist [x, y] cs) :
    List.Sublist (x.holes ++ y.holes) (Sh.holesL cs) := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    rcases List.sublist_cons_iff.mp h with h | ⟨r, he, hr⟩
    · exact (ih h).trans (List.sublist_append_right _ _)
    · simp at he
      obtain ⟨rfl, rfl⟩ := he
      have hy : y ∈ cs := List.singleton_sublist.mp hr
      exact (holes_sub hy).append_left _

/-- Un trou d'une liste sans doublon appartient à un seul élément. -/
theorem owner {cs : List (Sh ι)} (hn : (Sh.holesL cs).Nodup) {x y : Sh ι} {i : ι}
    (hx : x ∈ cs) (hy : y ∈ cs) (hix : i ∈ x.holes) (hiy : i ∈ y.holes) : x = y := by
  induction cs with
  | nil => simp at hx
  | cons a cs ih =>
    rw [holesL_cons, List.nodup_append] at hn
    obtain ⟨_, hn2, hd⟩ := hn
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'
      exact absurd rfl (hd i hix i (mem_holesL.mpr ⟨y, hy', hiy⟩))
    · subst hy'
      exact absurd rfl (hd i hiy i (mem_holesL.mpr ⟨x, hx', hix⟩))
    · exact ih hn2 hx' hy'

/-- Deux éléments à des positions différentes ont des trous disjoints. -/
theorem disj {cs : List (Sh ι)} (hn : (Sh.holesL cs).Nodup) {x y : Sh ι} {i : ι}
    (h : List.Sublist [x, y] cs) (hi : i ∈ x.holes) : i ∉ y.holes := by
  intro hj
  have := (holes_sub2 h).nodup hn
  rw [List.nodup_append] at this
  exact this.2.2 i hi i hj rfl

theorem sub2_total {x y : Sh ι} {cs : List (Sh ι)} (hx : x ∈ cs) (hy : y ∈ cs) (hne : x ≠ y) :
    List.Sublist [x, y] cs ∨ List.Sublist [y, x] cs := by
  induction cs with
  | nil => simp at hx
  | cons a cs ih =>
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hne
    · subst hx'
      exact .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy'))
    · subst hy'
      exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hx'))
    · rcases ih hx' hy' with h | h
      · exact .inl (h.cons _)
      · exact .inr (h.cons _)

theorem antisym_list {α : Type} {l : List α} (hn : l.Nodup) {a b : α}
    (h₁ : List.Sublist [a, b] l) (h₂ : List.Sublist [b, a] l) : False := by
  induction l with
  | nil => simp at h₁
  | cons z t ih =>
    rw [List.nodup_cons] at hn
    rcases List.sublist_cons_iff.mp h₁ with g₁ | ⟨r, he, hr⟩ <;>
    rcases List.sublist_cons_iff.mp h₂ with g₂ | ⟨r', he', hr'⟩
    · exact ih hn.2 g₁ g₂
    · simp at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact hn.1 (g₁.subset (by simp))
    · simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact hn.1 (g₂.subset (by simp))
    · simp at he he'
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h1, rfl⟩ := he'
      have := List.singleton_sublist.mp hr
      simp_all

theorem antisym_holes {cs : List (Sh ι)} (hn : (Sh.holesL cs).Nodup) {x y : Sh ι} {i j : ι}
    (h₁ : List.Sublist [x, y] cs) (h₂ : List.Sublist [y, x] cs) (hi : i ∈ x.holes)
    (hj : j ∈ y.holes) : False :=
  antisym_list hn ((sub2_of_mem hi hj).trans (holes_sub2 h₁))
    ((sub2_of_mem hj hi).trans (holes_sub2 h₂))


/-! ### Conteneur de nature `k` -/

/-- Le conteneur de nature `k` (tableau pour `arrR`, objet pour `objR`) sur une liste d'enfants. -/
def Sh.mk : Rel → List (Sh ι) → Sh ι
  | .arrR, cs => .arr cs
  | .objR, cs => .obj cs

/-- La forme est un conteneur de nature `k`. -/
def Sh.isK : Rel → Sh ι → Bool
  | .arrR, c => c.isArr
  | .objR, c => c.isObj

/-- La nature opposée. -/
def Rel.opp : Rel → Rel
  | .arrR => .objR
  | .objR => .arrR

theorem Rel.opp_ne (k : Rel) : k.opp ≠ k := by cases k <;> decide

theorem Sh.holes_mk (k : Rel) (cs : List (Sh ι)) : (Sh.mk k cs).holes = Sh.holesL cs := by
  cases k <;> rfl

/-- Deux enfants `x` et `y` d'un conteneur de nature `k` : dans cet ordre pour un tableau, dans un
ordre quelconque pour un objet. -/
def Pos (k : Rel) (x y : Sh ι) (cs : List (Sh ι)) : Prop :=
  List.Sublist [x, y] cs ∨ (k = .objR ∧ List.Sublist [y, x] cs)

theorem Pos.sub {k : Rel} {x y : Sh ι} {cs : List (Sh ι)} (h : Pos k x y cs) :
    List.Sublist [x, y] cs ∨ List.Sublist [y, x] cs :=
  h.imp id (fun h => h.2)

theorem Pos.mem {k : Rel} {x y : Sh ι} {cs : List (Sh ι)} (h : Pos k x y cs) :
    x ∈ cs ∧ y ∈ cs := by
  rcases h.sub with h | h
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩

theorem Pos.ins {k : Rel} {x y c : Sh ι} {l₁ l₂ : List (Sh ι)} (h : Pos k x y (l₁ ++ l₂)) :
    Pos k x y (l₁ ++ c :: l₂) :=
  h.imp (fun h => h.trans (sub_insert _ _ _)) (fun h => ⟨h.1, h.2.trans (sub_insert _ _ _)⟩)

theorem Pos.rm {k : Rel} {x y c : Sh ι} {l₁ l₂ : List (Sh ι)} (h : Pos k x y (l₁ ++ c :: l₂))
    (hx : x ≠ c) (hy : y ≠ c) : Pos k x y (l₁ ++ l₂) := by
  rcases h with h | ⟨hk, h⟩
  · rcases sub2_cases h with h | ⟨e, _⟩ | ⟨e, _⟩
    · exact .inl h
    · exact absurd e hx
    · exact absurd e hy
  · rcases sub2_cases h with h | ⟨e, _⟩ | ⟨e, _⟩
    · exact .inr ⟨hk, h⟩
    · exact absurd e hy
    · exact absurd e hx

theorem LcaS.mem {i j : ι} {r : Rel} {s : Sh ι} (h : LcaS i j r s) :
    i ∈ s.holes ∧ j ∈ s.holes := by
  induction h with
  | arrH hs hi hj =>
    exact ⟨mem_holesL.mpr ⟨_, hs.subset (by simp), hi⟩, mem_holesL.mpr ⟨_, hs.subset (by simp), hj⟩⟩
  | objH hs hi hj =>
    rcases hs with hs | hs
    · exact ⟨mem_holesL.mpr ⟨_, hs.subset (by simp), hi⟩,
        mem_holesL.mpr ⟨_, hs.subset (by simp), hj⟩⟩
    · exact ⟨mem_holesL.mpr ⟨_, hs.subset (by simp), hi⟩,
        mem_holesL.mpr ⟨_, hs.subset (by simp), hj⟩⟩
  | inArr hx _ ih => exact ⟨mem_holesL.mpr ⟨_, hx, ih.1⟩, mem_holesL.mpr ⟨_, hx, ih.2⟩⟩
  | inObj hx _ ih => exact ⟨mem_holesL.mpr ⟨_, hx, ih.1⟩, mem_holesL.mpr ⟨_, hx, ih.2⟩⟩

theorem LcaS.top {k : Rel} {cs : List (Sh ι)} {x y : Sh ι} {i j : ι} (h : Pos k x y cs)
    (hi : i ∈ x.holes) (hj : j ∈ y.holes) : LcaS i j k (Sh.mk k cs) := by
  cases k
  · exact .objH (h.sub) hi hj
  · exact .arrH (h.resolve_right (fun h => nomatch h.1)) hi hj

theorem LcaS.up {k : Rel} {cs : List (Sh ι)} {x : Sh ι} {i j : ι} {r : Rel} (hx : x ∈ cs)
    (h : LcaS i j r x) : LcaS i j r (Sh.mk k cs) := by
  cases k
  · exact .inObj hx h
  · exact .inArr hx h

theorem LcaS.mk_inv {k : Rel} {cs : List (Sh ι)} {i j : ι} {r : Rel}
    (h : LcaS i j r (Sh.mk k cs)) :
    (r = k ∧ ∃ x y, Pos k x y cs ∧ i ∈ x.holes ∧ j ∈ y.holes) ∨ ∃ x ∈ cs, LcaS i j r x := by
  cases k
  · change LcaS i j r (.obj cs) at h
    cases h with
    | objH hp hi hj => exact .inl ⟨rfl, _, _, hp.imp id (fun h => ⟨rfl, h⟩), hi, hj⟩
    | inObj hx hl => exact .inr ⟨_, hx, hl⟩
  · change LcaS i j r (.arr cs) at h
    cases h with
    | arrH hp hi hj => exact .inl ⟨rfl, _, _, .inl hp, hi, hj⟩
    | inArr hx hl => exact .inr ⟨_, hx, hl⟩

theorem mem_ins {x c : Sh ι} {l₁ l₂ : List (Sh ι)} (h : x ∈ l₁ ++ l₂) : x ∈ l₁ ++ c :: l₂ :=
  (sub_insert l₁ l₂ c).subset h

theorem mem_rm {x c : Sh ι} {l₁ l₂ : List (Sh ι)} (h : x ∈ l₁ ++ c :: l₂) (hne : x ≠ c) :
    x ∈ l₁ ++ l₂ := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h hne
    · exact List.mem_append_right _ h

theorem LcaS.ins {k : Rel} {l₁ l₂ : List (Sh ι)} {c : Sh ι} {i j : ι} {r : Rel}
    (h : LcaS i j r (Sh.mk k (l₁ ++ l₂))) : LcaS i j r (Sh.mk k (l₁ ++ c :: l₂)) := by
  rcases h.mk_inv with ⟨rfl, x, y, hp, hi, hj⟩ | ⟨x, hx, hl⟩
  · exact LcaS.top hp.ins hi hj
  · exact LcaS.up (mem_ins hx) hl

theorem LcaS.rst {k : Rel} {l₁ l₂ : List (Sh ι)} {c : Sh ι} {i j : ι} {r : Rel}
    (hi : i ∉ c.holes) (hj : j ∉ c.holes) (h : LcaS i j r (Sh.mk k (l₁ ++ c :: l₂))) :
    LcaS i j r (Sh.mk k (l₁ ++ l₂)) := by
  rcases h.mk_inv with ⟨rfl, x, y, hp, hix, hjy⟩ | ⟨x, hx, hl⟩
  · exact LcaS.top (hp.rm (fun e => hi (e ▸ hix)) (fun e => hj (e ▸ hjy))) hix hjy
  · have hxc : x ≠ c := fun e => hi (e ▸ hl.mem.1)
    exact LcaS.up (mem_rm hx hxc) hl

theorem LcaS.restrict {k : Rel} {cs : List (Sh ι)} {c : Sh ι} {i j : ι} {r : Rel}
    (hn : (Sh.holesL cs).Nodup) (hc : c ∈ cs) (hi : i ∈ c.holes) (hj : j ∈ c.holes)
    (h : LcaS i j r (Sh.mk k cs)) : LcaS i j r c := by
  rcases h.mk_inv with ⟨_, x, y, hp, hix, hjy⟩ | ⟨x, hx, hl⟩
  · obtain ⟨hxm, hym⟩ := hp.mem
    have e₁ := owner hn hxm hc hix hi
    have e₂ := owner hn hym hc hjy hj
    subst e₁
    subst e₂
    exfalso
    rcases hp.sub with h | h
    · exact disj hn h hix hi
    · exact disj hn h hjy hj
  · have := owner hn hx hc hl.mem.1 hi
    subst this
    exact hl

/-- Deux enfants distincts : leurs trous sont reliés par la nature du conteneur. -/
theorem LcaS.E {k : Rel} {cs : List (Sh ι)} {x y : Sh ι} {a b : ι} (hx : x ∈ cs) (hy : y ∈ cs)
    (hne : x ≠ y) (ha : a ∈ x.holes) (hb : b ∈ y.holes) :
    LcaS a b k (Sh.mk k cs) ∨ LcaS b a k (Sh.mk k cs) := by
  rcases sub2_total hx hy hne with h | h
  · exact .inl (LcaS.top (.inl h) ha hb)
  · exact .inr (LcaS.top (.inl h) hb ha)

/-- Deux trous dans deux enfants distincts d'un conteneur sans doublon ne sont reliés que par la
nature de ce conteneur, et, pour un tableau, dans l'ordre des enfants. -/
theorem LcaS.U {k : Rel} {cs : List (Sh ι)} {x y : Sh ι} {a b : ι} {r : Rel}
    (hn : (Sh.holesL cs).Nodup) (hx : x ∈ cs) (hy : y ∈ cs) (hne : x ≠ y) (ha : a ∈ x.holes)
    (hb : b ∈ y.holes) (h : LcaS a b r (Sh.mk k cs)) :
    r = k ∧ (k = .arrR → List.Sublist [x, y] cs) := by
  rcases h.mk_inv with ⟨hr, x', y', hp, ha', hb'⟩ | ⟨x', hx', hl⟩
  · obtain ⟨h1, h2⟩ := hp.mem
    have e₁ := owner hn h1 hx ha' ha
    have e₂ := owner hn h2 hy hb' hb
    subst e₁
    subst e₂
    refine ⟨hr, fun hk => ?_⟩
    rcases hp with hp | ⟨hk', _⟩
    · exact hp
    · rw [hk] at hk'
      cases hk'
  · exfalso
    obtain ⟨h1, h2⟩ := hl.mem
    exact hne ((owner hn hx hx' ha h1).trans (owner hn hx' hy h2 hb))

/-! ### Formes normales -/

theorem holes_ne_of {cs : List (Sh ι)} (hl : 2 ≤ cs.length) (h : ∀ c ∈ cs, ∃ i, i ∈ c.holes) :
    ∃ i, i ∈ Sh.holesL cs := by
  cases cs with
  | nil => simp at hl
  | cons c cs =>
    obtain ⟨i, hi⟩ := h c (by simp)
    exact ⟨i, mem_holesL.mpr ⟨c, by simp, hi⟩⟩

theorem Nrm.holes_ne {s : Sh ι} (h : Nrm s) : ∃ i, i ∈ s.holes := by
  induction h with
  | var i => exact ⟨i, by simp [Sh.holes]⟩
  | arr hl _ _ ih => exact holes_ne_of hl ih
  | obj hl _ _ ih => exact holes_ne_of hl ih

theorem Nrm.cases' {s : Sh ι} (h : Nrm s) :
    (∃ i, s = .var i) ∨ ∃ k cs, s = Sh.mk k cs ∧ 2 ≤ cs.length ∧ (∀ c ∈ cs, Nrm c) ∧
      (∀ c ∈ cs, c.isK k = false) := by
  cases h with
  | var i => exact .inl ⟨i, rfl⟩
  | arr hl hn hk => exact .inr ⟨.arrR, _, rfl, hl, hn, hk⟩
  | obj hl hn hk => exact .inr ⟨.objR, _, rfl, hl, hn, hk⟩

theorem Nrm.nonK {c : Sh ι} {k : Rel} (h : Nrm c) (hk : c.isK k = false) :
    (∃ i, c = .var i) ∨ ∃ es, c = Sh.mk k.opp es ∧ 2 ≤ es.length ∧ (∀ e ∈ es, Nrm e) ∧
      (∀ e ∈ es, e.isK k.opp = false) := by
  rcases h.cases' with h | ⟨k', es, rfl, hl, hn, hk'⟩
  · exact .inl h
  · right
    have : k' = k.opp := by
      cases k <;> cases k' <;> simp_all [Sh.mk, Sh.isK, Sh.isArr, Sh.isObj, Rel.opp]
    subst this
    exact ⟨es, rfl, hl, hn, hk'⟩

/-- Dans une liste sans doublon d'au moins deux formes normales, un trou n'appartenant pas à `e`. -/
theorem other {es : List (Sh ι)} (hn : (Sh.holesL es).Nodup) (hl : 2 ≤ es.length)
    (hne : ∀ e ∈ es, Nrm e) {e : Sh ι} (he : e ∈ es) : ∃ g, g ∈ Sh.holesL es ∧ g ∉ e.holes := by
  rcases es with _ | ⟨e₀, _ | ⟨e₁, t⟩⟩
  · simp at hl
  · simp at hl
  · obtain ⟨a, ha⟩ := Nrm.holes_ne (hne e₀ (by simp))
    obtain ⟨b, hb⟩ := Nrm.holes_ne (hne e₁ (by simp))
    have hsub : List.Sublist [e₀, e₁] (e₀ :: e₁ :: t) :=
      List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (by simp))
    by_cases hee : e = e₀
    · subst hee
      exact ⟨b, mem_holesL.mpr ⟨e₁, by simp, hb⟩, fun h => disj hn hsub h hb⟩
    · exact ⟨a, mem_holesL.mpr ⟨e₀, by simp, ha⟩, fun h => hee (owner hn he (by simp) h ha)⟩

/-- Une liste d'enfants d'un conteneur normal : sans doublon, enfants normaux et de l'autre nature. -/
structure LOK (k : Rel) (cs : List (Sh ι)) : Prop where
  nodup : (Sh.holesL cs).Nodup
  nrm : ∀ c ∈ cs, Nrm c
  nk : ∀ c ∈ cs, c.isK k = false

theorem LOK.rm {k : Rel} {l₁ l₂ : List (Sh ι)} {c : Sh ι} (h : LOK k (l₁ ++ c :: l₂)) :
    LOK k (l₁ ++ l₂) where
  nodup := by
    refine h.nodup.sublist ?_
    rw [holesL_append, holesL_append, holesL_cons]
    exact (List.sublist_append_right _ _).append_left _
  nrm c hc := h.nrm c (mem_ins hc)
  nk c hc := h.nk c (mem_ins hc)


/-! ### Un enfant et son correspondant -/

section Match
variable {k : Rel} {cs ds : List (Sh ι)}

theorem sub_first (x y : Sh ι) (t : List (Sh ι)) : List.Sublist [x, y] (x :: y :: t) :=
  List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (by simp))

/-- Si `c` et `d` ont un trou commun, ils ont les mêmes trous. -/
theorem star (hc : LOK k cs) (hd : LOK k ds) (ho : ∀ i, i ∈ Sh.holesL cs ↔ i ∈ Sh.holesL ds)
    (hr : ∀ i j r, LcaS i j r (Sh.mk k cs) ↔ LcaS i j r (Sh.mk k ds))
    {c d : Sh ι} (hcm : c ∈ cs) (hdm : d ∈ ds) {i : ι} (hi : i ∈ c.holes) (hid : i ∈ d.holes) :
    ∀ h, h ∈ c.holes → h ∈ d.holes := by
  intro h hh
  refine Classical.byContradiction fun hhd => ?_
  have hne : h ≠ i := fun e => hhd (e ▸ hid)
  obtain ⟨d', hd'm, hhd'⟩ := mem_holesL.mp ((ho h).mp (mem_holesL.mpr ⟨c, hcm, hh⟩))
  have hdd' : d' ≠ d := fun e => hhd (e ▸ hhd')
  have cross : ∀ {a b : ι} {x y : Sh ι}, x ∈ ds → y ∈ ds → x ≠ y → a ∈ x.holes → b ∈ y.holes →
      (LcaS a b k.opp c ∨ LcaS b a k.opp c) → False := by
    intro a b x y hx hy hxy ha hb hab
    rcases hab with h | h
    · exact Rel.opp_ne k (LcaS.U hd.nodup hx hy hxy ha hb ((hr a b _).mp (LcaS.up hcm h))).1
    · exact Rel.opp_ne k (LcaS.U hd.nodup hy hx hxy.symm hb ha ((hr b a _).mp (LcaS.up hcm h))).1
  have hsubc := holes_sub hcm
  rcases Nrm.nonK (hc.nrm c hcm) (hc.nk c hcm) with ⟨x, rfl⟩ | ⟨es, rfl, hl, hn, hk⟩
  · simp [Sh.holes] at hi hh
    exact hne (hh.trans hi.symm)
  · rw [Sh.holes_mk] at hi hh hsubc
    have hnd : (Sh.holesL es).Nodup := hc.nodup.sublist hsubc
    obtain ⟨ei, hei, hiei⟩ := mem_holesL.mp hi
    obtain ⟨eh, heh, hheh⟩ := mem_holesL.mp hh
    by_cases hee : ei = eh
    · have hheh' : h ∈ ei.holes := hee ▸ hheh
      obtain ⟨g, hg, hge⟩ := other hnd hl hn hei
      obtain ⟨e', he', hge'⟩ := mem_holesL.mp hg
      have hne' : e' ≠ ei := fun e => hge (e ▸ hge')
      have hgc : g ∈ Sh.holesL cs := hsubc.subset hg
      obtain ⟨d'', hd''m, hgd''⟩ := mem_holesL.mp ((ho g).mp hgc)
      by_cases h1 : d'' = d'
      · have hd''d : d'' ≠ d := fun e => hdd' (h1 ▸ e)
        exact cross hd''m hdm hd''d hgd'' hid (LcaS.E he' hei hne' hge' hiei)
      · exact cross hd''m hd'm h1 hgd'' hhd' (LcaS.E he' hei hne' hge' hheh')
    · exact cross hd'm hdm hdd' hhd' hid (LcaS.E heh hei (Ne.symm hee) hheh hiei)

theorem match_of (hc : LOK k cs) (hd : LOK k ds) (ho : ∀ i, i ∈ Sh.holesL cs ↔ i ∈ Sh.holesL ds)
    (hr : ∀ i j r, LcaS i j r (Sh.mk k cs) ↔ LcaS i j r (Sh.mk k ds))
    {c : Sh ι} (hcm : c ∈ cs) {i : ι} (hi : i ∈ c.holes) :
    ∃ d ∈ ds, ∀ h, h ∈ c.holes ↔ h ∈ d.holes := by
  obtain ⟨d, hdm, hid⟩ := mem_holesL.mp ((ho i).mp (mem_holesL.mpr ⟨c, hcm, hi⟩))
  exact ⟨d, hdm, fun h => ⟨star hc hd ho hr hcm hdm hi hid h,
    star hd hc (fun i => (ho i).symm) (fun i j r => (hr i j r).symm) hdm hcm hid hi h⟩⟩

theorem local_rel_aux (hd : LOK k ds)
    (hr : ∀ i j r, LcaS i j r (Sh.mk k cs) ↔ LcaS i j r (Sh.mk k ds))
    {c d : Sh ι} (hcm : c ∈ cs) (hdm : d ∈ ds) (hcd : ∀ h, h ∈ c.holes → h ∈ d.holes)
    {i j : ι} {r : Rel} (h : LcaS i j r c) : LcaS i j r d := by
  obtain ⟨hi, hj⟩ := h.mem
  exact LcaS.restrict hd.nodup hdm (hcd i hi) (hcd j hj) ((hr i j r).mp (LcaS.up hcm h))

/-- Les relations de `c` sont celles de `d`. -/
theorem local_rel (hc : LOK k cs) (hd : LOK k ds)
    (hr : ∀ i j r, LcaS i j r (Sh.mk k cs) ↔ LcaS i j r (Sh.mk k ds))
    {c d : Sh ι} (hcm : c ∈ cs) (hdm : d ∈ ds) (hcd : ∀ h, h ∈ c.holes ↔ h ∈ d.holes) :
    ∀ i j r, LcaS i j r c ↔ LcaS i j r d :=
  fun _ _ _ => ⟨local_rel_aux hd hr hcm hdm (fun h => (hcd h).mp),
    local_rel_aux hc (fun i j r => (hr i j r).symm) hdm hcm (fun h => (hcd h).mpr)⟩

/-- Dans un tableau, le correspondant du premier enfant est le premier enfant. -/
theorem head_nil {c : Sh ι} {cs' : List (Sh ι)} {d : Sh ι} {ds₁ ds₂ : List (Sh ι)}
    (hc : LOK .arrR (c :: cs')) (hd : LOK .arrR (ds₁ ++ d :: ds₂))
    (ho : ∀ i, i ∈ Sh.holesL (c :: cs') ↔ i ∈ Sh.holesL (ds₁ ++ d :: ds₂))
    (hr : ∀ i j r, LcaS i j r (Sh.mk .arrR (c :: cs')) ↔
      LcaS i j r (Sh.mk .arrR (ds₁ ++ d :: ds₂)))
    (hcd : ∀ h, h ∈ c.holes ↔ h ∈ d.holes) : ds₁ = [] := by
  cases ds₁ with
  | nil => rfl
  | cons d₀ ds₁' =>
    exfalso
    have hd₀m : d₀ ∈ d₀ :: ds₁' ++ d :: ds₂ := by simp
    have hdm : d ∈ d₀ :: ds₁' ++ d :: ds₂ := by simp
    have hsub : List.Sublist [d₀, d] (d₀ :: ds₁' ++ d :: ds₂) := sub2_last ds₂ (by simp)
    obtain ⟨g, hg⟩ := Nrm.holes_ne (hd.nrm d₀ hd₀m)
    obtain ⟨i, hi⟩ := Nrm.holes_ne (hc.nrm c (by simp))
    have hgd : g ∉ d.holes := disj hd.nodup hsub hg
    obtain ⟨c', hc'm, hgc'⟩ := mem_holesL.mp ((ho g).mpr (mem_holesL.mpr ⟨d₀, hd₀m, hg⟩))
    have hgc : g ∉ c.holes := fun h => hgd ((hcd g).mp h)
    have hc'cs : c' ∈ cs' := by
      rcases List.mem_cons.mp hc'm with e | e
      · subst e
        exact absurd hgc' hgc
      · exact e
    have hlca : LcaS i g .arrR (Sh.mk .arrR (c :: cs')) :=
      LcaS.top (.inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hc'cs))) hi hgc'
    have hid : i ∈ d.holes := (hcd i).mp hi
    have hne : d ≠ d₀ := fun e => by
      subst e
      exact disj hd.nodup hsub hid hid
    have := (LcaS.U hd.nodup hdm hd₀m hne hid hg ((hr i g _).mp hlca)).2 rfl
    exact antisym_holes hd.nodup hsub this hg hid

theorem rm_not_mem {l₁ l₂ : List (Sh ι)} {c : Sh ι} (hn : (Sh.holesL (l₁ ++ c :: l₂)).Nodup)
    {i : ι} (h : i ∈ Sh.holesL (l₁ ++ l₂)) : i ∉ c.holes := by
  intro hi
  rw [holesL_append, holesL_cons, List.nodup_append] at hn
  obtain ⟨_, hn2, hd⟩ := hn
  rw [holesL_append] at h
  rw [List.nodup_append] at hn2
  rcases List.mem_append.mp h with h | h
  · exact hd i h i (List.mem_append_left _ hi) rfl
  · exact hn2.2.2 i hi i h rfl

theorem mem_holes_ins {l₁ l₂ : List (Sh ι)} {c : Sh ι} {i : ι} :
    i ∈ Sh.holesL (l₁ ++ c :: l₂) ↔ i ∈ c.holes ∨ i ∈ Sh.holesL (l₁ ++ l₂) := by
  simp only [holesL_append, holesL_cons, List.mem_append]
  constructor <;> rintro (h | h | h) <;> simp [h]

/-- Une fois `c` et `d` appariés, le reste vérifie les mêmes hypothèses. -/
theorem tail_data {c d : Sh ι} {cs' ds₁ ds₂ : List (Sh ι)} (hc : LOK k (c :: cs'))
    (hd : LOK k (ds₁ ++ d :: ds₂))
    (ho : ∀ i, i ∈ Sh.holesL (c :: cs') ↔ i ∈ Sh.holesL (ds₁ ++ d :: ds₂))
    (hr : ∀ i j r, LcaS i j r (Sh.mk k (c :: cs')) ↔ LcaS i j r (Sh.mk k (ds₁ ++ d :: ds₂)))
    (hcd : ∀ h, h ∈ c.holes ↔ h ∈ d.holes) :
    LOK k cs' ∧ LOK k (ds₁ ++ ds₂) ∧ (∀ i, i ∈ Sh.holesL cs' ↔ i ∈ Sh.holesL (ds₁ ++ ds₂)) ∧
      (∀ i j r, LcaS i j r (Sh.mk k cs') ↔ LcaS i j r (Sh.mk k (ds₁ ++ ds₂))) := by
  have nc : ∀ i, i ∈ Sh.holesL cs' → i ∉ c.holes :=
    fun i h => rm_not_mem (l₁ := []) hc.nodup h
  have nd : ∀ i, i ∈ Sh.holesL (ds₁ ++ ds₂) → i ∉ d.holes := fun i h => rm_not_mem hd.nodup h
  refine ⟨LOK.rm (l₁ := []) hc, LOK.rm hd, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      have h1 : i ∈ Sh.holesL (c :: cs') := by
        rw [holesL_cons, List.mem_append]
        exact .inr h
      rcases mem_holes_ins.mp ((ho i).mp h1) with h3 | h3
      · exact absurd ((hcd i).mpr h3) (nc i h)
      · exact h3
    · intro h
      have h1 := (ho i).mpr (mem_holes_ins.mpr (.inr h))
      rw [holesL_cons, List.mem_append] at h1
      rcases h1 with h3 | h3
      · exact absurd ((hcd i).mp h3) (nd i h)
      · exact h3
  · intro i j r
    constructor
    · intro h
      obtain ⟨hi, hj⟩ := h.mem
      rw [Sh.holes_mk] at hi hj
      have h1 : LcaS i j r (Sh.mk k (c :: cs')) := LcaS.ins (l₁ := []) h
      exact LcaS.rst (fun h => nc i hi ((hcd i).mpr h)) (fun h => nc j hj ((hcd j).mpr h))
        ((hr i j r).mp h1)
    · intro h
      obtain ⟨hi, hj⟩ := h.mem
      rw [Sh.holes_mk] at hi hj
      have h1 : LcaS i j r (Sh.mk k (ds₁ ++ d :: ds₂)) := LcaS.ins h
      exact LcaS.rst (l₁ := []) (fun h => nd i hi ((hcd i).mp h)) (fun h => nd j hj ((hcd j).mp h))
        ((hr i j r).mpr h1)

end Match

/-! ### Les natures de la racine coïncident -/

theorem kind_mismatch {k k' : Rel} (hne : k ≠ k') {cs ds : List (Sh ι)} (hlc : 2 ≤ cs.length)
    (hld : 2 ≤ ds.length) (hc : LOK k cs) (hd : LOK k' ds)
    (ho : ∀ i, i ∈ Sh.holesL cs ↔ i ∈ Sh.holesL ds)
    (hr : ∀ i j r, LcaS i j r (Sh.mk k cs) ↔ LcaS i j r (Sh.mk k' ds)) : False := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, t⟩⟩
  · simp at hlc
  · simp at hlc
  obtain ⟨i, hi⟩ := Nrm.holes_ne (hc.nrm c₀ (by simp))
  obtain ⟨j, hj⟩ := Nrm.holes_ne (hc.nrm c₁ (by simp))
  have hsub := sub_first c₀ c₁ t
  have hij := (hr i j k).mp (LcaS.top (.inl hsub) hi hj)
  rcases hij.mk_inv with ⟨hk, _⟩ | ⟨d, hdm, hl⟩
  · exact hne hk
  · obtain ⟨hid, hjd⟩ := hl.mem
    obtain ⟨g, hg, hgd⟩ := other hd.nodup hld hd.nrm hdm
    obtain ⟨d', hd'm, hgd'⟩ := mem_holesL.mp hg
    obtain ⟨x, hxm, hgx⟩ := mem_holesL.mp ((ho g).mpr hg)
    have hdd' : d' ≠ d := fun e => hgd (e ▸ hgd')
    have cross : ∀ {y : Sh ι} {b : ι}, y ∈ c₀ :: c₁ :: t → b ∈ y.holes → b ∈ d.holes →
        x ≠ y → False := by
      intro y b hy hb hbd hxy
      rcases LcaS.E (k := k) hxm hy hxy hgx hb with h | h
      · exact hne (LcaS.U hd.nodup hd'm hdm hdd' hgd' hbd ((hr g b k).mp h)).1
      · exact hne (LcaS.U hd.nodup hdm hd'm hdd'.symm hbd hgd' ((hr b g k).mp h)).1
    by_cases h1 : x = c₁
    · have hx0 : x ≠ c₀ := fun e => disj hc.nodup hsub hi (by rw [← h1, e]; exact hi)
      exact cross (by simp) hi hid hx0
    · exact cross (by simp) hj hjd h1

theorem var_mk {cs : List (Sh ι)} {i : ι} (hl : 2 ≤ cs.length) (hc : ∀ c ∈ cs, Nrm c)
    (hn : (Sh.holesL cs).Nodup) (ho : ∀ x, x ∈ Sh.holesL cs → x = i) : False := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, t⟩⟩
  · simp at hl
  · simp at hl
  obtain ⟨a, ha⟩ := Nrm.holes_ne (hc c₀ (by simp))
  obtain ⟨b, hb⟩ := Nrm.holes_ne (hc c₁ (by simp))
  have hab : a ≠ b := fun e => disj hn (sub_first c₀ c₁ t) ha (by rw [e]; exact hb)
  exact hab ((ho a (mem_holesL.mpr ⟨c₀, by simp, ha⟩)).trans
    (ho b (mem_holesL.mpr ⟨c₁, by simp, hb⟩)).symm)


/-! ### Doublons et auto-relations -/

theorem LcaS.dup {i : ι} {r : Rel} {s : Sh ι} (h : LcaS i i r s) : ¬ s.holes.Nodup := by
  induction h with
  | arrH hs hi hj => exact fun hn => disj hn hs hi hj
  | objH hs hi hj =>
    rcases hs with hs | hs
    · exact fun hn => disj hn hs hi hj
    · exact fun hn => disj hn hs hj hi
  | inArr hx _ ih => exact fun hn => ih (hn.sublist (holes_sub hx))
  | inObj hx _ ih => exact fun hn => ih (hn.sublist (holes_sub hx))

-- Un trou répété : un enfant a déjà un trou répété, ou deux enfants à des positions différentes
-- partagent un trou.
mutual
theorem dupS : ∀ (s : Sh ι), ¬ s.holes.Nodup → ∃ i r, LcaS i i r s
  | .var i, h => absurd (by simp [Sh.holes]) h
  | .sc _, h => absurd (by simp [Sh.holes]) h
  | .arr cs, h => by
    rcases dupL cs h with ⟨i, r, x, hx, hl⟩ | ⟨i, x, y, hs, hi, hj⟩
    · exact ⟨i, r, .inArr hx hl⟩
    · exact ⟨i, _, .arrH hs hi hj⟩
  | .obj cs, h => by
    rcases dupL cs h with ⟨i, r, x, hx, hl⟩ | ⟨i, x, y, hs, hi, hj⟩
    · exact ⟨i, r, .inObj hx hl⟩
    · exact ⟨i, _, .objH (.inl hs) hi hj⟩
theorem dupL : ∀ (cs : List (Sh ι)), ¬ (Sh.holesL cs).Nodup →
    (∃ i r, ∃ x ∈ cs, LcaS i i r x) ∨
      ∃ i x y, List.Sublist [x, y] cs ∧ i ∈ x.holes ∧ i ∈ y.holes
  | [], h => absurd List.nodup_nil h
  | c :: cs, h => by
    rw [holesL_cons] at h
    by_cases h1 : c.holes.Nodup
    · by_cases h2 : (Sh.holesL cs).Nodup
      · by_cases h3 : ∀ a ∈ c.holes, ∀ b ∈ Sh.holesL cs, a ≠ b
        · exact absurd (List.nodup_append.mpr ⟨h1, h2, h3⟩) h
        · obtain ⟨a, ha, b, hb, e⟩ : ∃ a ∈ c.holes, ∃ b ∈ Sh.holesL cs, a = b :=
            Classical.byContradiction fun hh =>
              h3 fun a ha b hb e => hh ⟨a, ha, b, hb, e⟩
          obtain ⟨y, hy, hby⟩ := mem_holesL.mp hb
          exact .inr ⟨a, c, y, List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy), ha,
            e ▸ hby⟩
      · rcases dupL cs h2 with ⟨i, r, x, hx, hl⟩ | ⟨i, x, y, hs, hi, hj⟩
        · exact .inl ⟨i, r, x, List.mem_cons_of_mem _ hx, hl⟩
        · exact .inr ⟨i, x, y, hs.cons _, hi, hj⟩
    · obtain ⟨i, r, hl⟩ := dupS c h1
      exact .inl ⟨i, r, c, by simp, hl⟩
end

/-- Un trou répété est en relation avec lui-même. -/
theorem LcaS.of_dup {s : Sh ι} (hs : ¬ s.holes.Nodup) : ∃ i r, LcaS i i r s :=
  dupS s hs

/-- Dans une forme sans trou répété, un trou n'est pas en relation avec lui-même. -/
theorem LcaS.irrefl {s : Sh ι} (hs : s.holes.Nodup) (i : ι) (r : Rel) : ¬ LcaS i i r s :=
  fun h => h.dup hs

/-! ### Unicité -/

mutual
theorem uniq : ∀ (s₁ s₂ : Sh ι), Nrm s₁ → Nrm s₂ → s₁.holes.Nodup → s₂.holes.Nodup →
    (∀ i, i ∈ s₁.holes ↔ i ∈ s₂.holes) → (∀ i j r, LcaS i j r s₁ ↔ LcaS i j r s₂) → PEq s₁ s₂
  | .var i, s₂, _, h₂, _, hl₂, ho, _ => by
    rcases h₂.cases' with ⟨j, rfl⟩ | ⟨k, ds, rfl, hlen, hn, hk⟩
    · have := (ho i).mp (by simp [Sh.holes])
      simp [Sh.holes] at this
      subst this
      exact .var i
    · exfalso
      rw [Sh.holes_mk] at hl₂ ho
      exact var_mk hlen hn hl₂ (fun x hx => by simpa [Sh.holes] using (ho x).mpr hx)
  | .sc _, _, h₁, _, _, _, _, _ => by cases h₁
  | .arr cs, s₂, h₁, h₂, hl₁, hl₂, ho, hr => by
    cases h₁ with
    | arr hlen' hn' hk' =>
    rcases h₂.cases' with ⟨j, rfl⟩ | ⟨k, ds, rfl, hlen, hn, hk⟩
    · exfalso
      exact var_mk hlen' hn' hl₁ (fun x hx => by simpa [Sh.holes] using (ho x).mp hx)
    · rw [Sh.holes_mk] at hl₂ ho
      cases k with
      | arrR => exact .arr (uniqL cs ds ⟨hl₁, hn', hk'⟩ ⟨hl₂, hn, hk⟩ ho hr)
      | objR => exact (kind_mismatch (k := .arrR) (k' := .objR) (by decide) hlen' hlen
          ⟨hl₁, hn', hk'⟩ ⟨hl₂, hn, hk⟩ ho hr).elim
  | .obj cs, s₂, h₁, h₂, hl₁, hl₂, ho, hr => by
    cases h₁ with
    | obj hlen' hn' hk' =>
    rcases h₂.cases' with ⟨j, rfl⟩ | ⟨k, ds, rfl, hlen, hn, hk⟩
    · exfalso
      exact var_mk hlen' hn' hl₁ (fun x hx => by simpa [Sh.holes] using (ho x).mp hx)
    · rw [Sh.holes_mk] at hl₂ ho
      cases k with
      | objR => exact .obj (uniqP cs ds ⟨hl₁, hn', hk'⟩ ⟨hl₂, hn, hk⟩ ho hr)
      | arrR => exact (kind_mismatch (k := .objR) (k' := .arrR) (by decide) hlen' hlen
          ⟨hl₁, hn', hk'⟩ ⟨hl₂, hn, hk⟩ ho hr).elim
theorem uniqL : ∀ (cs ds : List (Sh ι)), LOK .arrR cs → LOK .arrR ds →
    (∀ i, i ∈ Sh.holesL cs ↔ i ∈ Sh.holesL ds) →
    (∀ i j r, LcaS i j r (Sh.mk .arrR cs) ↔ LcaS i j r (Sh.mk .arrR ds)) → PEqL cs ds
  | [], ds, _, hd, ho, _ => by
    cases ds with
    | nil => exact .nil
    | cons d ds =>
      exfalso
      obtain ⟨i, hi⟩ := Nrm.holes_ne (hd.nrm d (by simp))
      have := (ho i).mpr (mem_holesL.mpr ⟨d, by simp, hi⟩)
      simp [Sh.holesL] at this
  | c :: cs', ds, hc, hd, ho, hr => by
    obtain ⟨i, hi⟩ := Nrm.holes_ne (hc.nrm c (by simp))
    obtain ⟨d, hdm, hcd⟩ := match_of hc hd ho hr (by simp) hi
    obtain ⟨ds₁, ds₂, rfl⟩ := List.append_of_mem hdm
    have h1 := head_nil hc hd ho hr hcd
    subst h1
    obtain ⟨hc', hd', ho', hr'⟩ := tail_data hc hd ho hr hcd
    exact .cons (uniq c d (hc.nrm c (by simp)) (hd.nrm d hdm)
      (hc.nodup.sublist (holes_sub (by simp))) (hd.nodup.sublist (holes_sub hdm)) hcd
      (local_rel hc hd hr (by simp) hdm hcd)) (uniqL cs' ds₂ hc' hd' ho' hr')
theorem uniqP : ∀ (cs ds : List (Sh ι)), LOK .objR cs → LOK .objR ds →
    (∀ i, i ∈ Sh.holesL cs ↔ i ∈ Sh.holesL ds) →
    (∀ i j r, LcaS i j r (Sh.mk .objR cs) ↔ LcaS i j r (Sh.mk .objR ds)) → PEqP cs ds
  | [], ds, _, hd, ho, _ => by
    cases ds with
    | nil => exact .nil
    | cons d ds =>
      exfalso
      obtain ⟨i, hi⟩ := Nrm.holes_ne (hd.nrm d (by simp))
      have := (ho i).mpr (mem_holesL.mpr ⟨d, by simp, hi⟩)
      simp [Sh.holesL] at this
  | c :: cs', ds, hc, hd, ho, hr => by
    obtain ⟨i, hi⟩ := Nrm.holes_ne (hc.nrm c (by simp))
    obtain ⟨d, hdm, hcd⟩ := match_of hc hd ho hr (by simp) hi
    obtain ⟨ds₁, ds₂, rfl⟩ := List.append_of_mem hdm
    obtain ⟨hc', hd', ho', hr'⟩ := tail_data hc hd ho hr hcd
    exact .pick (uniq c d (hc.nrm c (by simp)) (hd.nrm d hdm)
      (hc.nodup.sublist (holes_sub (by simp))) (hd.nodup.sublist (holes_sub hdm)) hcd
      (local_rel hc hd hr (by simp) hdm hcd)) (uniqP cs' (ds₁ ++ ds₂) hc' hd' ho' hr')
end

/-- **Unicité de la forme normale.** -/
theorem Nrm.uniq {s₁ s₂ : Sh ι} (h₁ : Nrm s₁) (h₂ : Nrm s₂)
    (hl₁ : s₁.holes.Nodup) (hl₂ : s₂.holes.Nodup)
    (ho : ∀ i, i ∈ s₁.holes ↔ i ∈ s₂.holes)
    (hr : ∀ i j r, LcaS i j r s₁ ↔ LcaS i j r s₂) : PEq s₁ s₂ :=
  Finitude.uniq s₁ s₂ h₁ h₂ hl₁ hl₂ ho hr

end Finitude
