/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Every document of `R` is a skeleton of `R` whose holes are filled.
-/
import Finitude.Skeleton

namespace Finitude

/-- The subvalue of a document at the end of a path, if it exists. -/
def subAt : Doc → Path → Option Doc
  | v, [] => some v
  | .arr xs, .idx a :: p => (xs[a]?).bind (fun x => subAt x p)
  | .obj f, .key k :: p => (f k).bind (fun x => subAt x p)
  | _, _ => none

theorem subAt_append (u : Doc) (p q : Path) :
    subAt u (p ++ q) = (subAt u p).bind (fun w => subAt w q) := by
  induction p generalizing u with
  | nil => simp [subAt]
  | cons st p ih =>
    cases u with
    | var i => exact i.elim
    | sc c => cases st <;> simp [subAt]
    | arr xs =>
      cases st with
      | key k => simp [subAt]
      | idx a =>
        simp only [List.cons_append, subAt]
        cases xs[a]? with
        | none => simp
        | some x => simp [ih]
    | obj f =>
      cases st with
      | idx a => simp [subAt]
      | key k =>
        simp only [List.cons_append, subAt]
        cases f k with
        | none => simp
        | some x => simp [ih]

theorem subAt_idx {u₀ : Doc} {p : Path} {xs : List Doc} {a : Nat} {x : Doc}
    (h : subAt u₀ p = some (.arr xs)) (hx : xs[a]? = some x) :
    subAt u₀ (p ++ [.idx a]) = some x := by
  simp [subAt_append, h, subAt, hx]

theorem subAt_key {u₀ : Doc} {p : Path} {f : Key → Option Doc} {k : Key} {x : Doc}
    (h : subAt u₀ p = some (.obj f)) (hx : f k = some x) :
    subAt u₀ (p ++ [.key k]) = some x := by
  simp [subAt_append, h, subAt, hx]

open Classical in
/-- The elements of the array located at the path of hole `i` in document `u₀`, if they all have
the type announced by the hole; the empty sequence otherwise. -/
noncomputable def elems (u₀ : Doc) (i : Hole) : List Doc :=
  match subAt u₀ i.path with
  | some (.arr xs) => if ∀ x, x ∈ xs → Mem x i.ty then xs else []
  | _ => []

theorem elems_mem {u₀ : Doc} {i : Hole} {x : Doc} (h : x ∈ elems u₀ i) : Mem x i.ty := by
  unfold elems at h
  split at h
  · rename_i xs _
    by_cases hall : ∀ x, x ∈ xs → Mem x i.ty
    · rw [ite_eq_left hall] at h; exact hall x h
    · rw [ite_eq_right hall] at h; simp at h
  · simp at h

theorem elems_eq {u₀ : Doc} {p : Path} {t : Ty} {m : Nat} {xs : List Doc}
    (h : subAt u₀ p = some (.arr xs)) (hx : ∀ x, x ∈ xs → Mem x t) :
    elems u₀ ⟨p, t, m⟩ = xs := by
  have h' : subAt u₀ (Hole.mk p t m).path = some (.arr xs) := h
  simp only [elems, h']
  exact ite_eq_left hx

/-- Choice along a list. -/
theorem list_choice {α β : Type} (xs : List α) (P : Nat → α → β → Prop)
    (h : ∀ a x, xs[a]? = some x → ∃ y, P a x y) :
    ∃ ys : List β, ys.length = xs.length ∧
      ∀ a x, xs[a]? = some x → ∃ y, ys[a]? = some y ∧ P a x y := by
  induction xs generalizing P with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨y0, hy0⟩ := h 0 x (by simp)
    obtain ⟨ys, hlen, hys⟩ := ih (fun a => P (a + 1)) (fun a z hz => h (a + 1) z (by simpa using hz))
    refine ⟨y0 :: ys, by simp [hlen], ?_⟩
    intro a z hz
    cases a with
    | zero => simp at hz; subst hz; exact ⟨y0, by simp, hy0⟩
    | succ a => simpa using hys a z (by simpa using hz)

theorem bindL_eq_map {ι κ : Type} (τ : ι → JVal κ) (xs : List (JVal ι)) :
    bindL τ xs = xs.map (bind τ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem nodup_fst_unique {ps : List (Key × Ty × Bool)} (hn : (ps.map (·.1)).Nodup)
    {k : Key} {t t' : Ty} {r r' : Bool} (h : (k, t, r) ∈ ps) (h' : (k, t', r') ∈ ps) :
    t = t' ∧ r = r' := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
    · rw [← h] at h'; simp at h'; exact ⟨h'.1.symm, h'.2.symm⟩
    · exfalso; apply hn.1; rw [← h]; exact List.mem_map_of_mem (f := (·.1)) h'
    · exfalso; apply hn.1; rw [← h']; exact List.mem_map_of_mem (f := (·.1)) h
    · exact ih hn.2 h h'

theorem cover_aux {u : Doc} {t : Ty} (h : Mem u t) :
    t.WF → ∀ (u₀ : Doc) (p : Path), subAt u₀ p = some u →
      ∃ S : JVal Hole, Skel t p S ∧ bind (asArr (elems u₀)) S = u := by
  induction h with
  | sc hc =>
    intro _ u₀ p _
    exact ⟨.sc _, .sc hc, by simp⟩
  | @arr t m M xs hm hM hx ih =>
    intro ht u₀ p hsub
    cases ht with
    | arr ht' _ =>
      cases M with
      | none =>
        refine ⟨.var ⟨p, t, m⟩, .hole, ?_⟩
        simp [asArr, elems_eq hsub hx]
      | some n =>
        have hch : ∀ a x, xs[a]? = some x →
            ∃ S : JVal Hole, Skel t (p ++ [.idx a]) S ∧ bind (asArr (elems u₀)) S = x := by
          intro a x hax
          exact ih x (List.mem_of_getElem? hax) ht' u₀ (p ++ [.idx a]) (subAt_idx hsub hax)
        obtain ⟨ys, hlen, hys⟩ := list_choice xs _ hch
        refine ⟨.arr ys, .arr (by omega) (by rw [hlen]; exact hM n rfl) ?_, ?_⟩
        · intro a y hy
          have ha : a < xs.length := by
            rw [← hlen]
            exact (List.getElem?_eq_some_iff.mp hy).1
          obtain ⟨y', hy', hsk, _⟩ := hys a xs[a] (by simp [ha])
          rw [hy] at hy'
          cases hy'
          exact hsk
        · simp only [bind_arr, bindL_eq_map]
          congr 1
          apply List.ext_getElem?
          intro a
          rw [List.getElem?_map]
          cases hxa : xs[a]? with
          | none =>
            have : ys[a]? = none := by
              rw [List.getElem?_eq_none_iff] at hxa ⊢
              omega
            simp [this]
          | some x =>
            obtain ⟨y, hy, _, hb⟩ := hys a x hxa
            simp [hy, hb]
  | @obj ps f hclosed htyped hreq ih =>
    intro ht u₀ p hsub
    cases ht with
    | obj hnd hwf =>
      have hk : ∀ k, ∃ o : Option (JVal Hole), (f k = none → o = none) ∧
          (∀ v, f k = some v → ∃ S, o = some S ∧
            (∀ t r, (k, t, r) ∈ ps → Skel t (p ++ [.key k]) S) ∧
            bind (asArr (elems u₀)) S = v) := by
        intro k
        cases hfk : f k with
        | none => exact ⟨none, fun _ => rfl, fun v hv => by simp at hv⟩
        | some v =>
          obtain ⟨t, r, hmem⟩ := hclosed k v hfk
          obtain ⟨S, hS, hb⟩ := ih k v t r hfk hmem (hwf k t r hmem) u₀ (p ++ [.key k])
            (subAt_key hsub hfk)
          refine ⟨some S, fun h => by simp at h, ?_⟩
          intro v' hv'
          cases hv'
          refine ⟨S, rfl, ?_, hb⟩
          intro t' r' hmem'
          obtain ⟨rfl, _⟩ := nodup_fst_unique hnd hmem hmem'
          exact hS
      obtain ⟨g, hg⟩ := Classical.axiomOfChoice hk
      refine ⟨.obj g, .obj ?_ ?_ ?_, ?_⟩
      · intro k x hgk
        cases hfk : f k with
        | none => rw [(hg k).1 hfk] at hgk; simp at hgk
        | some v => exact hclosed k v hfk
      · intro k x t r hgk hmem
        cases hfk : f k with
        | none => rw [(hg k).1 hfk] at hgk; simp at hgk
        | some v =>
          obtain ⟨S, hS, hsk, _⟩ := (hg k).2 v hfk
          rw [hS] at hgk
          cases hgk
          exact hsk t r hmem
      · intro k t hmem
        obtain ⟨v, hfk⟩ := hreq k t hmem
        obtain ⟨S, hS, _, _⟩ := (hg k).2 v hfk
        exact ⟨S, hS⟩
      · simp only [bind_obj]
        congr 1
        funext k
        cases hfk : f k with
        | none => simp [(hg k).1 hfk]
        | some v =>
          obtain ⟨S, hS, _, hb⟩ := (hg k).2 v hfk
          simp [hS, hb]
  | unL _ ih =>
    intro ht u₀ p hsub
    cases ht with
    | un ha _ =>
      obtain ⟨S, hS, hb⟩ := ih ha u₀ p hsub
      exact ⟨S, .unL hS, hb⟩
  | unR _ ih =>
    intro ht u₀ p hsub
    cases ht with
    | un _ hb' =>
      obtain ⟨S, hS, hb⟩ := ih hb' u₀ p hsub
      exact ⟨S, .unR hS, hb⟩

/-- Every document of a well-formed schema `R` is obtained by filling the holes of a skeleton of
`R` with sequences of elements of the announced type. -/
theorem Mem.cover {u : Doc} {R : Ty} (hR : R.WF) (h : Mem u R) :
    ∃ (S : JVal Hole) (τ : Hole → List Doc),
      Skel R [] S ∧ bind (asArr τ) S = u ∧ (∀ i x, x ∈ τ i → Mem x i.ty) := by
  obtain ⟨S, hS, hb⟩ := cover_aux h hR u [] (by simp [subAt])
  exact ⟨S, elems u, hS, hb, fun _ _ hx => elems_mem hx⟩

end Finitude
