/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Les squelettes d'un schéma sont des valeurs finies et, aux scalaires près, en nombre fini.
-/
import Finitude.Skeleton

namespace Finitude

namespace EnumAux

/-- Énoncé renforcé : la liste `L` couvre les squelettes de `t` en `p`, et les trous de la forme
trouvée ont `p` pour préfixe. -/
def Good (t : Ty) (p : Path) (L : List (Sh Hole)) : Prop :=
  ∀ S, Skel t p S → ∃ s, Rep s S ∧ s.holes.Nodup ∧ s.eraseSc ∈ L ∧
    ∀ i ∈ s.holes, ∃ q, i.path = p ++ q

theorem step_inj {p : Path} {x y : PStep} {u v : Path}
    (h : p ++ [x] ++ u = p ++ [y] ++ v) : x = y := by
  simp at h
  exact h.1

/-- Les listes de formes de longueur `n` dont l'élément en position `a + j` est dans `Lp (a + j)`. -/
def genL (Lp : Nat → List (Sh Hole)) : Nat → Nat → List (List (Sh Hole))
  | _, 0 => [[]]
  | a, n + 1 => (Lp a).flatMap fun c => (genL Lp (a + 1) n).map (c :: ·)

theorem arrList (t : Ty) (p : Path) (Lp : Nat → List (Sh Hole))
    (hLp : ∀ b, Good t (p ++ [.idx b]) (Lp b)) :
    ∀ (xs : List (JVal Hole)) (a : Nat),
      (∀ j x, xs[j]? = some x → Skel t (p ++ [.idx (a + j)]) x) →
      ∃ cs, RepL cs xs ∧ (Sh.holesL cs).Nodup ∧ Sh.eraseScL cs ∈ genL Lp a xs.length ∧
        ∀ i ∈ Sh.holesL cs, ∃ b q, a ≤ b ∧ i.path = p ++ [.idx b] ++ q := by
  intro xs
  induction xs with
  | nil =>
    intro a _
    refine ⟨[], .nil, ?_, ?_, ?_⟩
    · simp [Sh.holesL]
    · simp [Sh.eraseScL, genL]
    · simp [Sh.holesL]
  | cons x xs ih =>
    intro a h
    have hx : Skel t (p ++ [.idx a]) x := by simpa using h 0 x rfl
    have htl : ∀ j y, xs[j]? = some y → Skel t (p ++ [.idx (a + 1 + j)]) y := by
      intro j y hy
      have := h (j + 1) y (by simpa using hy)
      have e : a + 1 + j = a + (j + 1) := by omega
      rw [e]; exact this
    obtain ⟨cs, hR, hnd, hm, hpre⟩ := ih (a + 1) htl
    obtain ⟨s, hRs, hsn, hse, hsp⟩ := hLp a x hx
    refine ⟨s :: cs, .cons hRs hR, ?_, ?_, ?_⟩
    · show (Sh.holes s ++ Sh.holesL cs).Nodup
      refine List.nodup_append.mpr ⟨hsn, hnd, ?_⟩
      intro u hu v hv huv
      subst huv
      obtain ⟨q, hq⟩ := hsp u hu
      obtain ⟨b, q', hb, hq'⟩ := hpre u hv
      have := step_inj (hq.symm.trans hq')
      simp at this
      omega
    · show Sh.eraseSc s :: Sh.eraseScL cs ∈ genL Lp a (xs.length + 1)
      simp only [genL, List.mem_flatMap, List.mem_map]
      exact ⟨_, hse, _, hm, rfl⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨q, hq⟩ := hsp i hi
        exact ⟨a, q, Nat.le_refl _, hq⟩
      · obtain ⟨b, q, hb, hq⟩ := hpre i hi
        exact ⟨b, q, by omega, hq⟩

theorem repK_congr : ∀ (ks : List Key) (cs : List (Sh Hole)) (f g : Key → Option (JVal Hole)),
    RepK cs ks f → (∀ k ∈ ks, f k = g k) → RepK cs ks g := by
  intro ks
  induction ks with
  | nil =>
    intro cs f g h _
    cases h
    exact .nil
  | cons k ks ih =>
    intro cs f g h hfg
    cases h with
    | cons hx hc hr =>
      exact .cons (by rw [← hfg k (List.mem_cons_self ..)]; exact hx) hc
        (ih _ f g hr fun k' hk' => hfg k' (List.mem_cons_of_mem _ hk'))

theorem objList (p : Path) :
    ∀ (qs : List (Key × Ty × Bool)), (qs.map (·.1)).Nodup →
    (∀ k t r, (k, t, r) ∈ qs → ∀ p, ∃ L, Good t p L) →
    ∃ Lc : List (List (Sh Hole)), ∀ f : Key → Option (JVal Hole),
      (∀ k x, f k = some x → ∃ t r, (k, t, r) ∈ qs) →
      (∀ k x t r, f k = some x → (k, t, r) ∈ qs → Skel t (p ++ [.key k]) x) →
      ∃ ks cs, RepK cs ks f ∧ ks.Nodup ∧ (∀ k, k ∉ ks → f k = none) ∧
        (∀ k ∈ ks, ∃ t r, (k, t, r) ∈ qs) ∧
        (Sh.holesL cs).Nodup ∧ Sh.eraseScL cs ∈ Lc ∧
        ∀ i ∈ Sh.holesL cs, ∃ k q, (∃ t r, (k, t, r) ∈ qs) ∧ i.path = p ++ [.key k] ++ q := by
  intro qs
  induction qs with
  | nil =>
    intro _ _
    refine ⟨[[]], fun f h1 _ => ?_⟩
    refine ⟨[], [], .nil, List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _
      cases hf : f k with
      | none => rfl
      | some x =>
        obtain ⟨t, r, h⟩ := h1 k x hf
        simp at h
    · simp
    · simp [Sh.holesL]
    · simp [Sh.eraseScL]
    · simp [Sh.holesL]
  | cons e qs ih =>
    obtain ⟨k, t, r⟩ := e
    intro hnd H
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hk, hnd'⟩ := hnd
    have hk' : ∀ t r, (k, t, r) ∉ qs := fun t r h => hk (List.mem_map.mpr ⟨_, h, rfl⟩)
    obtain ⟨Lc', hLc'⟩ := ih hnd' (fun k' t' r' h => H k' t' r' (List.mem_cons_of_mem _ h))
    obtain ⟨Lt, hLt⟩ := H k t r (List.mem_cons_self ..) (p ++ [.key k])
    refine ⟨Lc' ++ Lt.flatMap fun c => Lc'.map (c :: ·), fun f h1 h2 => ?_⟩
    have h1' : ∀ k' x, upd f k none k' = some x → ∃ t' r', (k', t', r') ∈ qs := by
      intro k' x hx
      have hne : k' ≠ k := by
        intro e; subst e; simp [upd] at hx
      have hx' : f k' = some x := by simpa [upd, hne] using hx
      obtain ⟨t', r', hm⟩ := h1 k' x hx'
      rcases List.mem_cons.mp hm with he | hm
      · exact (hne (Prod.mk.inj he).1).elim
      · exact ⟨t', r', hm⟩
    have h2' : ∀ k' x t' r', upd f k none k' = some x → (k', t', r') ∈ qs →
        Skel t' (p ++ [.key k']) x := by
      intro k' x t' r' hx hm
      have hne : k' ≠ k := by
        intro e; subst e; simp [upd] at hx
      have hx' : f k' = some x := by simpa [upd, hne] using hx
      exact h2 k' x t' r' hx' (List.mem_cons_of_mem _ hm)
    obtain ⟨ks, cs, hR, hndk, hnone, hsub, hhn, hLm, hpre⟩ := hLc' (upd f k none) h1' h2'
    have hkks : k ∉ ks := fun h => by
      obtain ⟨t', r', hm⟩ := hsub k h
      exact hk' t' r' hm
    have hR' : RepK cs ks f :=
      repK_congr ks cs _ _ hR fun k' hk' => by
        have : k' ≠ k := fun e => hkks (e ▸ hk')
        simp [upd, this]
    cases hfk : f k with
    | none =>
      refine ⟨ks, cs, hR', hndk, ?_, ?_, hhn, List.mem_append_left _ hLm, ?_⟩
      · intro k' hk'
        by_cases e : k' = k
        · subst e; exact hfk
        · have := hnone k' hk'
          simpa [upd, e] using this
      · intro k' hk'
        obtain ⟨t', r', hm⟩ := hsub k' hk'
        exact ⟨t', r', List.mem_cons_of_mem _ hm⟩
      · intro i hi
        obtain ⟨k', q, ⟨t', r', hm⟩, hq⟩ := hpre i hi
        exact ⟨k', q, ⟨t', r', List.mem_cons_of_mem _ hm⟩, hq⟩
    | some x =>
      have hSk : Skel t (p ++ [.key k]) x := h2 k x t r hfk (List.mem_cons_self ..)
      obtain ⟨s, hRs, hsn, hse, hsp⟩ := hLt x hSk
      refine ⟨k :: ks, s :: cs, .cons hfk hRs hR', List.nodup_cons.mpr ⟨hkks, hndk⟩, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro k' hk'
        have e : k' ≠ k := fun e => hk' (e ▸ List.mem_cons_self ..)
        have hk'' : k' ∉ ks := fun h => hk' (List.mem_cons_of_mem _ h)
        have := hnone k' hk''
        simpa [upd, e] using this
      · intro k' hk'
        rcases List.mem_cons.mp hk' with e | hk'
        · subst e; exact ⟨t, r, List.mem_cons_self ..⟩
        · obtain ⟨t', r', hm⟩ := hsub k' hk'
          exact ⟨t', r', List.mem_cons_of_mem _ hm⟩
      · show (Sh.holes s ++ Sh.holesL cs).Nodup
        refine List.nodup_append.mpr ⟨hsn, hhn, ?_⟩
        intro u hu v hv huv
        subst huv
        obtain ⟨q, hq⟩ := hsp u hu
        obtain ⟨k', q', ⟨t', r', hm⟩, hq'⟩ := hpre u hv
        have := step_inj (hq.symm.trans hq')
        simp at this
        exact hk' t' r' (this ▸ hm)
      · show Sh.eraseSc s :: Sh.eraseScL cs ∈ _
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hse, ?_⟩)
        exact List.mem_map.mpr ⟨_, hLm, rfl⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · obtain ⟨q, hq⟩ := hsp i hi
          exact ⟨k, q, ⟨t, r, List.mem_cons_self ..⟩, hq⟩
        · obtain ⟨k', q, ⟨t', r', hm⟩, hq⟩ := hpre i hi
          exact ⟨k', q, ⟨t', r', List.mem_cons_of_mem _ hm⟩, hq⟩

theorem aux {t : Ty} (ht : t.WF) : ∀ p, ∃ L, Good t p L := by
  induction ht with
  | @sc s hs =>
    intro p
    refine ⟨[.sc .null], fun S hS => ?_⟩
    cases hS with
    | sc h =>
      exact ⟨.sc _, .sc _, by simp [Sh.holes], by simp [Sh.eraseSc], by simp [Sh.holes]⟩
  | @arr t m M hwf hmM ih =>
    intro p
    cases M with
    | none =>
      refine ⟨[.var ⟨p, t, m⟩], fun S hS => ?_⟩
      cases hS with
      | hole =>
        exact ⟨.var _, .var _, by simp [Sh.holes], by simp [Sh.eraseSc],
          fun i hi => ⟨[], by simp [Sh.holes] at hi; simp [hi]⟩⟩
    | some n =>
      obtain ⟨Lf, hLf⟩ := Classical.axiomOfChoice ih
      refine ⟨(List.range (n + 1)).flatMap fun len =>
        (genL (fun b => Lf (p ++ [.idx b])) 0 len).map Sh.arr, fun S hS => ?_⟩
      cases hS with
      | arr hm hn hSk =>
        rename_i xs
        obtain ⟨cs, hR, hnd, hm', hpre⟩ :=
          arrList t p (fun b => Lf (p ++ [.idx b])) (fun b => hLf _) xs 0
            (fun j x hx => by simpa using hSk j x hx)
        refine ⟨.arr cs, .arr hR, hnd, ?_, ?_⟩
        · show Sh.arr (Sh.eraseScL cs) ∈ _
          exact List.mem_flatMap.mpr ⟨xs.length, List.mem_range.mpr (by omega),
            List.mem_map.mpr ⟨_, hm', rfl⟩⟩
        · intro i hi
          obtain ⟨b, q, _, hq⟩ := hpre i hi
          exact ⟨[.idx b] ++ q, by simp [hq]⟩
  | @obj ps hnd hwf ih =>
    intro p
    obtain ⟨Lc, hLc⟩ := objList p ps hnd ih
    refine ⟨Lc.map Sh.obj, fun S hS => ?_⟩
    cases hS with
    | obj h1 h2 h3 =>
      rename_i f
      obtain ⟨ks, cs, hR, hkn, hnone, -, hhn, hLm, hpre⟩ := hLc f h1 h2
      refine ⟨.obj cs, .obj ks hkn hR hnone, hhn, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨_, hLm, rfl⟩
      · intro i hi
        obtain ⟨k, q, -, hq⟩ := hpre i hi
        exact ⟨[.key k] ++ q, by simp [hq]⟩
  | @un a b _ _ iha ihb =>
    intro p
    obtain ⟨La, hLa⟩ := iha p
    obtain ⟨Lb, hLb⟩ := ihb p
    refine ⟨La ++ Lb, fun S hS => ?_⟩
    cases hS with
    | unL h =>
      obtain ⟨s, h1, h2, h3, h4⟩ := hLa S h
      exact ⟨s, h1, h2, List.mem_append_left _ h3, h4⟩
    | unR h =>
      obtain ⟨s, h1, h2, h3, h4⟩ := hLb S h
      exact ⟨s, h1, h2, List.mem_append_right _ h3, h4⟩

end EnumAux

/-- Les squelettes d'un schéma bien formé, placés à un chemin donné, sont des valeurs finies sans
trou répété ; une fois leurs scalaires effacés, leurs formes sont en nombre fini. -/
theorem Skel.enum {t : Ty} (ht : t.WF) (p : Path) :
    ∃ L : List (Sh Hole), ∀ S, Skel t p S → ∃ s, Rep s S ∧ s.holes.Nodup ∧ s.eraseSc ∈ L := by
  obtain ⟨L, hL⟩ := EnumAux.aux ht p
  refine ⟨L, fun S hS => ?_⟩
  obtain ⟨s, h1, h2, h3, -⟩ := hL S hS
  exact ⟨s, h1, h2, h3⟩

end Finitude
