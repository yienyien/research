/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Réalisations d'une forme : lecture des trous et des relations, indifférence à l'ordre des enfants
d'un objet, passage d'une réalisation à une autre par renommage de clés.
-/
import Finitude.Shape
import Finitude.Within

namespace Finitude

variable {ι : Type}

/-! ### Tailles -/

theorem Sh.size_le_sizeL {c : Sh ι} {cs : List (Sh ι)} (h : c ∈ cs) : c.size ≤ Sh.sizeL cs := by
  induction cs with
  | nil => simp at h
  | cons d ds ih =>
    simp only [Sh.sizeL]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem Sh.children_lt {cs : List (Sh ι)} {n : Nat} (h : 1 + Sh.sizeL cs < n + 1) :
    ∀ c ∈ cs, c.size < n := by
  intro c hc
  have := Sh.size_le_sizeL hc
  omega

/-! ### Lecture des réalisations -/

theorem RepL.exists_iff {P : JVal ι → Prop} {Q : Sh ι → Prop} :
    ∀ {cs : List (Sh ι)} {xs : List (JVal ι)}, RepL cs xs →
      (∀ c ∈ cs, ∀ x, Rep c x → (P x ↔ Q c)) → ((∃ x ∈ xs, P x) ↔ ∃ c ∈ cs, Q c) := by
  intro cs
  induction cs with
  | nil => intro xs h _; cases h; simp
  | cons c cs ih =>
    intro xs h hPQ
    cases h with
    | @cons c x cs xs hr hrest =>
      have h1 := hPQ c List.mem_cons_self x hr
      have h2 := ih hrest (fun d hd => hPQ d (List.mem_cons_of_mem _ hd))
      simp [h1, h2]

theorem RepK.exists_iff {P : JVal ι → Prop} {Q : Sh ι → Prop} :
    ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)}, RepK cs ks f →
      (∀ c ∈ cs, ∀ x, Rep c x → (P x ↔ Q c)) →
      ((∃ k ∈ ks, ∃ x, f k = some x ∧ P x) ↔ ∃ c ∈ cs, Q c) := by
  intro cs
  induction cs with
  | nil => intro ks f h _; cases h; simp
  | cons c cs ih =>
    intro ks f h hPQ
    cases h with
    | @cons c x cs k ks f hk hr hrest =>
      have h1 := hPQ c List.mem_cons_self x hr
      have h2 := ih hrest (fun d hd => hPQ d (List.mem_cons_of_mem _ hd))
      constructor
      · rintro ⟨k0, hk0, y, hy, hp⟩
        rcases List.mem_cons.mp hk0 with rfl | hk0
        · rw [hk] at hy
          cases hy
          exact ⟨c, List.mem_cons_self, h1.mp hp⟩
        · obtain ⟨d, hd, hq⟩ := h2.mp ⟨k0, hk0, y, hy, hp⟩
          exact ⟨d, List.mem_cons_of_mem _ hd, hq⟩
      · rintro ⟨d, hd, hq⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨k, List.mem_cons_self, x, hk, h1.mpr hq⟩
        · obtain ⟨k0, hk0, y, hy, hp⟩ := h2.mpr ⟨d, hd, hq⟩
          exact ⟨k0, List.mem_cons_of_mem _ hk0, y, hy, hp⟩

theorem RepL.mem_fwd : ∀ {cs : List (Sh ι)} {xs : List (JVal ι)} {c : Sh ι}, RepL cs xs → c ∈ cs →
    ∃ x ∈ xs, Rep c x := by
  intro cs
  induction cs with
  | nil => intro xs c _ h; simp at h
  | cons d cs ih =>
    intro xs c h hc
    cases h with
    | @cons d x cs xs hr hrest =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨x, List.mem_cons_self, hr⟩
      · obtain ⟨y, hy, hry⟩ := ih hrest hc
        exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

theorem RepL.mem_bwd : ∀ {cs : List (Sh ι)} {xs : List (JVal ι)} {x : JVal ι}, RepL cs xs → x ∈ xs →
    ∃ c ∈ cs, Rep c x := by
  intro cs
  induction cs with
  | nil => intro xs x h hx; cases h; simp at hx
  | cons d cs ih =>
    intro xs x h hx
    cases h with
    | @cons d x0 cs xs hr hrest =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d, List.mem_cons_self, hr⟩
      · obtain ⟨c, hc, hrc⟩ := ih hrest hx
        exact ⟨c, List.mem_cons_of_mem _ hc, hrc⟩

theorem RepL.sub2_fwd : ∀ {cs : List (Sh ι)} {xs : List (JVal ι)} {cx cy : Sh ι}, RepL cs xs →
    List.Sublist [cx, cy] cs → ∃ x y, List.Sublist [x, y] xs ∧ Rep cx x ∧ Rep cy y := by
  intro cs
  induction cs with
  | nil => intro xs cx cy h hs; simp at hs
  | cons d cs ih =>
    intro xs cx cy h hs
    cases h with
    | @cons d x0 cs xs hr hrest =>
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, he, hr'⟩
      · obtain ⟨x, y, hxy, hx, hy⟩ := ih hrest hs
        exact ⟨x, y, hxy.cons _, hx, hy⟩
      · simp at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨y, hy, hry⟩ := RepL.mem_fwd hrest (List.singleton_sublist.mp hr')
        exact ⟨x0, y, List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy), hr, hry⟩

theorem RepL.sub2_bwd : ∀ {cs : List (Sh ι)} {xs : List (JVal ι)} {x y : JVal ι}, RepL cs xs →
    List.Sublist [x, y] xs → ∃ cx cy, List.Sublist [cx, cy] cs ∧ Rep cx x ∧ Rep cy y := by
  intro cs
  induction cs with
  | nil => intro xs x y h hs; cases h; simp at hs
  | cons d cs ih =>
    intro xs x y h hs
    cases h with
    | @cons d x0 cs xs hr hrest =>
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, he, hr'⟩
      · obtain ⟨cx, cy, hxy, hx, hy⟩ := ih hrest hs
        exact ⟨cx, cy, hxy.cons _, hx, hy⟩
      · simp at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨cy, hcy, hry⟩ := RepL.mem_bwd hrest (List.singleton_sublist.mp hr')
        exact ⟨d, cy, List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hcy), hr, hry⟩

theorem RepK.length : ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)},
    RepK cs ks f → ks.length = cs.length := by
  intro cs
  induction cs with
  | nil => intro ks f h; cases h; rfl
  | cons c cs ih =>
    intro ks f h
    cases h with
    | @cons c x cs k ks f hk hr hrest => simp [ih hrest]

theorem RepK.mem_fwd : ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)} {c : Sh ι},
    RepK cs ks f → c ∈ cs → ∃ k ∈ ks, ∃ x, f k = some x ∧ Rep c x := by
  intro cs
  induction cs with
  | nil => intro ks f c _ h; simp at h
  | cons d cs ih =>
    intro ks f c h hc
    cases h with
    | @cons d x cs k ks f hk hr hrest =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨k, List.mem_cons_self, x, hk, hr⟩
      · obtain ⟨k0, hk0, y, hy, hry⟩ := ih hrest hc
        exact ⟨k0, List.mem_cons_of_mem _ hk0, y, hy, hry⟩

theorem RepK.mem_bwd : ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)}
    {k : Key} {x : JVal ι}, RepK cs ks f → k ∈ ks → f k = some x → ∃ c ∈ cs, Rep c x := by
  intro cs
  induction cs with
  | nil => intro ks f k x h hk; cases h; simp at hk
  | cons d cs ih =>
    intro ks f k x h hk hx
    cases h with
    | @cons d x0 cs k0 ks f hk0 hr hrest =>
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [hk0] at hx
        cases hx
        exact ⟨d, List.mem_cons_self, hr⟩
      · obtain ⟨c, hc, hrc⟩ := ih hrest hk hx
        exact ⟨c, List.mem_cons_of_mem _ hc, hrc⟩

theorem RepK.sub2_bwd : ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)}
    {k₁ k₂ : Key} {x y : JVal ι}, RepK cs ks f → k₁ ≠ k₂ → k₁ ∈ ks → k₂ ∈ ks →
    f k₁ = some x → f k₂ = some y →
    ∃ cx cy, (List.Sublist [cx, cy] cs ∨ List.Sublist [cy, cx] cs) ∧ Rep cx x ∧ Rep cy y := by
  intro cs
  induction cs with
  | nil => intro ks f k₁ k₂ x y h _ h1; cases h; simp at h1
  | cons d cs ih =>
    intro ks f k₁ k₂ x y h hne h1 h2 hx hy
    cases h with
    | @cons d x0 cs k0 ks f hk0 hr hrest =>
      rcases List.mem_cons.mp h1 with e1 | h1'
      · rcases List.mem_cons.mp h2 with e2 | h2'
        · exact absurd (e1.trans e2.symm) hne
        · subst e1
          rw [hk0] at hx
          cases hx
          obtain ⟨cy, hcy, hry⟩ := RepK.mem_bwd hrest h2' hy
          exact ⟨d, cy, .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hcy)), hr, hry⟩
      · rcases List.mem_cons.mp h2 with e2 | h2'
        · subst e2
          rw [hk0] at hy
          cases hy
          obtain ⟨cx, hcx, hrx⟩ := RepK.mem_bwd hrest h1' hx
          exact ⟨cx, d, .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hcx)), hrx, hr⟩
        · obtain ⟨cx, cy, hs, hrx, hry⟩ := ih hrest hne h1' h2' hx hy
          exact ⟨cx, cy, hs.imp (·.cons _) (·.cons _), hrx, hry⟩

theorem RepK.sub2_fwd : ∀ {cs : List (Sh ι)} {ks : List Key} {f : Key → Option (JVal ι)}
    {cx cy : Sh ι}, ks.Nodup → RepK cs ks f → List.Sublist [cx, cy] cs →
    ∃ k₁ k₂ x y, k₁ ≠ k₂ ∧ f k₁ = some x ∧ f k₂ = some y ∧ Rep cx x ∧ Rep cy y := by
  intro cs
  induction cs with
  | nil => intro ks f cx cy _ h hs; simp at hs
  | cons d cs ih =>
    intro ks f cx cy hnd h hs
    cases h with
    | @cons d x0 cs k0 ks f hk0 hr hrest =>
      have hnd' := List.nodup_cons.mp hnd
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, he, hr'⟩
      · obtain ⟨k₁, k₂, x, y, hne, h1, h2, hx, hy⟩ := ih hnd'.2 hrest hs
        exact ⟨k₁, k₂, x, y, hne, h1, h2, hx, hy⟩
      · simp at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨k, hk, y, hy, hry⟩ := RepK.mem_fwd hrest (List.singleton_sublist.mp hr')
        exact ⟨k0, k, x0, y, fun e => hnd'.1 (e ▸ hk), hk0, hy, hr, hry⟩

/-! ### Trous -/

/-- Les clés d'un objet qui portent une valeur sont celles de la liste. -/
theorem key_mem {ks : List Key} {f : Key → Option (JVal ι)} (hnone : ∀ k, k ∉ ks → f k = none)
    {k : Key} {x : JVal ι} (h : f k = some x) : k ∈ ks := by
  refine Classical.byContradiction fun hc => ?_
  rw [hnone k hc] at h
  cases h

theorem key_exists_iff {ks : List Key} {f : Key → Option (JVal ι)}
    (hnone : ∀ k, k ∉ ks → f k = none) {P : JVal ι → Prop} :
    (∃ k x, f k = some x ∧ P x) ↔ (∃ k ∈ ks, ∃ x, f k = some x ∧ P x) :=
  ⟨fun ⟨k, x, hk, hp⟩ => ⟨k, key_mem hnone hk, x, hk, hp⟩,
   fun ⟨k, _, x, hk, hp⟩ => ⟨k, x, hk, hp⟩⟩

theorem Sh.mem_holesL {i : ι} {cs : List (Sh ι)} : i ∈ Sh.holesL cs ↔ ∃ c ∈ cs, i ∈ c.holes := by
  induction cs with
  | nil => simp [Sh.holesL]
  | cons c cs ih => simp [Sh.holesL, ih]

theorem Occ.arr_iff {i : ι} {xs : List (JVal ι)} : Occ i (.arr xs) ↔ ∃ x ∈ xs, Occ i x := by
  constructor
  · intro h
    cases h with
    | arr hm ho => exact ⟨_, hm, ho⟩
  · rintro ⟨x, hx, ho⟩
    exact .arr hx ho

theorem Occ.obj_iff {i : ι} {f : Key → Option (JVal ι)} :
    Occ i (.obj f) ↔ ∃ k x, f k = some x ∧ Occ i x := by
  constructor
  · intro h
    cases h with
    | obj hk ho => exact ⟨_, _, hk, ho⟩
  · rintro ⟨k, x, hk, ho⟩
    exact .obj hk ho

theorem Rep.occ_aux (n : Nat) : ∀ (s : Sh ι) (v : JVal ι), s.size < n → Rep s v →
    ∀ i, (Occ i v ↔ i ∈ s.holes) := by
  induction n with
  | zero => intro s v h; omega
  | succ n ih =>
    intro s v hs h i
    cases s with
    | var j =>
      cases h
      constructor
      · intro ho
        cases ho
        simp [Sh.holes]
      · intro hi
        simp [Sh.holes] at hi
        subst hi
        exact .var
    | sc c =>
      cases h
      constructor
      · intro ho; cases ho
      · intro hi; simp [Sh.holes] at hi
    | arr cs =>
      cases h with
      | arr hL =>
        have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
        have := RepL.exists_iff (P := Occ i) (Q := fun c => i ∈ c.holes) hL
          (fun c hc x hx => ih c x (hlt c hc) hx i)
        rw [Occ.arr_iff, this]
        exact Sh.mem_holesL.symm
    | obj cs =>
      cases h with
      | obj ks hnd hK hnone =>
        have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
        have := RepK.exists_iff (P := Occ i) (Q := fun c => i ∈ c.holes) hK
          (fun c hc x hx => ih c x (hlt c hc) hx i)
        rw [Occ.obj_iff, key_exists_iff hnone, this]
        exact Sh.mem_holesL.symm

/-- Les trous d'une valeur sont ceux de sa forme. -/
theorem Rep.occ {s : Sh ι} {v : JVal ι} (h : Rep s v) (i : ι) : Occ i v ↔ i ∈ s.holes :=
  Rep.occ_aux (s.size + 1) s v (Nat.lt_succ_self _) h i

/-! ### Relations entre trous -/

theorem Rep.lca_aux (n : Nat) : ∀ (s : Sh ι) (v : JVal ι), s.size < n → Rep s v →
    ∀ i j r, (Lca i j r v ↔ LcaS i j r s) := by
  induction n with
  | zero => intro s v h; omega
  | succ n ih =>
    intro s v hs h i j r
    cases s with
    | var a =>
      cases h
      constructor <;> intro hl <;> cases hl
    | sc c =>
      cases h
      constructor <;> intro hl <;> cases hl
    | arr cs =>
      cases h with
      | arr hL =>
        have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
        have hPQ : ∀ c ∈ cs, ∀ x, Rep c x → (Lca i j r x ↔ LcaS i j r c) :=
          fun c hc x hx => ih c x (hlt c hc) hx i j r
        constructor
        · intro hl
          cases hl with
          | arrH hsub hi hj =>
            obtain ⟨cx, cy, hs', hrx, hry⟩ := RepL.sub2_bwd hL hsub
            exact .arrH hs' ((Rep.occ hrx i).mp hi) ((Rep.occ hry j).mp hj)
          | inArr hm hl =>
            obtain ⟨c, hc, hrc⟩ := RepL.mem_bwd hL hm
            exact .inArr hc ((hPQ c hc _ hrc).mp hl)
        · intro hl
          cases hl with
          | arrH hsub hi hj =>
            obtain ⟨x, y, hs', hrx, hry⟩ := RepL.sub2_fwd hL hsub
            exact .arrH hs' ((Rep.occ hrx i).mpr hi) ((Rep.occ hry j).mpr hj)
          | inArr hm hl =>
            obtain ⟨x, hx, hrx⟩ := RepL.mem_fwd hL hm
            exact .inArr hx ((hPQ _ hm _ hrx).mpr hl)
    | obj cs =>
      cases h with
      | obj ks hnd hK hnone =>
        have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
        have hPQ : ∀ c ∈ cs, ∀ x, Rep c x → (Lca i j r x ↔ LcaS i j r c) :=
          fun c hc x hx => ih c x (hlt c hc) hx i j r
        constructor
        · intro hl
          cases hl with
          | objH hne h1 h2 hi hj =>
            obtain ⟨cx, cy, hsub, hrx, hry⟩ :=
              RepK.sub2_bwd hK hne (key_mem hnone h1) (key_mem hnone h2) h1 h2
            exact .objH hsub ((Rep.occ hrx i).mp hi) ((Rep.occ hry j).mp hj)
          | inObj hk hl =>
            obtain ⟨c, hc, hrc⟩ := RepK.mem_bwd hK (key_mem hnone hk) hk
            exact .inObj hc ((hPQ c hc _ hrc).mp hl)
        · intro hl
          cases hl with
          | objH hsub hi hj =>
            rcases hsub with hs' | hs'
            · obtain ⟨k₁, k₂, x, y, hne, h1, h2, hrx, hry⟩ := RepK.sub2_fwd hnd hK hs'
              exact .objH hne h1 h2 ((Rep.occ hrx i).mpr hi) ((Rep.occ hry j).mpr hj)
            · obtain ⟨k₁, k₂, y, x, hne, h1, h2, hry, hrx⟩ := RepK.sub2_fwd hnd hK hs'
              exact .objH hne.symm h2 h1 ((Rep.occ hrx i).mpr hi) ((Rep.occ hry j).mpr hj)
          | inObj hm hl =>
            obtain ⟨k, hk, x, hfk, hrx⟩ := RepK.mem_fwd hK hm
            exact .inObj hfk ((hPQ _ hm _ hrx).mpr hl)

/-- Les relations entre trous d'une valeur sont celles de sa forme. -/
theorem Rep.lca {s : Sh ι} {v : JVal ι} (h : Rep s v) (i j : ι) (r : Rel) :
    Lca i j r v ↔ LcaS i j r s :=
  Rep.lca_aux (s.size + 1) s v (Nat.lt_succ_self _) h i j r

/-! ### Ordre des enfants -/

theorem PEqL.rep : ∀ {cs ds : List (Sh ι)}, PEqL cs ds →
    (∀ c ∈ cs, ∀ d, PEq c d → ∀ x, Rep c x → Rep d x) → ∀ {xs : List (JVal ι)},
    RepL cs xs → RepL ds xs := by
  intro cs
  induction cs with
  | nil =>
    intro ds hp _ xs hr
    cases hp
    cases hr
    exact .nil
  | cons c cs ih =>
    intro ds hp hih xs hr
    cases hp with
    | @cons c d cs ds hcd hrest =>
      cases hr with
      | @cons c x cs xs hx hxs =>
        exact .cons (hih c List.mem_cons_self d hcd x hx)
          (ih hrest (fun e he => hih e (List.mem_cons_of_mem _ he)) hxs)

/-- Insérer un enfant au milieu d'une réalisation de `ds₁ ++ ds₂`. -/
theorem RepK.insert {d : Sh ι} {x : JVal ι} {k : Key} {f : Key → Option (JVal ι)}
    (hk : f k = some x) (hd : Rep d x) :
    ∀ {ds₁ ds₂ : List (Sh ι)} {ks : List Key}, RepK (ds₁ ++ ds₂) ks f →
      ∃ ks', RepK (ds₁ ++ d :: ds₂) ks' f ∧ ks'.Perm (k :: ks) := by
  intro ds₁
  induction ds₁ with
  | nil =>
    intro ds₂ ks h
    exact ⟨k :: ks, .cons hk hd h, List.Perm.refl _⟩
  | cons e ds₁ ih =>
    intro ds₂ ks h
    cases h with
    | @cons e y cs k0 ks f hk0 hr hrest =>
      obtain ⟨ks', hK, hperm⟩ := ih hrest
      exact ⟨k0 :: ks', .cons hk0 hr hK,
        (List.Perm.cons k0 hperm).trans (List.Perm.swap k k0 ks)⟩

theorem PEqP.rep : ∀ {cs ds : List (Sh ι)}, PEqP cs ds →
    (∀ c ∈ cs, ∀ d, PEq c d → ∀ x, Rep c x → Rep d x) →
    ∀ {ks : List Key} {f : Key → Option (JVal ι)}, RepK cs ks f →
      ∃ ks', RepK ds ks' f ∧ ks'.Perm ks := by
  intro cs
  induction cs with
  | nil =>
    intro ds hp _ ks f hr
    cases hp
    cases hr
    exact ⟨[], .nil, List.Perm.refl _⟩
  | cons c cs ih =>
    intro ds hp hih ks f hr
    cases hp with
    | @pick c d cs ds₁ ds₂ hcd hrest =>
      cases hr with
      | @cons c x cs k ks f hk hx hxs =>
        obtain ⟨ks₁, hK₁, hperm₁⟩ :=
          ih hrest (fun e he => hih e (List.mem_cons_of_mem _ he)) hxs
        obtain ⟨ks₂, hK₂, hperm₂⟩ :=
          RepK.insert (d := d) hk (hih c List.mem_cons_self d hcd x hx) hK₁
        exact ⟨ks₂, hK₂, hperm₂.trans (List.Perm.cons k hperm₁)⟩

theorem Rep.peq_aux (n : Nat) : ∀ (s s' : Sh ι) (v : JVal ι), s.size < n → PEq s s' →
    Rep s v → Rep s' v := by
  induction n with
  | zero => intro s s' v h; omega
  | succ n ih =>
    intro s s' v hs hp hr
    cases hp with
    | var i => exact hr
    | sc c => exact hr
    | arr hL =>
      rename_i cs ds
      have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
      cases hr with
      | arr hxs =>
        exact .arr (PEqL.rep hL (fun c hc d hcd x hx => ih c d x (hlt c hc) hcd hx) hxs)
    | obj hP =>
      rename_i cs ds
      have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
      cases hr with
      | obj ks hnd hK hnone =>
        obtain ⟨ks', hK', hperm⟩ :=
          PEqP.rep hP (fun c hc d hcd x hx => ih c d x (hlt c hc) hcd hx) hK
        exact .obj ks' (hperm.nodup_iff.mpr hnd) hK'
          (fun k hk => hnone k (fun hm => hk (hperm.mem_iff.mpr hm)))

/-- Deux formes égales à l'ordre près des enfants des objets ont les mêmes réalisations. -/
theorem Rep.peq {s s' : Sh ι} {v : JVal ι} (h : PEq s s') (hr : Rep s v) : Rep s' v :=
  Rep.peq_aux (s.size + 1) s s' v (Nat.lt_succ_self _) h hr

/-! ### Changement de clés -/

/-- Relation entre deux listes, position par position. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Pairs R as bs → Pairs R (a :: as) (b :: bs)

theorem Pairs.mono {α β : Type} {R S : α → β → Prop} :
    ∀ {A : List α} {B : List β}, Pairs R A B → (∀ a ∈ A, ∀ b, R a b → S a b) → Pairs S A B := by
  intro A B h
  induction h with
  | nil => intro _; exact .nil
  | cons hr _ ih =>
    intro hm
    exact .cons (hm _ List.mem_cons_self _ hr) (ih (fun a ha b hb => hm a (List.mem_cons_of_mem _ ha) b hb))

theorem Pairs.right {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, Pairs R A B → ∀ {b}, b ∈ B → ∃ a ∈ A, R a b := by
  intro A B h
  induction h with
  | nil => intro b hb; simp at hb
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem Pairs.tri {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} :
    ∀ {A : List α} {B : List β} {C : List γ}, Pairs R A B → Pairs S B C → Pairs T A C →
      Pairs (fun a c => ∃ b, R a b ∧ S b c ∧ T a c) A C := by
  intro A B C h
  induction h generalizing C with
  | nil =>
    intro h2 h3
    cases h2
    cases h3
    exact .nil
  | cons hr _ ih =>
    intro h2 h3
    cases h2 with
    | cons hs hs' =>
      cases h3 with
      | cons ht ht' => exact .cons ⟨_, hr, hs, ht⟩ (ih hs' ht')

/-- Renommer en une fois une liste de clés vers une liste de clés absentes. -/
theorem bulk_rename : ∀ (A B : List Key) (g : Key → Option (JVal ι)),
    A.length = B.length → A.Nodup → B.Nodup → (∀ a ∈ A, g a ≠ none) → (∀ b ∈ B, g b = none) →
    ∃ g', Steps A.length (.obj g) (.obj g') ∧ (∀ k, k ∉ A → k ∉ B → g' k = g k) ∧
      Pairs (fun a b => g' b = g a) A B ∧ (∀ a ∈ A, a ∉ B → g' a = none) := by
  intro A
  induction A with
  | nil =>
    intro B g hl _ _ _ _
    cases B with
    | nil => exact ⟨g, .refl _, fun _ _ _ => rfl, .nil, by simp⟩
    | cons b B => simp at hl
  | cons a A ih =>
    intro B g hl hA hB hga hgb
    cases B with
    | nil => simp at hl
    | cons b B =>
      have hA' := List.nodup_cons.mp hA
      have hB' := List.nodup_cons.mp hB
      have hga' : g a ≠ none := hga a List.mem_cons_self
      have hgb' : g b = none := hgb b List.mem_cons_self
      obtain ⟨x, hx⟩ : ∃ x, g a = some x := by
        cases h : g a with
        | none => exact absurd h hga'
        | some x => exact ⟨x, rfl⟩
      have hab : a ≠ b := fun e => by rw [e, hgb'] at hx; cases hx
      have hop : Step (.obj g) (.obj (upd (upd g a none) b (some x))) :=
        .op (.ren hx hgb')
      -- propriétés de la clé a' ∈ A
      have hA_ne_a : ∀ a' ∈ A, a' ≠ a := fun a' ha' e => hA'.1 (e ▸ ha')
      have hA_ne_b : ∀ a' ∈ A, a' ≠ b := fun a' ha' e => by
        have := hga a' (List.mem_cons_of_mem _ ha')
        rw [e, hgb'] at this
        exact this rfl
      have hB_ne_a : ∀ b' ∈ B, b' ≠ a := fun b' hb' e => by
        have := hgb b' (List.mem_cons_of_mem _ hb')
        rw [e, hx] at this
        cases this
      have hB_ne_b : ∀ b' ∈ B, b' ≠ b := fun b' hb' e => hB'.1 (e ▸ hb')
      obtain ⟨g', hs, p1, p2, p3⟩ := ih B (upd (upd g a none) b (some x))
        (by simpa using hl) hA'.2 hB'.2
        (fun a' ha' => by
          simp [upd, hA_ne_a a' ha', hA_ne_b a' ha']
          exact hga a' (List.mem_cons_of_mem _ ha'))
        (fun b' hb' => by
          simp [upd, hB_ne_a b' hb', hB_ne_b b' hb']
          exact hgb b' (List.mem_cons_of_mem _ hb'))
      have haB : a ∉ B := fun h => hB_ne_a a h rfl
      have hbA : b ∉ A := fun h => hA_ne_b b h rfl
      refine ⟨g', .cons hop hs, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        have hka : k ≠ a := fun e => hk1 (e ▸ List.mem_cons_self)
        have hkb : k ≠ b := fun e => hk2 (e ▸ List.mem_cons_self)
        rw [p1 k (fun h => hk1 (List.mem_cons_of_mem _ h)) (fun h => hk2 (List.mem_cons_of_mem _ h))]
        simp [upd, hka, hkb]
      · refine .cons ?_ (p2.mono ?_)
        · rw [p1 b hbA (fun h => hB'.1 h)]
          simp [upd, hx]
        · intro a' ha' b' hb'
          rw [hb']
          simp [upd, hA_ne_a a' ha', hA_ne_b a' ha']
      · intro a'' ha'' hb''
        rcases List.mem_cons.mp ha'' with rfl | ha''
        · rw [p1 a'' hA'.1 haB]
          have : a'' ≠ b := fun e => hb'' (e ▸ List.mem_cons_self)
          simp [upd, this]
        · exact p3 a'' ha'' (fun h => hb'' (List.mem_cons_of_mem _ h))

/-- `n` clés consécutives à partir de `F`. -/
def fresh : Nat → Nat → List Nat
  | _, 0 => []
  | F, n + 1 => F :: fresh (F + 1) n

theorem fresh_length : ∀ (F n : Nat), (fresh F n).length = n := by
  intro F n
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp [fresh, ih]

theorem fresh_ge : ∀ (n F : Nat), ∀ k ∈ fresh F n, F ≤ k := by
  intro n
  induction n with
  | zero => intro F k hk; simp [fresh] at hk
  | succ n ih =>
    intro F k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Nat.le_refl _
    · have := ih (F + 1) k hk
      omega

theorem fresh_nodup : ∀ (n F : Nat), (fresh F n).Nodup := by
  intro n
  induction n with
  | zero => intro F; exact List.nodup_nil
  | succ n ih =>
    intro F
    exact List.nodup_cons.mpr ⟨fun hm => by have := fresh_ge n (F + 1) F hm; omega, ih (F + 1)⟩

theorem exists_bound : ∀ L : List Nat, ∃ F, ∀ k ∈ L, k < F := by
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨max (a + 1) F, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · have := hF k hk
      omega

theorem RepK.congr : ∀ {cs : List (Sh ι)} {ks : List Key} {f h : Key → Option (JVal ι)},
    RepK cs ks f → (∀ k ∈ ks, f k = h k) → RepK cs ks h := by
  intro cs
  induction cs with
  | nil => intro ks f h hr _; cases hr; exact .nil
  | cons c cs ih =>
    intro ks f h hr hfh
    cases hr with
    | @cons c x cs k ks f hk hx hrest =>
      refine .cons ?_ hx (ih hrest (fun k' hk' => hfh k' (List.mem_cons_of_mem _ hk')))
      rw [← hfh k List.mem_cons_self]
      exact hk

/-- Étape 1 : transformer chaque valeur en place, sans toucher aux clés. -/
theorem rekey_values : ∀ (cs : List (Sh ι)),
    (∀ c ∈ cs, ∀ x y, Rep c x → Rep c y → Within (2 * c.props) x y) →
    ∀ (ks ks' : List Key) (f f' : Key → Option (JVal ι)), RepK cs ks f → RepK cs ks' f' →
      ks.Nodup →
      ∃ g, Within (2 * Sh.propsL cs) (.obj f) (.obj g) ∧ (∀ k, k ∉ ks → g k = f k) ∧
        (∀ k ∈ ks, g k ≠ none) ∧ Pairs (fun k k' => g k = f' k') ks ks' := by
  intro cs
  induction cs with
  | nil =>
    intro _ ks ks' f f' h h' _
    cases h
    cases h'
    exact ⟨f, Within.mono (Nat.zero_le _) (Within.refl _), fun _ _ => rfl, by simp, .nil⟩
  | cons c cs ih =>
    intro hch ks ks' f f' h h' hnd
    cases h with
    | @cons c x cs k ks f hk hx hrest =>
      cases h' with
      | @cons c y cs k' ks' f' hk' hy hrest' =>
        have hnd' := List.nodup_cons.mp hnd
        have hw : Within (2 * c.props) x y := hch c List.mem_cons_self x y hx hy
        have hrest1 : RepK cs ks (upd f k (some y)) :=
          RepK.congr hrest (fun k0 hk0 => by
            have : k0 ≠ k := fun e => hnd'.1 (e ▸ hk0)
            simp [upd, this])
        obtain ⟨g, hwg, hgout, hgne, hP⟩ :=
          ih (fun d hd => hch d (List.mem_cons_of_mem _ hd)) ks ks' (upd f k (some y)) f'
            hrest1 hrest' hnd'.2
        have hgk : g k = some y := by rw [hgout k hnd'.1]; simp [upd]
        refine ⟨g, ?_, ?_, ?_, .cons (by rw [hgk, hk']) hP⟩
        · refine Within.mono ?_ ((hw.inObj hk).trans hwg)
          simp only [Sh.propsL]
          omega
        · intro k0 hk0
          have h1 : k0 ≠ k := fun e => hk0 (e ▸ List.mem_cons_self)
          rw [hgout k0 (fun h => hk0 (List.mem_cons_of_mem _ h))]
          simp [upd, h1]
        · intro k0 hk0
          rcases List.mem_cons.mp hk0 with rfl | hk0
          · rw [hgk]; simp
          · exact hgne k0 hk0

/-- Cas des tableaux. -/
theorem rekey_arr : ∀ (cs : List (Sh ι)),
    (∀ c ∈ cs, ∀ x y, Rep c x → Rep c y → Within (2 * c.props) x y) →
    ∀ (pre xs ys : List (JVal ι)), RepL cs xs → RepL cs ys →
      Within (2 * Sh.propsL cs) (.arr (pre ++ xs)) (.arr (pre ++ ys)) := by
  intro cs
  induction cs with
  | nil =>
    intro _ pre xs ys h h'
    cases h
    cases h'
    exact Within.mono (Nat.zero_le _) (Within.refl _)
  | cons c cs ih =>
    intro hch pre xs ys h h'
    cases h with
    | @cons c x cs xs hx hxs =>
      cases h' with
      | @cons c y cs ys hy hys =>
        have w1 := (hch c List.mem_cons_self x y hx hy).inArr pre xs
        have w2 := ih (fun d hd => hch d (List.mem_cons_of_mem _ hd)) (pre ++ [y]) xs ys hxs hys
        simp only [List.append_assoc, List.singleton_append] at w2
        refine Within.mono ?_ (w1.trans w2)
        simp only [Sh.propsL]
        omega

theorem Rep.rekey_aux (n : Nat) : ∀ (s : Sh ι) (v v' : JVal ι), s.size < n → Rep s v → Rep s v' →
    Within (2 * s.props) v v' := by
  induction n with
  | zero => intro s v v' h; omega
  | succ n ih =>
    intro s v v' hs h h'
    cases s with
    | var a =>
      cases h
      cases h'
      exact Within.mono (Nat.zero_le _) (Within.refl _)
    | sc c =>
      cases h
      cases h'
      exact Within.mono (Nat.zero_le _) (Within.refl _)
    | arr cs =>
      have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
      have hch : ∀ c ∈ cs, ∀ x y, Rep c x → Rep c y → Within (2 * c.props) x y :=
        fun c hc x y hx hy => ih c x y (hlt c hc) hx hy
      cases h with
      | arr hL =>
        cases h' with
        | arr hL' => exact rekey_arr cs hch [] _ _ hL hL'
    | obj cs =>
      have hlt := Sh.children_lt (by simpa [Sh.size] using hs)
      have hch : ∀ c ∈ cs, ∀ x y, Rep c x → Rep c y → Within (2 * c.props) x y :=
        fun c hc x y hx hy => ih c x y (hlt c hc) hx hy
      cases h with
      | @obj cs f ks hnd hK hnone =>
        cases h' with
        | @obj cs f' ks' hnd' hK' hnone' =>
          obtain ⟨g, hw1, hgout, hgne, hP⟩ := rekey_values cs hch ks ks' f f' hK hK' hnd
          have hlen : ks.length = cs.length := hK.length
          have hlen' : ks'.length = cs.length := hK'.length
          have hgnone : ∀ k, k ∉ ks → g k = none := fun k hk => by
            rw [hgout k hk]; exact hnone k hk
          obtain ⟨F, hF⟩ := exists_bound (ks ++ ks')
          obtain ⟨Fs, hFl, hFn, hFge⟩ : ∃ Fs : List Nat, Fs.length = ks.length ∧ Fs.Nodup ∧
              ∀ k ∈ Fs, F ≤ k :=
            ⟨fresh F ks.length, fresh_length _ _, fresh_nodup _ _, fun k hk => fresh_ge _ _ k hk⟩
          have hFks : ∀ k ∈ ks, k ∉ Fs := fun k hk hm => by
            have := hF k (List.mem_append.mpr (.inl hk))
            have := hFge k hm
            omega
          have hFks' : ∀ k ∈ ks', k ∉ Fs := fun k hk hm => by
            have := hF k (List.mem_append.mpr (.inr hk))
            have := hFge k hm
            omega
          obtain ⟨g1, hs1, p1, p2, p3⟩ := bulk_rename ks Fs g hFl.symm hnd hFn hgne
            (fun b hb => hgnone b (fun hbk => hFks b hbk hb))
          obtain ⟨g2, hs2, q1, q2, q3⟩ := bulk_rename Fs ks' g1 (by omega) hFn hnd'
            (fun a ha => by
              obtain ⟨a0, ha0, h0⟩ := p2.right ha
              rw [h0]
              exact hgne a0 ha0)
            (fun b hb => by
              by_cases hbk : b ∈ ks
              · exact p3 b hbk (hFks' b hb)
              · rw [p1 b hbk (hFks' b hb)]
                exact hgnone b hbk)
          have hg2 : g2 = f' := by
            funext k
            by_cases hk : k ∈ ks'
            · obtain ⟨a, ha, c, h1, h2, h3⟩ := (Pairs.tri p2 q2 hP).right hk
              rw [h2, h1, h3]
            · rw [hnone' k hk]
              by_cases hkF : k ∈ Fs
              · exact q3 k hkF hk
              · rw [q1 k hkF hk]
                by_cases hka : k ∈ ks
                · exact p3 k hka hkF
                · rw [p1 k hka hkF]
                  exact hgnone k hka
          subst hg2
          have hp : (Sh.obj cs).props = cs.length + Sh.propsL cs := rfl
          exact Within.mono (by rw [hp]; omega)
            ((hw1.trans ⟨_, Nat.le_refl _, hs1⟩).trans ⟨_, Nat.le_refl _, hs2⟩)

/-- Deux réalisations d'une même forme ne diffèrent que par leurs clés : on passe de l'une à l'autre
en renommant, au plus deux fois chaque propriété. -/
theorem Rep.rekey {s : Sh ι} {v v' : JVal ι} (h : Rep s v) (h' : Rep s v') :
    Within (2 * s.props) v v' :=
  Rep.rekey_aux (s.size + 1) s v v' (Nat.lt_succ_self _) h h'

end Finitude
