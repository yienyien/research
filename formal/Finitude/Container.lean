/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Lemme du conteneur commun : preuve.

`Step.occ`  : une opération ne crée ni ne supprime aucun trou.
`Step.lca`  : une opération conserve la relation `Lca` entre deux trous.
`Steps.lca` : il en va de même d'une suite d'opérations.
-/
import Finitude.Lca

namespace Finitude

variable {ι : Type}

/-! ### Remplacement d'un enfant -/

theorem Occ.arr_replace {i : ι} {l₁ l₂ : List (JVal ι)} {x y : JVal ι} (hi : Occ i x → Occ i y) :
    Occ i (.arr (l₁ ++ x :: l₂)) → Occ i (.arr (l₁ ++ y :: l₂)) := by
  intro h
  cases h with
  | arr hm ho =>
    rcases List.mem_append.mp hm with hm | hm
    · exact .arr (List.mem_append_left _ hm) ho
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .arr (List.mem_append_right _ List.mem_cons_self) (hi ho)
      · exact .arr (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) ho

theorem Occ.obj_replace {i : ι} {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι}
    (hk : f k = some x) (hi : Occ i x → Occ i y) :
    Occ i (.obj f) → Occ i (.obj (upd f k (some y))) := by
  intro h
  cases h with
  | @obj _ k₁ z h₁ ho =>
    by_cases e : k₁ = k
    · subst e
      rw [hk] at h₁; cases h₁
      exact .obj (k := k₁) (by simp [upd]) (hi ho)
    · exact .obj (k := k₁) (by simp [upd, e, h₁]) ho

theorem Lca.arr_replace {i j : ι} {r : Rel} {l₁ l₂ : List (JVal ι)} {x y : JVal ι}
    (hi : Occ i x → Occ i y) (hj : Occ j x → Occ j y) (hl : Lca i j r x → Lca i j r y) :
    Lca i j r (.arr (l₁ ++ x :: l₂)) → Lca i j r (.arr (l₁ ++ y :: l₂)) := by
  intro h
  cases h with
  | arrH hs oi oj =>
    rcases sub2_cases hs with hs | ⟨rfl, hq⟩ | ⟨rfl, hp⟩
    · exact .arrH (hs.trans (sub_insert l₁ l₂ y)) oi oj
    · exact .arrH (sub2_head l₁ hq) (hi oi) oj
    · exact .arrH (sub2_last l₂ hp) oi (hj oj)
  | inArr hm h' =>
    rcases List.mem_append.mp hm with hm | hm
    · exact .inArr (List.mem_append_left _ hm) h'
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .inArr (List.mem_append_right _ List.mem_cons_self) (hl h')
      · exact .inArr (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) h'

theorem Lca.obj_replace {i j : ι} {r : Rel} {f : Key → Option (JVal ι)} {k : Key} {x y : JVal ι}
    (hk : f k = some x)
    (hi : Occ i x → Occ i y) (hj : Occ j x → Occ j y) (hl : Lca i j r x → Lca i j r y) :
    Lca i j r (.obj f) → Lca i j r (.obj (upd f k (some y))) := by
  intro h
  have same : ∀ k₁ z, k₁ ≠ k → f k₁ = some z → upd f k (some y) k₁ = some z := by
    intro k₁ z e h; simp [upd, e, h]
  have atk : upd f k (some y) k = some y := by simp [upd]
  cases h with
  | @objH _ k₁ k₂ p t hne h₁ h₂ oi oj =>
    by_cases e₁ : k₁ = k
    · subst e₁
      rw [hk] at h₁; cases h₁
      exact .objH hne atk (same k₂ t (Ne.symm hne) h₂) (hi oi) oj
    · by_cases e₂ : k₂ = k
      · subst e₂
        rw [hk] at h₂; cases h₂
        exact .objH hne (same k₁ p e₁ h₁) atk oi (hj oj)
      · exact .objH hne (same k₁ p e₁ h₁) (same k₂ t e₂ h₂) oi oj
  | @inObj _ k₁ z _ h₁ h' =>
    by_cases e₁ : k₁ = k
    · subst e₁
      rw [hk] at h₁; cases h₁
      exact .inObj atk (hl h')
    · exact .inObj (same k₁ z e₁ h₁) h'

/-! ### Une opération à la racine conserve les trous -/

theorem Op.occ {u v : JVal ι} (h : Op u v) (i : ι) : Occ i u ↔ Occ i v := by
  cases h with
  | chg _ => constructor <;> (intro h; cases h)
  | @addA l₁ l₂ x hx =>
    constructor
    · intro h
      cases h with
      | arr hm ho => exact .arr ((sub_insert l₁ l₂ x).subset hm) ho
    · intro h
      cases h with
      | arr hm ho =>
        rcases List.mem_append.mp hm with hm | hm
        · exact .arr (List.mem_append_left _ hm) ho
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact absurd ho (hx.not_occ i)
          · exact .arr (List.mem_append_right _ hm) ho
  | @addO f k x hk hx =>
    constructor
    · refine Occ.obj_reindex id ?_
      intro k₁ z h₁ _
      have : k₁ ≠ k := by intro e; subst e; simp [hk] at h₁
      simp [upd, this, h₁]
    · refine Occ.obj_reindex id ?_
      intro k₁ z h₁ ho
      by_cases e : k₁ = k
      · subst e
        simp [upd] at h₁; subst h₁
        exact absurd ho (hx.not_occ i)
      · simpa [upd, e] using h₁
  | @ren f k k' x hk hk' =>
    have hkk : k ≠ k' := by intro e; subst e; simp [hk'] at hk
    constructor
    · refine Occ.obj_reindex (fun a => if a = k then k' else a) ?_
      intro k₁ z h₁ _
      by_cases e : k₁ = k
      · subst e
        rw [hk] at h₁; cases h₁
        simp [upd]
      · have e' : k₁ ≠ k' := by intro e'; subst e'; simp [hk'] at h₁
        simp [upd, e, e', h₁]
    · refine Occ.obj_reindex (fun a => if a = k' then k else a) ?_
      intro k₁ z h₁ _
      by_cases e' : k₁ = k'
      · subst e'
        simp [upd] at h₁; subst h₁
        simp [hk]
      · have e : k₁ ≠ k := by intro e; subst e; simp [upd, e'] at h₁
        simp [upd, e, e'] at h₁
        simp [e', h₁]
  | wrapA x =>
    constructor
    · intro h; exact .arr (List.mem_singleton_self _) h
    · intro h
      cases h with
      | arr hm ho => simp at hm; subst hm; exact ho
  | wrapO k x =>
    constructor
    · intro h; exact .obj (k := k) (by simp [single]) h
    · intro h
      cases h with
      | obj hk ho =>
        simp [single] at hk
        obtain ⟨_, rfl⟩ := hk
        exact ho
  | grpA l₁ seg l₂ =>
    constructor
    · intro h
      cases h with
      | arr hm ho =>
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact .arr (List.mem_append_left _ hm) ho
          · exact .arr (List.mem_append_right _ List.mem_cons_self) (.arr hm ho)
        · exact .arr (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) ho
    · intro h
      cases h with
      | arr hm ho =>
        rcases List.mem_append.mp hm with hm | hm
        · exact .arr (List.mem_append_left _ (List.mem_append_left _ hm)) ho
        · rcases List.mem_cons.mp hm with rfl | hm
          · cases ho with
            | arr hm' ho' => exact .arr (List.mem_append_left _ (List.mem_append_right _ hm')) ho'
          · exact .arr (List.mem_append_right _ hm) ho
  | @grpO f q k hq =>
    constructor
    · intro h
      cases h with
      | @obj _ k₁ z h₁ ho =>
        by_cases hq₁ : q k₁ = true
        · have hin : Occ i (.obj (fun y => if q y then f y else none)) :=
            .obj (k := k₁) (by simp [hq₁, h₁]) ho
          exact .obj (k := k) (by simp [group]) hin
        · have hne : k₁ ≠ k := by
            intro e; subst e
            rcases hq with hq | hq
            · exact hq₁ hq
            · simp [hq] at h₁
          exact .obj (k := k₁) (by simp [group, hne, hq₁, h₁]) ho
    · intro h
      cases h with
      | @obj _ k₁ z h₁ ho =>
        by_cases e : k₁ = k
        · subst e
          simp [group] at h₁; subst h₁
          cases ho with
          | @obj _ k₂ w h₂ ho₂ =>
            by_cases hq₂ : q k₂ = true
            · simp [hq₂] at h₂; exact .obj h₂ ho₂
            · simp [hq₂] at h₂
        · by_cases hq₁ : q k₁ = true
          · simp [group, e, hq₁] at h₁
          · simp [group, e, hq₁] at h₁; exact .obj h₁ ho

/-! ### Une opération à la racine conserve la relation entre deux trous -/

theorem Op.lca_mp {u v : JVal ι} (h : Op u v) (i j : ι) (r : Rel) : Lca i j r u → Lca i j r v := by
  cases h with
  | chg _ => intro h; cases h
  | @addA l₁ l₂ x hx =>
    intro h
    cases h with
    | arrH hs hi hj => exact .arrH (hs.trans (sub_insert l₁ l₂ x)) hi hj
    | inArr hm hl => exact .inArr ((sub_insert l₁ l₂ x).subset hm) hl
  | @addO f k x hk hx =>
    refine Lca.obj_reindex id ?_ ?_
    · intro k₁ z h₁ _
      have : k₁ ≠ k := by intro e; subst e; simp [hk] at h₁
      simp [upd, this, h₁]
    · intro _ _ _ _ _ _ _ _ e; exact e
  | @ren f k k' x hk hk' =>
    refine Lca.obj_reindex (fun a => if a = k then k' else a) ?_ ?_
    · intro k₁ z h₁ _
      by_cases e : k₁ = k
      · subst e
        rw [hk] at h₁; cases h₁
        simp [upd]
      · have e' : k₁ ≠ k' := by intro e'; subst e'; simp [hk'] at h₁
        simp [upd, e, e', h₁]
    · intro k₁ k₂ p t h₁ h₂ _ _ e
      have n₁ : k₁ ≠ k' := by intro e'; subst e'; simp [hk'] at h₁
      have n₂ : k₂ ≠ k' := by intro e'; subst e'; simp [hk'] at h₂
      by_cases e₁ : k₁ = k <;> by_cases e₂ : k₂ = k <;> simp [e₁, e₂] at e
      · rw [e₁, e₂]
      · exact absurd e.symm n₂
      · exact absurd e n₁
      · exact e
  | wrapA x => intro h; exact .inArr (List.mem_singleton_self _) h
  | wrapO k x => intro h; exact .inObj (k := k) (by simp [single]) h
  | grpA l₁ seg l₂ =>
    intro h
    cases h with
    | arrH hs hi hj =>
      rcases sub2_append hs with h | ⟨hp, hq⟩ | h
      · rcases sub2_append h with h | ⟨hp, hq⟩ | h
        · exact .arrH (List.sublist_append_of_sublist_left h) hi hj
        · exact .arrH (sub2_last l₂ hp) hi (.arr hq hj)
        · exact .inArr (List.mem_append_right _ List.mem_cons_self) (.arrH h hi hj)
      · rcases List.mem_append.mp hp with hp | hp
        · exact .arrH (sub2_of_mem hp (List.mem_cons_of_mem _ hq)) hi hj
        · exact .arrH (sub2_head l₁ hq) (.arr hp hi) hj
      · exact .arrH (List.sublist_append_of_sublist_right (List.Sublist.cons _ h)) hi hj
    | inArr hm hl =>
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact .inArr (List.mem_append_left _ hm) hl
        · exact .inArr (List.mem_append_right _ List.mem_cons_self) (.inArr hm hl)
      · exact .inArr (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) hl
  | @grpO f q k hq =>
    intro h
    have hg : group f q k k = some (.obj (fun y => if q y then f y else none)) := by simp [group]
    have houter : ∀ k₁ z, f k₁ = some z → q k₁ ≠ true → k₁ ≠ k ∧ group f q k k₁ = some z := by
      intro k₁ z h₁ hq₁
      have hne : k₁ ≠ k := by
        intro e; subst e
        rcases hq with hq | hq
        · exact hq₁ hq
        · simp [hq] at h₁
      exact ⟨hne, by simp [group, hne, hq₁, h₁]⟩
    cases h with
    | @objH _ k₁ k₂ p t hne h₁ h₂ hi hj =>
      by_cases q₁ : q k₁ = true <;> by_cases q₂ : q k₂ = true
      · exact .inObj hg (.objH hne (by simp [q₁, h₁]) (by simp [q₂, h₂]) hi hj)
      · obtain ⟨n₂, g₂⟩ := houter k₂ t h₂ q₂
        exact .objH (Ne.symm n₂) hg g₂ (.obj (k := k₁) (by simp [q₁, h₁]) hi) hj
      · obtain ⟨n₁, g₁⟩ := houter k₁ p h₁ q₁
        exact .objH n₁ g₁ hg hi (.obj (k := k₂) (by simp [q₂, h₂]) hj)
      · obtain ⟨_, g₁⟩ := houter k₁ p h₁ q₁
        obtain ⟨_, g₂⟩ := houter k₂ t h₂ q₂
        exact .objH hne g₁ g₂ hi hj
    | @inObj _ k₁ z _ h₁ hl =>
      by_cases q₁ : q k₁ = true
      · exact .inObj hg (.inObj (k := k₁) (by simp [q₁, h₁]) hl)
      · exact .inObj (houter k₁ z h₁ q₁).2 hl

theorem Op.lca_mpr {u v : JVal ι} (h : Op u v) (i j : ι) (r : Rel) : Lca i j r v → Lca i j r u := by
  cases h with
  | chg _ => intro h; cases h
  | @addA l₁ l₂ x hx =>
    intro h
    cases h with
    | arrH hs hi hj =>
      rcases List.sublist_or_mem_of_sublist hs with hs | hm
      · exact .arrH hs hi hj
      · simp at hm
        rcases hm with rfl | rfl
        · exact absurd hi (hx.not_occ i)
        · exact absurd hj (hx.not_occ j)
    | inArr hm hl =>
      rcases List.mem_append.mp hm with hm | hm
      · exact .inArr (List.mem_append_left _ hm) hl
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hl (hx.not_lca i j r)
        · exact .inArr (List.mem_append_right _ hm) hl
  | @addO f k x hk hx =>
    refine Lca.obj_reindex id ?_ ?_
    · intro k₁ z h₁ ho
      by_cases e : k₁ = k
      · subst e
        simp [upd] at h₁; subst h₁
        rcases ho with ho | ho
        · exact absurd ho (hx.not_occ i)
        · exact absurd ho (hx.not_occ j)
      · simpa [upd, e] using h₁
    · intro _ _ _ _ _ _ _ _ e; exact e
  | @ren f k k' x hk hk' =>
    have hkk : k ≠ k' := by intro e; subst e; simp [hk'] at hk
    have absent : ∀ z, upd (upd f k none) k' (some x) k ≠ some z := by
      intro z; simp [upd, hkk]
    refine Lca.obj_reindex (fun a => if a = k' then k else a) ?_ ?_
    · intro k₁ z h₁ _
      by_cases e' : k₁ = k'
      · subst e'
        simp [upd] at h₁; subst h₁
        simp [hk]
      · have e : k₁ ≠ k := by intro e; subst e; exact absent z h₁
        simp [upd, e, e'] at h₁
        simp [e', h₁]
    · intro k₁ k₂ p t h₁ h₂ _ _ e
      have n₁ : k₁ ≠ k := by intro e₁; subst e₁; exact absent p h₁
      have n₂ : k₂ ≠ k := by intro e₂; subst e₂; exact absent t h₂
      by_cases e₁ : k₁ = k' <;> by_cases e₂ : k₂ = k' <;> simp [e₁, e₂] at e
      · rw [e₁, e₂]
      · exact absurd e.symm n₂
      · exact absurd e n₁
      · exact e
  | wrapA x =>
    intro h
    cases h with
    | arrH hs _ _ => have := hs.length_le; simp at this
    | inArr hm hl => simp at hm; subst hm; exact hl
  | wrapO k x =>
    intro h
    cases h with
    | objH hne h₁ h₂ _ _ =>
      simp [single] at h₁ h₂
      exact absurd (h₁.1.trans h₂.1.symm) hne
    | inObj hk hl =>
      simp [single] at hk
      obtain ⟨_, rfl⟩ := hk
      exact hl
  | grpA l₁ seg l₂ =>
    intro h
    cases h with
    | arrH hs hi hj =>
      rcases sub2_cases hs with hs | ⟨rfl, hq⟩ | ⟨rfl, hp⟩
      · have : List.Sublist (l₁ ++ l₂) (l₁ ++ seg ++ l₂) := by
          rw [List.append_assoc]
          exact (List.sublist_append_right seg l₂).append_left l₁
        exact .arrH (hs.trans this) hi hj
      · cases hi with
        | arr hz hi' => exact .arrH (sub2_of_mem (List.mem_append_right _ hz) hq) hi' hj
      · cases hj with
        | arr hz hj' =>
          exact .arrH (List.sublist_append_of_sublist_left (sub2_of_mem hp hz)) hi hj'
    | inArr hm hl =>
      rcases List.mem_append.mp hm with hm | hm
      · exact .inArr (List.mem_append_left _ (List.mem_append_left _ hm)) hl
      · rcases List.mem_cons.mp hm with rfl | hm
        · cases hl with
          | arrH hs hi hj =>
            have : List.Sublist seg (l₁ ++ seg ++ l₂) :=
              List.sublist_append_of_sublist_left (List.sublist_append_right l₁ seg)
            exact .arrH (hs.trans this) hi hj
          | inArr hz hl' => exact .inArr (List.mem_append_left _ (List.mem_append_right _ hz)) hl'
        · exact .inArr (List.mem_append_right _ hm) hl
  | @grpO f q k hq =>
    intro h
    have inner : ∀ a w, (if q a then f a else none) = some w → q a = true ∧ f a = some w := by
      intro a w h
      by_cases qa : q a = true
      · simp [qa] at h; exact ⟨qa, h⟩
      · simp [qa] at h
    have outer : ∀ k₁ z, k₁ ≠ k → group f q k k₁ = some z → q k₁ ≠ true ∧ f k₁ = some z := by
      intro k₁ z e h
      by_cases q₁ : q k₁ = true
      · simp [group, e, q₁] at h
      · simp [group, e, q₁] at h; exact ⟨q₁, h⟩
    cases h with
    | @objH _ k₁ k₂ p t hne h₁ h₂ hi hj =>
      by_cases e₁ : k₁ = k
      · subst e₁
        simp [group] at h₁; subst h₁
        obtain ⟨q₂, f₂⟩ := outer k₂ t (Ne.symm hne) h₂
        cases hi with
        | @obj _ a w ha hi' =>
          obtain ⟨qa, fa⟩ := inner a w ha
          have : a ≠ k₂ := by intro e; subst e; exact q₂ qa
          exact .objH this fa f₂ hi' hj
      · by_cases e₂ : k₂ = k
        · subst e₂
          simp [group] at h₂; subst h₂
          obtain ⟨q₁, f₁⟩ := outer k₁ p e₁ h₁
          cases hj with
          | @obj _ a w ha hj' =>
            obtain ⟨qa, fa⟩ := inner a w ha
            have : k₁ ≠ a := by intro e; subst e; exact q₁ qa
            exact .objH this f₁ fa hi hj'
        · obtain ⟨_, f₁⟩ := outer k₁ p e₁ h₁
          obtain ⟨_, f₂⟩ := outer k₂ t e₂ h₂
          exact .objH hne f₁ f₂ hi hj
    | @inObj _ k₁ z _ h₁ hl =>
      by_cases e₁ : k₁ = k
      · subst e₁
        simp [group] at h₁; subst h₁
        cases hl with
        | @objH _ a b p t hne ha hb hi hj =>
          obtain ⟨_, fa⟩ := inner a p ha
          obtain ⟨_, fb⟩ := inner b t hb
          exact .objH hne fa fb hi hj
        | @inObj _ a w _ ha hl' =>
          obtain ⟨_, fa⟩ := inner a w ha
          exact .inObj fa hl'
      · exact .inObj (outer k₁ z e₁ h₁).2 hl

/-! ### Le lemme, pour une opération puis pour une suite -/

/-- Une opération ne crée ni ne supprime aucun trou. -/
theorem Step.occ {u v : JVal ι} (h : Step u v) (i : ι) : Occ i u ↔ Occ i v := by
  induction h with
  | op h => exact h.occ i
  | inv h => exact (h.occ i).symm
  | inArr _ ih => exact ⟨Occ.arr_replace ih.mp, Occ.arr_replace ih.mpr⟩
  | @inObj f k x y hk _ ih =>
    refine ⟨Occ.obj_replace hk ih.mp, ?_⟩
    intro h
    have h1 : upd f k (some y) k = some y := by simp [upd]
    have := Occ.obj_replace (y := x) h1 ih.mpr h
    rwa [upd_upd_self hk] at this

theorem Step.lca_mp {u v : JVal ι} (h : Step u v) (i j : ι) (r : Rel) :
    Lca i j r u → Lca i j r v := by
  induction h with
  | op h => exact h.lca_mp i j r
  | inv h => exact h.lca_mpr i j r
  | inArr s ih => exact Lca.arr_replace (s.occ i).mp (s.occ j).mp ih
  | inObj hk s ih => exact Lca.obj_replace hk (s.occ i).mp (s.occ j).mp ih

/-- **Lemme du conteneur commun, pour une opération.** La nature du plus petit ancêtre commun de
deux trous, et l'ordre de leurs branches quand c'est un tableau, sont les mêmes avant et après. -/
theorem Step.lca {u v : JVal ι} (h : Step u v) (i j : ι) (r : Rel) : Lca i j r u ↔ Lca i j r v :=
  ⟨h.lca_mp i j r, h.symm.lca_mp i j r⟩

/-- Une suite d'opérations ne crée ni ne supprime aucun trou. -/
theorem Steps.occ {n : Nat} {u v : JVal ι} (h : Steps n u v) (i : ι) : Occ i u ↔ Occ i v := by
  induction h with
  | refl u => exact Iff.rfl
  | cons s _ ih => exact (s.occ i).trans ih

/-- **Lemme du conteneur commun, pour une suite d'opérations.** -/
theorem Steps.lca {n : Nat} {u v : JVal ι} (h : Steps n u v) (i j : ι) (r : Rel) :
    Lca i j r u ↔ Lca i j r v := by
  induction h with
  | refl u => exact Iff.rfl
  | cons s _ ih => exact (s.lca i j r).trans ih

end Finitude
