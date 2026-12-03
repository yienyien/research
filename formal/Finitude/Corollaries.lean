/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Deux conséquences concrètes du théorème, qui montrent qu'il tranche dans les deux sens.

* `wrap_finite`    : de « tableau de scalaires » à « `{0: tableau de scalaires}` », la distance est finie.
* `merge_infinite` : de « `{0: tableau de scalaires, 1: tableau de scalaires}` » à « tableau de
  scalaires », la distance est infinie.
-/
import Finitude.Main

namespace Finitude

/-- Le type « un scalaire quelconque ». -/
def anySc : Ty := .sc (fun _ => True)

/-- Le schéma « tableau de scalaires, de longueur quelconque ». -/
def scArr : Ty := .arr anySc 0 none

/-- Le schéma `{0: tableau de scalaires}`. -/
def wrapped : Ty := .obj [(0, scArr, true)]

/-- Le schéma `{0: tableau de scalaires, 1: tableau de scalaires}`. -/
def twoArrays : Ty := .obj [(0, scArr, true), (1, scArr, true)]

theorem anySc_wf : anySc.WF := .sc ⟨.null, trivial⟩

theorem scArr_wf : scArr.WF := .arr anySc_wf (by intro n h; cases h)

theorem wrapped_wf : wrapped.WF := by
  refine .obj (by simp) ?_
  intro k t r h
  simp at h
  obtain ⟨_, rfl, _⟩ := h
  exact scArr_wf

theorem twoArrays_wf : twoArrays.WF := by
  refine .obj (by simp) ?_
  intro k t r h
  simp at h
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact scArr_wf

/-- **Emballer est une édition bornée.** La distance du schéma « tableau de scalaires » au schéma
`{0: tableau de scalaires}` est finie. -/
theorem wrap_finite : FiniteDist scArr wrapped := by
  refine (finitude scArr_wf wrapped_wf).mpr ?_
  intro S hS
  have hS' : Skel (.arr anySc 0 none) [] S := hS
  cases hS' with
  | hole =>
    refine ⟨.obj (single 0 (.var ⟨[], anySc, 0⟩)), ⟨?_, ?_⟩, ?_⟩
    · intro i
      constructor
      · intro hi
        cases hi
        exact .obj (k := 0) (by simp [single]) .var
      · intro hi
        cases hi with
        | obj hk ho =>
          simp [single] at hk
          obtain ⟨_, rfl⟩ := hk
          exact ho
    · intro i j r
      constructor
      · intro hl; cases hl
      · intro hl
        cases hl with
        | objH hne h₁ h₂ _ _ =>
          simp [single] at h₁ h₂
          exact absurd (h₁.1.trans h₂.1.symm) hne
        | inObj hk hl =>
          simp [single] at hk
          obtain ⟨_, rfl⟩ := hk
          cases hl
    · intro σ hσ
      simp only [fill]
      refine .obj ?_ ?_ ?_
      · intro k v hk
        by_cases e : k = 0
        · subst e; exact ⟨scArr, true, by simp⟩
        · simp [single, e, fillO] at hk
      · intro k v t r hk hmem
        simp at hmem
        obtain ⟨rfl, rfl, _⟩ := hmem
        simp [single, fillO, fill] at hk
        subst hk
        exact .arr (Nat.zero_le _) (by intro n hn; cases hn) (fun x hx => hσ _ x hx)
      · intro k t hmem
        simp at hmem
        obtain ⟨rfl, _⟩ := hmem
        exact ⟨fill σ (.var ⟨[], anySc, 0⟩), by simp [single, fillO]⟩

theorem mem_fillL {ι κ : Type} (σ : ι → List (JVal κ)) {x : JVal ι} :
    ∀ {xs : List (JVal ι)}, x ∈ xs → (∀ i, x ≠ .var i) → fill σ x ∈ fillL σ xs
  | [], hm, _ => by simp at hm
  | y :: ys, hm, hne => by
    by_cases e : x = y
    · subst e
      cases x with
      | var i => exact absurd rfl (hne i)
      | sc c => simp [fillL]
      | arr zs => simp [fillL]
      | obj f => simp [fillL]
    · have hm' : x ∈ ys := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h e
        · exact h
      have ih := mem_fillL σ hm' hne
      cases y with
      | var i => simp only [fillL]; exact List.mem_append_right _ ih
      | sc c => simp only [fillL]; exact List.mem_cons_of_mem _ ih
      | arr zs => simp only [fillL]; exact List.mem_cons_of_mem _ ih
      | obj f => simp only [fillL]; exact List.mem_cons_of_mem _ ih

/-- **Fusionner n'est pas une édition bornée.** La distance du schéma
`{0: tableau de scalaires, 1: tableau de scalaires}` au schéma « tableau de scalaires » est infinie :
aucune borne ne vaut pour tous les documents. -/
theorem merge_infinite : ¬ FiniteDist twoArrays scArr := by
  intro hfin
  have hC := (finitude twoArrays_wf scArr_wf).mp hfin
  let h0 : Hole := ⟨[.key 0], anySc, 0⟩
  let h1 : Hole := ⟨[.key 1], anySc, 0⟩
  let S : JVal Hole :=
    .obj (fun k => if k = 0 then some (.var h0) else if k = 1 then some (.var h1) else none)
  have hS : Skel twoArrays [] S := by
    show Skel (.obj [(0, scArr, true), (1, scArr, true)]) [] S
    refine .obj ?_ ?_ ?_
    · intro k x hk
      by_cases e0 : k = 0
      · subst e0; exact ⟨scArr, true, by simp⟩
      · by_cases e1 : k = 1
        · subst e1; exact ⟨scArr, true, by simp⟩
        · simp [e0, e1] at hk
    · intro k x t r hk hmem
      simp at hmem
      rcases hmem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · simp at hk
        subst hk
        exact .hole
      · simp at hk
        subst hk
        exact .hole
    · intro k t hmem
      simp at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨.var h0, rfl⟩
      · exact ⟨.var h1, rfl⟩
  obtain ⟨V, hsame, hrecv⟩ := hC S hS
  have hl : Lca h0 h1 .objR S :=
    .objH (k₁ := 0) (k₂ := 1) (by decide) rfl rfl .var .var
  have hlV : Lca h0 h1 .objR V := (hsame.2 h0 h1 .objR).mp hl
  have hm : Mem (fill (fun _ => []) V) (.arr anySc 0 none) :=
    hrecv (fun _ => []) (by intro i x hx; simp at hx)
  cases V with
  | var i => cases hlV
  | sc c => cases hlV
  | obj f => simp only [fill] at hm; cases hm
  | arr xs =>
    cases hlV with
    | @inArr _ x _ hx hlx =>
      simp only [fill] at hm
      cases hm with
      | arr _ _ hel =>
        have hne : ∀ i, x ≠ .var i := by
          intro i e; subst e; cases hlx
        have hsc : Mem (fill (fun _ => []) x) (.sc (fun _ => True)) := hel _ (mem_fillL _ hx hne)
        cases x with
        | var i => exact absurd rfl (hne i)
        | sc c => cases hlx
        | arr ys => simp only [fill] at hsc; cases hsc
        | obj g => simp only [fill] at hsc; cases hsc

end Finitude
