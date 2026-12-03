/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Suffisance : si chaque squelette de `R` a un receveur de `T` de même forme, la distance de `R` à
`T` est finie. Preuve informelle : `notes/preuve-finitude.md`, section 6 ; plan de la preuve Lean : `formal/README.md`,
« How sufficiency is assembled ».
-/
import Finitude.Cover
import Finitude.Enum
import Finitude.Receiver
import Finitude.Transport

namespace Finitude

theorem list_bound {α : Type} (g : α → Nat) (L : List α) : ∃ B, ∀ a, a ∈ L → g a ≤ B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (g x), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (hB a ha) (Nat.le_max_left _ _)

theorem Sh.nbnd_eq_of_size {ι : Type} {s e : Sh ι} (h : s.size = e.size) : s.nbnd = e.nbnd := by
  simp [Sh.nbnd, h]

/-- **Suffisance.** -/
theorem sufficiency {R T : Ty} (hR : R.WF) (hT : T.WF) : CondC R T → FiniteDist R T := by
  intro hC
  obtain ⟨L, hL⟩ := Skel.enum hR []
  -- À chaque forme effacée correspond une borne valable pour tous les squelettes de cette forme.
  have key : ∀ e : Sh Hole, ∃ c : Nat, ∀ (S : JVal Hole) (s : Sh Hole) (τ : Hole → List Doc),
      Skel R [] S → Rep s S → s.holes.Nodup → s.eraseSc = e → (∀ i x, x ∈ τ i → Mem x i.ty) →
      ∃ v, Mem v T ∧ Within c (bind (asArr τ) S) v := by
    intro e
    by_cases hex : ∃ (S : JVal Hole) (s : Sh Hole), Skel R [] S ∧ Rep s S ∧ s.eraseSc = e
    · obtain ⟨S₀, s₀, hsk₀, hrep₀, he₀⟩ := hex
      obtain ⟨V, hsh, hrecv⟩ := hC S₀ hsk₀
      obtain ⟨s', hV⟩ := hrecv.finite hT
      obtain ⟨C, hCt⟩ := transport hV
      refine ⟨2 * e.size + e.nbnd + C + s'.size, ?_⟩
      intro S s τ _ hrep hlin he hτ
      have hsame : SameShape S V := by
        constructor
        · intro i
          have h1 : Occ i S ↔ i ∈ e.holes := by rw [hrep.occ i, ← he, Sh.holes_eraseSc]
          have h2 : Occ i S₀ ↔ i ∈ e.holes := by rw [hrep₀.occ i, ← he₀, Sh.holes_eraseSc]
          exact h1.trans (h2.symm.trans (hsh.1 i))
        · intro i j r
          have h1 : Lca i j r S ↔ LcaS i j r e := by rw [hrep.lca i j r, ← he, LcaS.eraseSc_iff]
          have h2 : Lca i j r S₀ ↔ LcaS i j r e := by rw [hrep₀.lca i j r, ← he₀, LcaS.eraseSc_iff]
          exact h1.trans (h2.symm.trans (hsh.2 i j r))
      have hsz : s.size = e.size := by rw [← he, Sh.size_eraseSc]
      have h1 := (hCt hrep hlin hsame).bind (asArr τ)
      have h2 := hV.fill_bind τ
      refine ⟨fill τ V, hrecv τ hτ, ?_⟩
      rw [hsz, Sh.nbnd_eq_of_size hsz] at h1
      exact h1.trans h2
    · refine ⟨0, ?_⟩
      intro S s τ hsk hrep _ he _
      exact absurd ⟨S, s, hsk, hrep, he⟩ hex
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice key
  obtain ⟨B, hB⟩ := list_bound c L
  refine ⟨B, ?_⟩
  intro u hu
  obtain ⟨S, τ, hsk, hbind, hτ⟩ := Mem.cover hR hu
  obtain ⟨s, hrep, hlin, hin⟩ := hL S hsk
  obtain ⟨v, hv, hw⟩ := hc s.eraseSc S s τ hsk hrep hlin rfl hτ
  refine ⟨v, hv, ?_⟩
  rw [← hbind]
  exact hw.mono (hB _ hin)

end Finitude
