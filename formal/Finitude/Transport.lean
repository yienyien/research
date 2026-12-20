/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Transport lemma: two finite values with holes that have the same holes, joined by containers of the
same kind and in the same order, are connected by a sequence of operations whose length does not
depend on what will be put into the holes.
-/
import Finitude.Container
import Finitude.Realize
import Finitude.Norm
import Finitude.Uniq

namespace Finitude

variable {ι : Type}

/-- **Transport lemma.** For a fixed finite value `V`, there is a constant `C` such that every
finite value `S`, without repeated holes and of the same shape as `V`, is at distance at most
`2 * s.size + s.nbnd + C` from `V`. The bound depends on `S` only through its size. -/
theorem transport {s' : Sh ι} {V : JVal ι} (hV : Rep s' V) :
    ∃ C, ∀ {s : Sh ι} {S : JVal ι}, Rep s S → s.holes.Nodup → SameShape S V →
      Within (2 * s.size + s.nbnd + C) S V := by
  by_cases hh' : s'.holes = []
  · -- no hole: erase everything, then rebuild
    refine ⟨2 * s'.size, ?_⟩
    intro s S hS _ hsh
    have hh : s.holes = [] := by
      cases hs : s.holes with
      | nil => rfl
      | cons i l =>
        have h1 : Occ i S := (hS.occ i).mpr (by simp [hs])
        have h2 : i ∈ s'.holes := (hV.occ i).mp ((hsh.1 i).mp h1)
        simp [hh'] at h2
    have e1 := hS.erase hh
    have e2 := (hV.erase hh').symm
    exact (e1.trans e2).mono (by omega)
  · -- at least one hole: normal forms, uniqueness, renaming
    obtain ⟨n', V₁, hn', hholes', hrep', hw'⟩ := hV.norm hh'
    refine ⟨s'.nbnd + 2 * n'.props, ?_⟩
    intro s S hS hlin hsh
    have hh : s.holes ≠ [] := by
      intro hh
      cases hs' : s'.holes with
      | nil => exact hh' hs'
      | cons i l =>
        have h1 : Occ i V := (hV.occ i).mpr (by simp [hs'])
        have h2 : i ∈ s.holes := (hS.occ i).mp ((hsh.1 i).mpr h1)
        simp [hh] at h2
    obtain ⟨n, S₁, hn, hholes, hrep, hw⟩ := hS.norm hh
    obtain ⟨a, _, sa⟩ := hw
    obtain ⟨b, _, sb⟩ := hw'
    -- the normal forms have the same holes and the same relations
    have ho : ∀ i, i ∈ n.holes ↔ i ∈ n'.holes := by
      intro i
      rw [← hrep.occ i, ← hrep'.occ i, ← sa.occ i, ← sb.occ i]
      exact hsh.1 i
    have hr : ∀ i j r, LcaS i j r n ↔ LcaS i j r n' := by
      intro i j r
      rw [← hrep.lca i j r, ← hrep'.lca i j r, ← sa.lca i j r, ← sb.lca i j r]
      exact hsh.2 i j r
    have hl₁ : n.holes.Nodup := by rw [hholes]; exact hlin
    have hl₂ : n'.holes.Nodup := by
      apply Classical.byContradiction
      intro hnd
      obtain ⟨i, r, hd⟩ := LcaS.of_dup hnd
      exact LcaS.irrefl hl₁ i r ((hr i i r).mpr hd)
    have hpe : PEq n n' := Nrm.uniq hn hn' hl₁ hl₂ ho hr
    have hk : Within (2 * n'.props) S₁ V₁ := (hrep.peq hpe).rekey hrep'
    have t1 : Within s.nbnd S S₁ := ⟨a, by assumption, sa⟩
    have t2 : Within s'.nbnd V V₁ := ⟨b, by assumption, sb⟩
    exact ((t1.trans hk).trans t2.symm).mono (by omega)

end Finitude
