/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Receivers: a receiver is a finite value; pouring a sequence into a hole amounts to putting an array
there, then flattening it.
-/
import Finitude.Skeleton

namespace Finitude

/-! ### Finiteness of a document of a well-formed schema -/

theorem Rep.listChoice {ι : Type} {xs : List (JVal ι)} (h : ∀ x ∈ xs, ∃ s, Rep s x) :
    ∃ cs, RepL cs xs := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨s, hs⟩ := h x (by simp)
    obtain ⟨cs, hcs⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨s :: cs, .cons hs hcs⟩

theorem RepK.choice {ι : Type} {f : Key → Option (JVal ι)} :
    ∀ ks : List Key, (∀ k ∈ ks, ∃ v s, f k = some v ∧ Rep s v) → ∃ cs, RepK cs ks f
  | [], _ => ⟨[], .nil⟩
  | k :: ks, h => by
    obtain ⟨v, s, hv, hs⟩ := h k (by simp)
    obtain ⟨cs, hcs⟩ := RepK.choice ks (fun k' hk' => h k' (by simp [hk']))
    exact ⟨s :: cs, .cons hv hs hcs⟩

/-- A document of a well-formed schema is finite. -/
theorem Mem.finite {w : Doc} {t : Ty} (h : Mem w t) (hT : t.WF) : ∃ s, Rep s w := by
  induction h with
  | sc _ => exact ⟨.sc _, .sc _⟩
  | arr hm hM hx ih =>
    cases hT with
    | arr hw _ =>
      obtain ⟨cs, hcs⟩ := Rep.listChoice (fun x hx' => ih x hx' hw)
      exact ⟨.arr cs, .arr hcs⟩
  | @obj ps f hdom hmem hreq ih =>
    cases hT with
    | obj hnd hwf =>
      have hks : ((ps.map (·.1)).filter (fun k => (f k).isSome)).Nodup := hnd.filter _
      have hK := RepK.choice (f := f) ((ps.map (·.1)).filter (fun k => (f k).isSome)) (by
        intro k hk
        obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk2
        obtain ⟨⟨k', t, r⟩, hp, hpk⟩ := List.mem_map.mp hk1
        simp only at hpk
        subst hpk
        obtain ⟨s, hs⟩ := ih k' v t r hv hp (hwf k' t r hp)
        exact ⟨v, s, hv, hs⟩)
      obtain ⟨cs, hcs⟩ := hK
      refine ⟨.obj cs, .obj ((ps.map (·.1)).filter (fun k => (f k).isSome)) hks hcs ?_⟩
      intro k hk
      cases hfk : f k with
      | none => rfl
      | some v =>
        exfalso
        apply hk
        obtain ⟨t, r, htr⟩ := hdom k v hfk
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(k, t, r), htr, rfl⟩, by simp [hfk]⟩
  | unL _ ih => cases hT with | un ha _ => exact ih ha
  | unR _ ih => cases hT with | un _ hb => exact ih hb


/-! ### A receiver is finite -/

/-- The holes receive the empty sequence. -/
def σ₀ : Hole → List Doc := fun _ => []

theorem fillL_cons_of_ne {ι κ : Type} (σ : ι → List (JVal κ)) (x : JVal ι) (xs : List (JVal ι))
    (h : ∀ i, x ≠ .var i) : fillL σ (x :: xs) = fill σ x :: fillL σ xs := by
  cases x <;> first | exact absurd rfl (h _) | simp [fillL]

theorem RepK.transfer {ι κ : Type} {g : Key → Option (JVal κ)} {f : Key → Option (JVal ι)}
    (P : ∀ k x c, g k = some x → Rep c x → ∃ c' y, f k = some y ∧ Rep c' y) :
    ∀ (cs : List (Sh κ)) (ks : List Key), RepK cs ks g → ∃ cs', RepK cs' ks f
  | [], _, h => by cases h; exact ⟨[], .nil⟩
  | c :: cs, _, h => by
    cases h with
    | cons hg hc hK =>
      obtain ⟨c', y, hy, hc'⟩ := P _ _ _ hg hc
      obtain ⟨cs', hK'⟩ := RepK.transfer P cs _ hK
      exact ⟨c' :: cs', .cons hy hc' hK'⟩

mutual
theorem finV : ∀ (V : JVal Hole) (s : Sh Empty), Rep s (fill σ₀ V) → ∃ s', Rep s' V
  | .var i, _, _ => ⟨.var i, .var i⟩
  | .sc c, _, _ => ⟨.sc c, .sc c⟩
  | .arr xs, s, h => by
    have h' : Rep s (.arr (fillL σ₀ xs)) := h
    cases h' with
    | arr hl =>
      obtain ⟨cs, hcs⟩ := finL xs _ hl
      exact ⟨.arr cs, .arr hcs⟩
  | .obj f, s, h => by
    have h' : Rep s (.obj fun k => fillO σ₀ (f k)) := h
    cases h' with
    | obj ks hnd hK hout =>
      obtain ⟨cs', hK'⟩ := RepK.transfer (f := f)
        (fun k x c hx hc => finO (f k) x c hx hc) _ _ hK
      refine ⟨.obj cs', .obj ks hnd hK' ?_⟩
      intro k hk
      have := hout k hk
      cases hfk : f k with
      | none => rfl
      | some v => simp [hfk, fillO] at this
theorem finL : ∀ (xs : List (JVal Hole)) (cs : List (Sh Empty)),
    RepL cs (fillL σ₀ xs) → ∃ cs', RepL cs' xs
  | [], _, _ => ⟨[], .nil⟩
  | x :: xs, cs, h => by
    by_cases hv : ∃ i, x = .var i
    · obtain ⟨i, rfl⟩ := hv
      have h' : RepL cs (fillL σ₀ xs) := h
      obtain ⟨cs', hcs'⟩ := finL xs cs h'
      exact ⟨.var i :: cs', .cons (.var i) hcs'⟩
    · rw [fillL_cons_of_ne _ x xs (fun i hi => hv ⟨i, hi⟩)] at h
      cases h with
      | cons hc hl =>
        obtain ⟨s', hs'⟩ := finV x _ hc
        obtain ⟨cs', hcs'⟩ := finL xs _ hl
        exact ⟨s' :: cs', .cons hs' hcs'⟩
theorem finO : ∀ (o : Option (JVal Hole)) (x : JVal Empty) (c : Sh Empty),
    fillO σ₀ o = some x → Rep c x → ∃ c' y, o = some y ∧ Rep c' y
  | none, x, c, h, _ => by simp [fillO] at h
  | some v, x, c, h, hc => by
    have hx : fill σ₀ v = x := by simpa [fillO] using h
    subst hx
    obtain ⟨s', hs'⟩ := finV v c hc
    exact ⟨s', v, rfl, hs'⟩
end

/-- A receiver of a well-formed schema is a finite value. -/
theorem Recv.finite {T : Ty} (hT : T.WF) {V : JVal Hole} (h : Recv T V) : ∃ s, Rep s V := by
  have hm := h σ₀ (by intro i x hx; simp [σ₀] at hx)
  obtain ⟨s, hs⟩ := Mem.finite hm hT
  exact finV V s hs

/-! ### Pouring the sequences into the holes -/

mutual
theorem fillBind (τ : Hole → List Doc) :
    ∀ (s : Sh Hole) (V : JVal Hole), Rep s V → Within s.size (bind (asArr τ) V) (fill τ V)
  | .var i, _, h => by
    cases h
    exact Within.mono (Nat.zero_le _) (Within.of_eq (by simp [asArr, fill]))
  | .sc c, _, h => by
    cases h
    exact Within.mono (Nat.zero_le _) (Within.of_eq (by simp [fill]))
  | .arr cs, _, h => by
    cases h with
    | arr hl =>
      have := fillBindL τ cs _ hl []
      simp only [List.nil_append] at this
      simpa [fill, Sh.size] using Within.mono (Nat.le_add_left _ 1) this
  | .obj cs, _, h => by
    cases h with
    | obj ks hnd hK hout =>
      rename_i f
      have := fillBindK τ cs ks f hK hnd (fun k => bindO (asArr τ) (f k))
        (fun k => fillO τ (f k)) (fun _ _ => rfl) (fun _ _ => rfl) (by
          intro k hk
          simp [hout k hk, fillO])
      simpa [fill, Sh.size] using Within.mono (Nat.le_add_left _ 1) this
theorem fillBindL (τ : Hole → List Doc) :
    ∀ (cs : List (Sh Hole)) (xs : List (JVal Hole)), RepL cs xs → ∀ pre : List Doc,
      Within (Sh.sizeL cs) (.arr (pre ++ bindL (asArr τ) xs)) (.arr (pre ++ fillL τ xs))
  | [], [], _, pre => by
    exact Within.of_eq (by simp [fillL])
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | c :: cs, x :: xs, h, pre => by
    cases h with
    | cons hc hcs =>
      by_cases hv : ∃ i, x = .var i
      · obtain ⟨i, rfl⟩ := hv
        cases hc
        have e1 : bindL (asArr τ) (.var i :: xs) = .arr (τ i) :: bindL (asArr τ) xs := by
          simp [asArr]
        have e2 : fillL τ (.var i :: xs) = τ i ++ fillL τ xs := by simp [fillL]
        rw [e1, e2]
        have s1 : Step (.arr (pre ++ .arr (τ i) :: bindL (asArr τ) xs))
            (.arr (pre ++ τ i ++ bindL (asArr τ) xs)) :=
          Step.inv (Op.grpA pre (τ i) (bindL (asArr τ) xs))
        have := (Within.step s1).trans (fillBindL τ cs xs hcs (pre ++ τ i))
        simp only [List.append_assoc] at this
        exact this
      · rw [fillL_cons_of_ne τ x xs (fun i hi => hv ⟨i, hi⟩), bindL_cons]
        have h2 := (fillBind τ c x hc).inArr pre (bindL (asArr τ) xs)
        have ih := fillBindL τ cs xs hcs (pre ++ [fill τ x])
        simp only [List.append_assoc, List.singleton_append] at ih
        exact h2.trans ih
theorem fillBindK (τ : Hole → List Doc) :
    ∀ (cs : List (Sh Hole)) (ks : List Key) (f : Key → Option (JVal Hole)),
      RepK cs ks f → ks.Nodup → ∀ g g' : Key → Option Doc,
      (∀ k ∈ ks, g k = bindO (asArr τ) (f k)) → (∀ k ∈ ks, g' k = fillO τ (f k)) →
      (∀ k, k ∉ ks → g' k = g k) → Within (Sh.sizeL cs) (.obj g) (.obj g')
  | [], _, _, h, _, g, g', _, _, h3 => by
    cases h
    have : g' = g := funext fun k => h3 k (by simp)
    subst this
    exact Within.refl _
  | c :: cs, _, f, h, hnd, g, g', h1, h2, h3 => by
    cases h with
    | @cons _ x _ k ks _ hfk hc hK =>
      obtain ⟨hk, hnd'⟩ := List.nodup_cons.mp hnd
      have hgk : g k = some (bind (asArr τ) x) := by
        rw [h1 k (by simp), hfk]; rfl
      have hw := Within.inObj (fillBind τ c x hc) hgk
      have hg'k : g' k = some (fill τ x) := by
        rw [h2 k (by simp), hfk]; rfl
      have ih := fillBindK τ cs ks f hK hnd' (upd g k (some (fill τ x))) g'
        (by
          intro k' hk'
          have : k' ≠ k := fun e => hk (e ▸ hk')
          simp [upd, this, h1 k' (by simp [hk'])])
        (fun k' hk' => h2 k' (by simp [hk']))
        (by
          intro k' hk'
          by_cases e : k' = k
          · subst e; simp [upd, hg'k]
          · simp [upd, e, h3 k' (by simp [e, hk'])])
      exact hw.trans ih
end

/-- Pouring the sequences into the holes amounts to putting arrays there, then flattening those
that sit among the elements of an array: at most one operation per hole. -/
theorem Rep.fill_bind {s : Sh Hole} {V : JVal Hole} (h : Rep s V) (τ : Hole → List Doc) :
    Within s.size (bind (asArr τ) V) (fill τ V) :=
  fillBind τ s V h

end Finitude
