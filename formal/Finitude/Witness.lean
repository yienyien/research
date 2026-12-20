/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Ingredients of the adversarial document: bounds of a schema, witnesses of non-inclusion, repetition
of a block, and the fact that a correctly filled skeleton is a document of the schema.
-/
import Finitude.NecDefs

namespace Finitude

namespace WitnessAux

mutual
def bnd : Ty → Nat
  | .sc _ => 0
  | .arr t m M => max (bnd t) (max m (M.getD 0))
  | .obj ps => bndL ps
  | .un a b => max (bnd a) (bnd b)
def bndL : List (Key × Ty × Bool) → Nat
  | [] => 0
  | (_, t, _) :: ps => max (bnd t) (bndL ps)
end

theorem bndL_ge {ps : List (Key × Ty × Bool)} {k : Key} {t : Ty} {r : Bool}
    (h : (k, t, r) ∈ ps) : bnd t ≤ bndL ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    obtain ⟨k', t', r'⟩ := q
    simp only [List.mem_cons, Prod.mk.injEq] at h
    simp only [bndL]
    rcases h with ⟨_, rfl, _⟩ | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def selfb : Ty → Nat
  | .arr _ m M => max m (M.getD 0)
  | _ => 0

theorem bnd_self (T : Ty) : selfb T ≤ bnd T := by
  cases T <;> simp [bnd, selfb] <;> omega

theorem bnd_sub {t' T : Ty} (h : SubTy t' T) : bnd t' ≤ bnd T ∧ selfb t' ≤ bnd T := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, bnd_self _⟩
  | arr _ ih =>
    simp only [bnd]
    refine ⟨?_, ?_⟩ <;> omega
  | obj hm _ ih =>
    have := bndL_ge hm
    simp only [bnd]
    refine ⟨?_, ?_⟩ <;> omega
  | unL _ ih => simp only [bnd]; refine ⟨?_, ?_⟩ <;> omega
  | unR _ ih => simp only [bnd]; refine ⟨?_, ?_⟩ <;> omega

mutual
def ul : Ty → List Ty
  | .sc _ => []
  | .arr t _ none => t :: ul t
  | .arr t _ (some _) => ul t
  | .obj ps => ulL ps
  | .un a b => ul a ++ ul b
def ulL : List (Key × Ty × Bool) → List Ty
  | [] => []
  | (_, t, _) :: ps => ul t ++ ulL ps
end

theorem ulL_sub {ps : List (Key × Ty × Bool)} {k : Key} {t : Ty} {r : Bool}
    (h : (k, t, r) ∈ ps) : ∀ θ, θ ∈ ul t → θ ∈ ulL ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    obtain ⟨k', t', r'⟩ := q
    simp only [List.mem_cons, Prod.mk.injEq] at h
    intro θ hθ
    simp only [ulL, List.mem_append]
    rcases h with ⟨_, rfl, _⟩ | h
    · exact .inl hθ
    · exact .inr (ih h θ hθ)

theorem ul_sub {t' T : Ty} (h : SubTy t' T) : ∀ θ m, t' = .arr θ m none → θ ∈ ul T := by
  induction h with
  | refl => intro θ m e; subst e; simp [ul]
  | @arr t m M _ ih =>
    intro θ m' e
    have := ih θ m' e
    cases M <;> simp [ul, this]
  | obj hm _ ih => intro θ m e; exact ulL_sub hm θ (ih θ m e)
  | unL _ ih => intro θ m e; simp [ul, ih θ m e]
  | unR _ ih => intro θ m e; simp [ul, ih θ m e]

theorem ps_unique {ps : List (Key × Ty × Bool)} (hn : (ps.map (·.1)).Nodup) {k : Key}
    {t t₂ : Ty} {r r₂ : Bool} (h : (k, t, r) ∈ ps) (h₂ : (k, t₂, r₂) ∈ ps) : t = t₂ := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    obtain ⟨k', t', r'⟩ := q
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h h₂
    have key : ∀ {t₀ r₀}, (k, t₀, r₀) ∈ ps → k ≠ k' := by
      intro t₀ r₀ hm e
      exact hn.1 ⟨(k, t₀, r₀), hm, e⟩
    rcases h with ⟨hk1, rfl, _⟩ | h <;> rcases h₂ with ⟨hk2, rfl, _⟩ | h₂
    · rfl
    · exact (key h₂ hk1).elim
    · exact (key h hk2).elim
    · exact ih hn.2 h h₂

theorem bindL_eq_map (τ : Hole → Doc) (xs : List (JVal Hole)) :
    Finitude.bindL τ xs = xs.map (Finitude.bind τ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem rep_succ (n : Nat) (B : List Doc) : rep (n + 1) B = B ++ rep n B := rfl

end WitnessAux

/-- A bound common to all the minimal and maximal lengths that occur in `T`. -/
theorem Ty.bounds (T : Ty) :
    ∃ b : Nat, ∀ t' m M, SubTy (.arr t' m M) T → m ≤ b ∧ ∀ n, M = some n → n ≤ b := by
  refine ⟨WitnessAux.bnd T, fun t' m M h => ?_⟩
  have := (WitnessAux.bnd_sub h).2
  simp only [WitnessAux.selfb] at this
  refine ⟨by omega, fun n hn => ?_⟩
  subst hn
  simp at this
  omega

/-- The item types of the unbounded arrays of `T` are finitely many. -/
theorem Ty.uitems (T : Ty) : ∃ L : List Ty, ∀ θ m, SubTy (.arr θ m none) T → θ ∈ L := by
  exact ⟨WitnessAux.ul T, fun θ m h => WitnessAux.ul_sub h θ m rfl⟩

/-- A well-formed schema has at least one document. -/
theorem Ty.WF.inhabited {t : Ty} (ht : t.WF) : ∃ v, Mem v t := by
  induction ht with
  | @sc s hs =>
    obtain ⟨c, hc⟩ := hs
    exact ⟨.sc c, .sc hc⟩
  | @arr t m M _ hmM ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨.arr (List.replicate m v), .arr (by simp) ?_ ?_⟩
    · intro n hn; simpa using hmM n hn
    · intro x hx; rw [List.eq_of_mem_replicate hx]; exact hv
  | @obj ps hn hc ih =>
    have P : ∀ k, ∃ o : Option Doc,
        (∀ v, o = some v → ∃ t r, (k, t, r) ∈ ps) ∧
        (∀ v t r, o = some v → (k, t, r) ∈ ps → Mem v t) ∧
        (∀ t, (k, t, true) ∈ ps → ∃ v, o = some v) := by
      intro k
      by_cases hk : ∃ t r, (k, t, r) ∈ ps
      · obtain ⟨t, r, hm⟩ := hk
        obtain ⟨v, hv⟩ := ih k t r hm
        refine ⟨some v, fun _ _ => ⟨t, r, hm⟩, ?_, fun _ _ => ⟨v, rfl⟩⟩
        intro v' t₂ r₂ e hm₂
        cases e
        have := WitnessAux.ps_unique hn hm hm₂
        subst this; exact hv
      · refine ⟨none, by simp, by simp, ?_⟩
        intro t ht; exact absurd ⟨t, true, ht⟩ hk
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice P
    exact ⟨.obj f, .obj (fun k v h => (hf k).1 v h) (fun k v t r h hm => (hf k).2.1 v t r h hm)
      (fun k t h => (hf k).2.2 t h)⟩
  | un _ _ iha _ =>
    obtain ⟨v, hv⟩ := iha
    exact ⟨v, .unL hv⟩

/-- Witnesses: a non-empty block of documents of `ρ` such that every type of the list that contains
the block contains all of `ρ`. -/
theorem witnesses {ρ : Ty} (hρ : ρ.WF) (L : List Ty) :
    ∃ B : List Doc, B ≠ [] ∧ (∀ x, x ∈ B → Mem x ρ) ∧
      ∀ θ, θ ∈ L → (∀ x, x ∈ B → Mem x θ) → ∀ x, Mem x ρ → Mem x θ := by
  induction L with
  | nil =>
    obtain ⟨v, hv⟩ := hρ.inhabited
    exact ⟨[v], by simp, by simpa using hv, by simp⟩
  | cons θ L ih =>
    obtain ⟨B, hB, hBm, hBL⟩ := ih
    by_cases h : ∀ x, Mem x ρ → Mem x θ
    · refine ⟨B, hB, hBm, ?_⟩
      intro θ' hθ' hall
      rcases List.mem_cons.mp hθ' with rfl | hθ'
      · exact h
      · exact hBL θ' hθ' hall
    · obtain ⟨x, hx, hxθ⟩ := Classical.not_forall.mp h |>.imp fun x hx => Classical.not_imp.mp hx
      
      refine ⟨x :: B, by simp, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hBm y hy
      · intro θ' hθ' hall
        rcases List.mem_cons.mp hθ' with rfl | hθ'
        · exact absurd (hall x (by simp)) hxθ
        · exact hBL θ' hθ' (fun y hy => hall y (List.mem_cons_of_mem _ hy))

theorem rep_length (n : Nat) (B : List Doc) : (rep n B).length = n * B.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [WitnessAux.rep_succ, List.length_append, ih, Nat.succ_mul]; omega

theorem rep_mem {n : Nat} {B : List Doc} {x : Doc} (h : x ∈ rep n B) : x ∈ B := by
  induction n with
  | zero => simp [rep] at h
  | succ n ih =>
    rw [WitnessAux.rep_succ, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact ih h

/-- Every long enough run of the repetition of a block contains each element of the block. -/
theorem rep_window {n : Nat} {B : List Doc} {a ℓ : Nat} (hℓ : 2 * B.length ≤ ℓ)
    (ha : a + ℓ ≤ n * B.length) :
    ∀ x, x ∈ B → ∃ d, d < ℓ ∧ (rep n B)[a + d]? = some x := by
  intro x hx
  have hlen : 0 < B.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  induction n generalizing a with
  | zero => simp at ha; omega
  | succ n ih =>
    rw [Nat.succ_mul] at ha
    by_cases hab : B.length ≤ a
    · obtain ⟨d, hd, he⟩ := ih (a := a - B.length) (by omega)
      refine ⟨d, hd, ?_⟩
      rw [WitnessAux.rep_succ, List.getElem?_append_right (by omega)]
      have : a + d - B.length = a - B.length + d := by omega
      rw [this]; exact he
    · cases n with
      | zero => simp at ha; omega
      | succ n =>
        obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hx
        have hc' : c < B.length := (List.getElem?_eq_some_iff.mp hc).1
        refine ⟨B.length + c - a, by omega, ?_⟩
        have : a + (B.length + c - a) = B.length + c := by omega
        rw [this, WitnessAux.rep_succ, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, WitnessAux.rep_succ, List.getElem?_append_left hc']
        exact hc

/-- The item type of a hole of a skeleton of a well-formed schema is well-formed. -/
theorem Skel.hole_wf {t : Ty} {p : Path} {S : JVal Hole} (h : Skel t p S) (ht : t.WF) {i : Hole}
    (hi : Occ i S) : i.ty.WF := by
  revert ht i hi
  induction h with
  | sc _ => intro ht i hi; cases hi
  | hole =>
    intro ht i hi
    cases hi
    cases ht with
    | arr h _ => exact h
  | arr _ _ _ ih =>
    intro ht i hi
    cases hi with
    | arr hm ho =>
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hm
      cases ht with
      | arr h _ => exact ih a _ ha h ho
  | obj hdom _ _ ih =>
    intro ht i hi
    cases hi with
    | obj hk ho =>
      obtain ⟨t, r, hm⟩ := hdom _ _ hk
      cases ht with
      | obj _ hc => exact ih _ _ t r hk hm (hc _ t r hm) ho
  | unL _ ih =>
    intro ht i hi
    cases ht with
    | un h _ => exact ih h hi
  | unR _ ih =>
    intro ht i hi
    cases ht with
    | un _ h => exact ih h hi

/-- A skeleton whose holes each receive a long enough sequence of elements of the right type is a
document of the schema. -/
theorem Skel.sound {t : Ty} {p : Path} {S : JVal Hole} (h : Skel t p S) (τ : Hole → List Doc)
    (hτ : ∀ i, Occ i S → i.min ≤ (τ i).length ∧ ∀ x, x ∈ τ i → Mem x i.ty) :
    Mem (Finitude.bind (asArr τ) S) t := by
  revert hτ
  induction h with
  | sc hs => intro _; simpa using Mem.sc hs
  | @hole t m p =>
    intro hτ
    have := hτ ⟨p, t, m⟩ Occ.var
    simp only [Finitude.bind_var, asArr]
    exact Mem.arr this.1 (by simp) this.2
  | @arr t m n p xs hl1 hl2 hsk ih =>
    intro hτ
    rw [Finitude.bind_arr, WitnessAux.bindL_eq_map]
    refine Mem.arr (by simpa using hl1) (fun n' hn' => ?_) ?_
    · cases hn'; simpa using hl2
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hz
      exact ih a z ha (fun i hi => hτ i (Occ.arr hz hi))
  | @obj ps p f hdom hsk hreq ih =>
    intro hτ
    rw [Finitude.bind_obj]
    refine Mem.obj ?_ ?_ ?_
    · intro k v hv
      cases hfk : f k with
      | none => simp [hfk] at hv
      | some y => exact hdom k y hfk
    · intro k v t r hv hm
      cases hfk : f k with
      | none => simp [hfk] at hv
      | some y =>
        simp only [hfk, Finitude.bindO_some, Option.some.injEq] at hv
        subst hv
        exact ih k y t r hfk hm (fun i hi => hτ i (Occ.obj hfk hi))
    · intro k t hm
      obtain ⟨x, hx⟩ := hreq k t hm
      exact ⟨Finitude.bind (asArr τ) x, by simp [hx]⟩
  | unL _ ih => intro hτ; exact .unL (ih hτ)
  | unR _ ih => intro hτ; exact .unR (ih hτ)

end Finitude
