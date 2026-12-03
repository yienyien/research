/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Trous et relations entre trous après substitution.
-/
import Finitude.NecDefs
import Finitude.Lca

namespace Finitude

namespace BindRelAux

variable {ι κ μ : Type}

theorem bindL_eq_map (τ : ι → JVal κ) (xs : List (JVal ι)) : bindL τ xs = xs.map (Finitude.bind τ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem mem_bindL (τ : ι → JVal κ) {xs : List (JVal ι)} {x : JVal ι} (h : x ∈ xs) :
    Finitude.bind τ x ∈ bindL τ xs := by
  rw [bindL_eq_map]; exact List.mem_map_of_mem h

theorem sub2_map {α β : Type} {f : α → β} {p q : β} {l : List α}
    (h : List.Sublist [p, q] (l.map f)) :
    ∃ x y, List.Sublist [x, y] l ∧ p = f x ∧ q = f y := by
  obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp h
  match l', hl', he with
  | [x, y], hl', he =>
    simp at he
    exact ⟨x, y, hl', he.1, he.2⟩
  | [], _, he => simp at he
  | [_], _, he => simp at he
  | _ :: _ :: _ :: _, _, he => simp at he

mutual
theorem bind_bind_V (ζ : ι → JVal κ) (ξ : κ → JVal μ) :
    ∀ C : JVal ι, Finitude.bind ξ (Finitude.bind ζ C) = Finitude.bind (fun i => Finitude.bind ξ (ζ i)) C
  | .var i => by simp
  | .sc c => by simp
  | .arr xs => by simp [bind_bind_L ζ ξ xs]
  | .obj f => by
    simp only [bind_obj]
    congr 1
    funext k
    exact bind_bind_O ζ ξ (f k)
theorem bind_bind_L (ζ : ι → JVal κ) (ξ : κ → JVal μ) :
    ∀ xs : List (JVal ι), bindL ξ (bindL ζ xs) = bindL (fun i => Finitude.bind ξ (ζ i)) xs
  | [] => by simp
  | x :: xs => by simp [bind_bind_V ζ ξ x, bind_bind_L ζ ξ xs]
theorem bind_bind_O (ζ : ι → JVal κ) (ξ : κ → JVal μ) :
    ∀ o : Option (JVal ι), bindO ξ (bindO ζ o) = bindO (fun i => Finitude.bind ξ (ζ i)) o
  | none => by simp
  | some v => by simp [bind_bind_V ζ ξ v]
end

/-! ### Occ -/

theorem occ_bind_mpr {ζ : ι → JVal κ} {h : κ} {i : ι} {C : JVal ι} (hi : Occ i C)
    (hz : Occ h (ζ i)) : Occ h (Finitude.bind ζ C) := by
  induction hi with
  | var => simpa using hz
  | arr hm _ ih => simpa using Occ.arr (mem_bindL ζ hm) ih
  | obj hk _ ih => simpa using Occ.obj (k := _) (bindO_eq_some hk) ih

mutual
theorem occ_bind_V (ζ : ι → JVal κ) (h : κ) :
    ∀ C : JVal ι, Occ h (Finitude.bind ζ C) → ∃ i, Occ i C ∧ Occ h (ζ i)
  | .var i, H => ⟨i, .var, by simpa using H⟩
  | .sc c, H => by simp at H; cases H
  | .arr xs, H => by
    simp only [bind_arr] at H
    cases H with
    | arr hm ho =>
      obtain ⟨y, hy, i, hi, hz⟩ := occ_bind_L ζ h xs _ hm ho
      exact ⟨i, .arr hy hi, hz⟩
  | .obj f, H => by
    simp only [bind_obj] at H
    cases H with
    | obj hk ho =>
      obtain ⟨y, hy, i, hi, hz⟩ := occ_bind_O ζ h (f _) _ hk ho
      exact ⟨i, .obj hy hi, hz⟩
theorem occ_bind_L (ζ : ι → JVal κ) (h : κ) :
    ∀ (xs : List (JVal ι)) (x : JVal κ), x ∈ bindL ζ xs → Occ h x →
      ∃ y, y ∈ xs ∧ ∃ i, Occ i y ∧ Occ h (ζ i)
  | [], x, hm, _ => by simp at hm
  | y :: ys, x, hm, ho => by
    simp only [bindL_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · obtain ⟨i, hi, hz⟩ := occ_bind_V ζ h y ho
      exact ⟨y, List.mem_cons_self, i, hi, hz⟩
    · obtain ⟨z, hz, r⟩ := occ_bind_L ζ h ys x hm ho
      exact ⟨z, List.mem_cons_of_mem _ hz, r⟩
theorem occ_bind_O (ζ : ι → JVal κ) (h : κ) :
    ∀ (o : Option (JVal ι)) (x : JVal κ), bindO ζ o = some x → Occ h x →
      ∃ y, o = some y ∧ ∃ i, Occ i y ∧ Occ h (ζ i)
  | none, x, hm, _ => by simp at hm
  | some v, x, hm, ho => by
    simp only [bindO_some, Option.some.injEq] at hm
    subst hm
    obtain ⟨i, hi, hz⟩ := occ_bind_V ζ h v ho
    exact ⟨v, rfl, i, hi, hz⟩
end

theorem occ_bind_iff (ζ : ι → JVal κ) (C : JVal ι) (h : κ) :
    Occ h (Finitude.bind ζ C) ↔ ∃ i, Occ i C ∧ Occ h (ζ i) :=
  ⟨occ_bind_V ζ h C, fun ⟨_, hi, hz⟩ => occ_bind_mpr hi hz⟩

/-! ### Lca -/

/-- Right-hand side of `Lca.bind_iff`. -/
def LcaBP (ζ : ι → JVal κ) (C : JVal ι) (h h' : κ) (r : Rel) : Prop :=
  (∃ i, Occ i C ∧ Lca h h' r (ζ i)) ∨ (∃ i j, Lca i j r C ∧ Occ h (ζ i) ∧ Occ h' (ζ j))

theorem LcaBP.arr {ζ : ι → JVal κ} {h h' : κ} {r : Rel} {xs : List (JVal ι)} {y : JVal ι}
    (hm : y ∈ xs) : LcaBP ζ y h h' r → LcaBP ζ (.arr xs) h h' r := by
  rintro (⟨i, hi, hl⟩ | ⟨i, j, hl, h1, h2⟩)
  · exact .inl ⟨i, .arr hm hi, hl⟩
  · exact .inr ⟨i, j, .inArr hm hl, h1, h2⟩

theorem LcaBP.obj {ζ : ι → JVal κ} {h h' : κ} {r : Rel} {f : Key → Option (JVal ι)} {k : Key}
    {y : JVal ι} (hk : f k = some y) : LcaBP ζ y h h' r → LcaBP ζ (.obj f) h h' r := by
  rintro (⟨i, hi, hl⟩ | ⟨i, j, hl, h1, h2⟩)
  · exact .inl ⟨i, .obj hk hi, hl⟩
  · exact .inr ⟨i, j, .inObj hk hl, h1, h2⟩

theorem lca_bind_mpr {ζ : ι → JVal κ} {h h' : κ} {r : Rel} {C : JVal ι} :
    LcaBP ζ C h h' r → Lca h h' r (Finitude.bind ζ C) := by
  rintro (⟨i, hi, hl⟩ | ⟨i, j, hl, h1, h2⟩)
  · induction hi with
    | var => simpa using hl
    | arr hm _ ih => simpa using Lca.inArr (mem_bindL ζ hm) ih
    | obj hk _ ih => simpa using Lca.inObj (k := _) (bindO_eq_some hk) ih
  · induction hl with
    | arrH hs hi hj =>
      rw [bind_arr, bindL_eq_map]
      exact .arrH (hs.map _) (occ_bind_mpr hi h1) (occ_bind_mpr hj h2)
    | objH hne hx hy hi hj =>
      simp only [bind_obj]
      exact .objH hne (bindO_eq_some hx) (bindO_eq_some hy) (occ_bind_mpr hi h1) (occ_bind_mpr hj h2)
    | inArr hm _ ih => simpa using Lca.inArr (mem_bindL ζ hm) ih
    | inObj hk _ ih => simpa using Lca.inObj (k := _) (bindO_eq_some hk) ih

mutual
theorem lca_bind_V (ζ : ι → JVal κ) (h h' : κ) :
    ∀ (C : JVal ι) (r : Rel), Lca h h' r (Finitude.bind ζ C) → LcaBP ζ C h h' r
  | .var i, r, H => .inl ⟨i, .var, by simpa using H⟩
  | .sc c, r, H => by simp at H; cases H
  | .arr xs, r, H => by
    simp only [bind_arr] at H
    cases H with
    | arrH hs ho ho' =>
      rw [bindL_eq_map] at hs
      obtain ⟨a, b, hab, rfl, rfl⟩ := sub2_map hs
      obtain ⟨i, hi, hz⟩ := occ_bind_V ζ h a ho
      obtain ⟨j, hj, hz'⟩ := occ_bind_V ζ h' b ho'
      exact .inr ⟨i, j, .arrH hab hi hj, hz, hz'⟩
    | inArr hm hl =>
      obtain ⟨y, hy, hp⟩ := lca_bind_L ζ h h' xs _ _ hm hl
      exact LcaBP.arr hy hp
  | .obj f, r, H => by
    simp only [bind_obj] at H
    cases H with
    | objH hne h1 h2 ho ho' =>
      obtain ⟨a, ha, i, hi, hz⟩ := occ_bind_O ζ h (f _) _ h1 ho
      obtain ⟨b, hb, j, hj, hz'⟩ := occ_bind_O ζ h' (f _) _ h2 ho'
      exact .inr ⟨i, j, .objH hne ha hb hi hj, hz, hz'⟩
    | inObj hk hl =>
      obtain ⟨y, hy, hp⟩ := lca_bind_O ζ h h' (f _) _ _ hk hl
      exact LcaBP.obj hy hp
theorem lca_bind_L (ζ : ι → JVal κ) (h h' : κ) :
    ∀ (xs : List (JVal ι)) (x : JVal κ) (r : Rel), x ∈ bindL ζ xs → Lca h h' r x →
      ∃ y, y ∈ xs ∧ LcaBP ζ y h h' r
  | [], x, r, hm, _ => by simp at hm
  | y :: ys, x, r, hm, hl => by
    simp only [bindL_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨y, List.mem_cons_self, lca_bind_V ζ h h' y r hl⟩
    · obtain ⟨z, hz, p⟩ := lca_bind_L ζ h h' ys x r hm hl
      exact ⟨z, List.mem_cons_of_mem _ hz, p⟩
theorem lca_bind_O (ζ : ι → JVal κ) (h h' : κ) :
    ∀ (o : Option (JVal ι)) (x : JVal κ) (r : Rel), bindO ζ o = some x → Lca h h' r x →
      ∃ y, o = some y ∧ LcaBP ζ y h h' r
  | none, x, r, hm, _ => by simp at hm
  | some v, x, r, hm, hl => by
    simp only [bindO_some, Option.some.injEq] at hm
    subst hm
    exact ⟨v, rfl, lca_bind_V ζ h h' v r hl⟩
end

end BindRelAux

theorem bind_bind {ι κ μ : Type} (ζ : ι → JVal κ) (ξ : κ → JVal μ) (C : JVal ι) :
    Finitude.bind ξ (Finitude.bind ζ C) = Finitude.bind (fun i => Finitude.bind ξ (ζ i)) C :=
  BindRelAux.bind_bind_V ζ ξ C

theorem not_occ_lift {ι : Type} (d : Doc) (h : ι) : ¬ Occ h (lift d : JVal ι) := by
  intro H
  obtain ⟨e, _⟩ := (BindRelAux.occ_bind_iff _ d h).mp H
  exact e.elim

theorem bind_lift {ι κ : Type} (ξ : ι → JVal κ) (d : Doc) : Finitude.bind ξ (lift d : JVal ι) = lift d := by
  unfold lift
  rw [bind_bind]
  congr 1
  funext e
  exact e.elim

/-- Un trou de la valeur substituée vient d'un trou de la valeur de départ. -/
theorem Occ.bind_iff {ι κ : Type} (ζ : ι → JVal κ) (C : JVal ι) (h : κ) :
    Occ h (Finitude.bind ζ C) ↔ ∃ i, Occ i C ∧ Occ h (ζ i) :=
  BindRelAux.occ_bind_iff ζ C h

/-- Deux trous de la valeur substituée sont en relation soit à l'intérieur d'une même valeur
substituée, soit parce que les trous qu'elles remplacent le sont. -/
theorem Lca.bind_iff {ι κ : Type} (ζ : ι → JVal κ) (C : JVal ι) (h h' : κ) (r : Rel) :
    Lca h h' r (Finitude.bind ζ C) ↔
      (∃ i, Occ i C ∧ Lca h h' r (ζ i)) ∨ (∃ i j, Lca i j r C ∧ Occ h (ζ i) ∧ Occ h' (ζ j)) :=
  ⟨BindRelAux.lca_bind_V ζ h h' C r, BindRelAux.lca_bind_mpr⟩

theorem Sibs.bind {ι κ : Type} (ζ : ι → JVal κ) {C : JVal ι} {i : ι} {hs : List κ}
    (hi : Occ i C) (h : Sibs hs (ζ i)) : Sibs hs (Finitude.bind ζ C) := by
  induction hi with
  | var => simpa using h
  | arr hm _ ih => simpa using Sibs.inArr (BindRelAux.mem_bindL ζ hm) ih
  | obj hk _ ih => simpa using Sibs.inObj (k := _) (bindO_eq_some hk) ih

end Finitude
