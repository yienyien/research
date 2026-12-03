/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Du document final au receveur : si chaque tableau de premier niveau a gardé une longue plage
d'éléments dans un même tableau du document final, on obtient un receveur en remettant un trou à la
place du premier élément de chaque plage.
-/
import Finitude.NecDefs
import Finitude.Container
import Finitude.Receiver

namespace Finitude
namespace RecvWindowsAux

/-- Le trou `h` est le premier élément de la plage d'un tableau choisi. -/
def Sp (sel : Hole → Prop) (a : Hole → Nat) (h : EH) : Prop := sel h.1 ∧ h.2 = a h.1

/-- La plage de `ℓ` éléments consécutifs du tableau `i`. -/
def win (a : Hole → Nat) (ℓ : Nat) (i : Hole) : List EH :=
  (List.range ℓ).map (fun d => ((i, a i + d) : EH))

/-- Invariant d'une sous-valeur : aucun trou n'y est lié à lui-même, et si le trou choisi `(i, a i)`
y apparaît, la plage de `i` est dans un même tableau de cette sous-valeur. -/
def J (sel : Hole → Prop) (a : Hole → Nat) (ℓ : Nat) (C : JVal EH) : Prop :=
  (∀ h r, ¬ Lca h h r C) ∧ ∀ i, sel i → Occ ((i, a i) : EH) C → Sibs (win a ℓ i) C

/-! ### Listes -/

theorem pair_sub {α : Type} {p q : α} (hne : p ≠ q) :
    ∀ {xs : List α}, p ∈ xs → q ∈ xs → List.Sublist [p, q] xs ∨ List.Sublist [q, p] xs
  | [], hp, _ => by simp at hp
  | x :: xs, hp, hq => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hne
      · exact .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hq'))
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hp'))
      · rcases pair_sub hne hp' hq' with h | h
        · exact .inl (h.cons _)
        · exact .inr (h.cons _)

theorem dup_arr {xs : List (JVal EH)} (hl : ∀ h r, ¬ Lca h h r (.arr xs)) {h : EH} {p q : JVal EH}
    (hp : p ∈ xs) (hq : q ∈ xs) (hne : p ≠ q) (op : Occ h p) (oq : Occ h q) : False := by
  rcases pair_sub hne hp hq with hs | hs
  · exact hl h .arrR (.arrH hs op oq)
  · exact hl h .arrR (.arrH hs oq op)

theorem sibs_occ {hs : List EH} {v : JVal EH} (h : Sibs hs v) {e : EH} (he : e ∈ hs) : Occ e v := by
  induction h with
  | here hx => exact .arr (hx e he) .var
  | inArr hx _ ih => exact .arr hx ih
  | inObj hk _ ih => exact .obj hk ih

theorem zero_mem_win {a : Hole → Nat} {ℓ : Nat} (hℓ : 0 < ℓ) (i : Hole) :
    ((i, a i) : EH) ∈ win a ℓ i := by
  simp only [win, List.mem_map, List.mem_range]
  exact ⟨0, hℓ, by simp⟩

/-! ### L'invariant `J` -/

section J
variable {sel : Hole → Prop} {a : Hole → Nat} {ℓ : Nat}

theorem J.var {h : EH} (hn : ¬ Sp sel a h) : J sel a ℓ (.var h) := by
  refine ⟨(fun h' r hl => by cases hl), fun i hi ho => ?_⟩
  cases ho
  exact absurd ⟨hi, rfl⟩ hn

theorem J.not_sp {h : EH} (hj : J sel a ℓ (.var h)) : ¬ Sp sel a h := by
  rintro ⟨hs, he⟩
  obtain ⟨i, k⟩ := h
  simp only at hs he
  subst he
  have := hj.2 i hs .var
  cases this

theorem J.arr_special {xs : List (JVal EH)} (hj : J sel a ℓ (.arr xs)) (hℓ : 0 < ℓ) {h : EH}
    (hm : JVal.var h ∈ xs) (hs : Sp sel a h) : ∀ d, d < ℓ → JVal.var ((h.1, a h.1 + d) : EH) ∈ xs := by
  obtain ⟨i, k⟩ := h
  obtain ⟨hs, he⟩ := hs
  simp only at hs he
  subst he
  have hS := hj.2 i hs (.arr hm .var)
  cases hS with
  | here hall =>
    intro d hd
    exact hall _ (by simp only [win, List.mem_map, List.mem_range]; exact ⟨d, hd, rfl⟩)
  | inArr hy hs' =>
    exfalso
    have ho := sibs_occ hs' (zero_mem_win hℓ i)
    refine dup_arr hj.1 hy hm ?_ ho .var
    rintro rfl
    cases hs'

theorem J.arr_elem {xs : List (JVal EH)} (hj : J sel a ℓ (.arr xs)) (hℓ : 0 < ℓ) {x : JVal EH}
    (hx : x ∈ xs) (hv : ∀ h, x ≠ .var h) : J sel a ℓ x := by
  refine ⟨fun h r hl => hj.1 h r (.inArr hx hl), fun i hi ho => ?_⟩
  have hS := hj.2 i hi (.arr hx ho)
  cases hS with
  | here hall =>
    exfalso
    exact dup_arr hj.1 hx (hall _ (zero_mem_win hℓ i)) (hv _) ho .var
  | inArr hy hs' =>
    rename_i y
    by_cases hyx : y = x
    · subst hyx; exact hs'
    · exact (dup_arr hj.1 hy hx hyx (sibs_occ hs' (zero_mem_win hℓ i)) ho).elim

theorem J.obj_val {f : Key → Option (JVal EH)} (hj : J sel a ℓ (.obj f)) (hℓ : 0 < ℓ) {k : Key}
    {x : JVal EH} (hk : f k = some x) : J sel a ℓ x := by
  refine ⟨fun h r hl => hj.1 h r (.inObj hk hl), fun i hi ho => ?_⟩
  have hS := hj.2 i hi (.obj hk ho)
  cases hS with
  | inObj hk' hs' =>
    rename_i k' y
    by_cases hkk : k = k'
    · subst hkk
      rw [hk] at hk'
      cases hk'
      exact hs'
    · exact (hj.1 _ .objR (.objH hkk hk hk' ho (sibs_occ hs' (zero_mem_win hℓ i)))).elim

end J

/-! ### Documents sans trou -/

theorem lift_ne_var (d : Doc) (i : Hole) : (lift d : JVal Hole) ≠ .var i := by
  cases d with
  | var e => exact e.elim
  | sc c => simp [lift]
  | arr xs => simp [lift]
  | obj f => simp [lift]

mutual
theorem fill_bindE {ι : Type} (σ : ι → List Doc) :
    ∀ d : Doc, fill σ (bind (fun e : Empty => e.elim) d : JVal ι) = d
  | .var e => e.elim
  | .sc c => by simp [fill]
  | .arr xs => by simp [fill, fillL_bindE σ xs]
  | .obj f => by
    simp only [bind_obj, fill, JVal.obj.injEq]
    funext k
    exact fillO_bindE σ (f k)
theorem fillL_bindE {ι : Type} (σ : ι → List Doc) :
    ∀ xs : List Doc, fillL σ (bindL (fun e : Empty => e.elim) xs : List (JVal ι)) = xs
  | [] => by simp [fillL]
  | x :: xs => by
    have hne : ∀ i, (bind (fun e : Empty => e.elim) x : JVal ι) ≠ .var i := by
      intro i
      cases x with
      | var e => exact e.elim
      | sc c => simp
      | arr xs => simp
      | obj f => simp
    rw [bindL_cons, fillL_cons_of_ne _ _ _ hne, fill_bindE σ x, fillL_bindE σ xs]
theorem fillO_bindE {ι : Type} (σ : ι → List Doc) :
    ∀ o : Option Doc, fillO σ (bindO (fun e : Empty => e.elim) o : Option (JVal ι)) = o
  | none => by simp [fillO]
  | some v => by simp [fillO, fill_bindE σ v]
end

theorem fill_lift (σ : Hole → List Doc) (d : Doc) : fill σ (lift d : JVal Hole) = d :=
  fill_bindE σ d


/-! ### Le remplissage de la valeur finale -/

section Fill
variable {sel : Hole → Prop} {a : Hole → Nat} {ρ : EH → Doc} (σ : Hole → List Doc)

theorem selη_sp {h : EH} (hs : Sp sel a h) : selη sel a ρ h = .var h.1 := by
  simp only [selη]; simp only [Sp] at hs; simp [hs]

theorem selη_ns {h : EH} (hn : ¬ Sp sel a h) : selη sel a ρ h = lift (ρ h) := by
  simp only [selη]; simp only [Sp] at hn; simp [hn]

theorem fill_var_ns {h : EH} (hn : ¬ Sp sel a h) :
    fill σ (Finitude.bind (selη sel a ρ) (.var h)) = ρ h := by
  rw [bind_var, selη_ns hn, fill_lift]

theorem fillL_cons_sp {h : EH} (hs : Sp sel a h) (xs : List (JVal EH)) :
    fillL σ (bindL (selη sel a ρ) (.var h :: xs)) = σ h.1 ++ fillL σ (bindL (selη sel a ρ) xs) := by
  rw [bindL_cons, bind_var, selη_sp hs]
  simp [fillL]

theorem fillL_cons_ns {x : JVal EH} (hn : ¬ ∃ h, x = .var h ∧ Sp sel a h) (xs : List (JVal EH)) :
    fillL σ (bindL (selη sel a ρ) (x :: xs)) =
      fill σ (Finitude.bind (selη sel a ρ) x) :: fillL σ (bindL (selη sel a ρ) xs) := by
  rw [bindL_cons]
  apply fillL_cons_of_ne
  intro i
  cases x with
  | var h => rw [bind_var, selη_ns (fun hs => hn ⟨h, rfl, hs⟩)]; exact lift_ne_var _ _
  | sc c => simp
  | arr ys => simp
  | obj f => simp

theorem mem_fillL : ∀ (xs : List (JVal EH)) (y : JVal Empty),
    y ∈ fillL σ (bindL (selη sel a ρ) xs) →
      (∃ h, JVal.var h ∈ xs ∧ Sp sel a h ∧ y ∈ σ h.1) ∨
      (∃ x ∈ xs, ¬ (∃ h, x = .var h ∧ Sp sel a h) ∧ y = fill σ (Finitude.bind (selη sel a ρ) x))
  | [], y, hy => by simp [fillL] at hy
  | x :: xs, y, hy => by
    by_cases hx : ∃ h, x = .var h ∧ Sp sel a h
    · obtain ⟨h, rfl, hs⟩ := hx
      rw [fillL_cons_sp σ hs] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact .inl ⟨h, by simp, hs, hy⟩
      · rcases mem_fillL xs y hy with ⟨h', hm, hs', hy'⟩ | ⟨x, hx, hn, e⟩
        · exact .inl ⟨h', by simp [hm], hs', hy'⟩
        · exact .inr ⟨x, by simp [hx], hn, e⟩
    · rw [fillL_cons_ns σ hx] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inr ⟨x, by simp, hx, rfl⟩
      · rcases mem_fillL xs y hy with ⟨h', hm, hs', hy'⟩ | ⟨x', hx', hn, e⟩
        · exact .inl ⟨h', by simp [hm], hs', hy'⟩
        · exact .inr ⟨x', by simp [hx'], hn, e⟩

theorem fillL_nosp : ∀ xs : List (JVal EH), (∀ x ∈ xs, ¬ ∃ h, x = .var h ∧ Sp sel a h) →
    fillL σ (bindL (selη sel a ρ) xs) = xs.map (fun x => fill σ (Finitude.bind (selη sel a ρ) x))
  | [], _ => by simp [fillL]
  | x :: xs, h => by
    rw [fillL_cons_ns σ (h x (by simp)), List.map_cons,
      fillL_nosp xs (fun y hy => h y (by simp [hy]))]

open Classical in
theorem len_ge : ∀ xs : List (JVal EH),
    (xs.filter (fun x => decide (¬ ∃ h, x = .var h ∧ Sp sel a h))).length ≤
      (fillL σ (bindL (selη sel a ρ) xs)).length
  | [] => by simp [fillL]
  | x :: xs => by
    have ih := len_ge xs
    by_cases hx : ∃ h, x = .var h ∧ Sp sel a h
    · obtain ⟨h, rfl, hs⟩ := hx
      rw [fillL_cons_sp σ hs]
      simp only [List.filter_cons, List.length_append]
      have hd : decide (¬ ∃ h', (JVal.var h : JVal EH) = .var h' ∧ Sp sel a h') = false :=
        decide_eq_false (fun hn => hn ⟨h, rfl, hs⟩)
      simp only [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [fillL_cons_ns σ hx]
      have hd : decide (¬ ∃ h, x = .var h ∧ Sp sel a h) = true := decide_eq_true hx
      simp only [List.filter_cons, hd, ↓reduceIte, List.length_cons]
      omega

open Classical in
theorem len_ge' (xs S : List (JVal EH)) (hS : S.Nodup)
    (hsub : ∀ s ∈ S, s ∈ xs ∧ ¬ ∃ h, s = .var h ∧ Sp sel a h) :
    S.length ≤ (fillL σ (bindL (selη sel a ρ) xs)).length :=
  Nat.le_trans (hS.length_le_of_subset (l₂ := xs.filter _)
    (fun s hs => List.mem_filter.mpr ⟨(hsub s hs).1, decide_eq_true (hsub s hs).2⟩))
    (len_ge σ xs)

end Fill

theorem nodup_rngv (i : Hole) (k n : Nat) :
    ((List.range n).map (fun d => (JVal.var ((i, k + d) : EH) : JVal EH))).Nodup :=
  List.Pairwise.map _ (fun d e hde h => by
    simp only [JVal.var.injEq, Prod.mk.injEq, true_and] at h
    exact hde (by omega)) List.nodup_range


/-! ### Le cas des tableaux -/

theorem subTy_trans {x y z : Ty} (h1 : SubTy x y) (h2 : SubTy y z) : SubTy x z := by
  revert h1
  induction h2 with
  | refl => exact id
  | arr _ ih => exact fun h => .arr (ih h)
  | obj hm _ ih => exact fun h => .obj hm (ih h)
  | unL _ ih => exact fun h => .unL (ih h)
  | unR _ ih => exact fun h => .unR (ih h)

theorem mem_bindL {ι κ : Type} (τ : ι → JVal κ) :
    ∀ {xs : List (JVal ι)} {x : JVal ι}, x ∈ xs → Finitude.bind τ x ∈ bindL τ xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp [mem_bindL τ h]

theorem length_bindL {ι κ : Type} (τ : ι → JVal κ) :
    ∀ xs : List (JVal ι), (bindL τ xs).length = xs.length
  | [] => by simp
  | _ :: xs => by simp [length_bindL τ xs]

section Main
variable {T : Ty} {b ℓ : Nat} {ρ : EH → Doc} {sel : Hole → Prop} {a : Hole → Nat}

theorem arr_case
    (hb : ∀ t' m M, SubTy (.arr t' m M) T → m ≤ b ∧ ∀ n, M = some n → n ≤ b)
    (hℓ : b + 2 ≤ ℓ)
    (hincl : ∀ i, sel i → ∀ θ m, SubTy (.arr θ m none) T →
      (∀ d, d < ℓ → Mem (ρ (i, a i + d)) θ) → ∀ x, Mem x i.ty → Mem x θ)
    (σ : Hole → List Doc) (hσ : ∀ i x, x ∈ σ i → Mem x i.ty)
    {θ : Ty} {m : Nat} {M : Option Nat} {xs : List (JVal EH)}
    (hJ : J sel a ℓ (.arr xs)) (hsub : SubTy (.arr θ m M) T)
    (hm : m ≤ (bindL ρ xs).length) (hM : ∀ n, M = some n → (bindL ρ xs).length ≤ n)
    (hx : ∀ y ∈ bindL ρ xs, Mem y θ ∧ ∀ C, J sel a ℓ C → y = Finitude.bind ρ C → SubTy θ T →
      Mem (fill σ (Finitude.bind (selη sel a ρ) C)) θ) :
    Mem (.arr (fillL σ (bindL (selη sel a ρ) xs))) (.arr θ m M) := by
  have hℓ0 : 0 < ℓ := by omega
  have hθ : SubTy θ T := subTy_trans (.arr (.refl θ)) hsub
  have hlen := length_bindL ρ xs
  have hns : ∀ x ∈ xs, ¬ (∃ h, x = .var h ∧ Sp sel a h) →
      Mem (fill σ (Finitude.bind (selη sel a ρ) x)) θ := by
    intro x hxm hn
    have hJx : J sel a ℓ x := by
      by_cases hv : ∃ h, x = .var h
      · obtain ⟨h, rfl⟩ := hv
        exact J.var (fun hs => hn ⟨h, rfl, hs⟩)
      · exact J.arr_elem hJ hℓ0 hxm (fun h e => hv ⟨h, e⟩)
    exact (hx _ (mem_bindL ρ hxm)).2 x hJx rfl hθ
  by_cases hsp : ∃ h, JVal.var h ∈ xs ∧ Sp sel a h
  · obtain ⟨h0, hm0, hs0⟩ := hsp
    have hwin := hJ.arr_special hℓ0 hm0 hs0
    have hge : ℓ ≤ xs.length := by
      have := (nodup_rngv h0.1 (a h0.1) ℓ).length_le_of_subset (l₂ := xs) (by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
        exact hwin d (List.mem_range.mp hd))
      simpa using this
    have hM0 : M = none := by
      cases M with
      | none => rfl
      | some n =>
        have h1 := hM n rfl
        have h2 := (hb _ _ _ hsub).2 n rfl
        omega
    subst hM0
    have hb1 := (hb _ _ _ hsub).1
    refine Mem.arr ?_ (fun n hn => by cases hn) ?_
    · have h1 := len_ge' (sel := sel) (a := a) (ρ := ρ) σ xs _ (nodup_rngv h0.1 (a h0.1 + 1) (ℓ - 1)) (by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
        have hd := List.mem_range.mp hd
        refine ⟨?_, ?_⟩
        · have := hwin (1 + d) (by omega)
          rwa [show a h0.1 + (1 + d) = a h0.1 + 1 + d by omega] at this
        · rintro ⟨h, he, hs⟩
          simp only [JVal.var.injEq] at he
          subst he
          have := hs.2
          simp only at this
          omega)
      simp only [List.length_map, List.length_range] at h1
      omega
    · intro y hy
      rcases mem_fillL σ xs y hy with ⟨h, hmh, hsh, hy'⟩ | ⟨x, hxm, hn, rfl⟩
      · refine hincl h.1 hsh.1 θ m hsub ?_ y (hσ h.1 y hy')
        intro d hd
        have := (hx _ (mem_bindL ρ (hJ.arr_special hℓ0 hmh hsh d hd))).1
        simpa using this
      · exact hns x hxm hn
  · have hall : ∀ x ∈ xs, ¬ ∃ h, x = .var h ∧ Sp sel a h := by
      rintro x hxm ⟨h, rfl, hs⟩
      exact hsp ⟨h, hxm, hs⟩
    rw [fillL_nosp σ xs hall]
    refine Mem.arr (by simpa [hlen] using hm) (fun n hn => by simpa [hlen] using hM n hn) ?_
    intro y hy
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp hy
    exact hns x hxm (hall x hxm)

theorem var_goal (σ : Hole → List Doc) {h : EH} {w : Doc} {t : Ty}
    (hJ : J sel a ℓ (.var h)) (hw : w = Finitude.bind ρ (.var h)) (hm : Mem w t) :
    Mem (fill σ (Finitude.bind (selη sel a ρ) (.var h))) t := by
  rw [fill_var_ns σ hJ.not_sp]
  rw [hw, bind_var] at hm
  exact hm

theorem main_ind
    (hb : ∀ t' m M, SubTy (.arr t' m M) T → m ≤ b ∧ ∀ n, M = some n → n ≤ b)
    (hℓ : b + 2 ≤ ℓ)
    (hincl : ∀ i, sel i → ∀ θ m, SubTy (.arr θ m none) T →
      (∀ d, d < ℓ → Mem (ρ (i, a i + d)) θ) → ∀ x, Mem x i.ty → Mem x θ)
    (σ : Hole → List Doc) (hσ : ∀ i x, x ∈ σ i → Mem x i.ty) :
    ∀ w t, Mem w t → Mem w t ∧ ∀ C : JVal EH, J sel a ℓ C → w = Finitude.bind ρ C →
      SubTy t T → Mem (fill σ (Finitude.bind (selη sel a ρ) C)) t := by
  have hℓ0 : 0 < ℓ := by omega
  intro w t hm
  induction hm with
  | @sc s c hs =>
    have hmem : Mem (.sc c) (.sc s) := .sc hs
    refine ⟨hmem, fun C hJ hw hsub => ?_⟩
    cases C with
    | var h => exact var_goal σ hJ hw hmem
    | sc c' =>
      simp only [bind_sc, JVal.sc.injEq] at hw
      subst hw
      simpa [fill] using hmem
    | arr ys => simp at hw
    | obj f => simp at hw
  | @arr t m M xs hm hM hx ih =>
    have hmem : Mem (.arr xs) (.arr t m M) := .arr hm hM hx
    refine ⟨hmem, fun C hJ hw hsub => ?_⟩
    cases C with
    | var h => exact var_goal σ hJ hw hmem
    | sc c => simp at hw
    | obj f => simp at hw
    | arr ys =>
      simp only [bind_arr, JVal.arr.injEq] at hw
      subst hw
      simp only [bind_arr, fill]
      exact arr_case hb hℓ hincl σ hσ hJ hsub hm hM ih
  | @obj ps f hdom hmem hreq ih =>
    have hm0 : Mem (.obj f) (.obj ps) := .obj hdom hmem hreq
    refine ⟨hm0, fun C hJ hw hsub => ?_⟩
    cases C with
    | var h => exact var_goal σ hJ hw hm0
    | sc c => simp at hw
    | arr ys => simp at hw
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hw
      simp only [bind_obj, fill]
      refine Mem.obj ?_ ?_ ?_
      · intro k v hk
        cases hgk : g k with
        | none => simp [hgk, fillO] at hk
        | some u =>
          exact hdom k (Finitude.bind ρ u) (by rw [hw]; simp [hgk])
      · intro k v t r hk hkp
        cases hgk : g k with
        | none => simp [hgk, fillO] at hk
        | some u =>
          simp only [hgk, bindO_some, fillO, Option.some.injEq] at hk
          subst hk
          have hfk : f k = some (Finitude.bind ρ u) := by rw [hw]; simp [hgk]
          exact (ih k _ t r hfk hkp).2 u (J.obj_val hJ hℓ0 hgk) rfl
            (subTy_trans (.obj hkp (.refl t)) hsub)
      · intro k t hk
        obtain ⟨v, hv⟩ := hreq k t hk
        cases hgk : g k with
        | none => rw [hw] at hv; simp [hgk] at hv
        | some u => exact ⟨fill σ (Finitude.bind (selη sel a ρ) u), by simp [bindO_some, fillO]⟩
  | @unL a' b' v hv ih =>
    exact ⟨.unL ih.1, fun C hJ hw hsub =>
      .unL (ih.2 C hJ hw (subTy_trans (.unL (.refl _)) hsub))⟩
  | @unR a' b' v hv ih =>
    exact ⟨.unR ih.1, fun C hJ hw hsub =>
      .unR (ih.2 C hJ hw (subTy_trans (.unR (.refl _)) hsub))⟩

end Main

end RecvWindowsAux

theorem recv_of_windows {T : Ty} {b ℓ : Nat}
    (hb : ∀ t' m M, SubTy (.arr t' m M) T → m ≤ b ∧ ∀ n, M = some n → n ≤ b)
    (hℓ : b + 2 ≤ ℓ)
    {C' : JVal EH} {ρ : EH → Doc} (sel : Hole → Prop) (a : Hole → Nat)
    (hv : Mem (Finitude.bind ρ C') T)
    (hlin : ∀ h r, ¬ Lca h h r C')
    (hwin : ∀ i, sel i → Sibs ((List.range ℓ).map (fun d => ((i, a i + d) : EH))) C')
    (hincl : ∀ i, sel i → ∀ θ m, SubTy (.arr θ m none) T →
      (∀ d, d < ℓ → Mem (ρ (i, a i + d)) θ) → ∀ x, Mem x i.ty → Mem x θ) :
    Recv T (Finitude.bind (selη sel a ρ) C') := by
  intro σ hσ
  have hJ : RecvWindowsAux.J sel a ℓ C' := ⟨hlin, fun i hi _ => hwin i hi⟩
  exact (RecvWindowsAux.main_ind hb hℓ hincl σ hσ _ _ hv).2 C' hJ rfl (.refl T)

end Finitude
