/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Mise sous forme normale : on retire ce qui ne contient aucun trou, on déballe les conteneurs à un
seul enfant, on aplatit un tableau dans un tableau et un objet dans un objet.
-/
import Finitude.Shape
import Finitude.Within
import Finitude.Realize

namespace Finitude

variable {ι : Type}

/-- Borne sur le nombre d'opérations de la mise sous forme normale. -/
def Sh.nbnd (s : Sh ι) : Nat := 4 * s.size * s.size

theorem Sh.size_pos (s : Sh ι) : 1 ≤ s.size := by
  cases s <;> simp only [Sh.size] <;> omega

/-- Changer la fonction d'un objet sans toucher aux clés des enfants préserve la réalisation. -/
theorem RepK.congrN : ∀ (cs : List (Sh ι)) (ks : List Key) (f g : Key → Option (JVal ι)),
    RepK cs ks f → (∀ k, k ∈ ks → g k = f k) → RepK cs ks g
  | [], _, _, _, h, _ => by cases h; exact .nil
  | c :: cs, _, f, g, h, hg => by
    cases h with
    | cons hk hr ht =>
      refine .cons ?_ hr (RepK.congrN cs _ f g ht (fun j hj => hg j (List.mem_cons_of_mem _ hj)))
      rw [hg _ (List.mem_cons_self ..)]; exact hk

theorem Step.rmA (p q : List (JVal ι)) {x : JVal ι} (hx : Leaf x) :
    Step (.arr (p ++ x :: q)) (.arr (p ++ q)) := .inv (.addA hx)

theorem Step.rmO {f : Key → Option (JVal ι)} {k : Key} {x : JVal ι} (hx : Leaf x) :
    Step (.obj (upd f k (some x))) (.obj (upd f k none)) := by
  have op : Op (.obj (upd f k none)) (.obj (upd (upd f k none) k (some x))) :=
    .addO (by simp [upd]) hx
  rw [upd_upd] at op
  exact .inv op

mutual
/-- Une valeur sans trou se ramène à une feuille. -/
theorem leafify : ∀ (s : Sh ι) (v : JVal ι), Rep s v → s.holes = [] →
    ∃ x, Leaf x ∧ Within (2 * s.size - 2) v x
  | .var i, _, _, hh => by simp [Sh.holes] at hh
  | .sc c, v, h, _ => by
    cases h
    exact ⟨_, .sc c, Within.mono (Nat.zero_le _) (Within.refl _)⟩
  | .arr cs, v, h, hh => by
    cases h with
    | arr hr =>
      have := eraseAL cs _ hr hh
      refine ⟨.arr [], .arr, Within.mono ?_ this⟩
      simp only [Sh.size]; omega
  | .obj cs, v, h, hh => by
    cases h with
    | obj ks hn hr hk =>
      have := eraseOK cs ks _ hr hn hk hh
      refine ⟨.obj emptyObj, .obj, Within.mono ?_ this⟩
      simp only [Sh.size]; omega

theorem eraseAL : ∀ (cs : List (Sh ι)) (xs : List (JVal ι)), RepL cs xs → Sh.holesL cs = [] →
    Within (2 * Sh.sizeL cs) (.arr xs) (.arr [])
  | [], _, h, _ => by
    cases h
    exact Within.mono (Nat.zero_le _) (Within.refl _)
  | c :: cs, _, h, hh => by
    cases h with
    | @cons _ x _ xs' hr ht =>
      simp only [Sh.holesL, List.append_eq_nil_iff] at hh
      obtain ⟨y, hy, w⟩ := leafify c x hr hh.1
      have w1 := w.inArr [] xs'
      have w2 := Within.step (Step.rmA [] xs' hy)
      have w3 := eraseAL cs xs' ht hh.2
      have := (w1.trans w2).trans w3
      have hp := Sh.size_pos c
      simp only [List.nil_append] at this
      refine Within.mono ?_ this
      simp only [Sh.sizeL]; omega

theorem eraseOK : ∀ (cs : List (Sh ι)) (ks : List Key) (f : Key → Option (JVal ι)),
    RepK cs ks f → ks.Nodup → (∀ k, k ∉ ks → f k = none) → Sh.holesL cs = [] →
    Within (2 * Sh.sizeL cs) (.obj f) (.obj emptyObj)
  | [], _, f, h, _, hk, _ => by
    cases h
    have : f = emptyObj := by funext a; exact hk a (by simp)
    subst this
    exact Within.mono (Nat.zero_le _) (Within.refl _)
  | c :: cs, _, f, h, hn, hk, hh => by
    cases h with
    | @cons _ x _ k ks' _ hfk hr ht =>
      simp only [Sh.holesL, List.append_eq_nil_iff] at hh
      rw [List.nodup_cons] at hn
      obtain ⟨y, hy, w⟩ := leafify c x hr hh.1
      have w1 := w.inObj hfk
      have w2 := Within.step (Step.rmO (f := f) (k := k) hy)
      have ht' : RepK cs ks' (upd f k none) := RepK.congrN cs ks' f _ ht (by
        intro j hj
        have : j ≠ k := fun e => hn.1 (e ▸ hj)
        simp [upd, this])
      have w3 := eraseOK cs ks' (upd f k none) ht' hn.2 (by
        intro j hj
        by_cases e : j = k
        · simp [upd, e]
        · simp only [upd, e, ite_false]
          exact hk j (by simp [e, hj])) hh.2
      have := (w1.trans w2).trans w3
      have hp := Sh.size_pos c
      refine Within.mono ?_ this
      simp only [Sh.sizeL]; omega
end

/-- Une valeur finie sans trou se ramène au tableau vide. -/
theorem Rep.erase {s : Sh ι} {v : JVal ι} (h : Rep s v) (hh : s.holes = []) :
    Within (2 * s.size) v (.arr []) := by
  obtain ⟨x, hx, w⟩ := leafify s v h hh
  have s1 : Step x (.arr [x]) := .op (.wrapA x)
  have s2 : Step (.arr [x]) (.arr []) := Step.rmA [] [] hx
  have := (w.trans (Within.step s1)).trans (Within.step s2)
  have hp := Sh.size_pos s
  exact Within.mono (by omega) this

/-! ### Outils pour la mise sous forme normale -/

/-- Somme des bornes des enfants. -/
def Sh.nbndL : List (Sh ι) → Nat
  | [] => 0
  | c :: cs => c.nbnd + Sh.nbndL cs

theorem Sh.holesL_append (l₁ l₂ : List (Sh ι)) :
    Sh.holesL (l₁ ++ l₂) = Sh.holesL l₁ ++ Sh.holesL l₂ := by
  induction l₁ with
  | nil => simp [Sh.holesL]
  | cons c cs ih => simp [Sh.holesL, ih, List.append_assoc]

theorem Sh.sizeL_append (l₁ l₂ : List (Sh ι)) :
    Sh.sizeL (l₁ ++ l₂) = Sh.sizeL l₁ + Sh.sizeL l₂ := by
  induction l₁ with
  | nil => simp [Sh.sizeL]
  | cons c cs ih => simp [Sh.sizeL, ih]; omega

theorem Sh.length_le_sizeL (l : List (Sh ι)) : l.length ≤ Sh.sizeL l := by
  induction l with
  | nil => simp [Sh.sizeL]
  | cons c cs ih => have := Sh.size_pos c; simp [Sh.sizeL]; omega

mutual
theorem Sh.props_lt_size : ∀ s : Sh ι, s.props + 1 ≤ s.size
  | .var _ => by simp [Sh.props, Sh.size]
  | .sc _ => by simp [Sh.props, Sh.size]
  | .arr cs => by have := Sh.propsL_le_sizeL cs; simp [Sh.props, Sh.size]; omega
  | .obj cs => by
    have := Sh.propsL_le_sizeL cs
    simp [Sh.props, Sh.size]; omega
theorem Sh.propsL_le_sizeL : ∀ l : List (Sh ι), Sh.propsL l + l.length ≤ Sh.sizeL l
  | [] => by simp [Sh.propsL, Sh.sizeL]
  | c :: cs => by
    have := Sh.props_lt_size c
    have := Sh.propsL_le_sizeL cs
    simp [Sh.propsL, Sh.sizeL]; omega
end

theorem sq_add (a b : Nat) : a * a + b * b ≤ (a + b) * (a + b) := by
  simp only [Nat.add_mul, Nat.mul_add]
  have := Nat.mul_comm a b
  omega

theorem Sh.nbndL_le (l : List (Sh ι)) : Sh.nbndL l ≤ 4 * (Sh.sizeL l * Sh.sizeL l) := by
  induction l with
  | nil => simp [Sh.nbndL, Sh.sizeL]
  | cons c cs ih =>
    have h := sq_add c.size (Sh.sizeL cs)
    have e : ∀ x : Nat, 4 * x * x = 4 * (x * x) := fun x => Nat.mul_assoc ..
    simp only [Sh.nbndL, Sh.sizeL, Sh.nbnd, e]
    omega

/-- Le coût d'un conteneur : ses enfants, plus un coût linéaire, plus un déballage, tient dans
la borne du conteneur. -/
theorem Sh.nbnd_bound (cs : List (Sh ι)) :
    Sh.nbndL cs + 3 * Sh.sizeL cs + 1 ≤ 4 * (1 + Sh.sizeL cs) * (1 + Sh.sizeL cs) := by
  have h := Sh.nbndL_le cs
  have e : 4 * (1 + Sh.sizeL cs) * (1 + Sh.sizeL cs) =
      4 + 8 * Sh.sizeL cs + 4 * (Sh.sizeL cs * Sh.sizeL cs) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  omega

theorem RepL.append : ∀ (ds fl : List (Sh ι)) (zs ys : List (JVal ι)),
    RepL ds zs → RepL fl ys → RepL (ds ++ fl) (zs ++ ys)
  | [], _, _, _, h, h2 => by cases h; exact h2
  | d :: ds, fl, _, ys, h, h2 => by
    cases h with
    | cons hr ht => exact .cons hr (RepL.append ds fl _ ys ht h2)

theorem RepK.append : ∀ (ds fl : List (Sh ι)) (ks kq : List Key) (g : Key → Option (JVal ι)),
    RepK ds ks g → RepK fl kq g → RepK (ds ++ fl) (ks ++ kq) g
  | [], _, _, _, _, h, h2 => by cases h; exact h2
  | d :: ds, fl, _, kq, g, h, h2 => by
    cases h with
    | cons hk hr ht => exact .cons hk hr (RepK.append ds fl _ kq g ht h2)

theorem RepK.vals : ∀ (ds : List (Sh ι)) (ks : List Key) (h : Key → Option (JVal ι)),
    RepK ds ks h → ∃ vs, RepL ds vs
  | [], _, _, hr => ⟨[], .nil⟩
  | d :: ds, _, h, hr => by
    cases hr with
    | cons hk hr ht =>
      obtain ⟨vs, hvs⟩ := RepK.vals ds _ h ht
      exact ⟨_ :: vs, .cons hr hvs⟩

theorem RepL.length : ∀ (ds : List (Sh ι)) (vs : List (JVal ι)), RepL ds vs → vs.length = ds.length
  | [], _, h => by cases h; rfl
  | d :: ds, _, h => by
    cases h with
    | cons hr ht => simp [RepL.length ds _ ht]

/-- L'objet dont les propriétés sont données par une liste de clés et une liste de valeurs. -/
def buildO : List Key → List (JVal ι) → (Key → Option (JVal ι))
  | k :: ks, v :: vs => upd (buildO ks vs) k (some v)
  | _, _ => emptyObj

theorem buildO_none : ∀ (ks : List Key) (vs : List (JVal ι)) (y : Key), y ∉ ks → buildO ks vs y = none
  | [], _, _, _ => by simp [buildO, emptyObj]
  | k :: ks, [], y, _ => by simp [buildO, emptyObj]
  | k :: ks, v :: vs, y, hy => by
    simp only [List.mem_cons, not_or] at hy
    simp [buildO, upd, hy.1, buildO_none ks vs y hy.2]

theorem RepK_build : ∀ (ds : List (Sh ι)) (vs : List (JVal ι)) (ks : List Key),
    RepL ds vs → ks.Nodup → ks.length = ds.length → RepK ds ks (buildO ks vs)
  | [], _, ks, h, _, hl => by
    cases h
    cases ks with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | d :: ds, _, ks, h, hn, hl => by
    cases h with
    | @cons _ v _ vs' hr ht =>
      cases ks with
      | nil => simp at hl
      | cons k ks' =>
        rw [List.nodup_cons] at hn
        have ih := RepK_build ds vs' ks' ht hn.2 (by simpa using hl)
        refine .cons (by simp [buildO, upd]) hr ?_
        refine RepK.congrN ds ks' _ _ ih ?_
        intro j hj
        have : j ≠ k := fun e => hn.1 (e ▸ hj)
        simp [buildO, upd, this]

theorem exists_fresh : ∀ l : List Nat, ∃ N, ∀ j, j ∈ l → j < N
  | [] => ⟨0, by simp⟩
  | a :: l => by
    obtain ⟨N, hN⟩ := exists_fresh l
    refine ⟨max N (a + 1), ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with e | e
    · omega
    · have := hN j e; omega

mutual
/-- Version interne de `Rep.norm`, avec en plus la taille de la forme obtenue. -/
theorem normAux : ∀ (s : Sh ι) (v : JVal ι), Rep s v → s.holes ≠ [] →
    ∃ (n : Sh ι) (v' : JVal ι), Nrm n ∧ n.holes = s.holes ∧ Rep n v' ∧ n.size ≤ s.size ∧
      Within s.nbnd v v'
  | .var i, v, h, _ => by
    cases h
    exact ⟨.var i, .var i, .var i, rfl, .var i, Nat.le_refl _, Within.mono (Nat.zero_le _) (Within.refl _)⟩
  | .sc c, v, h, hh => by simp [Sh.holes] at hh
  | .arr cs, v, h, hh => by
    cases h with
    | @arr _ xs hr =>
      obtain ⟨fl, ys, hfl, hho, hrep, hsz, hw⟩ := normAL cs xs [] hr
      simp only [List.nil_append] at hw
      simp only [Sh.holes] at hh
      have hb := Sh.nbnd_bound cs
      rcases fl with _ | ⟨d, _ | ⟨e, rest⟩⟩
      · simp [Sh.holesL] at hho; rw [hho] at hh; exact absurd rfl hh
      · cases hrep with
        | @cons _ y _ _ hy ht =>
          cases ht
          have s1 : Step (.arr [y]) y := .inv (.wrapA y)
          have hd := hfl d (by simp)
          refine ⟨d, y, hd.1, by simpa [Sh.holesL, Sh.holes] using hho, hy, ?_, ?_⟩
          · simp [Sh.sizeL, Sh.size] at hsz ⊢; omega
          · have := hw.trans (Within.step s1)
            exact Within.mono (by simp only [Sh.nbnd, Sh.size]; omega) this
      · refine ⟨.arr (d :: e :: rest), .arr ys, ?_, by simpa [Sh.holes] using hho, .arr hrep, ?_, ?_⟩
        · exact .arr (by simp) (fun c hc => (hfl c hc).1) (fun c hc => (hfl c hc).2)
        · simp only [Sh.size]; omega
        · exact Within.mono (by simp only [Sh.nbnd, Sh.size]; omega) hw
  | .obj cs, v, h, hh => by
    cases h with
    | @obj _ f ks hn hr hk =>
      obtain ⟨fl, kq, g, hfl, hho, hrep, hnd, hout, _, hsz, hw⟩ :=
        normOK cs ks [] f hr (by simpa using hn) (by simpa using hk)
      simp only [Sh.holes] at hh
      have hb := Sh.nbnd_bound cs
      rcases fl with _ | ⟨d, _ | ⟨e, rest⟩⟩
      · simp [Sh.holesL] at hho; rw [hho] at hh; exact absurd rfl hh
      · cases hrep with
        | @cons _ y _ k0 _ _ hg hy ht =>
          cases ht
          have hgs : g = single k0 y := by
            funext z
            by_cases hz : z = k0
            · subst hz; simp [single, hg]
            · simp [single, hz]; exact hout z (by simp [hz])
          have s1 : Step (.obj g) y := by rw [hgs]; exact .inv (.wrapO k0 y)
          have hd := hfl d (by simp)
          refine ⟨d, y, hd.1, by simpa [Sh.holesL, Sh.holes] using hho, hy, ?_, ?_⟩
          · simp [Sh.sizeL, Sh.size] at hsz ⊢; omega
          · have := hw.trans (Within.step s1)
            exact Within.mono (by simp only [Sh.nbnd, Sh.size]; omega) this
      · refine ⟨.obj (d :: e :: rest), .obj g, ?_, by simpa [Sh.holes] using hho,
          .obj kq (by simpa using hnd) hrep (by simpa using hout), ?_, ?_⟩
        · exact .obj (by simp) (fun c hc => (hfl c hc).1) (fun c hc => (hfl c hc).2)
        · simp only [Sh.size]; omega
        · exact Within.mono (by simp only [Sh.nbnd, Sh.size]; omega) hw

theorem normAL : ∀ (cs : List (Sh ι)) (xs p : List (JVal ι)), RepL cs xs →
    ∃ (fl : List (Sh ι)) (ys : List (JVal ι)),
      (∀ c, c ∈ fl → Nrm c ∧ c.isArr = false) ∧ Sh.holesL fl = Sh.holesL cs ∧ RepL fl ys ∧
      Sh.sizeL fl ≤ Sh.sizeL cs ∧
      Within (Sh.nbndL cs + 3 * Sh.sizeL cs) (.arr (p ++ xs)) (.arr (p ++ ys))
  | [], _, p, h => by
    cases h
    exact ⟨[], [], by simp, rfl, .nil, Nat.le_refl _, Within.mono (Nat.zero_le _) (Within.refl _)⟩
  | c :: cs, _, p, h => by
    cases h with
    | @cons _ x _ xs' hr ht =>
      have hp := Sh.size_pos c
      by_cases hc : c.holes = []
      · have er := Rep.erase hr hc
        have w1 := er.inArr p xs'
        have w2 := Within.step (Step.rmA p xs' (Leaf.arr (ι := ι)))
        obtain ⟨fl, ys, hfl, hho, hrep, hsz, hw⟩ := normAL cs xs' p ht
        refine ⟨fl, ys, hfl, by simp [Sh.holesL, hc, hho], hrep, ?_, ?_⟩
        · simp only [Sh.sizeL]; omega
        · have := (w1.trans w2).trans hw
          refine Within.mono ?_ this
          simp only [Sh.nbndL, Sh.sizeL]; omega
      · obtain ⟨n, x', hn, hnh, hrn, hsn, hw0⟩ := normAux c x hr hc
        have w1 := hw0.inArr p xs'
        by_cases ha : n.isArr = true
        · cases n with
          | var i => simp [Sh.isArr] at ha
          | sc c => simp [Sh.isArr] at ha
          | obj ds => simp [Sh.isArr] at ha
          | arr ds =>
            cases hn with
            | arr h2 hnds hna =>
              cases hrn with
              | @arr _ zs hz =>
                have w2 := Within.step (Step.inv (Op.grpA p zs xs') :
                  Step (.arr (p ++ .arr zs :: xs')) (.arr (p ++ zs ++ xs')))
                obtain ⟨fl, ys, hfl, hho, hrep, hsz, hw⟩ := normAL cs xs' (p ++ zs) ht
                refine ⟨ds ++ fl, zs ++ ys, ?_, ?_, RepL.append _ _ _ _ hz hrep, ?_, ?_⟩
                · intro c' hc'
                  rcases List.mem_append.1 hc' with e | e
                  · exact ⟨hnds c' e, hna c' e⟩
                  · exact hfl c' e
                · simp only [Sh.holes] at hnh
                  simp [Sh.holesL, Sh.holesL_append, hnh, hho]
                · simp only [Sh.size] at hsn
                  simp only [Sh.sizeL, Sh.sizeL_append]; omega
                · have := (w1.trans w2).trans hw
                  simp only [List.append_assoc] at this
                  refine Within.mono ?_ this
                  simp only [Sh.nbndL, Sh.sizeL]; omega
        · have ha' : n.isArr = false := by simpa using ha
          have w2 := w1
          obtain ⟨fl, ys, hfl, hho, hrep, hsz, hw⟩ := normAL cs xs' (p ++ [x']) ht
          refine ⟨n :: fl, x' :: ys, ?_, ?_, .cons hrn hrep, ?_, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.1 hc' with e | e
            · subst e; exact ⟨hn, ha'⟩
            · exact hfl c' e
          · simp [Sh.holesL, hnh, hho]
          · simp only [Sh.sizeL]; omega
          · simp only [List.append_assoc, List.singleton_append] at hw
            have := w1.trans hw
            refine Within.mono ?_ this
            simp only [Sh.nbndL, Sh.sizeL]; omega

theorem normOK : ∀ (cs : List (Sh ι)) (ks kp : List Key) (f : Key → Option (JVal ι)),
    RepK cs ks f → (kp ++ ks).Nodup → (∀ k, k ∉ kp ++ ks → f k = none) →
    ∃ (fl : List (Sh ι)) (kq : List Key) (g : Key → Option (JVal ι)),
      (∀ c, c ∈ fl → Nrm c ∧ c.isObj = false) ∧ Sh.holesL fl = Sh.holesL cs ∧ RepK fl kq g ∧
      (kp ++ kq).Nodup ∧ (∀ k, k ∉ kp ++ kq → g k = none) ∧ (∀ k, k ∈ kp → g k = f k) ∧
      Sh.sizeL fl ≤ Sh.sizeL cs ∧
      Within (Sh.nbndL cs + 3 * Sh.sizeL cs) (.obj f) (.obj g)
  | [], _, kp, f, h, hn, hk => by
    cases h
    exact ⟨[], [], f, by simp, rfl, .nil, hn, hk, fun _ _ => rfl, Nat.le_refl _,
      Within.mono (Nat.zero_le _) (Within.refl _)⟩
  | c :: cs, _, kp, f, h, hn, hk => by
    cases h with
    | @cons _ x _ k ks' _ hfk hr ht =>
      have hp := Sh.size_pos c
      have hn0 := hn
      rw [List.nodup_append, List.nodup_cons] at hn0
      have hkp : k ∉ kp := fun e => hn0.2.2 k e k (by simp) rfl
      have hks : k ∉ ks' := hn0.2.1.1
      by_cases hc : c.holes = []
      · -- enfant sans trou : on le supprime
        have er := Rep.erase hr hc
        have w1 := er.inObj hfk
        have w2 := Within.step (Step.rmO (f := f) (k := k) (Leaf.arr (ι := ι)))
        have ht' : RepK cs ks' (upd f k none) := RepK.congrN cs ks' f _ ht (fun j hj => by
          have : j ≠ k := fun e => hks (e ▸ hj)
          simp [upd, this])
        have hn' : (kp ++ ks').Nodup := by
          rw [List.nodup_append]
          exact ⟨hn0.1, hn0.2.1.2, fun a ha b hb => hn0.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        have hk' : ∀ j, j ∉ kp ++ ks' → upd f k none j = none := by
          intro j hj
          by_cases e : j = k
          · simp [upd, e]
          · simp only [upd, e, ite_false]
            apply hk
            simp only [List.mem_append, List.mem_cons, not_or] at hj ⊢
            grind
        obtain ⟨fl, kq, g, hfl, hho, hrep, hnd, hout, hfr, hsz, hw⟩ :=
          normOK cs ks' kp (upd f k none) ht' hn' hk'
        refine ⟨fl, kq, g, hfl, by simp [Sh.holesL, hc, hho], hrep, hnd, hout, ?_, ?_, ?_⟩
        · intro y hy
          rw [hfr y hy]
          have : y ≠ k := fun e => hkp (e ▸ hy)
          simp [upd, this]
        · simp only [Sh.sizeL]; omega
        · have := (w1.trans w2).trans hw
          refine Within.mono ?_ this
          simp only [Sh.nbndL, Sh.sizeL]; omega
      · obtain ⟨n, x', hnn, hnh, hrn, hsn, hw0⟩ := normAux c x hr hc
        have w1 := hw0.inObj hfk
        by_cases ha : n.isObj = true
        · -- le résultat est un objet : on l'aplatit dans le parent
          cases n with
          | var i => simp [Sh.isObj] at ha
          | sc c' => simp [Sh.isObj] at ha
          | arr ds => simp [Sh.isObj] at ha
          | obj ds =>
            have hrn0 := hrn
            cases hnn with
            | obj h2 hnds hno =>
              cases hrn with
              | @obj _ h₀ js hjn hrk hjo =>
                obtain ⟨vs, hvs⟩ := RepK.vals ds js h₀ hrk
                have hlen := RepL.length ds vs hvs
                obtain ⟨N, hN⟩ := exists_fresh (kp ++ k :: ks')
                obtain ⟨nks, hnksn, hnksl, hnksm⟩ : ∃ nks : List Key, nks.Nodup ∧
                    nks.length = ds.length ∧ ∀ y : Nat, y ∈ nks → N ≤ y :=
                  ⟨List.range' N ds.length, List.nodup_range', by simp, by
                    intro y hy; simp at hy; omega⟩
                obtain ⟨h'', hrep2, hnone⟩ : ∃ h'' : Key → Option (JVal ι), RepK ds nks h'' ∧
                    ∀ y, y ∉ nks → h'' y = none :=
                  ⟨buildO nks vs, RepK_build ds vs nks hvs hnksn hnksl,
                    fun y hy => buildO_none nks vs y hy⟩
                have wr := Rep.rekey hrn0 (.obj nks hnksn hrep2 hnone)
                have f1k : upd f k (some (JVal.obj h₀)) k = some (JVal.obj h₀) := by simp [upd]
                have w2 := wr.inObj f1k
                rw [upd_upd] at w2
                have key_lt : ∀ a b : Nat, a < N → N ≤ b → a ≠ b := by
                  intro a b h1 h2 h; omega
                have hkn : k ∉ nks := fun e => key_lt k k (hN k (by simp)) (hnksm k e) rfl
                have hoff : ∀ y, y ∈ nks → f y = none := fun y hyn =>
                  hk y (fun hm => by have := hN y hm; have := hnksm y hyn; omega)
                let q : Key → Bool := fun y => decide (y ∈ nks)
                let F : Key → Option (JVal ι) := fun y => if y ∈ nks then h'' y else upd f k none y
                have hFk : F k = none := by simp [F, hkn, upd]
                have hgrp : upd f k (some (JVal.obj h'')) = group F q k := by
                  funext y
                  by_cases hy : y = k
                  · simp only [group, upd, hy, ite_true]
                    congr 2
                    funext z
                    by_cases hz : z ∈ nks
                    · simp [q, F, hz]
                    · simp [q, hz, hnone z hz]
                  · by_cases hyn : y ∈ nks
                    · simp [group, upd, hy, q, hyn, hoff y hyn]
                    · simp [group, upd, hy, q, hyn, F]
                rw [hgrp] at w2
                have s3 : Step (.obj (group F q k)) (.obj F) :=
                  .inv (Op.grpO (f := F) q k (Or.inr hFk))
                have htF : RepK cs ks' F := RepK.congrN cs ks' f F ht (fun j hj => by
                  have hjk : j ≠ k := fun e => hks (e ▸ hj)
                  have hjn : j ∉ nks := fun e => by
                    have := hnksm j e; have := hN j (by simp [hj]); omega
                  simp [F, hjn, upd, hjk])
                have hnF : ((kp ++ nks) ++ ks').Nodup := by
                  rw [List.nodup_append, List.nodup_append]
                  refine ⟨⟨hn0.1, hnksn, ?_⟩, hn0.2.1.2, ?_⟩
                  · intro a ha b hb e
                    exact key_lt a b (hN a (by simp [ha])) (hnksm b hb) e
                  · intro a ha b hb
                    rcases List.mem_append.1 ha with ha | ha
                    · exact hn0.2.2 a ha b (List.mem_cons_of_mem _ hb)
                    · intro e
                      exact key_lt b a (hN b (by simp [hb])) (hnksm a ha) e.symm
                have hkF : ∀ j, j ∉ (kp ++ nks) ++ ks' → F j = none := by
                  intro j hj
                  by_cases hjn : j ∈ nks
                  · exact absurd (by simp [hjn]) hj
                  · by_cases e : j = k
                    · simp [F, upd, e, hkn]
                    · simp only [F, hjn, upd, e, ite_false]
                      apply hk
                      simp only [List.mem_append, List.mem_cons, not_or] at hj ⊢
                      grind
                obtain ⟨fl, kq, g, hfl, hho, hrep, hnd, hout, hfr, hsz, hw⟩ :=
                  normOK cs ks' (kp ++ nks) F htF hnF hkF
                have hpr := Sh.props_lt_size (Sh.obj ds)
                simp only [Sh.holes] at hnh
                simp only [Sh.size] at hsn hpr
                refine ⟨ds ++ fl, nks ++ kq, g, ?_, ?_, ?_, by simpa using hnd, ?_, ?_, ?_, ?_⟩
                · intro c' hc'
                  rcases List.mem_append.1 hc' with e | e
                  · exact ⟨hnds c' e, hno c' e⟩
                  · exact hfl c' e
                · simp [Sh.holesL, Sh.holesL_append, hnh, hho]
                · refine RepK.append ds fl nks kq g
                    (RepK.congrN ds nks h'' g hrep2 (fun y hy => ?_)) hrep
                  rw [hfr y (by simp [hy])]; simp [F, hy]
                · intro y hy
                  exact hout y (by simpa using hy)
                · intro y hy
                  rw [hfr y (by simp [hy])]
                  have hyn : y ∉ nks := fun e => by
                    have := hN y (by simp [hy]); have := hnksm y e; omega
                  have : y ≠ k := fun e => hkp (e ▸ hy)
                  simp [F, hyn, upd, this]
                · simp only [Sh.sizeL, Sh.sizeL_append]; omega
                · have := (w1.trans (w2.trans (Within.step s3))).trans hw
                  refine Within.mono ?_ this
                  simp only [Sh.nbndL, Sh.sizeL]; omega
        · -- le résultat n'est pas un objet : il reste à la clé `k`
          have ha' : n.isObj = false := by simpa using ha
          have ht' : RepK cs ks' (upd f k (some x')) := RepK.congrN cs ks' f _ ht (fun j hj => by
            have : j ≠ k := fun e => hks (e ▸ hj)
            simp [upd, this])
          have hn' : ((kp ++ [k]) ++ ks').Nodup := by simpa using hn
          have hk' : ∀ j, j ∉ (kp ++ [k]) ++ ks' → upd f k (some x') j = none := by
            intro j hj
            have : j ≠ k := by intro e; apply hj; simp [e]
            simp only [upd, this, ite_false]
            apply hk
            simp only [List.mem_append, List.mem_cons, not_or] at hj ⊢
            grind
          obtain ⟨fl, kq, g, hfl, hho, hrep, hnd, hout, hfr, hsz, hw⟩ :=
            normOK cs ks' (kp ++ [k]) (upd f k (some x')) ht' hn' hk'
          have hgk : g k = some x' := by
            rw [hfr k (by simp)]; simp [upd]
          refine ⟨n :: fl, k :: kq, g, ?_, by simp [Sh.holesL, hnh, hho], .cons hgk hrn hrep,
            by simpa using hnd, by simpa using hout, ?_, ?_, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.1 hc' with e | e
            · subst e; exact ⟨hnn, ha'⟩
            · exact hfl c' e
          · intro y hy
            rw [hfr y (by simp [hy])]
            have : y ≠ k := fun e => hkp (e ▸ hy)
            simp [upd, this]
          · simp only [Sh.sizeL]; omega
          · have := w1.trans hw
            refine Within.mono ?_ this
            simp only [Sh.nbndL, Sh.sizeL]; omega
end

/-- Une valeur finie qui contient au moins un trou se ramène à une forme normale ayant les mêmes
trous, dans le même ordre. -/
theorem Rep.norm {s : Sh ι} {v : JVal ι} (h : Rep s v) (hh : s.holes ≠ []) :
    ∃ (n : Sh ι) (v' : JVal ι), Nrm n ∧ n.holes = s.holes ∧ Rep n v' ∧ Within s.nbnd v v' := by
  obtain ⟨n, v', hn, hh', hr, _, hw⟩ := normAux s v h hh
  exact ⟨n, v', hn, hh', hr, hw⟩

end Finitude
