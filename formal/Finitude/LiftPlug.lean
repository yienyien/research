/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Relèvement : une suite d'opérations sur un document obtenu en remplissant les trous d'une valeur se
relève en une suite d'opérations sur la valeur à trous, une fois bouchés au plus autant de trous
qu'il y a d'opérations.
-/
import Finitude.NecDefs
import Finitude.BindRel

namespace Finitude
namespace LiftPlugAux

variable {ι κ : Type}

/-! ### Substitutions identité et lecture d'un document -/

mutual
theorem bind_empty (τ : Empty → JVal Empty) : ∀ d : JVal Empty, bind τ d = d
  | .var i => i.elim
  | .sc c => by simp
  | .arr xs => by simp [bindL_empty τ xs]
  | .obj f => by
      simp only [bind_obj]
      congr 1; funext k; exact bindO_empty τ (f k)
theorem bindL_empty (τ : Empty → JVal Empty) : ∀ xs : List (JVal Empty), bindL τ xs = xs
  | [] => by simp
  | x :: xs => by simp [bind_empty τ x, bindL_empty τ xs]
theorem bindO_empty (τ : Empty → JVal Empty) : ∀ o : Option (JVal Empty), bindO τ o = o
  | none => by simp
  | some v => by simp [bind_empty τ v]
end

theorem lift_eq (d : Doc) : (lift d : JVal Empty) = d := bind_empty _ d

theorem bind_lift' {ρ : ι → Doc} (d : Doc) : bind ρ (lift d : JVal ι) = d := by
  rw [bind_lift, lift_eq]

mutual
theorem bind_id : ∀ C : JVal ι, bind (fun i => JVal.var i) C = C
  | .var i => by simp
  | .sc c => by simp
  | .arr xs => by simp [bindL_id xs]
  | .obj f => by
      simp only [bind_obj]
      congr 1; funext k; exact bindO_id (f k)
theorem bindL_id : ∀ xs : List (JVal ι), bindL (fun i => JVal.var i) xs = xs
  | [] => by simp
  | x :: xs => by simp [bind_id x, bindL_id xs]
theorem bindO_id : ∀ o : Option (JVal ι), bindO (fun i => JVal.var i) o = o
  | none => by simp
  | some v => by simp [bind_id v]
end

/-! ### La substitution de `plug` -/

open Classical in
/-- La substitution utilisée par `plug`. -/
noncomputable def sub (ρ : ι → Doc) (P : List ι) (i : ι) : JVal ι :=
  if i ∈ P then lift (ρ i) else .var i

theorem plug_eq (ρ : ι → Doc) (P : List ι) (C : JVal ι) : plug ρ P C = bind (sub ρ P) C := rfl

theorem bind_sub (ρ : ι → Doc) (P : List ι) (i : ι) : bind ρ (sub ρ P i) = ρ i := by
  unfold sub
  split
  · exact bind_lift' _
  · simp

theorem bind_plug (ρ : ι → Doc) (P : List ι) (C : JVal ι) :
    bind ρ (plug ρ P C) = bind ρ C := by
  rw [plug_eq, bind_bind]
  have : (fun i => bind ρ (sub ρ P i)) = ρ := funext (bind_sub ρ P)
  rw [this]

theorem bindL_plug (ρ : ι → Doc) (P : List ι) :
    ∀ cs : List (JVal ι), bindL ρ (bindL (sub ρ P) cs) = bindL ρ cs
  | [] => by simp
  | c :: cs => by simp [← plug_eq, bind_plug, bindL_plug ρ P cs]

theorem bindO_plug (ρ : ι → Doc) (P : List ι) :
    ∀ o : Option (JVal ι), bindO ρ (bindO (sub ρ P) o) = bindO ρ o
  | none => by simp
  | some c => by simp [← plug_eq, bind_plug]

theorem sub_nil (ρ : ι → Doc) : sub ρ [] = fun i => JVal.var i := by
  funext i; simp [sub]

theorem plug_nil (ρ : ι → Doc) (C : JVal ι) : plug ρ [] C = C := by
  rw [plug_eq, sub_nil, bind_id]

theorem plug_append (ρ : ι → Doc) (P₁ P₂ : List ι) (C : JVal ι) :
    plug ρ (P₁ ++ P₂) C = plug ρ P₂ (plug ρ P₁ C) := by
  rw [plug_eq, plug_eq, plug_eq, bind_bind]
  congr 1
  funext i
  by_cases h1 : i ∈ P₁
  · simp [sub, h1, bind_lift]
  · by_cases h2 : i ∈ P₂ <;> simp [sub, h1, h2]

/-! ### Inversion de `bindL` et `bindO` -/

theorem bindL_split (τ : ι → JVal κ) :
    ∀ (a b : List (JVal κ)) (cs : List (JVal ι)), bindL τ cs = a ++ b →
      ∃ ca cb, cs = ca ++ cb ∧ bindL τ ca = a ∧ bindL τ cb = b
  | [], b, cs, h => ⟨[], cs, by simp, by simp, by simpa using h⟩
  | x :: a, b, [], h => by simp at h
  | x :: a, b, c :: cs, h => by
      simp only [bindL_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨ca, cb, h1, h2, h3⟩ := bindL_split τ a b cs h.2
      exact ⟨c :: ca, cb, by simp [h1], by simp [h.1, h2], h3⟩

theorem bindL_cons_inv (τ : ι → JVal κ) {cs : List (JVal ι)} {x : JVal κ} {b : List (JVal κ)}
    (h : bindL τ cs = x :: b) : ∃ c cs', cs = c :: cs' ∧ bind τ c = x ∧ bindL τ cs' = b := by
  cases cs with
  | nil => simp at h
  | cons c cs' =>
    simp only [bindL_cons, List.cons.injEq] at h
    exact ⟨c, cs', rfl, h.1, h.2⟩

theorem bindL_split3 (τ : ι → JVal κ) {cs : List (JVal ι)} {a : List (JVal κ)} {x : JVal κ}
    {b : List (JVal κ)} (h : bindL τ cs = a ++ x :: b) :
    ∃ c₁ c c₂, cs = c₁ ++ c :: c₂ ∧ bindL τ c₁ = a ∧ bind τ c = x ∧ bindL τ c₂ = b := by
  obtain ⟨ca, cb, rfl, h1, h2⟩ := bindL_split τ a (x :: b) cs h
  obtain ⟨c, cs', rfl, h3, h4⟩ := bindL_cons_inv τ h2
  exact ⟨ca, c, cs', rfl, h1, h3, h4⟩

theorem bindO_some_inv (τ : ι → JVal κ) {o : Option (JVal ι)} {x : JVal κ}
    (h : bindO τ o = some x) : ∃ c, o = some c ∧ bind τ c = x := by
  cases o with
  | none => simp at h
  | some c => exact ⟨c, rfl, by simpa using h⟩

theorem bindO_none_inv (τ : ι → JVal κ) {o : Option (JVal ι)} (h : bindO τ o = none) :
    o = none := by
  cases o with
  | none => rfl
  | some c => simp at h

theorem upd_none_same {f : Key → Option (JVal ι)} {k : Key} (h : f k = none) :
    upd f k none = f := by
  funext a
  by_cases ha : a = k
  · subst ha; simp [upd, h]
  · simp [upd, ha]

/-! ### Opérations à la racine, dans le sens direct -/

theorem leaf_lift {d : Doc} (h : Leaf d) : Leaf (lift d : JVal ι) := Leaf.bind h _

theorem op_fwd {ρ : ι → Doc} {u w : Doc} (h : Op u w) (C : JVal ι) (hC : ∀ j, C ≠ .var j)
    (hu : bind ρ C = u) : ∃ C', Step C C' ∧ bind ρ C' = w := by
  cases h with
  | @chg c c' hne =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu; subst hu; exact ⟨.sc c', .op (.chg hne), by simp⟩
    | arr cs => simp at hu
    | obj f => simp at hu
  | @addA l₁ l₂ x hx =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨c₁, c₂, rfl, h1, h2⟩ := bindL_split ρ l₁ l₂ cs hu
      refine ⟨.arr (c₁ ++ lift x :: c₂), .op (.addA (leaf_lift hx)), ?_⟩
      simp [h1, h2, bind_lift']
    | obj f => simp at hu
  | @addO f k x hk hx =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      subst hu
      have hk' : g k = none := bindO_none_inv ρ hk
      refine ⟨.obj (upd g k (some (lift x))), .op (.addO hk' (leaf_lift hx)), ?_⟩
      simp [bindO_upd, bind_lift']
  | @ren f k k' x hk hk' =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      subst hu
      obtain ⟨c, hc, hcx⟩ := bindO_some_inv ρ hk
      have hk'' : g k' = none := bindO_none_inv ρ hk'
      refine ⟨.obj (upd (upd g k none) k' (some c)), .op (.ren hc hk''), ?_⟩
      simp [bindO_upd, hcx]
  | wrapA x =>
    exact ⟨.arr [C], .op (.wrapA C), by simp [hu]⟩
  | wrapO k x =>
    exact ⟨.obj (single k C), .op (.wrapO k C), by simp [bindO_single, hu]⟩
  | grpA l₁ seg l₂ =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨cab, c₂, rfl, h12, h3⟩ := bindL_split ρ (l₁ ++ seg) l₂ cs (by simpa using hu)
      obtain ⟨c₁, cm, rfl, h1, h2⟩ := bindL_split ρ l₁ seg cab h12
      refine ⟨.arr (c₁ ++ .arr cm :: c₂), ?_, ?_⟩
      · simpa using Step.op (Op.grpA c₁ cm c₂)
      · simp [h1, h2, h3]
    | obj f => simp at hu
  | @grpO f q k hq =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      subst hu
      have hq' : q k = true ∨ g k = none := by
        rcases hq with hq | hq
        · exact .inl hq
        · exact .inr (bindO_none_inv ρ hq)
      refine ⟨.obj (group g q k), .op (.grpO q k hq'), ?_⟩
      simp [bindO_group]

/-! ### Opérations à la racine, dans le sens inverse -/

theorem leaf_arr_inv {xs : List (JVal ι)} (h : Leaf (.arr xs)) : xs = [] := by
  cases h; rfl

theorem leaf_obj_inv {f : Key → Option (JVal ι)} (h : Leaf (.obj f)) : f = emptyObj := by
  cases h; rfl

/-- Un enfant dont la valeur est une feuille devient, une fois bouché au besoin, une feuille. -/
theorem plug_leaf {ρ : ι → Doc} {c : JVal ι} (h : Leaf (bind ρ c)) :
    ∃ P : List ι, P.length ≤ 1 ∧ Leaf (plug ρ P c) := by
  cases c with
  | var j =>
    refine ⟨[j], by simp, ?_⟩
    simp only [bind_var] at h
    rw [plug_eq]
    simpa [sub] using leaf_lift h
  | sc c => exact ⟨[], by simp, by rw [plug_nil]; exact .sc c⟩
  | arr cs =>
    simp only [bind_arr] at h
    have := leaf_arr_inv h
    cases cs with
    | nil => exact ⟨[], by simp, by rw [plug_nil]; exact .arr⟩
    | cons c cs => simp at this
  | obj f =>
    simp only [bind_obj] at h
    have := leaf_obj_inv h
    refine ⟨[], by simp, ?_⟩
    rw [plug_nil]
    have hf : f = emptyObj := by
      funext a
      have := congrFun this a
      exact bindO_none_inv ρ this
    rw [hf]; exact .obj

/-- Un enfant dont la valeur est un tableau devient, une fois bouché au besoin, un tableau. -/
theorem plug_arr {ρ : ι → Doc} {c : JVal ι} {seg : List Doc} (h : bind ρ c = .arr seg) :
    ∃ P : List ι, P.length ≤ 1 ∧ ∃ pseg : List (JVal ι),
      plug ρ P c = .arr pseg ∧ bindL ρ pseg = seg := by
  cases c with
  | var j =>
    refine ⟨[j], by simp, bindL (fun e : Empty => e.elim) seg, ?_, ?_⟩
    · simp only [bind_var] at h
      rw [plug_eq]
      simp [sub, h, lift]
    · have := bind_lift' (ρ := ρ) (.arr seg : Doc)
      simpa [lift] using this
  | sc c => simp at h
  | arr cs =>
    simp only [bind_arr, JVal.arr.injEq] at h
    exact ⟨[], by simp, cs, by rw [plug_nil], h⟩
  | obj f => simp at h

/-- Un enfant dont la valeur est un objet devient, une fois bouché au besoin, un objet. -/
theorem plug_obj {ρ : ι → Doc} {c : JVal ι} {g : Key → Option Doc} (h : bind ρ c = .obj g) :
    ∃ P : List ι, P.length ≤ 1 ∧ ∃ pg : Key → Option (JVal ι),
      plug ρ P c = .obj pg ∧ (fun a => bindO ρ (pg a)) = g := by
  cases c with
  | var j =>
    refine ⟨[j], by simp, fun a => bindO (fun e : Empty => e.elim) (g a), ?_, ?_⟩
    · simp only [bind_var] at h
      rw [plug_eq]
      simp [sub, h, lift]
    · have := bind_lift' (ρ := ρ) (.obj g : Doc)
      simp only [lift, bind_obj, JVal.obj.injEq] at this
      exact this
  | sc c => simp at h
  | arr cs => simp at h
  | obj f =>
    simp only [bind_obj, JVal.obj.injEq] at h
    exact ⟨[], by simp, f, by rw [plug_nil], h⟩

theorem conc_nil {ρ : ι → Doc} {C C' : JVal ι} {w : Doc} (hs : Step C C') (hw : bind ρ C' = w) :
    ∃ (P : List ι) (C' : JVal ι), P.length ≤ 1 ∧ Step (plug ρ P C) C' ∧ bind ρ C' = w :=
  ⟨[], C', by simp, by rw [plug_nil]; exact hs, hw⟩

theorem op_inv {ρ : ι → Doc} {u w : Doc} (h : Op w u) (C : JVal ι) (hC : ∀ j, C ≠ .var j)
    (hu : bind ρ C = u) :
    ∃ (P : List ι) (C' : JVal ι), P.length ≤ 1 ∧ Step (plug ρ P C) C' ∧ bind ρ C' = w := by
  cases h with
  | @chg c c' hne =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 =>
      simp at hu; subst hu
      exact conc_nil (.inv (.chg hne)) (by simp)
    | arr cs => simp at hu
    | obj f => simp at hu
  | @addA l₁ l₂ x hx =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨c₁, c, c₂, rfl, h1, h2, h3⟩ := bindL_split3 ρ hu
      subst h2
      obtain ⟨P, hP, hl⟩ := plug_leaf hx
      refine ⟨P, .arr (bindL (sub ρ P) c₁ ++ bindL (sub ρ P) c₂), hP, ?_, ?_⟩
      · have e : plug ρ P (.arr (c₁ ++ c :: c₂)) =
            .arr (bindL (sub ρ P) c₁ ++ plug ρ P c :: bindL (sub ρ P) c₂) := by
          simp [plug_eq]
        rw [e]
        exact .inv (.addA hl)
      · simp [bindL_plug, h1, h3]
    | obj f => simp at hu
  | @addO f k x hk hx =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      have hk0 := congrFun hu k
      simp only [upd, ite_true] at hk0
      obtain ⟨c, hgc, hcx⟩ := bindO_some_inv ρ hk0
      subst hcx
      obtain ⟨P, hP, hl⟩ := plug_leaf hx
      have hpk : (fun a => bindO (sub ρ P) (g a)) k = some (plug ρ P c) := by
        simp [hgc, plug_eq]
      refine ⟨P, .obj (upd (fun a => bindO (sub ρ P) (g a)) k none), hP, ?_, ?_⟩
      · have e : plug ρ P (.obj g) = .obj (fun a => bindO (sub ρ P) (g a)) := by
          simp [plug_eq]
        rw [e]
        have hop := Op.addO (f := upd (fun a => bindO (sub ρ P) (g a)) k none) (k := k)
          (x := plug ρ P c) (by simp [upd]) hl
        rw [upd_upd, upd_same hpk] at hop
        exact .inv hop
      · simp only [bind_obj, JVal.obj.injEq]
        rw [bindO_upd]
        have h2 : (fun a => bindO ρ ((fun a => bindO (sub ρ P) (g a)) a)) =
            fun a => bindO ρ (g a) := by
          funext a; exact bindO_plug ρ P (g a)
        rw [h2, hu, upd_upd]
        simp only [bindO_none]
        exact upd_none_same hk
  | @ren f k k' x hk hk' =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      have hkk : k ≠ k' := by
        intro e; subst e; rw [hk] at hk'; simp at hk'
      have hk0 := congrFun hu k'
      simp only [upd, ite_true] at hk0
      obtain ⟨c, hgc, hcx⟩ := bindO_some_inv ρ hk0
      have hk1 := congrFun hu k
      simp only [upd, hkk, ite_true, ite_false, ite_false] at hk1
      have hgk : g k = none := bindO_none_inv ρ hk1
      refine conc_nil (C' := .obj (upd (upd g k' none) k (some c))) ?_ ?_
      · have hop := Op.ren (f := upd (upd g k' none) k (some c)) (k := k) (k' := k') (x := c)
          (by simp [upd]) (by simp [upd, hkk.symm])
        have e : upd (upd (upd (upd g k' none) k (some c)) k none) k' (some c) = g := by
          funext a
          by_cases h1 : a = k
          · subst h1; simp [upd, hkk, hgk]
          · by_cases h2 : a = k'
            · subst h2; simp [upd, hgc]
            · simp [upd, h1, h2]
        rw [e] at hop
        exact .inv hop
      · simp only [bind_obj]
        rw [bindO_upd, bindO_upd, hu]
        simp only [bindO_none, bindO_some, hcx]
        congr 1
        funext a
        by_cases h1 : a = k
        · subst h1; simp [upd, hk]
        · by_cases h2 : a = k'
          · subst h2; simp [upd, h1, hk']
          · simp [upd, h1, h2]
  | wrapA x =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨c, cs', rfl, h1, h2⟩ := bindL_cons_inv ρ hu
      cases cs' with
      | nil => exact conc_nil (.inv (.wrapA c)) h1
      | cons _ _ => simp at h2
    | obj f => simp at hu
  | wrapO k x =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      have hk0 := congrFun hu k
      simp only [single, ite_true] at hk0
      obtain ⟨c, hgc, hcx⟩ := bindO_some_inv ρ hk0
      have hg : g = single k c := by
        funext a
        by_cases ha : a = k
        · subst ha; simp [single, hgc]
        · have := congrFun hu a
          simp only [single, ha, ite_false] at this
          simp [single, ha, bindO_none_inv ρ this]
      subst hg
      exact conc_nil (.inv (.wrapO k c)) hcx
  | grpA l₁ seg l₂ =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨c₁, c, c₂, rfl, h1, h2, h3⟩ := bindL_split3 ρ hu
      obtain ⟨P, hP, pseg, hpc, hps⟩ := plug_arr h2
      refine ⟨P, .arr (bindL (sub ρ P) c₁ ++ pseg ++ bindL (sub ρ P) c₂), hP, ?_, ?_⟩
      · have e : plug ρ P (.arr (c₁ ++ c :: c₂)) =
            .arr (bindL (sub ρ P) c₁ ++ plug ρ P c :: bindL (sub ρ P) c₂) := by
          simp [plug_eq]
        rw [e, hpc]
        exact .inv (.grpA _ _ _)
      · simp [bindL_plug, h1, h3, hps]
    | obj f => simp at hu
  | @grpO f q k hq =>
    cases C with
    | var j => exact absurd rfl (hC j)
    | sc c0 => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      have hk0 := congrFun hu k
      simp only [group, ite_true] at hk0
      obtain ⟨c, hgc, hcx⟩ := bindO_some_inv ρ hk0
      obtain ⟨P, hP, pg, hpc, hpg⟩ := plug_obj hcx
      have hpg' : ∀ y, bindO ρ (pg y) = if q y = true then f y else none := fun y =>
        congrFun hpg y
      have hbo : ∀ a, bindO ρ (bindO (sub ρ P) (g a)) = group f q k a := fun a => by
        rw [bindO_plug]; exact congrFun hu a
      have hfk : bindO (sub ρ P) (g k) = some (.obj pg) := by
        rw [hgc]; simp only [bindO_some]; rw [← plug_eq, hpc]
      let g' : Key → Option (JVal ι) := fun x =>
        if q x = true then pg x else if x = k then none else bindO (sub ρ P) (g x)
      have ha : group g' q k = fun a => bindO (sub ρ P) (g a) := by
        funext x
        by_cases hxk : x = k
        · subst hxk
          rw [hfk]
          simp only [group, ite_true]
          congr 2
          funext y
          by_cases hy : q y = true
          · simp [g', hy]
          · simp only [hy]
            have := hpg' y
            simp only [hy] at this
            exact (bindO_none_inv ρ this).symm
        · by_cases hqx : q x = true
          · have := hbo x
            simp only [group, hxk, hqx, ite_true, ite_false] at this
            simp [group, hxk, hqx, bindO_none_inv ρ this]
          · simp [group, g', hxk, hqx]
      have hq' : q k = true ∨ g' k = none := by
        by_cases hqk : q k = true
        · exact .inl hqk
        · exact .inr (by simp [g', hqk])
      refine ⟨P, .obj g', hP, ?_, ?_⟩
      · have e : plug ρ P (.obj g) = .obj (fun a => bindO (sub ρ P) (g a)) := by
          simp [plug_eq]
        rw [e, ← ha]
        exact .inv (.grpO q k hq')
      · simp only [bind_obj, JVal.obj.injEq]
        funext x
        by_cases hqx : q x = true
        · simp [g', hqx, hpg']
        · by_cases hxk : x = k
          · subst hxk
            have : f x = none := by
              rcases hq with hq | hq
              · exact absurd hq hqx
              · exact hq
            simp [g', hqx, this]
          · have := hbo x
            simp only [group, hxk, hqx, ite_false] at this
            simp [g', hqx, hxk, this]

/-! ### Un pas -/

theorem step_var {ρ : ι → Doc} {j : ι} {w : Doc} (hs : Step (ρ j) w) :
    ∃ (P : List ι) (C' : JVal ι), P.length ≤ 1 ∧ Step (plug ρ P (.var j)) C' ∧ bind ρ C' = w := by
  refine ⟨[j], lift w, by simp, ?_, bind_lift' w⟩
  have e : plug ρ [j] (.var j : JVal ι) = lift (ρ j) := by simp [plug_eq, sub]
  rw [e]
  exact hs.bind (fun e : Empty => e.elim)

theorem step_lift {ρ : ι → Doc} {u w : Doc} (hs : Step u w) :
    ∀ C : JVal ι, bind ρ C = u →
      ∃ (P : List ι) (C' : JVal ι), P.length ≤ 1 ∧ Step (plug ρ P C) C' ∧ bind ρ C' = w := by
  induction hs with
  | op h =>
    intro C hu
    by_cases hv : ∃ j, C = .var j
    · obtain ⟨j, rfl⟩ := hv
      simp only [bind_var] at hu
      subst hu
      exact step_var (.op h)
    · have hv' : ∀ j, C ≠ .var j := fun j e => hv ⟨j, e⟩
      obtain ⟨C', hs, hw⟩ := op_fwd h C hv' hu
      exact conc_nil hs hw
  | inv h =>
    intro C hu
    by_cases hv : ∃ j, C = .var j
    · obtain ⟨j, rfl⟩ := hv
      simp only [bind_var] at hu
      subst hu
      exact step_var (.inv h)
    · have hv' : ∀ j, C ≠ .var j := fun j e => hv ⟨j, e⟩
      exact op_inv h C hv' hu
  | @inArr l₁ l₂ x y hs ih =>
    intro C hu
    cases C with
    | var j =>
      simp only [bind_var] at hu
      exact step_var (hu ▸ .inArr hs)
    | sc c => simp at hu
    | obj f => simp at hu
    | arr cs =>
      simp only [bind_arr, JVal.arr.injEq] at hu
      obtain ⟨c₁, c, c₂, rfl, h1, h2, h3⟩ := bindL_split3 ρ hu
      obtain ⟨P, c', hP, hst, hc'⟩ := ih c h2
      refine ⟨P, .arr (bindL (sub ρ P) c₁ ++ c' :: bindL (sub ρ P) c₂), hP, ?_, ?_⟩
      · have e : plug ρ P (.arr (c₁ ++ c :: c₂)) =
            .arr (bindL (sub ρ P) c₁ ++ plug ρ P c :: bindL (sub ρ P) c₂) := by
          simp [plug_eq]
        rw [e]
        exact .inArr hst
      · simp [bindL_plug, h1, h3, hc']
  | @inObj f k x y hk hs ih =>
    intro C hu
    cases C with
    | var j =>
      simp only [bind_var] at hu
      exact step_var (hu ▸ .inObj hk hs)
    | sc c => simp at hu
    | arr cs => simp at hu
    | obj g =>
      simp only [bind_obj, JVal.obj.injEq] at hu
      subst hu
      obtain ⟨c, hgc, hcx⟩ := bindO_some_inv ρ hk
      obtain ⟨P, c', hP, hst, hc'⟩ := ih c hcx
      have hpk : (fun a => bindO (sub ρ P) (g a)) k = some (plug ρ P c) := by
        simp [hgc, plug_eq]
      refine ⟨P, .obj (upd (fun a => bindO (sub ρ P) (g a)) k (some c')), hP, ?_, ?_⟩
      · have e : plug ρ P (.obj g) = .obj (fun a => bindO (sub ρ P) (g a)) := by
          simp [plug_eq]
        rw [e]
        exact .inObj hpk hst
      · simp only [bind_obj]
        rw [bindO_upd]
        have h2 : (fun a => bindO ρ ((fun a => bindO (sub ρ P) (g a)) a)) =
            fun a => bindO ρ (g a) := by
          funext a; exact bindO_plug ρ P (g a)
        rw [h2, bindO_some, hc']

end LiftPlugAux

open LiftPlugAux in
theorem Steps.lift_plug {ι : Type} {ρ : ι → Doc} {n : Nat} {C : JVal ι} {w : Doc}
    (h : Steps n (Finitude.bind ρ C) w) :
    ∃ (P : List ι) (C' : JVal ι), P.length ≤ n ∧ Steps n (plug ρ P C) C' ∧ Finitude.bind ρ C' = w := by
  generalize hu : Finitude.bind ρ C = u at h
  induction h generalizing C with
  | refl u =>
    exact ⟨[], C, by simp, by rw [plug_nil]; exact .refl _, hu⟩
  | @cons n u v w' hs _ ih =>
    obtain ⟨P₁, C₁, hP₁, hst, hb₁⟩ := step_lift hs C hu
    obtain ⟨P₂, C', hP₂, hsts, hb'⟩ := ih (C := C₁) hb₁
    refine ⟨P₁ ++ P₂, C', by simp; omega, ?_, hb'⟩
    rw [plug_append]
    exact .cons (hst.bind (sub ρ P₂)) hsts

end Finitude
