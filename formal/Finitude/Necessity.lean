/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Nécessité : si la distance de `R` à `T` est finie, chaque squelette de `R` a un receveur de `T`
de même forme. Preuve informelle : `notes/preuve-finitude.md`, section 5 ; plan de la preuve Lean : `formal/README.md`,
« How necessity is assembled ».
-/
import Finitude.LiftPlug
import Finitude.BindRel
import Finitude.Siblings
import Finitude.RecvWindows
import Finitude.Witness
import Finitude.Enum
import Finitude.Realize
import Finitude.Uniq
import Finitude.Sufficiency

namespace Finitude

namespace NecessityAux

/-! ### Le tableau explicite de la valeur de départ -/

open Classical in
/-- Le remplacement des trous `(i, k)` : un trou bouché devient son document, les autres restent. -/
noncomputable def θ (ρ : EH → Doc) (P : List EH) : EH → JVal EH :=
  fun h => if h ∈ P then lift (ρ h) else .var h

theorem plug_eq (ρ : EH → Doc) (P : List EH) (C : JVal EH) :
    plug ρ P C = Finitude.bind (θ ρ P) C := by
  unfold plug θ; congr 1; funext h; congr

theorem θ_mem {ρ : EH → Doc} {P : List EH} {h : EH} (hh : h ∈ P) : θ ρ P h = lift (ρ h) := by
  simp [θ, hh]

theorem θ_not_mem {ρ : EH → Doc} {P : List EH} {h : EH} (hh : h ∉ P) : θ ρ P h = .var h := by
  simp [θ, hh]

/-- Le tableau du trou `i` dans la valeur de départ, de longueur `L i`. -/
noncomputable def ζ (ρ : EH → Doc) (P : List EH) (L : Hole → Nat) (i : Hole) : JVal EH :=
  .arr ((List.range (L i)).map (fun k => θ ρ P (i, k)))

theorem bindL_map_var {ι κ α : Type} (τ : ι → JVal κ) (g : α → ι) (l : List α) :
    bindL τ (l.map (fun k => (.var (g k) : JVal ι))) = l.map (fun k => τ (g k)) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem bind_arr_var {ι κ : Type} (τ : ι → JVal κ) (g : Nat → ι) (L : Nat) :
    Finitude.bind τ (.arr ((List.range L).map (fun k => (.var (g k) : JVal ι)))) =
      .arr ((List.range L).map (fun k => τ (g k))) := by
  rw [bind_arr, bindL_map_var]

theorem occ_θ {ρ : EH → Doc} {P : List EH} {i : Hole} {k : Nat} {h : EH} :
    Occ h (θ ρ P (i, k)) ↔ h = (i, k) ∧ (i, k) ∉ P := by
  by_cases hP : (i, k) ∈ P
  · rw [θ_mem hP]; exact ⟨fun ho => absurd ho (not_occ_lift _ _), fun ⟨_, h⟩ => absurd hP h⟩
  · rw [θ_not_mem hP]
    exact ⟨fun ho => by cases ho; exact ⟨rfl, hP⟩, fun ⟨e, _⟩ => e ▸ .var⟩

theorem occ_ζ {ρ : EH → Doc} {P : List EH} {L : Hole → Nat} {i : Hole} {h : EH} :
    Occ h (ζ ρ P L i) ↔ h.1 = i ∧ h.2 < L i ∧ h ∉ P := by
  constructor
  · intro ho
    cases ho with
    | arr hm ho =>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      have hk' := List.mem_range.mp hk
      by_cases hP : (i, k) ∈ P
      · rw [θ_mem hP] at ho; exact absurd ho (not_occ_lift _ _)
      · rw [θ_not_mem hP] at ho
        cases ho
        exact ⟨rfl, hk', hP⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i', k⟩ := h
    simp only at h1 h2; subst h1
    refine Occ.arr (List.mem_map.mpr ⟨k, List.mem_range.mpr h2, rfl⟩) ?_
    rw [θ_not_mem h3]; exact .var

theorem lca_ζ {ρ : EH → Doc} {P : List EH} {L : Hole → Nat} {i : Hole} {h h' : EH} {r : Rel}
    (hl : Lca h h' r (ζ ρ P L i)) :
    r = .arrR ∧ h.1 = i ∧ h'.1 = i ∧ h.2 < h'.2 ∧ h.2 < L i ∧ h'.2 < L i ∧ h ∉ P ∧ h' ∉ P := by
  cases hl with
  | arrH hs ho ho' =>
    obtain ⟨a, b, hab, ha, hb⟩ := sub2_map hs
    have hlt : a < b := by
      have := (List.pairwise_lt_range (n := L i)).sublist hab
      simpa using this
    have ha' : a ∈ List.range (L i) := hab.subset (by simp)
    have hb' : b ∈ List.range (L i) := hab.subset (by simp)
    have ha'' := List.mem_range.mp ha'
    have hb'' := List.mem_range.mp hb'
    subst ha hb
    obtain ⟨e1, hP1⟩ := occ_θ.mp ho
    obtain ⟨e2, hP2⟩ := occ_θ.mp ho'
    subst e1 e2
    exact ⟨rfl, rfl, rfl, hlt, ha'', hb'', hP1, hP2⟩
  | inArr hm hl =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    by_cases hP : (i, k) ∈ P
    · rw [θ_mem hP] at hl; exact absurd hl.occ_left (not_occ_lift _ _)
    · rw [θ_not_mem hP] at hl; cases hl

theorem lca_ζ_of {ρ : EH → Doc} {P : List EH} {L : Hole → Nat} {i : Hole} {k k' : Nat}
    (hk : k < k') (hk' : k' < L i) (hP : (i, k) ∉ P) (hP' : (i, k') ∉ P) :
    Lca (i, k) (i, k') .arrR (ζ ρ P L i) := by
  have hsub : List.Sublist [k, k'] (List.range (L i)) := by
    obtain ⟨m, hm⟩ : ∃ m, L i = (k + 1) + m := ⟨L i - (k + 1), by omega⟩
    rw [hm, List.range_add]
    refine sub2_of_mem (List.mem_range.mpr (by omega)) (List.mem_map.mpr ⟨k' - (k + 1), ?_, by omega⟩)
    exact List.mem_range.mpr (by omega)
  refine Lca.arrH (x := θ ρ P (i, k)) (y := θ ρ P (i, k')) ?_ ?_ ?_
  · simpa using hsub.map (fun k => θ ρ P (i, k))
  · exact occ_θ.mpr ⟨rfl, hP⟩
  · exact occ_θ.mpr ⟨rfl, hP'⟩

theorem sibs_ζ {ρ : EH → Doc} {P : List EH} {L : Hole → Nat} {i : Hole} {k : Nat}
    (hk : k + 1 < L i) (hP : (i, k) ∉ P) (hP' : (i, k + 1) ∉ P) :
    Sibs [(i, k), (i, k + 1)] (ζ ρ P L i) := by
  refine Sibs.here ?_
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), θ_not_mem hP⟩
  · exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr hk, θ_not_mem hP'⟩

theorem sibs_occ {ι : Type} {hs : List ι} {v : JVal ι} (h : Sibs hs v) {x : ι} (hx : x ∈ hs) :
    Occ x v := by
  induction h with
  | here hm => exact Occ.arr (hm x hx) .var
  | inArr hm _ ih => exact Occ.arr hm ih
  | inObj hk _ ih => exact Occ.obj hk ih

/-! ### Le contexte de départ -/

section Start
variable {S : JVal Hole} {ρ : EH → Doc} {P : List EH} {L : Hole → Nat}

/-- Aucun trou n'est en relation avec lui-même. -/
theorem start_noself (hirr : ∀ i r, ¬ Lca i i r S) (h : EH) (r : Rel) :
    ¬ Lca h h r (Finitude.bind (ζ ρ P L) S) := by
  intro hl
  rcases (Lca.bind_iff _ _ _ _ _).mp hl with ⟨i, _, hl⟩ | ⟨i, j, hl, o1, o2⟩
  · have := lca_ζ hl; omega
  · have e1 := (occ_ζ.mp o1).1
    have e2 := (occ_ζ.mp o2).1
    rw [e1] at e2; subst e2
    exact hirr _ _ hl

/-- Dans un même tableau, les éléments bons sont rangés dans l'ordre de leurs indices. -/
theorem start_ord (hirr : ∀ i r, ¬ Lca i i r S) {i : Hole} (hi : Occ i S) {k k' : Nat}
    (hk : k < k') (hk' : k' < L i) (hP : (i, k) ∉ P) (hP' : (i, k') ∉ P) :
    Lca (i, k) (i, k') .arrR (Finitude.bind (ζ ρ P L) S) ∧
      ¬ Lca (i, k') (i, k) .arrR (Finitude.bind (ζ ρ P L) S) := by
  refine ⟨?_, ?_⟩
  · exact (Lca.bind_iff _ _ _ _ _).mpr (.inl ⟨i, hi, lca_ζ_of hk hk' hP hP'⟩)
  · intro hl
    rcases (Lca.bind_iff _ _ _ _ _).mp hl with ⟨j, _, hl⟩ | ⟨j, j', hl, o1, o2⟩
    · have := lca_ζ hl; simp only at this; omega
    · have e1 := (occ_ζ.mp o1).1
      have e2 := (occ_ζ.mp o2).1
      simp only at e1 e2
      subst e1 e2
      exact hirr _ _ hl

/-- Entre deux tableaux distincts, la relation de départ est celle du squelette. -/
theorem start_lca {i j : Hole} (hij : i ≠ j) {k k' : Nat}
    (hk : k < L i) (hk' : k' < L j) (hP : (i, k) ∉ P) (hP' : (j, k') ∉ P) (r : Rel) :
    Lca (i, k) (j, k') r (Finitude.bind (ζ ρ P L) S) ↔ Lca i j r S := by
  constructor
  · intro hl
    rcases (Lca.bind_iff _ _ _ _ _).mp hl with ⟨m, _, hl⟩ | ⟨m, m', hl, o1, o2⟩
    · have := lca_ζ hl
      simp only at this
      exact absurd (this.2.1.trans this.2.2.1.symm) hij
    · have e1 := (occ_ζ.mp o1).1
      have e2 := (occ_ζ.mp o2).1
      simp only at e1 e2
      subst e1 e2
      exact hl
  · intro hl
    exact (Lca.bind_iff _ _ _ _ _).mpr (.inr ⟨i, j, hl, occ_ζ.mpr ⟨rfl, hk, hP⟩, occ_ζ.mpr ⟨rfl, hk', hP'⟩⟩)

/-- Deux éléments voisins bons sont éléments d'un même tableau. -/
theorem start_sibs {i : Hole} (hi : Occ i S) {k : Nat}
    (hk : k + 1 < L i) (hP : (i, k) ∉ P) (hP' : (i, k + 1) ∉ P) :
    Sibs [(i, k), (i, k + 1)] (Finitude.bind (ζ ρ P L) S) :=
  Sibs.bind _ hi (sibs_ζ hk hP hP')

end Start

/-! ### Une longue plage d'éléments bons restés dans un même tableau -/

theorem window_exists {n : Nat} {C₀ C' : JVal EH} (hs : Steps n C₀ C') (i : Hole) (P : List EH)
    (hPn : P.length ≤ n) (L ℓ : Nat) (hℓ : 2 ≤ ℓ) (hL : (3 * n + 1) * ℓ ≤ L)
    (hlin : ∀ h r, ¬ Lca h h r C₀)
    (hord : ∀ k k', k < k' → k' < L → (i, k) ∉ P → (i, k') ∉ P →
      Lca (i, k) (i, k') .arrR C₀ ∧ ¬ Lca (i, k') (i, k) .arrR C₀)
    (hsib : ∀ k, k + 1 < L → (i, k) ∉ P → (i, k + 1) ∉ P → Sibs [(i, k), (i, k + 1)] C₀) :
    ∃ a₀, a₀ + ℓ ≤ L ∧ (∀ d, d < ℓ → (i, a₀ + d) ∉ P) ∧
      Sibs ((List.range ℓ).map (fun d => ((i, a₀ + d) : EH))) C' := by
  obtain ⟨bad, hbad, hb⟩ := sib_run hs (fun k => ((i, k) : EH)) (fun k => k < L ∧ (i, k) ∉ P)
    (fun a ha r => hlin _ r)
    (fun a b ha hb hab => hord a b hab hb.1 ha.2 hb.2)
    (fun a ha hb => hsib a hb.1 ha.2 hb.2)
  have hlen : (bad ++ P.map Prod.snd).length ≤ 3 * n := by
    simp only [List.length_append, List.length_map]; omega
  obtain ⟨a₀, ha₀, hcl⟩ := clean_window (bad ++ P.map Prod.snd) ℓ L (by omega)
    (Nat.le_trans (Nat.mul_le_mul_right ℓ (by omega)) hL)
  have hnP : ∀ d, d < ℓ → (i, a₀ + d) ∉ P := by
    intro d hd hmem
    exact hcl (a₀ + d) (by omega) (by omega)
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩)))
  refine ⟨a₀, ha₀, hnP, ?_⟩
  refine sibs_window (fun k => ((i, k) : EH)) a₀ ℓ hℓ
    (fun a _ _ r h => hlin _ r ((hs.lca _ _ r).mpr h)) ?_
  · intro a h1 h2
    refine hb a ⟨by omega, ?_⟩ ⟨by omega, ?_⟩ ?_
    · have := hnP (a - a₀) (by omega); rwa [show a₀ + (a - a₀) = a by omega] at this
    · have := hnP (a + 1 - a₀) (by omega); rwa [show a₀ + (a + 1 - a₀) = a + 1 by omega] at this
    · intro hm; exact hcl a h1 (by omega) (List.mem_append.mpr (.inl hm))


end NecessityAux

open NecessityAux in
/-- **Nécessité.** -/
theorem necessity {R T : Ty} (hR : R.WF) (_hT : T.WF) : FiniteDist R T → CondC R T := by
  rintro ⟨K, hK⟩ S hS
  -- Constantes
  obtain ⟨b, hb⟩ := Ty.bounds T
  obtain ⟨Lθ, hLθ⟩ := Ty.uitems T
  obtain ⟨Ls, hLs⟩ := Skel.enum hR []
  obtain ⟨s, hrep, hnd, -⟩ := hLs S hS
  have hocc : ∀ i, Occ i S ↔ i ∈ s.holes := hrep.occ
  have hirr : ∀ i r, ¬ Lca i i r S := fun i r h => LcaS.irrefl hnd i r ((hrep.lca i i r).mp h)
  -- Blocs témoins
  have hwit : ∀ i : Hole, ∃ B : List Doc, i.ty.WF → B ≠ [] ∧ (∀ x, x ∈ B → Mem x i.ty) ∧
      ∀ θ', θ' ∈ Lθ → (∀ x, x ∈ B → Mem x θ') → ∀ x, Mem x i.ty → Mem x θ' := by
    intro i
    by_cases h : i.ty.WF
    · obtain ⟨B, h1, h2, h3⟩ := witnesses h Lθ
      exact ⟨B, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice hwit
  obtain ⟨rmax, hrmax⟩ := list_bound (fun i : Hole => (B i).length) s.holes
  obtain ⟨mmax, hmmax⟩ := list_bound (fun i : Hole => i.min) s.holes
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = b + 2 + 2 * rmax := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (3 * K + 1) * ℓ + mmax := ⟨_, rfl⟩
  let run : Hole → List Doc := fun i => rep N (B i)
  let L : Hole → Nat := fun i => (run i).length
  have hwf : ∀ i, Occ i S → i.ty.WF := fun i hi => Skel.hole_wf hS hR hi
  have hBlen : ∀ i, Occ i S → 1 ≤ (B i).length ∧ (B i).length ≤ rmax := by
    intro i hi
    have h1 : 0 < (B i).length := List.length_pos_iff.mpr (hB i (hwf i hi)).1
    have h2 : (B i).length ≤ rmax := hrmax i ((hocc i).mp hi)
    omega
  have hL : ∀ i, L i = N * (B i).length := fun i => rep_length _ _
  have hNL : ∀ i, Occ i S → N ≤ L i := by
    intro i hi
    rw [hL]; exact Nat.le_mul_of_pos_right _ (hBlen i hi).1
  -- Document adverse
  have hmem : Mem (Finitude.bind (asArr run) S) R := by
    refine Skel.sound hS run (fun i hi => ⟨?_, fun x hx => (hB i (hwf i hi)).2.1 x (rep_mem hx)⟩)
    have h1 : i.min ≤ mmax := hmmax i ((hocc i).mp hi)
    have h2 := hNL i hi
    show i.min ≤ L i
    omega
  obtain ⟨v, hv, n, hn, hst⟩ := hK _ hmem
  -- Trous d'éléments
  let ρ : EH → Doc := fun h => ((run h.1)[h.2]?).getD (.sc .null)
  let U : JVal EH := Finitude.bind
    (fun i => .arr ((List.range (L i)).map (fun k => (.var (i, k) : JVal EH)))) S
  have hU : Finitude.bind ρ U = Finitude.bind (asArr run) S := by
    rw [bind_bind]; congr 1; funext i
    refine (bind_arr_var ρ (fun k => (i, k)) (L i)).trans ?_
    unfold asArr; congr 1
    apply List.ext_getElem
    · simp [L]
    · intro k h1 h2
      simp [ρ, L, List.getElem?_eq_getElem h2]
  rw [← hU] at hst
  obtain ⟨P, C', hP, hsteps, hbind⟩ := Steps.lift_plug hst
  have hC0 : plug ρ P U = Finitude.bind (ζ ρ P L) S := by
    rw [plug_eq, bind_bind]; congr 1; funext i
    exact bind_arr_var (θ ρ P) (fun k => (i, k)) (L i)
  rw [hC0] at hsteps
  have hlin' : ∀ h r, ¬ Lca h h r C' :=
    fun h r hl => start_noself hirr h r ((hsteps.lca h h r).mpr hl)
  -- Plages
  have hgood : ∀ i, Occ i S → ∃ a₀, a₀ + ℓ ≤ L i ∧ (∀ d, d < ℓ → (i, a₀ + d) ∉ P) ∧
      Sibs ((List.range ℓ).map (fun d => ((i, a₀ + d) : EH))) C' := by
    intro i hi
    refine window_exists hsteps i P hP (L i) ℓ (by omega) ?_ (start_noself hirr)
      (fun k k' hk hk' h1 h2 => start_ord hirr hi hk hk' h1 h2)
      (fun k hk h1 h2 => start_sibs hi hk h1 h2)
    have h1 := hNL i hi
    have h2 : (3 * n + 1) * ℓ ≤ (3 * K + 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    omega
  have hex : ∀ i : Hole, ∃ a : Nat, Occ i S → (a + ℓ ≤ L i ∧ (∀ d, d < ℓ → (i, a + d) ∉ P) ∧
      Sibs ((List.range ℓ).map (fun d => ((i, a + d) : EH))) C') := by
    intro i
    by_cases hi : Occ i S
    · obtain ⟨a, h⟩ := hgood i hi
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hex
  have hgd : ∀ i, Occ i S → a i < L i ∧ (i, a i) ∉ P := by
    intro i hi
    have h := ha i hi
    exact ⟨by omega, by simpa using h.2.1 0 (by omega)⟩
  have hoccC : ∀ i, Occ i S → Occ (i, a i) C' := by
    intro i hi
    exact sibs_occ (ha i hi).2.2 (x := (i, a i)) (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  have occ_sel : ∀ (i : Hole) (h : EH),
      Occ i (selη (fun i => Occ i S) a ρ h) ↔ (Occ h.1 S ∧ h.2 = a h.1) ∧ i = h.1 := by
    intro i h
    simp only [selη]
    by_cases c : Occ h.1 S ∧ h.2 = a h.1
    · rw [ite_eq_left c]
      exact ⟨fun ho => by cases ho; exact ⟨c, rfl⟩, fun ⟨_, e⟩ => e ▸ .var⟩
    · rw [ite_eq_right c]
      exact ⟨fun ho => absurd ho (not_occ_lift _ _), fun ⟨c', _⟩ => absurd c' c⟩
  have lca_sel : ∀ (i j : Hole) (r : Rel) (h : EH), ¬ Lca i j r (selη (fun i => Occ i S) a ρ h) := by
    intro i j r h hl
    simp only [selη] at hl
    by_cases c : Occ h.1 S ∧ h.2 = a h.1
    · rw [ite_eq_left c] at hl; cases hl
    · rw [ite_eq_right c] at hl; exact not_occ_lift _ _ hl.occ_left
  refine ⟨Finitude.bind (selη (fun i => Occ i S) a ρ) C', ⟨?_, ?_⟩, ?_⟩
  · intro i
    symm
    rw [Occ.bind_iff (selη (fun i => Occ i S) a ρ) C' i]
    constructor
    · rintro ⟨h, -, ho⟩
      obtain ⟨⟨c, -⟩, e⟩ := (occ_sel i h).mp ho
      rw [e]; exact c
    · intro hi
      exact ⟨(i, a i), hoccC i hi, (occ_sel i _).mpr ⟨⟨hi, rfl⟩, rfl⟩⟩
  · intro i j r
    symm
    rw [Lca.bind_iff (selη (fun i => Occ i S) a ρ) C' i j r]
    constructor
    · rintro (⟨h, -, hl⟩ | ⟨h, h', hl, o1, o2⟩)
      · exact absurd hl (lca_sel _ _ _ _)
      · rcases h with ⟨i', k⟩
        rcases h' with ⟨j', k'⟩
        obtain ⟨⟨c1, e1⟩, ei⟩ := (occ_sel i _).mp o1
        obtain ⟨⟨c2, e2⟩, ej⟩ := (occ_sel j _).mp o2
        simp only at c1 e1 ei c2 e2 ej
        subst ei ej e1 e2
        have h0 := (hsteps.lca _ _ r).mpr hl
        by_cases hij : i = j
        · subst hij; exact absurd h0 (start_noself hirr _ r)
        · exact (start_lca hij (hgd i c1).1 (hgd j c2).1 (hgd i c1).2 (hgd j c2).2 r).mp h0
    · intro hl
      have hi := hl.occ_left
      have hj := hl.occ_right
      have hij : i ≠ j := fun e => hirr i r (e ▸ hl)
      refine .inr ⟨(i, a i), (j, a j), ?_, (occ_sel i _).mpr ⟨⟨hi, rfl⟩, rfl⟩,
        (occ_sel j _).mpr ⟨⟨hj, rfl⟩, rfl⟩⟩
      exact (hsteps.lca _ _ r).mp
        ((start_lca hij (hgd i hi).1 (hgd j hj).1 (hgd i hi).2 (hgd j hj).2 r).mpr hl)
  · refine recv_of_windows (b := b) (ℓ := ℓ) hb (by omega) (C' := C') (ρ := ρ)
      (fun i => Occ i S) a (by rw [hbind]; exact hv) hlin' (fun i hi => (ha i hi).2.2) ?_
    intro i hi θ' m hsub hθ x hx
    have hθL := hLθ θ' m hsub
    refine (hB i (hwf i hi)).2.2 θ' hθL ?_ x hx
    intro y hy
    have hlen := hBlen i hi
    have hwin : a i + ℓ ≤ N * (B i).length := by rw [← hL]; exact (ha i hi).1
    obtain ⟨d, hd, hget⟩ := rep_window (n := N) (B := B i) (a := a i) (ℓ := ℓ) (by omega) hwin y hy
    have h1 := hθ d hd
    have e : ρ (i, a i + d) = y := by simp [ρ, run, hget]
    rwa [e] at h1

end Finitude
