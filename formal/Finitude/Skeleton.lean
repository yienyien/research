/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Outils communs aux squelettes et aux receveurs : remplissage des trous par des tableaux, effacement
des scalaires d'une forme.
-/
import Finitude.Statement
import Finitude.Subst
import Finitude.Shape
import Finitude.Within

namespace Finitude

variable {ι : Type}

/-- Remplir chaque trou par le tableau de sa suite. -/
def asArr (τ : Hole → List Doc) : Hole → Doc := fun i => .arr (τ i)

namespace Sh

mutual
/-- La forme où chaque scalaire est remplacé par `null`. -/
def eraseSc : Sh ι → Sh ι
  | .var i => .var i
  | .sc _ => .sc .null
  | .arr cs => .arr (eraseScL cs)
  | .obj cs => .obj (eraseScL cs)
def eraseScL : List (Sh ι) → List (Sh ι)
  | [] => []
  | c :: cs => eraseSc c :: eraseScL cs
end

end Sh

theorem Sh.eraseScL_eq_map (cs : List (Sh ι)) : Sh.eraseScL cs = cs.map Sh.eraseSc := by
  induction cs with
  | nil => simp [Sh.eraseScL]
  | cons c cs ih => simp [Sh.eraseScL, ih]

mutual
/-- Effacer les scalaires ne change pas les trous. -/
theorem Sh.holes_eraseSc : ∀ (s : Sh ι), s.eraseSc.holes = s.holes
  | .var i => by simp [Sh.eraseSc]
  | .sc c => by simp [Sh.eraseSc, Sh.holes]
  | .arr cs => by simp [Sh.eraseSc, Sh.holes, Sh.holesL_eraseScL cs]
  | .obj cs => by simp [Sh.eraseSc, Sh.holes, Sh.holesL_eraseScL cs]
theorem Sh.holesL_eraseScL : ∀ (cs : List (Sh ι)), Sh.holesL (Sh.eraseScL cs) = Sh.holesL cs
  | [] => by simp [Sh.eraseScL]
  | c :: cs => by simp [Sh.eraseScL, Sh.holesL, Sh.holes_eraseSc c, Sh.holesL_eraseScL cs]
end

mutual
/-- Effacer les scalaires ne change pas la taille. -/
theorem Sh.size_eraseSc : ∀ (s : Sh ι), s.eraseSc.size = s.size
  | .var i => by simp [Sh.eraseSc]
  | .sc c => by simp [Sh.eraseSc, Sh.size]
  | .arr cs => by simp [Sh.eraseSc, Sh.size, Sh.sizeL_eraseScL cs]
  | .obj cs => by simp [Sh.eraseSc, Sh.size, Sh.sizeL_eraseScL cs]
theorem Sh.sizeL_eraseScL : ∀ (cs : List (Sh ι)), Sh.sizeL (Sh.eraseScL cs) = Sh.sizeL cs
  | [] => by simp [Sh.eraseScL]
  | c :: cs => by simp [Sh.eraseScL, Sh.sizeL, Sh.size_eraseSc c, Sh.sizeL_eraseScL cs]
end

theorem LcaS.eraseSc_mp {i j : ι} {r : Rel} {s : Sh ι} (h : LcaS i j r s) :
    LcaS i j r s.eraseSc := by
  induction h with
  | @arrH cs x y hs hi hj =>
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map]
    refine .arrH (x := x.eraseSc) (y := y.eraseSc) ?_ ?_ ?_
    · simpa using hs.map Sh.eraseSc
    · rw [Sh.holes_eraseSc]; exact hi
    · rw [Sh.holes_eraseSc]; exact hj
  | @objH cs x y hs hi hj =>
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map]
    refine .objH (x := x.eraseSc) (y := y.eraseSc) ?_ ?_ ?_
    · rcases hs with hs | hs
      · exact .inl (by simpa using hs.map Sh.eraseSc)
      · exact .inr (by simpa using hs.map Sh.eraseSc)
    · rw [Sh.holes_eraseSc]; exact hi
    · rw [Sh.holes_eraseSc]; exact hj
  | inArr hm _ ih =>
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map]
    exact .inArr (List.mem_map_of_mem hm) ih
  | inObj hm _ ih =>
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map]
    exact .inObj (List.mem_map_of_mem hm) ih

/-- Une sous-liste à deux éléments de l'image d'une liste vient d'une sous-liste à deux éléments. -/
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
theorem LcaS.eraseSc_mpr {i j : ι} {r : Rel} : ∀ (s : Sh ι), LcaS i j r s.eraseSc → LcaS i j r s
  | .var k, h => by simpa [Sh.eraseSc] using h
  | .sc c, h => by simp only [Sh.eraseSc] at h; cases h
  | .arr cs, h => by
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map] at h
    cases h with
    | arrH hs hi hj =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := sub2_map hs
      rw [Sh.holes_eraseSc] at hi hj
      exact .arrH hxy hi hj
    | inArr hm hl =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact .inArr hx (LcaS.eraseSc_mprL cs x hx hl)
  | .obj cs, h => by
    simp only [Sh.eraseSc, Sh.eraseScL_eq_map] at h
    cases h with
    | objH hs hi hj =>
      rcases hs with hs | hs
      · obtain ⟨x, y, hxy, rfl, rfl⟩ := sub2_map hs
        rw [Sh.holes_eraseSc] at hi hj
        exact .objH (.inl hxy) hi hj
      · obtain ⟨y, x, hyx, rfl, rfl⟩ := sub2_map hs
        rw [Sh.holes_eraseSc] at hi hj
        exact .objH (.inr hyx) hi hj
    | inObj hm hl =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact .inObj hx (LcaS.eraseSc_mprL cs x hx hl)
theorem LcaS.eraseSc_mprL {i j : ι} {r : Rel} :
    ∀ (cs : List (Sh ι)) (x : Sh ι), x ∈ cs → LcaS i j r x.eraseSc → LcaS i j r x
  | [], _, hm, _ => by simp at hm
  | c :: cs, x, hm, h => by
    by_cases e : x = c
    · rw [e]
      exact LcaS.eraseSc_mpr c (by rw [← e]; exact h)
    · have hm' : x ∈ cs := by
        rcases List.mem_cons.mp hm with h1 | h1
        · exact absurd h1 e
        · exact h1
      exact LcaS.eraseSc_mprL cs x hm' h
end

/-- Effacer les scalaires ne change pas les relations entre trous. -/
theorem LcaS.eraseSc_iff (s : Sh ι) (i j : ι) (r : Rel) : LcaS i j r s.eraseSc ↔ LcaS i j r s :=
  ⟨LcaS.eraseSc_mpr s, LcaS.eraseSc_mp⟩

end Finitude
