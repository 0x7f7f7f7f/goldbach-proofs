module

public import Mathlib

public section

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FrameDef -/
section
/-! Finite frames for homogeneous vertex colouring.
The relaxation at deficient vertices and the separate marked problem follow
August Norman, Hexagon 2612.08707v1, sections 3.1 and 3.2.
The carrier is kept fixed under deletions. -/

namespace Chroma
open Finset

abbrev Hue := Fin 4

def topHue : Hue := 3

structure Frame (V : Type) where
  verts : Finset V
  nb : V → Finset V
  sub : ∀ {x y : V}, y ∈ nb x → y ∈ verts
  symm : ∀ {x y : V}, y ∈ nb x → x ∈ nb y
  loop : ∀ x : V, x ∉ nb x
  bound : ∀ x : V, (nb x).card ≤ 3

namespace Frame

variable {V : Type} {A : Type} (G : Frame V)

def Proper (c : V → A) : Prop :=
  ∀ ⦃x y : V⦄, y ∈ G.nb x → c x ≠ c y

def Valid [DecidableEq A] (c : V → A) : Prop :=
  G.Proper c ∧ ∀ x ∈ G.verts, (G.nb x).card = 3 → ((G.nb x).image c).card = 2

def Paint : Prop := ∃ c : V → Hue, G.Valid c

def Possible : Prop := ∃ c : V → ℕ, G.Valid c

def Cubic : Prop := ∀ x ∈ G.verts, (G.nb x).card = 3

def Marked (c : V → Hue) : Prop :=
  G.Proper c ∧ ∀ x ∈ G.verts, if (G.nb x).card = 3 then ((G.nb x).image c).card = 2
    else c x ≠ topHue ∧ (insert topHue ((G.nb x).image c)).card = 2

def Filled : Prop := ∃ c, G.Marked c

def mass : ℕ := ∑ x ∈ G.verts, (G.nb x).card

def holes : ℕ := ∑ x ∈ G.verts, (3 - (G.nb x).card)

theorem src {x y : V} (h : y ∈ G.nb x) : x ∈ G.verts := G.sub (G.symm h)

theorem ne {x y : V} (h : y ∈ G.nb x) : x ≠ y := by
  rintro rfl
  exact G.loop _ h

theorem nb_sub (x : V) : G.nb x ⊆ G.verts := fun _ h => G.sub h

theorem nb_eq_empty {x : V} (h : x ∉ G.verts) : G.nb x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ e => h (G.src e)

theorem mem_swap {x y : V} : x ∈ G.nb y ↔ y ∈ G.nb x := ⟨G.symm, G.symm⟩

theorem mass_holes : G.mass + G.holes = 3 * G.verts.card := by
  unfold mass holes
  rw [← sum_add_distrib]
  have h : ∀ x ∈ G.verts, (G.nb x).card + (3 - (G.nb x).card) = 3 :=
    fun x _ => Nat.add_sub_of_le (G.bound x)
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

theorem mass_le : G.mass ≤ 3 * G.verts.card :=
  G.mass_holes ▸ Nat.le_add_right _ _

theorem Marked.valid {G : Frame V} {c : V → Hue} (h : G.Marked c) : G.Valid c := by
  refine ⟨h.1,fun x hx he => ?_⟩
  simpa only [he, ite_true] using h.2 x hx

theorem Filled.paint {G : Frame V} (h : G.Filled) : G.Paint := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.valid⟩

variable [DecidableEq V]

def restrict (S : Finset V) : Frame V where
  verts := G.verts ∩ S
  nb x := if x ∈ S then G.nb x ∩ S else ∅
  sub := by
    intro x y h
    split at h
    · exact mem_inter.mpr ⟨G.sub (mem_inter.mp h).1, (mem_inter.mp h).2⟩
    · exact (notMem_empty _ h).elim
  symm := by
    intro x y h
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx] at h
      obtain ⟨hy,hy'⟩ := mem_inter.mp h
      rw [ite_eq_left hy']
      exact mem_inter.mpr ⟨G.symm hy,hx⟩
    · rw [ite_eq_right hx] at h
      exact (notMem_empty _ h).elim
  loop := by
    intro x
    split
    · exact fun h => G.loop x (mem_inter.mp h).1
    · exact notMem_empty _
  bound := by
    intro x
    split
    · exact (card_le_card inter_subset_left).trans (G.bound x)
    · simp

def cross (S : Finset V) : ℕ := ∑ x ∈ S, (G.nb x \ S).card

def boundary (S : Finset V) : ℕ := ∑ x ∈ S, (3 - (G.nb x ∩ S).card)

def Linked (k : ℕ) : Prop := ∀ S ⊂ G.verts, S.Nonempty → k ≤ G.cross S

def P3 : Prop := ∀ S ⊂ G.verts, S.Nonempty → 3 ≤ G.boundary S

theorem restrict_verts {S : Finset V} (hs : S ⊆ G.verts) :
    (G.restrict S).verts = S := inter_eq_right.mpr hs

theorem restrict_nb {S : Finset V} {x : V} (hx : x ∈ S) :
    (G.restrict S).nb x = G.nb x ∩ S := ite_eq_left hx

theorem restrict_mem {S : Finset V} {x y : V} :
    y ∈ (G.restrict S).nb x ↔ x ∈ S ∧ y ∈ G.nb x ∧ y ∈ S := by
  by_cases hx : x ∈ S <;> simp [restrict,hx]

theorem restrict_sub (S : Finset V) (x : V) : (G.restrict S).nb x ⊆ G.nb x :=
  fun _ h => (G.restrict_mem.mp h).2.1

theorem restrict_full {S : Finset V} {x : V} (he : ((G.restrict S).nb x).card = 3) :
    (G.restrict S).nb x = G.nb x :=
  eq_of_subset_of_card_le (G.restrict_sub S x) (he.symm ▸ G.bound x)

theorem Valid.restrict {G : Frame V} [DecidableEq A] {c : V → A}
    (h : G.Valid c) (S : Finset V) : (G.restrict S).Valid c := by
  refine ⟨fun _ _ hadj => h.1 (G.restrict_mem.mp hadj).2.1, fun x hx he => ?_⟩
  have ee := G.restrict_full he
  rw [ee] at he ⊢
  exact h.2 x (mem_inter.mp hx).1 he

theorem Paint.restrict {G : Frame V} (h : G.Paint) (S : Finset V) :
    (G.restrict S).Paint := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.restrict S⟩

theorem Possible.restrict {G : Frame V} (h : G.Possible) (S : Finset V) :
    (G.restrict S).Possible := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.restrict S⟩

end Frame
end Chroma
end
