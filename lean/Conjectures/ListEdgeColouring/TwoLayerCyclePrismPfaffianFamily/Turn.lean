import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- General translations for the prism, following dts0's two-layer definitions.
   Prism parametrization after Sebastian Sonntag. -/
theorem turn_rim (b : Bool) (a x : ZMod p) :
    edgeTranslate (diagonal a) (rim b x) = rim b (x+a) := by
  apply Subtype.ext
  change (s((b,x),(b,x+1)) : Sym2 (Vert p)).map (StarterTwoLayer.translate (diagonal a)) = _
  rw [Sym2.map_mk,diagonal_translate,diagonal_translate]
  change s((b,x+a),(b,x+1+a)) = s((b,x+a),(b,x+a+1))
  rw [add_right_comm x 1 a]

theorem rim_eq (ho : Odd p) {b c : Bool} {x y : ZMod p} :
    rim b x = rim c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change s((b,x),(b,x+1)) = s((c,y),(c,y+1)) at h'
    rcases Sym2.eq_iff.mp h' with h'|h'
    · exact ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1⟩
    · have e : x = y+1 := congrArg Prod.snd h'.1
      have f : x+1 = y := congrArg Prod.snd h'.2
      have g : (↑(2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -e + f
      have h2 := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp g)
      have h3 : p.Prime := Fact.out
      obtain ⟨k,hk⟩ := ho
      have := h3.two_le
      omega
  rintro ⟨rfl,rfl⟩
  rfl

theorem rim_ne_cross (b : Bool) (a x d : ZMod p) :
    rim b a ≠ crossEdge x d := by
  intro e
  have h := congrArg Subtype.val e
  cases b <;> simp [rim, crossEdge] at h

theorem ce_eq {x y d f : ZMod p} :
    crossEdge x d = crossEdge y f ↔ x=y ∧ d=f := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simp [crossEdge] at h'
    obtain ⟨rfl,h'⟩ := h'
    exact ⟨rfl,add_left_cancel h'⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem in_turn (σ : Perm p) (t a : ZMod p) (e : Edge p) :
    e ∈ matchImage (diagonal a) (fan σ t) ↔
    e = rim false a ∨ e = rim true (t+a) ∨ ∃ i, e = crossEdge (z i+a) (diff σ i+t) := by
  change e ∈ (fan σ t).map (edgeTranslate (diagonal a)).toEmbedding ↔ _
  rw [mem_map]
  simp only [fan, mem_insert, mem_image, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f,h,rfl⟩
    rcases h with rfl|rfl|⟨i,rfl⟩
    · exact .inl (by rw [turn_rim,zero_add])
    · exact .inr (.inl (turn_rim ..))
    · exact .inr (.inr ⟨i,edgeTranslate_diagonal_cross ..⟩)
  rintro (rfl|rfl|⟨i,rfl⟩)
  · exact ⟨_,.inl rfl,by rw [turn_rim,zero_add]⟩
  · exact ⟨_,.inr (.inl rfl),turn_rim ..⟩
  · exact ⟨_,.inr (.inr ⟨i,rfl⟩),edgeTranslate_diagonal_cross ..⟩

theorem orbit_inj (ho : Odd p) (σ : Perm p) (t : ZMod p) :
    Function.Injective (fun a => matchImage (diagonal a) (fan σ t)) := by
  intro a b h
  have ha := (in_turn σ t a _).mpr (Or.inl rfl)
  rw [show matchImage (diagonal a) (fan σ t) = _ from h,in_turn] at ha
  rcases ha with e|e|⟨i,e⟩
  · exact ((rim_eq ho).mp e).2
  · exact (Bool.false_ne_true ((rim_eq ho).mp e).1).elim
  · exact (rim_ne_cross _ _ _ _ e).elim
