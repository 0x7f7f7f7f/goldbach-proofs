import Conjectures.TriangleLogSaving.Rq10.Sheet0
import Conjectures.TriangleLogSaving.Rq10.Sheet10
import Conjectures.TriangleLogSaving.Rq10.Pages

section
open Finset JR11Code RQTenRefine
noncomputable section
namespace RQTenData

def Can (s : Bool) (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn (sourceF s) g ∧ RQTenPub.short g (RQTenPub.bSet ∪ J)

def Useful (s : Bool) (W : DB) (i : ℕ) : Prop :=
  ∀ J ⊆ pick (W.get i), Can s J

def Qualified (s : Bool) (m w : ℕ) :=
  RQTenPub.certified m false = true ∧ (∀ i ∈ RQTenPub.bSet ∪ pick w, RQTenPub.cheap m i = true) ∧
    twist (sourceF s) (q ∘ RQTenPub.unpack m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma provide {s : Bool} {m : ℕ} {W : DB} {i : ℕ} (h : Qualified s m (W.get i)) :
    Useful s W i := by
  obtain ⟨c,b,t⟩ := h
  intro J hj
  refine ⟨_,(turn_iff _ _).mpr t,RQTenPub.witness c ?_⟩
  intro j hj'
  apply b j
  rcases mem_union.mp hj' with h|h
  · exact mem_union.mpr (Or.inl h)
  exact mem_union.mpr (Or.inr (hj h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma smaller {s : Bool} {J K : Finset ℕ} (h : J ⊆ K) (hc : Can s K) : Can s J := by
  obtain ⟨g,ht,m,hv,hb⟩ := hc
  refine ⟨g,ht,m,hv,?_⟩
  intro i hi
  apply hb i
  rcases mem_union.mp hi with h'|h'
  · exact mem_union.mpr (Or.inl h')
  exact mem_union.mpr (Or.inr (h h'))

end RQTenData
end
end
