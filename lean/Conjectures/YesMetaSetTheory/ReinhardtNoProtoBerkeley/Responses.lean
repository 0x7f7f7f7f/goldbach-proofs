import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Control
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.TransitiveHull

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Responses (δ : V) (C : V → Prop) : Prop :=
  ∀ M, TransSet M → δ ∈ M →
    ∃ j c, Fragment M j ∧ CriticalAt j c ∧ c ∈ δ ∧ C c

def WeakProto (δ : V) : Prop := Ord δ ∧ Responses δ (fun _ => True)
def WeakBerkeley (δ : V) : Prop :=
  Ord δ ∧ δ ≠ ∅ ∧ ∀ η, η ∈ δ → Responses δ (fun c => η ∈ c)

variable {δ θ : V}

theorem Berkeley.weak (h : Berkeley δ) : WeakBerkeley δ := by
  refine ⟨h.1,h.2.1,?_⟩
  intro η hη M hm hd
  obtain ⟨j,c,s,jc,h₁,h₂⟩ := h.2.2 M hm hd η hη
  exact ⟨j,c,s.fragment hm,jc,h₂,h₁⟩

theorem ProtoBerkeley.weak (h : ProtoBerkeley δ) : WeakProto δ := by
  refine ⟨h.1,?_⟩
  intro M hm hd
  obtain ⟨j,c,s,jc,hc⟩ := h.2 M hm hd
  exact ⟨j,c,s.fragment hm,jc,hc,trivial⟩

theorem WeakBerkeley.proto (h : WeakBerkeley δ) : WeakProto δ := by
  obtain ⟨η,hη⟩ := exists_mem h.2.1
  refine ⟨h.1,?_⟩
  intro M hm hd
  obtain ⟨j,c,s,jc,hc,_⟩ := h.2.2 η hη M hm hd
  exact ⟨j,c,s,jc,hc,trivial⟩

def omitted (A p : V) := sep A (fun x => x ≠ p)
theorem mem_omitted {A p x : V} : x ∈ omitted A p ↔ x ∈ A ∧ x ≠ p :=
  mem_sep (by exact (fun {Γ} {x} a => DT.ne a (DT.par p)))

theorem Responses.obtain_control {C P : V → Prop} (hr : Responses δ C) (hp : Control P) :
    ∃ j c, CriticalAt j c ∧ c ∈ δ ∧ C c ∧ P j := by
  obtain ⟨p,k⟩ := hp
  obtain ⟨A,hA,ha⟩ := exists_transSet (op δ (up p p))
  obtain ⟨hd,hpp⟩ := op_parts hA ha
  have hpA := (up_parts hA hpp).1
  let B := omitted A p
  have np : up p p ≠ p := by
    intro e
    have h : p ∈ up p p := mem_up.mpr (.inl rfl)
    rw [e] at h
    exact mem_not_self p h
  have nB : B ≠ p := by
    have hB : up p p ∈ B := mem_omitted.mpr ⟨hpp,np⟩
    intro e
    rw [e] at hB
    exact mem_asymm hB (mem_up.mpr (.inl rfl))
  have nba : B ∉ A := fun h => mem_not_self B (mem_omitted.mpr ⟨h,nB⟩)
   
  let N := bin A (up B B)
  have split : ∀ x, x ∈ N ↔ x ∈ A ∨ x = B := by
    intro x
    simp only [N,mem_bin,mem_up,or_self]
  have inc : A ⊆ N := fun x hx => (split x).mpr (.inl hx)
  have bi : B ∈ N := (split B).mpr (.inr rfl)
  have inner : ∀ x, x ∈ N → x ⊆ A := by
    intro x hx
    rcases (split x).mp hx with e|rfl
    · exact hA x e
    · exact fun _ hy => (mem_omitted.mp hy).1
  have tn : TransSet N := fun x hx y hy => inc y (inner x hx y hy)
  have top : Top N B := fun x hx h => nba (inner x hx _ h)
  have only : ∀ x, x ∈ N → Top N x → x = B := by
    intro x hx ht
    rcases (split x).mp hx with h|e
    · by_cases ex : x = p
      · subst x
        exact (ht _ (inc _ hpp) (mem_up.mpr (.inl rfl))).elim
      · exact (ht _ bi (mem_omitted.mpr ⟨h,ex⟩)).elim
    · exact e
  obtain ⟨j,c,s,cp,hc,kc⟩ := hr N tn (inc _ hd)
  have eb : app j B = B := only _ (s.selfMap.app bi) (s.top bi top)
  have pi := inc p hpA
  have ep : app j p = p := by
    have nin : app j p ∉ B := by
      intro h
      have e : p ∈ B := (s.preserves pi bi).mpr (eb.symm ▸ h)
      exact (mem_omitted.mp e).2 rfl
    rcases (split _).mp (s.selfMap.app pi) with z|z
    · exact Classical.byContradiction fun he => nin (mem_omitted.mpr ⟨z,he⟩)
    · exact (nB ((s.injective bi pi).mpr (eb.trans z.symm))).elim
  exact ⟨j,c,cp,hc,kc,k tn s pi ep⟩

end
end Bk
