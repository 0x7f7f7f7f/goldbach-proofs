import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Countermodel

namespace Bk

def ZFEntails (φ : Formula Empty) : Prop :=
  ∀ (V : Type) [Membership V V], ModelsZFAxioms V →
    φ.holds (Empty.elim : Empty → V)

def ZFProves (φ : Formula Empty) : Prop :=
  Tableau.Closed [(φ.ren (Empty.elim : Empty → Nat)).neg]

variable {φ : Formula Empty}

theorem ZFProves.sound (p : ZFProves φ) : ZFEntails φ := by
  intro V rel m
  obtain ⟨e,_⟩ := m.modelsZF.empty
  apply Classical.byContradiction
  intro n
  apply Tableau.Closed.sound p m (fun _ => e)
  intro f h
  obtain rfl := List.mem_singleton.mp h
  exact fun pos => n ((φ.holds_ren Empty.elim (fun i => nomatch i)).mp pos)

theorem ZFEntails.complete (h : ZFEntails φ) : ZFProves φ := by
  apply Classical.byContradiction
  intro no
  unfold ZFProves at no
  obtain ⟨V,rel,m,v,model⟩ := Tableau.countermodel no
  have vφ := h V m
  exact model _ (List.mem_singleton_self _) ((φ.holds_ren Empty.elim
    (w := v) (fun i => nomatch i)).mpr vφ)

theorem zf_completeness (φ : Formula Empty) : ZFProves φ ↔ ZFEntails φ :=
  ⟨ZFProves.sound, ZFEntails.complete⟩

end Bk
