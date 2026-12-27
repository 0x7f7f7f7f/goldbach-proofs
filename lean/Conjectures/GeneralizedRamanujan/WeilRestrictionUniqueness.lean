import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.RestrictionUnique

open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.Integration
open ResearchSupport.Defs.Ramanujan.C3

/- EDGE-Public IV C3 lines 325–336. Fix the tame coordinate and the
geometric Frobenius lift before comparing semisimplifications. -/
theorem Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness :
  (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (W : Type) [Group W] (d : W →* Multiplicative ℤ) (w : W), (d w).toAdd = 1 →
    ∀ (r s : W →* (Module.End ℂ V)ˣ)
      [Finite (r.comp d.ker.subtype).range] [Finite (s.comp d.ker.subtype).range]
      (t : d.ker →* Multiplicative ℂ), (∃ a, (t a).toAdd ≠ 0) →
    ∀ (N M : Module.End ℂ V) (n m : ℕ), 2 ≤ n → 2 ≤ m →
    (∀ a : d.ker, (r a.val).val * (∑ i ∈ Finset.range n,
      ((t a).toAdd^i / (i.factorial : ℂ)) • N^i) =
      (s a.val).val * (∑ i ∈ Finset.range m,
      ((t a).toAdd^i / (i.factorial : ℂ)) • M^i)) →
    (r w).val.IsSemisimple → (s w).val.IsSemisimple →
    ∀ u v : Module.End ℂ V, IsNilpotent (u-1) → IsNilpotent (v-1) →
    Commute (r w).val u → Commute (s w).val v → (r w).val*u = (s w).val*v →
    N = M ∧ r = s) := by
  intro V _ _ _ W _ d w hw r s fr fs t ht N M n m hn hm eq hr hs u v hu hv hru hsv h
  obtain ⟨he,hi⟩ := inertiaUnique (r.comp d.ker.subtype) (s.comp d.ker.subtype)
    t ht N M n m hn hm eq
  have hf : (r w).val = (s w).val := frobeniusUnique
    (x := (r w).val*u) ⟨hr,u,hu,hru,rfl⟩ ⟨hs,v,hv,hsv,h⟩
  have sub : Subgroup.closure (insert w (d.ker : Set W)) ≤ r.eqLocus s := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact Units.ext hf
    · exact DFunLike.congr_fun hi (⟨a,ha⟩ : d.ker)
  rw [inertiaGenerates _ _ hw] at sub
  exact ⟨he,MonoidHom.ext fun a => sub (Subgroup.mem_top a)⟩
