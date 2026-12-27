import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.InertiaRecovery
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

def tameHom {p : PlaceLift v} (t : TameSystem p ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ) :
    p.frame.degree.ker →* Multiplicative ℂ where
  toFun a := Multiplicative.ofAdd (tameValue t ι a)
  map_one' := by simp [tameValue]
  map_mul' := by intros; simp [tameValue]

theorem restrictionUnique (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
    (ht : ∃ a, tameValue t ι a ≠ 0)
    (P Q : LocalWD p.frame (localDual B p)) (hp : WDRestriction s p t P)
    (hq : WDRestriction s p t Q) : P.N = Q.N ∧ P.r = Q.r := by
  obtain ⟨fp,n,hn,_,ip⟩ := hp
  obtain ⟨fq,m,hm,_,iq⟩ := hq
  let G := (localDual B p).G
  let R (X : LocalWD p.frame (localDual B p)) :=
    G.subtype.comp (X.r.comp p.frame.degree.ker.subtype)
  have fin (X : LocalWD p.frame (localDual B p)) : Finite (R X).range := by
    let H := X.r.comp p.frame.degree.ker.subtype
    let _ : Finite H.range := X.inertiaFinite
    let f : H.range → (Module.End ℂ V)ˣ := fun a => a.val.val
    have hs : ((R X).range : Set (Module.End ℂ V)ˣ) ⊆ Set.range f := by
      rintro _ ⟨a,rfl⟩
      exact ⟨H.rangeRestrict a,rfl⟩
    exact Set.finite_coe_iff.mpr ((Set.finite_range f).subset hs)
  let _ := fin P
  let _ := fin Q
  obtain ⟨hN,hI⟩ := inertiaUnique (R P) (R Q) (tameHom t ι) ht P.N Q.N n m hn hm
    (fun a => (ip a).symm.trans (iq a))
  refine ⟨hN,?_⟩
  have he : Subgroup.closure (insert p.frame.frob (p.frame.degree.ker : Set p.weil)) ≤ P.r.eqLocus Q.r := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact Subtype.ext (Units.ext (frobeniusUnique fp fq))
    · exact Subtype.ext (DFunLike.congr_fun hI (⟨a,ha⟩ : p.frame.degree.ker))
  rw [inertiaGenerates _ _ p.frame.degree_frob] at he
  exact MonoidHom.ext fun a => he (Subgroup.mem_top a)

end
end ResearchSupport.Defs.Ramanujan.C3
