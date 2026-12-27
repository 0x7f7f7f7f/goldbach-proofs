import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.WeightCorrection
import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.DerivedTangent

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem gradedOrbit (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (h h' : Module.End ℂ V) (Z : Set (Module.End ℂ V))
    (ht : Tangent G h) (ht' : Tangent G h')
    (he : ∀ z ∈ Z, ∃ c : ℂ, h*z-z*h = c • z ∧ h'*z-z*h' = c • z)
    (hb : h'-h ∈ layer h 1) :
    ∃ u ∈ G, (∀ z ∈ Z, Commute u.val z) ∧ conjMap u h' = h := by
  obtain ⟨T,hT⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) G
  let S : Submodule ℂ (Module.End ℂ V) := T ⊓ ⨅ z : Z, LinearMap.ker (weightOp z.val)
  have mem (x : Module.End ℂ V) : x ∈ S ↔ Tangent G x ∧ ∀ z ∈ Z, Commute x z := by
    change x ∈ T ∧ x ∈ (⨅ z : Z, LinearMap.ker (weightOp z.val)) ↔ _
    rw [hT,Submodule.mem_iInf]
    apply and_congr_right
    intro _
    constructor
    · intro hx z hz
      have hh : z*x-x*z = 0 := hx ⟨z,hz⟩
      exact (sub_eq_zero.mp hh).symm
    · intro hx z
      exact sub_eq_zero.mpr (hx z.val z.property).eq.symm
  have hs : ∀ x ∈ S, h*x-x*h ∈ S := by
    intro x hx
    obtain ⟨hxt,hxz⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨Conjectures.GeneralizedRamanujan.TangentCommutator _ G h x ht hxt,?_⟩
    intro z hz
    obtain ⟨c,hc,_⟩ := he z hz
    change (h*x-x*h)*z = z*(h*x-x*h)
    apply sub_eq_zero.mp
    calc
      _ = h*(x*z-z*x)-(x*z-z*x)*h + ((h*z-z*h)*x-x*(h*z-z*h)) := by noncomm_ring
      _ = 0 := by rw [hc,smul_mul_assoc,mul_smul_comm,(hxz z hz).eq]; simp
  obtain ⟨k,hk⟩ := layerBound h
  have step (m : ℕ) (hm : 1 ≤ m) :
      ∃ u ∈ G, (∀ z ∈ Z, Commute u.val z) ∧ conjMap u h' - h ∈ layer h m := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨1,G.one_mem,fun z _ => Commute.one_left z,by simpa [conj_apply]⟩
    | succ m hm ih =>
      obtain ⟨u,hu,huz,hd⟩ := ih
      have hsu : conjMap u h' - h ∈ S := by
        apply (mem _).mpr
        constructor
        · apply (hT _).mp
          exact T.sub_mem ((hT _).mpr (Conjectures.GeneralizedRamanujan.TangentConjugation
            _ G u (fun _ hg => G.mul_mem (G.mul_mem hu hg) (G.inv_mem hu)) h' ht')) ((hT _).mpr ht)
        · intro z hz
          obtain ⟨c,ha,hb⟩ := he z hz
          have fix : conjMap u z = z := by
            rw [conj_apply,(huz z hz).eq,mul_assoc,Units.mul_inv,mul_one]
          have eq := conj_bracket u h' z
          change conjMap u (h'*z-z*h') = conjMap u h'*conjMap u z-conjMap u z*conjMap u h' at eq
          rw [hb,map_smul,fix,← ha] at eq
          change (conjMap u h'-h)*z = z*(conjMap u h'-h)
          rw [sub_mul,mul_sub]
          rw [sub_eq_iff_eq_add.mp eq.symm]; abel
      obtain ⟨v,hv,hvz,hv'⟩ := layerCorrection G hc h _ S hs
        (fun x hx => ((mem x).mp hx).1) m hm hsu hd
      rw [add_sub_cancel,conj_mul] at hv'
      exact ⟨v*u,G.mul_mem hv hu,fun z hz =>
        (hvz z (fun x hx => ((mem x).mp hx).2 z hz)).mul_left (huz z hz),hv'⟩
  obtain ⟨u,hu,huz,hd⟩ := step (k+1) (by omega)
  rw [hk _ (by omega),Submodule.mem_bot,sub_eq_zero] at hd
  exact ⟨u,hu,huz,hd⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
