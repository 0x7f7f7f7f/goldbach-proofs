import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Candidates

namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ G δ j h t c s : V}

structure LowerMap (θ G j : V) : Prop extends Action θ j where
  previous : ∀ k, k ∈ θ → ∀ a, a ∈ arena θ →
    app j (app (app G k) a) = app (app G (app j k)) (app j a)

theorem control_lower (θ G : V) : Control (LowerMap θ G) :=
  ((control_action θ).and
    (control_op2 θ (arena θ) (fun k a => app (app G k) a) (by exact (fun {Γ} {x y} a a_1 => app_df (app_df (DT.par G) a) a_1)))).imply
    fun _ z => ⟨z.1,z.2⟩

theorem LowerMap.good (m : LowerMap θ G j) (ot : Ord θ) (hh : h ∈ θ)
    (fix : app j h = h) (r : Agree θ j t) : Good θ G h t := by
  constructor
  · intro x hx
    have hx' := ot.mem_trans hh hx
    have ax := arena_ord ot hx'
    have step := (m.mem x ax h (arena_ord ot hh)).mp hx
    rw [fix] at step
    rw [r x ax]
    exact ⟨step,m.increasing ot hx'⟩
  · intro k hk ek
    have mk := ot.mem_trans hh hk
    refine ⟨m.tests ot r mk ek,?_⟩
    intro a ha ea iv
    have jk := (r k (arena_ord ot mk)).symm.trans ek
    have ja := (r a ha).symm.trans ea
    have av := arena_ord ot (ot.mem_trans mk iv)
    rw [r _ av,m.previous k mk a ha,jk,ja]

theorem LowerMap.passing (m : LowerMap θ G j) (ot : Ord θ) (hh : h ∈ θ)
    (fix : app j h = h) (r : Agree θ j t) (wf : WFOn (KW h h) (KRel h h))
    (ls : ListAt h s) (each : ∀ n, n ∈ omega V → app s n ∈ KW h h)
    (fs : app j s = s) : Pass h s t := by
  have hs := arena_countable ot (ot.mem_subset hh) ls
  have st := m.tests ot r hh ((r h (arena_ord ot hh)).trans fix)
  intro n hn
  apply st.reject_moved (ot.mem hh) wf (each _ hn)
  have an := arena_num ot hn
  have ad := arena_ultra ot (ot.mem_subset hh) (each _ hn)
  rw [r _ ad,m.eval s hs n an,m.num n hn,fs]

theorem WeakProto.gives_move (pr : WeakProto δ) (ot : Ord θ)
    (hh : h ∈ θ) (dh : δ ⊆ h)
    (wf : WFOn (KW h h) (KRel h h))
    (ls : ListAt h s) (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) (G : V) :
    witnesses θ G h s ≠ ∅ := by
  have c := ((control_lower θ G).and (control_fixed h)).and (control_fixed s)
  obtain ⟨q,x,hq,hx,_,⟨m,eqh⟩,eqs⟩ := pr.2.obtain_control c
  let f := graph (arena θ) (app q)
  have d : T₁ (app q) := by exact (fun {Γ} {x} a => app_df (DT.par q) a)
  have r : Agree θ q f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena θ) (arena θ) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have live := m.good ot hh eqh r
  have pass := m.passing ot hh eqh r wf ls each eqs
  have hxh := dh _ hx
  have moved : app f x ≠ x := by
    rw [r _ (arena_ord ot (ot.mem_trans hh hxh))]
    exact hq.2.1
  exact neEmpty_of_mem (mem_witnesses.mpr ⟨hxh,f,ht,live,pass,moved⟩)

end
end Bk
