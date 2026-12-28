import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Landings

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

structure TwinSeries (h d e b s : V) : Prop where
  start : app b ∅ = app d h
  bounded : ∀ n, n ∈ omega V → app b n ∈ app e h
  step : ∀ n, n ∈ omega V →
    app b (succ n) = app (kRank (app d h) (app d h)) (app d (app s n))
  list : ListAt h s
  each : ∀ n, n ∈ omega V → app s n ∈ KW h h
  derived : ∀ n, n ∈ omega V → app s n = trace e h (app b n)

variable {h d e b s t δ : V}

theorem build_series (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h) :
    ∃ b s, TwinSeries h d e b s := by
  have bound := md.1.bound md.ord me.1 me.ord kl
  let F := fun y => app (kRank (app d h) (app d h)) (app d (trace e h y))
  have df : T₁ F := by unfold F; exact (fun {Γ} {x} a => app_df (DT.par (kRank (app d h) (app d h))) (app_df (DT.par d) (trace_df (DT.par e) (DT.par h) a)))
  let b := omegaRec (app d h) F
  have bi : ∀ n, n ∈ omega V → app b n ∈ app e h :=
    omegaRec_closed df kl (fun y iy => bound.app (md.kw (me.trace iy)))
  let T := fun n => trace e h (app b n)
  have dt : T₁ T := by unfold T; exact (fun {Γ} {x} a => trace_df (DT.par e) (DT.par h) (app_df (DT.par b) a))
  let s := graph (omega V) T
  have se : ∀ n, n ∈ omega V → app s n = trace e h (app b n) :=
    fun _ hn => app_graph dt hn
  refine ⟨b,s,omegaRec_zero df,bi,?_,?_,?_,se⟩
  · intro n hn
    rw [se _ hn]
    exact omegaRec_succ df hn
  · exact isFun_graph dt fun n hn => KW_sub h h _ (me.trace (bi n hn))
  · intro n hn
    rw [se _ hn]
    exact me.trace (bi n hn)

theorem TwinSeries.fixes_seeds (w : TwinSeries h d e b s)
    (me : Landing h e) (ht : t ∈ testMaps h) (g : LocalGood h t) (pass : Pass h s t) :
    ∀ n, n ∈ omega V → app (app e t) (app b n) = app b n := by
  obtain ⟨high,moves,_⟩ := me.2.2.2.2.2 _ ht g
  intro n hn
  have ib := w.bounded n hn
  rcases (high.low _ ib).2 with fix|step
  · exact fix.symm
  · apply False.elim
    apply pass n hn
    rw [w.derived n hn,mem_trace,moves]
    exact ⟨movedSet_sub t h,mem_movedSet.mpr ⟨ib,step⟩⟩

theorem TwinSeries.fixes_move (w : TwinSeries h d e b s)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (ht : t ∈ testMaps h) (g : LocalGood h t) (pass : Pass h s t)
    (xh : row h s ∈ h) :
    app (app e t) (app d (row h s)) = app d (row h s) := by
  have high := (me.2.2.2.2.2 _ ht g).1
  have seeds := w.fixes_seeds me ht g pass
  have fix := seeds _ empty_mem_omega
  rw [w.start] at fix
  have checks := high.test me.ord kl fix
  obtain ⟨ls,values,transport⟩ := md.2.2.2.2.1.2 s w.list
  have keep : app (app e t) (app d s) = app d s := by
    apply checks.2 _ ls
    intro n hn
    rw [← values _ hn]
    apply checks.fixed md.ord (md.1.kwf md.ord) (md.kw (w.each n hn))
    · rw [←w.step n hn]
      exact mem_succ.mpr (.inl (w.bounded _ (succ_mem_omega hn)))
    · rw [←w.step n hn]
      exact seeds _ (succ_mem_omega hn)
  have ii := md.2.2.1 _ xh
  rw [transport] at ii ⊢
  exact high.protect me.ord kl fix ls keep ii

theorem WeakProto.impossible (pr : WeakProto δ) : False := by
  obtain ⟨h,d,e,oh,th,dh,md,me,kl,agree⟩ := pr.two_maps
  obtain ⟨b,s,w⟩ := build_series md me kl
  obtain ⟨xd,t,ht,g,pass,moved⟩ :=
    pr.localWitness oh (oh.mem_subset dh) (th.kwf oh) w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val,keep] at strict
  exact mem_not_self _ strict

theorem no_weak_proto (δ : V) : ¬ WeakProto δ :=
  fun pr => pr.impossible

theorem no_proto_berkeley (δ : V) : ¬ ProtoBerkeley δ :=
  fun pr => pr.weak.impossible

theorem no_berkeley (δ : V) : ¬ Berkeley δ :=
  fun bc => bc.weak.proto.impossible

end
end Bk
