import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Lower

namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ G e h t n s b : V}

structure UpperMap (θ G e : V) : Prop extends ThinAction θ e where
  lift : ∀ a, a ∈ θ → ∀ t, t ∈ funcs (arena θ) (arena θ) →
    (Good θ G a t ↔ Good θ G (app e a) (app e t))
  moves : ∀ t, t ∈ funcs (arena θ) (arena θ) → ∀ a, a ∈ θ →
    app e (movedSet t a) = movedSet (app e t) (app e a)
  evalMap : ∀ t, t ∈ funcs (arena θ) (arena θ) → ∀ x, x ∈ θ →
    app e (app t x) = app (app e t) (app e x)

theorem control_upper (θ G : V) : Control (UpperMap θ G) := by
  let S := funcs (arena θ) (arena θ)
  have h₁ := (control_thinAction θ).and (control_pred2 θ S (Good θ G) (by exact (fun {Γ} {x y} a a_1 => Good_df (DT.par θ) (DT.par G) a a_1)))
  have h₂ := (control_op2 S θ movedSet (by exact (fun {Γ} {x y} a a_1 => movedSet_df a a_1))).and
    (control_op2 S θ app (by exact (fun {Γ} {x y} a a_1 => app_df a a_1)))
  exact (h₁.and h₂).imply fun _ h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

structure Series (e h b s : V) : Prop where
  firstSeed : app b ∅ = h
  inTarget : ∀ n, n ∈ omega V → app b n ∈ app e h
  next : ∀ n, n ∈ omega V → app b (succ n) = app (kRank h h) (app s n)
  list : ListAt h s
  each : ∀ n, n ∈ omega V → app s n ∈ KW h h
  derived : ∀ n, n ∈ omega V → app s n = trace e h (app b n)

theorem ThinAction.series (u : ThinAction θ e) (ot : Ord θ) (hh : h ∈ θ)
    (cp : CriticalAt e h) : ∃ b s, Series e h b s := by
  obtain ⟨step,th,tl⟩ := u.bounds ot hh cp
  have ol := ot.mem (u.ord _ hh)
  have kr := th.bound cp.1 tl ol step
  have law := u.traceLaws ot (agree_refl _ _) hh hh
  have tr : ∀ y, y ∈ app e h → trace e h y ∈ KW h h :=
    fun _ iy => trace_mem_KW law iy (fun bad => (mem_not_self _ bad).elim)
  let F := fun y => app (kRank h h) (trace e h y)
  have df : T₁ F := by unfold F; exact (fun {Γ} {x} a => app_df (DT.par (kRank h h)) (trace_df (DT.par e) (DT.par h) a))
  let b := omegaRec h F
  have bi : ∀ n, n ∈ omega V → app b n ∈ app e h :=
    omegaRec_closed df step (fun y iy => kr.app (tr y iy))
  let T := fun n => trace e h (app b n)
  have dt : T₁ T := by unfold T; exact (fun {Γ} {x} a => trace_df (DT.par e) (DT.par h) (app_df (DT.par b) a))
  let s := graph (omega V) T
  have se : ∀ n, n ∈ omega V → app s n = trace e h (app b n) :=
    fun _ hn => app_graph dt hn
  refine ⟨b,s,omegaRec_zero df,bi,?_,?_,?_,se⟩
  · intro n hn
    rw [se _ hn]
    exact omegaRec_succ df hn
  · exact isFun_graph dt fun n hn => KW_sub h h _ (tr _ (bi n hn))
  · intro n hn
    rw [se _ hn]
    exact tr _ (bi n hn)

theorem UpperMap.protects (u : UpperMap θ G e) (ot : Ord θ)
    (hh : h ∈ θ) (cp : CriticalAt e h)
    (w : Series e h b s) (ht : t ∈ funcs (arena θ) (arena θ))
    (g : Good θ G h t) (pass : Pass h s t) :
    app (app e t) h = h ∧ app (app e t) s = s := by
  have high := (u.lift h hh t ht).mp g
  have seeds : ∀ n, n ∈ omega V → app (app e t) (app b n) = app b n := by
    intro n hn
    have ib := w.inTarget n hn
    rcases (high.1 _ ib).2 with he|he
    · exact he.symm
    · apply False.elim
      apply pass n hn
      rw [w.derived n hn,mem_trace,u.moves _ ht _ hh]
      exact ⟨movedSet_sub t h,mem_movedSet.mpr ⟨ib,he⟩⟩
  have fix := seeds _ empty_mem_omega
  rw [w.firstSeed] at fix
  obtain ⟨step,th,_⟩ := u.bounds ot hh cp
  have tst := (high.2 h step fix).1
  refine ⟨fix,tst.2 s w.list ?_⟩
  intro n hn
  apply tst.fixed cp.1 (th.kwf cp.1) (w.each n hn)
  · rw [←w.next n hn]
    exact ot.mem_trans (u.ord _ hh) (w.inTarget _ (succ_mem_omega hn))
  · rw [←w.next n hn]
    exact seeds _ (succ_mem_omega hn)

theorem UpperMap.no_move (u : UpperMap θ (record θ) e) (ot : Ord θ)
    (hh : h ∈ θ) (cp : CriticalAt e h)
    (w : Series e h b s) : witnesses θ (record θ) h s = ∅ := by
  apply Classical.byContradiction
  intro hn
  have sa := arena_countable ot (ot.mem_subset hh) w.list
  have it := record_witness ot hh sa hn
  let x := app (app (record θ) h) s
  obtain ⟨xm,t,ht,g,pass,ne⟩ := mem_witnesses.mp it
  have high := (u.lift h hh t ht).mp g
  have step := (u.bounds ot hh cp).1
  obtain ⟨fix,eqs⟩ := u.protects ot hh cp w ht g pass
  have ex : app (app e t) x = x := (high.2 h step fix).2 s sa eqs xm
  have eq := u.evalMap t ht x (ot.mem_trans hh xm)
  rw [cp.2.2 _ (g.1 x xm).1,cp.2.2 _ xm,ex] at eq
  exact ne eq

end
end Bk
