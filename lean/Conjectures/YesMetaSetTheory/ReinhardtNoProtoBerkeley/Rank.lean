import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Recursion

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def rankStep (a : V) (R : V → V → Prop) (x g : V) : V :=
  sep (bin (un (un g)) (un (un (un g)))) (fun b =>
    ∃ z, z ∈ a ∧ R z x ∧ ∃ y, op z y ∈ g ∧ (b = y ∨ b ∈ y))

def rank (a : V) (R : V → V → Prop) : V :=
  recGraph a R (rankStep a R)

variable {a b x y z g h : V} {R : V → V → Prop}

theorem rank_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2)) :
    DT Γ (fun i => rank (A i) (S i)) := by
  unfold rank
  apply recGraph_df da ds
  unfold rankStep
  apply sep_df
  · exact (bin_df (un_df (un_df DT.last)) (un_df (un_df (un_df DT.last))))
  · apply DP.ex
    apply DP.and (.mem .last da.old.old.old.old)
    apply DP.and
    · exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.dropLast.rel
        (S := S) ds (.inl rfl)
        (.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩, rfl⟩)
    · exact (DP.ex (DP.and (DP.mem (op_df (DT.old DT.last) DT.last) (DT.old (DT.old (DT.old DT.last)))) (DP.or (DP.eq (DT.old (DT.old DT.last)) DT.last) (DP.mem (DT.old (DT.old DT.last)) DT.last))))

theorem defRank (d : D₂ R) : T₁ (fun a => rank a R) := by
  intro Γ A da
  exact rank_df (S := fun _ => R) da (d DT.last.old .last)

theorem defRankStep (a : V) (d : D₂ R) : T₂ (rankStep a R) := by
  unfold rankStep
  exact (fun {Γ} {x y} a_1 a_2 => sep_df (bin_df (un_df (un_df a_2)) (un_df (un_df (un_df a_2)))) (DP.ex (DP.and (DP.mem DT.last (DT.par a)) (DP.and (d DT.last (DT.old (DT.old a_1))) (DP.ex (DP.and (DP.mem (op_df (DT.old DT.last) DT.last) (DT.old (DT.old (DT.old a_2)))) (DP.or (DP.eq (DT.old (DT.old DT.last)) DT.last) (DP.mem (DT.old (DT.old DT.last)) DT.last))))))))

theorem mem_rankStep (d : D₂ R) :
    b ∈ rankStep a R x g ↔
      ∃ z, z ∈ a ∧ R z x ∧ ∃ y, op z y ∈ g ∧ (b = y ∨ b ∈ y) := by
  unfold rankStep
  rw [mem_sep (by exact (fun {Γ} {x_1} a_1 => DP.ex (DP.and (DP.mem DT.last (DT.par a)) (DP.and (d DT.last (DT.par x)) (DP.ex (DP.and (DP.mem (op_df (DT.old DT.last) DT.last) (DT.par g)) (DP.or (DP.eq (DT.old (DT.old a_1)) DT.last) (DP.mem (DT.old (DT.old a_1)) DT.last))))))))]
  constructor
  · exact And.right
  · intro e
    refine ⟨?_, e⟩
    obtain ⟨z, _, _, y, hy, he | he⟩ := e
    · have hm : y ∈ un (un g) := mem_un.mpr ⟨up z y,
        mem_un.mpr ⟨op z y, hy, mem_up.mpr (.inr rfl)⟩,
        mem_up.mpr (.inr rfl)⟩
      exact mem_bin.mpr (.inl (he.symm ▸ hm))
    · have hm : y ∈ un (un g) := mem_un.mpr ⟨up z y,
        mem_un.mpr ⟨op z y, hy, mem_up.mpr (.inr rfl)⟩,
        mem_up.mpr (.inr rfl)⟩
      exact mem_bin.mpr (.inr (mem_un.mpr ⟨y, hm, he⟩))

theorem rankStep_local (a : V) (d : D₂ R) : PredLocal a R (rankStep a R) := by
  intro x _ u v e
  apply ext
  intro b
  rw [mem_rankStep d, mem_rankStep d]
  constructor
  · rintro ⟨z, hz, hr, y, hp, h⟩
    exact ⟨z, hz, hr, y, (e z hz hr y).mp hp, h⟩
  · rintro ⟨z, hz, hr, y, hp, h⟩
    exact ⟨z, hz, hr, y, (e z hz hr y).mpr hp, h⟩

theorem rank_app (d : D₂ R) (hx : x ∈ a) :
    app (rank a R) x = recVal a R (rankStep a R) x :=
  app_recGraph d (defRankStep a d) hx

theorem mem_rank_graph (d : D₂ R) :
    z ∈ rank a R ↔ ∃ x, x ∈ a ∧ z = op x (app (rank a R) x) := by
  have dt := @defRecVal V _ R (rankStep a R) a d (defRankStep a d)
  unfold rank recGraph
  rw [mem_graph dt]
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, hx, by rw [app_graph dt hx, hz]⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, hx, by rw [app_graph dt hx] at hz; exact hz⟩

theorem op_mem_rank (d : D₂ R) :
    op x y ∈ rank a R ↔ x ∈ a ∧ y = app (rank a R) x := by
  rw [mem_rank_graph d]
  constructor
  · rintro ⟨z, hz, hp⟩
    obtain ⟨rfl, rfl⟩ := op_inj hp
    exact ⟨hz, rfl⟩
  · exact fun ⟨hx, e⟩ => ⟨x, hx, congrArg (op x) e⟩

theorem WFOn.rank_mem_iff (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a) :
    b ∈ app (rank a R) x ↔ ∃ z, z ∈ a ∧ R z x ∧
      (b = app (rank a R) z ∨ b ∈ app (rank a R) z) := by
  have step : app (rank a R) x = rankStep a R x (rank a R) :=
    wf.rec_eq d (defRankStep a d) (rankStep_local a d) hx
  rw [step, mem_rankStep d]
  constructor
  · rintro ⟨z, hz, hr, y, hp, h⟩
    obtain ⟨_, rfl⟩ := (op_mem_rank d).mp hp
    exact ⟨z, hz, hr, h⟩
  · rintro ⟨z, hz, hr, h⟩
    exact ⟨z, hz, hr, _, (op_mem_rank d).mpr ⟨hz,rfl⟩, h⟩

theorem WFOn.rank_lt (wf : WFOn a R) (d : D₂ R)
    (hx : x ∈ a) (hy : y ∈ a) (hr : R x y) :
    app (rank a R) x ∈ app (rank a R) y :=
  (wf.rank_mem_iff d hy).mpr ⟨x,hx,hr,.inl rfl⟩

theorem WFOn.rankOrd (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a) :
    Ord (app (rank a R) x) := by
  refine wf.induction (fun t => Ord (app (rank a R) t)) (by exact (fun {Γ} {x} a_1 => Ord_df (app_df (DT.par (rank a R)) a_1))) ?_ x hx
  intro t ht ih
  constructor
  · intro u hu v hv
    obtain ⟨z, hz, hr, he | he⟩ := (wf.rank_mem_iff d ht).mp hu
    · subst u
      exact (wf.rank_mem_iff d ht).mpr ⟨z,hz,hr,.inr hv⟩
    · exact (wf.rank_mem_iff d ht).mpr
        ⟨z,hz,hr,.inr ((ih z hz hr).mem_trans he hv)⟩
  · intro u hu
    obtain ⟨z, hz, hr, he | he⟩ := (wf.rank_mem_iff d ht).mp hu
    · subst u; exact (ih z hz hr).1
    · exact (ih z hz hr).2 u he

theorem WFOn.rank_below (wf : WFOn a R) (d : D₂ R) (hx : x ∈ a)
    (hb : b ∈ app (rank a R) x) : ∃ y, y ∈ a ∧ app (rank a R) y = b := by
  refine wf.induction
    (fun t => ∀ u, u ∈ app (rank a R) t → ∃ y, y ∈ a ∧ app (rank a R) y = u)
    (by exact (fun {Γ} {x} a_1 => DP.all (DP.imp (DP.mem DT.last (app_df (DT.par (rank a R)) (DT.old a_1))) (DP.ex (DP.and (DP.mem DT.last (DT.par a)) (DP.eq (app_df (DT.par (rank a R)) DT.last) (DT.old DT.last))))))) ?_ x hx b hb
  intro t ht ih u hu
  obtain ⟨z,hz,hr,he | he⟩ := (wf.rank_mem_iff d ht).mp hu
  · exact ⟨z,hz,he.symm⟩
  · exact ih z hz hr u he

theorem WFOn.rank_le (wf : WFOn a R) (d : D₂ R)
    (f : V → V) (df : T₁ f) (ho : ∀ x, x ∈ a → Ord (f x))
    (hl : ∀ x, x ∈ a → ∀ y, y ∈ a → R x y → f x ∈ f y) (hx : x ∈ a) :
    app (rank a R) x ⊆ f x := by
  refine wf.induction (fun t => app (rank a R) t ⊆ f t) (by exact (fun {Γ} {x} a_1 => DT.sub (app_df (DT.par (rank a R)) a_1) (df a_1))) ?_ x hx
  intro t ht ih b hb
  obtain ⟨z,hz,hr,he⟩ := (wf.rank_mem_iff d ht).mp hb
  have hzlt := hl z hz t ht hr
  rcases he with e | e
  · subst b
    exact (ho t ht).subset_mem (wf.rankOrd d hz) hzlt (ih z hz hr)
  · exact (ho t ht).mem_trans hzlt (ih z hz hr _ e)

theorem WFOn.rank_bound (wf : WFOn a R) (d : D₂ R) (hh : Ord h)
    (hno : ∀ s : V, s ⊆ a → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y)
    (hx : x ∈ a) : app (rank a R) x ∈ h := by
  classical
  apply Classical.byContradiction
  intro hn
  have hr : h ⊆ app (rank a R) x := hh.of_not_mem (wf.rankOrd d hx) hn
  let f := fun y => app (rank a R) y
  let s := sep a (fun y => f y ∈ h)
  have df : T₁ f := by unfold f; exact (fun {Γ} {x} a_1 => app_df (DT.par (rank a R)) a_1)
  have dp : D₁ (fun y => f y ∈ h) := by exact (fun {Γ} {x} a => DP.mem (df a) (DT.par h))
  have hs : s ⊆ a := fun _ hy => ((mem_sep dp).mp hy).1
  have hg : IsFun (graph s f) s h :=
    isFun_graph df (fun _ hy => ((mem_sep dp).mp hy).2)
  apply hno s hs _ hg
  intro y hy
  obtain ⟨z, hz, he⟩ := wf.rank_below d hx (hr y hy)
  have hzs : z ∈ s := (mem_sep dp).mpr ⟨hz, by unfold f; rw [he]; exact hy⟩
  exact ⟨z, hzs, (app_graph df hzs).trans he⟩

theorem isFun_rank (d : D₂ R) (hi : ∀ x, x ∈ a → app (rank a R) x ∈ b) :
    IsFun (rank a R) a b := by
  exact isFun_graph (defRecVal a d (defRankStep a d))
    (fun x hx => by rw [← rank_app d hx]; exact hi x hx)

theorem WFOn.isFun_rank_bound (wf : WFOn a R) (d : D₂ R) (hh : Ord h)
    (hno : ∀ s : V, s ⊆ a → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y) :
    IsFun (rank a R) a h :=
  isFun_rank d (fun _ hx => wf.rank_bound d hh hno hx)

end

end Bk
