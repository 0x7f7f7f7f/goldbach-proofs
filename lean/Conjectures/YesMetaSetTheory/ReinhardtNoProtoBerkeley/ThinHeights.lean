import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Upper

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace Height

variable {a b x y r f s h : V}

def cover (x : V) : V := ifSet (Ord x) (succ x) ∅

def pointRank (a r x : V) : V :=
  app (rank a (fun z t => op z t ∈ r)) x

def onRel (a r : V) : V := un (repl a (fun x => cover (pointRank a r x)))

def bound (a : V) : V := un (repl (pow (pow (pow a))) (onRel a))

section
variable {Γ : Ctx V} {A R X : Γ.I → V}

theorem cover_df (dx : DT Γ X) : DT Γ (fun i => cover (X i)) := by
  unfold cover
  exact (ifSet_df (Ord_df dx) (succ_df dx) (DT.par ∅))

theorem pointRank_df (da : DT Γ A) (dr : DT Γ R) (dx : DT Γ X) :
    DT Γ (fun i => pointRank (A i) (R i) (X i)) := by
  unfold pointRank
  exact (app_df (rank_df da (DP.mem (op_df (DT.old DT.last) DT.last) (DT.old (DT.old dr)))) dx)

theorem onRel_df (da : DT Γ A) (dr : DT Γ R) :
    DT Γ (fun i => onRel (A i) (R i)) := by
  unfold onRel
  exact (un_df (repl_df da (cover_df (pointRank_df (DT.old da) (DT.old dr) DT.last))))

theorem bound_df (da : DT Γ A) : DT Γ (fun i => bound (A i)) := by
  unfold bound
  exact (un_df (repl_df (pow_df (pow_df (pow_df da))) (onRel_df (DT.old da) DT.last)))

end

theorem ord_cover (x : V) : Ord (cover x) := by
  unfold cover
  by_cases h : Ord x
  · rw [ifSet_pos h]
    exact h.succ
  · rw [ifSet_neg h]
    exact ord_empty

theorem ord_onRel (a r : V) : Ord (onRel a r) := by
  apply ord_un_of_ord_members
  intro x hx
  obtain ⟨y,_,rfl⟩ := (mem_repl (by exact (fun {Γ} {x} a_1 => cover_df (pointRank_df (DT.par a) (DT.par r) a_1)))).mp hx
  exact ord_cover _

theorem ord_bound (a : V) : Ord (bound a) := by
  apply ord_un_of_ord_members
  intro x hx
  obtain ⟨r,_,rfl⟩ := (mem_repl (by exact (fun {Γ} {x} a_1 => onRel_df (DT.par a) a_1))).mp hx
  exact ord_onRel _ _

theorem pointRank_lt (hr : r ∈ pow (pow (pow a))) (hx : x ∈ a)
    (ho : Ord (pointRank a r x)) : pointRank a r x ∈ bound a := by
  refine mem_un.mpr ⟨onRel a r, (mem_repl (by exact (fun {Γ} {x} a_1 => onRel_df (DT.par a) a_1))).mpr ⟨r, hr, rfl⟩, ?_⟩
  refine mem_un.mpr ⟨cover (pointRank a r x), (mem_repl (by exact (fun {Γ} {x} a_1 => cover_df (pointRank_df (DT.par a) (DT.par r) a_1)))).mpr ⟨x,hx,rfl⟩, ?_⟩
  rw [cover, ifSet_pos ho]
  exact self_mem_succ _

def pull (a s f : V) : V := sep (pow (pow a)) fun z =>
  ∃ x, x ∈ s ∧ ∃ y, y ∈ s ∧ z = op x y ∧ app f x ∈ app f y

theorem mem_pull (hs : s ⊆ a) :
    op x y ∈ pull a s f ↔ x ∈ s ∧ y ∈ s ∧ app f x ∈ app f y := by
  unfold pull
  rw [mem_sep (by exact (fun {Γ} {x} a => DP.ex (DP.and (DP.mem DT.last (DT.par s)) (DP.ex (DP.and (DP.mem DT.last (DT.par s)) (DP.and (DP.eq (DT.old (DT.old a)) (op_df (DT.old DT.last) DT.last)) (DP.mem (app_df (DT.par f) (DT.old DT.last)) (app_df (DT.par f) DT.last))))))))]
  constructor
  · rintro ⟨_, z, hz, t, ht, e, h⟩
    obtain ⟨rfl,rfl⟩ := op_inj e
    exact ⟨hz, ht, h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨op_mem_pow (hs _ hx) (hs _ hy),x,hx,y,hy,rfl,h⟩

theorem wf_pull (hs : s ⊆ a) (oh : Ord h) (hf : IsFun f s h) :
    WFOn a (fun x y => op x y ∈ pull a s f) := by
  apply WFOn.of_measure _ _ (fun x => ifSet (x ∈ s) (app f x) ∅) (by exact (fun {Γ} {x} a => ifSet_df (DP.mem a (DT.par s)) (app_df (DT.par f) a) (DT.par ∅)))
  · intro t _
    by_cases ht : t ∈ s
    · rw [ifSet_pos ht]
      exact oh.mem (hf.app ht)
    · rw [ifSet_neg ht]
      exact ord_empty
  · intro x _ y _ hxy
    obtain ⟨hx,hy,hlt⟩ := (mem_pull hs).mp hxy
    rw [ifSet_pos hx,ifSet_pos hy]
    exact hlt

theorem onto_bound (hs : s ⊆ a) (oh : Ord h) (hf : Onto f s h) : h ⊆ bound a := by
  let r := pull a s f
  have hr : r ∈ pow (pow (pow a)) := mem_pow.mpr fun z hz =>
    ((mem_sep (by exact (fun {Γ} {x} a => DP.ex (DP.and (DP.mem DT.last (DT.par s)) (DP.ex (DP.and (DP.mem DT.last (DT.par s)) (DP.and (DP.eq (DT.old (DT.old a)) (op_df (DT.old DT.last) DT.last)) (DP.mem (app_df (DT.par f) (DT.old DT.last)) (app_df (DT.par f) DT.last))))))))).mp hz).1
  have d : D₂ (fun x y => op x y ∈ r) := by exact (fun {Γ} {x y} a a_1 => DP.mem (op_df a a_1) (DT.par r))
  have wf : WFOn a (fun x y => op x y ∈ r) := wf_pull hs oh hf.1
  have covers : ∀ x, x ∈ a → x ∈ s → app f x ⊆ pointRank a r x := by
    apply wf.induction (fun t => t ∈ s → app f t ⊆ pointRank a r t) (by exact (fun {Γ} {x} a_1 => DP.imp (DP.mem a_1 (DT.par s)) (DT.sub (app_df (DT.par f) a_1) (pointRank_df (DT.par a) (DT.par r) a_1))))
    intro t ht ih hs' z hz
    obtain ⟨u, hu, he⟩ := hf.2 _ (oh.mem_trans (hf.1.app hs') hz)
    have rel : op u t ∈ r := (mem_pull hs).mpr ⟨hu,hs',he.symm ▸ hz⟩
    rw [← he]
    exact (wf.rankOrd d ht).subset_mem (oh.mem (hf.1.app hu))
      (wf.rank_lt d (hs u hu) ht rel) (ih u (hs u hu) rel hu)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hf.2 y hy
  exact (ord_bound a).subset_mem (oh.mem hy)
    (pointRank_lt hr (hs z hz) (wf.rankOrd d (hs z hz))) (covers z (hs z hz) hz)

def step (a : V) : V := bin (succ a) (succ (bound (pow (pow a))))

theorem defStep : T₁ (step (V := V)) := by unfold step; exact (fun {Γ} {x} a => bin_df (succ_df a) (succ_df (bound_df (pow_df (pow_df a)))))

theorem ord_step (ha : Ord a) : Ord (step a) := by
  apply ord_un_of_ord_members
  intro x hx
  rcases mem_up.mp hx with rfl | rfl
  · exact ha.succ
  · exact (ord_bound _).succ

theorem mem_step (a : V) : a ∈ step a :=
  mem_bin.mpr (.inl (self_mem_succ _))

theorem bound_mem_step (a : V) : bound (pow (pow a)) ∈ step a :=
  mem_bin.mpr (.inr (self_mem_succ _))

end Height

theorem exists_thin_above {a : V} (ha : Ord a) :
    ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h := by
  let f := omegaRec a Height.step
  let h := un (repl (omega V) (app f))
  have df : T₁ (app f) := by exact (fun {Γ} {x} a => app_df (DT.par f) a)
  have hs (n : V) (hn : n ∈ omega V) :
      app f (succ n) = Height.step (app f n) :=
    omegaRec_succ Height.defStep hn
  have h0 : app f ∅ = a := omegaRec_zero Height.defStep
  have ho : ∀ n, n ∈ omega V → Ord (app f n) := by
    apply omega_induction (fun n => Ord (app f n)) (by exact (fun {Γ} {x} a => Ord_df (app_df (DT.par f) a)))
    · rw [h0]
      exact ha
    · intro n hn ih
      rw [hs n hn]
      exact Height.ord_step ih
  have oh : Ord h := by
    apply ord_un_of_ord_members
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hx
    exact ho n hn
  have stepSub (n : V) (hn : n ∈ omega V) : Height.step (app f n) ⊆ h := by
    intro x hx
    exact mem_un.mpr ⟨_,(mem_repl df).mpr ⟨succ n,succ_mem_omega hn,(hs n hn).symm⟩,hx⟩
  refine ⟨h,oh,?_,?_⟩
  · intro b hb s hs' g hg
    obtain ⟨y,hy,hby⟩ := mem_un.mp hb
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hy
    have sub : s ⊆ pow (pow (app f n)) :=
      fun _ hx => pow_mono (pow_mono ((ho _ hn).mem_subset hby)) _ (hs' _ hx)
    have le := Height.onto_bound sub oh hg
    have lt := stepSub n hn _ (Height.bound_mem_step _)
    exact mem_not_self _ (le _ lt)
  · have above := stepSub ∅ empty_mem_omega _ (Height.mem_step _)
    rw [h0] at above
    exact above

end

end Bk
