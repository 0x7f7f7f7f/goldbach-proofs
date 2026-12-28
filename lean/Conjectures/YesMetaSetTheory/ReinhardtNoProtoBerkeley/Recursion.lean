import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Ordinal

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

def PredLocal (a : V) (R : V → V → Prop) (F : V → V → V) : Prop :=
  ∀ x, x ∈ a → ∀ u v : V,
    (∀ y, y ∈ a → R y x → ∀ z : V, op y z ∈ u ↔ op y z ∈ v) → F x u = F x v

def PartialSol (a : V) (R : V → V → Prop) (F : V → V → V) (g : V) : Prop :=
  ∀ x y, op x y ∈ g →
    x ∈ a ∧
    (∀ z, z ∈ a → R z x → ∃ w, op z w ∈ g) ∧
    y = F x g

def SolVal (a : V) (R : V → V → Prop) (F : V → V → V) (x y : V) : Prop :=
  ∃ g, PartialSol a R F g ∧ op x y ∈ g

def recVal (a : V) (R : V → V → Prop) (F : V → V → V) (x : V) : V :=
  desc (fun y => SolVal a R F x y)

def recGraph (a : V) (R : V → V → Prop) (F : V → V → V) : V :=
  graph a (recVal a R F)

variable {a x y z u v : V} {R : V → V → Prop} {F : V → V → V}

theorem PartialSol.compatible (hu : PartialSol a R F u) (hv : PartialSol a R F v)
    (wf : WFOn a R) (loc : PredLocal a R F)
    (hxy : op x y ∈ u) (hxz : op x z ∈ v) : y = z := by
  let P : V → Prop := fun t =>
    ∀ y z, op t y ∈ u → op t z ∈ v → y = z
  have dp : D₁ P := by
    unfold P
    exact (fun {Γ} {x} a => DP.all (DP.all (DP.imp (DP.mem (op_df (DT.old (DT.old a)) (DT.old DT.last)) (DT.par u)) (DP.imp (DP.mem (op_df (DT.old (DT.old a)) DT.last) (DT.par v)) (DP.eq (DT.old DT.last) DT.last)))))
  suffices ∀ t, t ∈ a → P t from this x (hu x y hxy).1 y z hxy hxz
  apply wf.induction P dp
  intro t ht ih m n hm hn
  obtain ⟨_, hmu, em⟩ := hu t m hm
  obtain ⟨_, hnv, en⟩ := hv t n hn
  rw [em, en]
  apply loc t ht
  intro k hk hr w
  obtain ⟨r, hru⟩ := hmu k hk hr
  obtain ⟨s, hsv⟩ := hnv k hk hr
  constructor
  · intro hw
    rw [ih k hk hr w s hw hsv]
    exact hsv
  · intro hw
    rw [← ih k hk hr r w hru hw]
    exact hru

theorem SolVal.unique (hy : SolVal a R F x y) (hz : SolVal a R F x z)
    (wf : WFOn a R) (loc : PredLocal a R F) : y = z := by
  obtain ⟨u, hu, hy⟩ := hy
  obtain ⟨v, hv, hz⟩ := hz
  exact hu.compatible hv wf loc hy hz

theorem SolVal.recVal_eq (hy : SolVal a R F x y) (wf : WFOn a R)
    (loc : PredLocal a R F) : recVal a R F x = y :=
  desc_eq hy (fun _ hz => hz.unique hy wf loc)

section Renaming
variable {Γ Δ : Ctx V} {j : Δ.I → Γ.I}

omit [ZF V] in
theorem Weaken.reflCtx (Γ : Ctx V) : Weaken Γ Γ (fun i => i) :=
  fun _ h => h

omit [ZF V] in
theorem Weaken.dropLast (w : Weaken Γ Δ j) :
    Weaken Γ Δ.more (fun i => j i.1) :=
  fun x hx => .inr ⟨_, w x hx, rfl⟩

omit [ZF V] in
theorem Weaken.addVar (w : Weaken Γ Δ j) {t : Δ.I → V} (ht : Δ.var t) :
    Weaken Γ.more Δ (fun i => (j i, t i)) := by
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact ht
  · exact w x hx

theorem Weaken.rel {S : Γ.I → V → V → Prop}
    (w : Weaken Γ Δ j) (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    {x y : Δ.I → V} (hx : Δ.var x) (hy : Δ.var y) :
    DP Δ (fun i => S (j i) (x i) (y i)) :=
  ds.move ((w.addVar hx).addVar hy)

theorem Weaken.opr {G : Γ.I → V → V → V}
    (w : Weaken Γ Δ j) (dg : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    {x y : Δ.I → V} (hx : Δ.var x) (hy : Δ.var y) :
    DT Δ (fun i => G (j i) (x i) (y i)) :=
  dg.move ((w.addVar hx).addVar hy)
end Renaming

theorem SolVal_df {Γ : Ctx V} {A X Y : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    (dx : DT Γ X) (dy : DT Γ Y) :
    DP Γ (fun i => SolVal (A i) (S i) (G i) (X i) (Y i)) := by
  unfold SolVal PartialSol
  apply DP.ex
  apply DP.and
  · apply DP.all
    apply DP.all
    apply DP.imp (.mem (op_df DT.last.old .last) DT.last.old.old)
    apply DP.and (.mem DT.last.old da.old.old.old)
    apply DP.and
    · apply DP.all
      apply DP.imp (.mem .last da.old.old.old.old)
      apply DP.imp
      · exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.dropLast.rel
          (S := S) dr (.inl rfl) (.inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩)
      · apply DP.ex
        exact .mem (op_df DT.last.old .last) DT.last.old.old.old.old
    · apply DP.eq DT.last
      exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.opr
        (G := G) df (.inr ⟨_, .inl rfl, rfl⟩) (.inr ⟨_, .inr ⟨_, .inl rfl, rfl⟩, rfl⟩)
  · exact .mem (op_df dx.old dy.old) .last

theorem recVal_df {Γ : Ctx V} {A X : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2))
    (dx : DT Γ X) :
    DT Γ (fun i => recVal (A i) (S i) (G i) (X i)) := by
  unfold recVal
  apply desc_df
  exact SolVal_df (Γ := Γ.more) (S := fun i => S i.1) (G := fun i => G i.1)
    da.old (dr.move (Weaken.reflCtx Γ).dropLast.more.more)
    (df.move (Weaken.reflCtx Γ).dropLast.more.more) dx.old .last

theorem defRecVal (a : V) (d : D₂ R) (f : T₂ F) : T₁ (recVal a R F) := by
  intro Γ X dx
  exact recVal_df (S := fun _ => R) (G := fun _ => F)
    (.par a) (d DT.last.old .last) (f DT.last.old .last) dx

theorem recGraph_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    {G : Γ.I → V → V → V} (da : DT Γ A)
    (dr : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2))
    (df : DT Γ.more.more (fun i => G i.1.1 i.1.2 i.2)) :
    DT Γ (fun i => recGraph (A i) (S i) (G i)) := by
  unfold recGraph
  apply graph_df da
  exact recVal_df (Γ := Γ.more) (S := fun i => S i.1) (G := fun i => G i.1)
    da.old (dr.move (Weaken.reflCtx Γ).dropLast.more.more)
    (df.move (Weaken.reflCtx Γ).dropLast.more.more) .last

theorem app_recGraph (d : D₂ R) (f : T₂ F) (hx : x ∈ a) :
    app (recGraph a R F) x = recVal a R F x :=
  app_graph (defRecVal a d f) hx

private theorem append_pair_iff {g k t : V} :
    op x y ∈ un (up g (up (op k t) (op k t))) ↔
    op x y ∈ g ∨ (x = k ∧ y = t) := by
  constructor
  · intro hc
    obtain ⟨w, hw, h⟩ := mem_un.mp hc
    rcases mem_up.mp hw with h' | h'
    · subst w; exact Or.inl h
    · subst w; exact Or.inr (op_inj ((mem_up.mp h).elim id id))
  · rintro (h | ⟨rfl, rfl⟩)
    · exact mem_un.mpr ⟨g, mem_up.mpr (Or.inl rfl), h⟩
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inr rfl), mem_up.mpr (Or.inl rfl)⟩

private theorem PartialSol.extend (hu : PartialSol a R F u) (loc : PredLocal a R F)
    (hx : x ∈ a) (miss : ∀ y, op x y ∉ u)
    (pred : ∀ y, y ∈ a → R y x → ∃ z, op y z ∈ u) :
    SolVal a R F x (F x u) := by
  let g := un (up u (up (op x (F x u)) (op x (F x u))))
  have agree : ∀ y, (∃ z, op y z ∈ u) →
      ∀ z, op y z ∈ u ↔ op y z ∈ g := by
    intro y h z
    rw [show g = _ from rfl, append_pair_iff]
    refine ⟨Or.inl, ?_⟩
    rintro (h' | ⟨rfl, _⟩)
    · exact h'
    · obtain ⟨t, ht⟩ := h
      exact False.elim (miss t ht)
  have add : ∀ y, (∃ z, op y z ∈ u) → ∃ z, op y z ∈ g := by
    rintro y ⟨z, hz⟩
    exact ⟨z, append_pair_iff.mpr (Or.inl hz)⟩
  refine ⟨g, ?_, append_pair_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩
  intro y z hyz
  rcases append_pair_iff.mp hyz with h | ⟨rfl, rfl⟩
  · obtain ⟨hy, hp, he⟩ := hu y z h
    exact ⟨hy, fun w hw hwy => add w (hp w hw hwy),
      he.trans (loc y hy u g (fun w hw hwy => agree w (hp w hw hwy)))⟩
  · exact ⟨hx, fun y hy hyx => add y (pred y hy hyx),
      loc _ hx u g (fun y hy hyx => agree y (pred y hy hyx))⟩

private theorem PartialSol.join (wf : WFOn a R) (loc : PredLocal a R F)
    (hj : ∀ x y, op x y ∈ u ↔ SolVal a R F x y) :
    PartialSol a R F u := by
  intro x y hxy
  obtain ⟨g, hg, hgxy⟩ := (hj x y).mp hxy
  obtain ⟨hx, hp, he⟩ := hg x y hgxy
  refine ⟨hx, ?_, he.trans (loc x hx g u ?_)⟩
  · intro z hz hzx
    obtain ⟨w, hw⟩ := hp z hz hzx
    exact ⟨w, (hj z w).mpr ⟨g, hg, hw⟩⟩
  · intro z hz hzx w
    rw [hj]
    refine ⟨fun hw => ⟨g, hg, hw⟩, ?_⟩
    intro h
    obtain ⟨v, hv⟩ := hp z hz hzx
    rw [h.unique ⟨g,hg,hv⟩ wf loc]
    exact hv

theorem WFOn.solVal_exists (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (hx : x ∈ a) :
    ∃ y, SolVal a R F x y := by
  classical
  let P := fun t => ∃ y, SolVal a R F t y
  have dP : D₁ P := by
    unfold P
    exact (fun {Γ} {x} a_1 => DP.ex (SolVal_df (DT.par a) (d (DT.old DT.last) DT.last) (f (DT.old DT.last) DT.last) (DT.old a_1) DT.last))
  let g := graph (sep a P) (recVal a R F)
  have hj : ∀ t y, op t y ∈ g ↔ SolVal a R F t y := by
    intro t y
    unfold g
    rw [op_mem_graph (defRecVal a d f), mem_sep dP]
    constructor
    · rintro ⟨⟨_, v, hv⟩, he⟩
      rw [he, hv.recVal_eq wf loc]
      exact hv
    · intro h
      have ht : t ∈ a := by
        obtain ⟨u, hu, htu⟩ := h
        exact (hu t y htu).1
      exact ⟨⟨ht, y, h⟩, (h.recVal_eq wf loc).symm⟩
  have hg : PartialSol a R F g := PartialSol.join wf loc hj
  refine wf.induction P dP ?_ x hx
  intro t ht ih
  by_cases hp : P t
  · exact hp
  refine ⟨F t g, hg.extend loc ht ?_ ?_⟩
  · exact fun y hy => hp ⟨y, (hj t y).mp hy⟩
  · intro y hy hr
    obtain ⟨z, hz⟩ := ih y hy hr
    exact ⟨z, (hj y z).mpr hz⟩

theorem WFOn.op_recGraph_iff (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (x y : V) :
    op x y ∈ recGraph a R F ↔ SolVal a R F x y := by
  unfold recGraph
  rw [op_mem_graph (defRecVal a d f)]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨v, hv⟩ := wf.solVal_exists d f loc hx
    rw [he, hv.recVal_eq wf loc]
    exact hv
  · intro h
    refine ⟨?_, (h.recVal_eq wf loc).symm⟩
    obtain ⟨u, hu, hx⟩ := h
    exact (hu x y hx).1

theorem WFOn.partial_recGraph (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) : PartialSol a R F (recGraph a R F) :=
  PartialSol.join wf loc (wf.op_recGraph_iff d f loc)

theorem WFOn.rec_eq (wf : WFOn a R) (d : D₂ R) (f : T₂ F)
    (loc : PredLocal a R F) (hx : x ∈ a) :
    app (recGraph a R F) x = F x (recGraph a R F) := by
  have hxg : op x (recVal a R F x) ∈ recGraph a R F :=
    (op_mem_graph (defRecVal a d f)).mpr ⟨hx, rfl⟩
  exact (app_recGraph d f hx).trans ((wf.partial_recGraph d f loc x _ hxg).2.2)

end

end Bk
