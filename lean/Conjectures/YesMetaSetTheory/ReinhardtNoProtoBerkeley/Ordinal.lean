import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Sets

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

def TransSet (x : V) : Prop := ∀ y, y ∈ x → y ⊆ x

def Ord (x : V) : Prop := TransSet x ∧ ∀ y, y ∈ x → TransSet y

def succ (x : V) : V := un (up x (up x x))

def WFOn (a : V) (R : V → V → Prop) : Prop :=
  ∀ s : V, s ⊆ a → s ≠ ∅ → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → ¬ R y x

variable {x y z a b h : V}

theorem mem_succ : y ∈ succ x ↔ y ∈ x ∨ y = x := by
  constructor
  · intro hy
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    rcases mem_up.mp hw with hw | hw
    · subst w; exact Or.inl hyw
    · subst w; exact Or.inr ((mem_up.mp hyw).elim id id)
  · rintro (hy | rfl)
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inl rfl), hy⟩
    · exact mem_un.mpr ⟨_, mem_up.mpr (Or.inr rfl), mem_up.mpr (Or.inl rfl)⟩

theorem self_mem_succ (a : V) : a ∈ succ a :=
  mem_succ.mpr (Or.inr rfl)

theorem neEmpty_of_mem (hx : x ∈ a) : a ≠ ∅ := by
  intro ha
  rw [ha] at hx
  exact not_mem_empty x hx

theorem mem_not_self (a : V) : a ∉ a := by
  intro h
  have ha : a ∈ up a a := mem_up.mpr (Or.inl rfl)
  obtain ⟨x, hx, hm⟩ := foundation (neEmpty_of_mem ha)
  have : x = a := (mem_up.mp hx).elim id id
  subst x
  exact hm a h ha

theorem mem_asymm (hxy : x ∈ y) : y ∉ x := by
  intro hyx
  have hx : x ∈ up x y := mem_up.mpr (Or.inl rfl)
  have hy : y ∈ up x y := mem_up.mpr (Or.inr rfl)
  obtain ⟨a, ha, hm⟩ := foundation (neEmpty_of_mem hx)
  rcases mem_up.mp ha with ha | ha
  · subst a; exact hm y hyx hy
  · subst a; exact hm x hxy hx

theorem mem_wfOn (a : V) : WFOn a (fun x y => x ∈ y) := by
  intro s _ hs
  obtain ⟨x, hx, hm⟩ := foundation hs
  exact ⟨x, hx, fun y hy hyx => hm y hyx hy⟩

theorem Ord.trans (ho : Ord x) : TransSet x := ho.1

theorem Ord.mem (ho : Ord x) (hy : y ∈ x) : Ord y := by
  exact ⟨ho.2 y hy, fun z hz => ho.2 z (ho.1 y hy z hz)⟩

theorem Ord.mem_trans (ho : Ord x) (hy : y ∈ x) (hz : z ∈ y) : z ∈ x :=
  ho.1 y hy z hz

theorem Ord.mem_subset (ho : Ord x) (hy : y ∈ x) : y ⊆ x :=
  ho.1 y hy

theorem ord_empty : Ord (∅ : V) := by
  exact ⟨fun y hy => False.elim (not_mem_empty y hy),
         fun y hy => False.elim (not_mem_empty y hy)⟩

theorem Ord.succ (ho : Ord x) : Ord (Bk.succ x) := by
  constructor
  · intro y hy z hz
    apply mem_succ.mpr
    rcases mem_succ.mp hy with hy | rfl
    · exact Or.inl (ho.mem_trans hy hz)
    · exact Or.inl hz
  · intro y hy
    rcases mem_succ.mp hy with hy | rfl
    · exact ho.2 y hy
    · exact ho.1

theorem ord_un_of_ord_members (ho : ∀ y, y ∈ a → Ord y) : Ord (un a) := by
  constructor
  · intro y hy z hz
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    exact mem_un.mpr ⟨w, hw, (ho w hw).mem_trans hyw hz⟩
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_un.mp hy
    exact (ho w hw).2 y hyw

theorem Ord.un (ho : Ord x) : Ord (Bk.un x) :=
  ord_un_of_ord_members (fun _ hy => ho.mem hy)

theorem Ord.un_succ (ho : Ord x) : Bk.un (Bk.succ x) = x := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    rcases mem_succ.mp hy with hy | rfl
    · exact ho.mem_trans hy hzy
    · exact hzy
  · intro hz
    exact mem_un.mpr ⟨x, self_mem_succ x, hz⟩

theorem WFOn.induction {R : V → V → Prop} (wf : WFOn a R)
    (p : V → Prop) (dp : D₁ p)
    (step : ∀ x, x ∈ a → (∀ y, y ∈ a → R y x → p y) → p x) :
    ∀ x, x ∈ a → p x := by
  classical
  intro z hz
  apply Classical.byContradiction
  intro hb
  have dn : D₁ (fun x => ¬ p x) := fun dx => DP.neg (dp dx)
  have hne : sep a (fun x => ¬ p x) ≠ ∅ :=
    neEmpty_of_mem ((mem_sep dn).mpr ⟨hz, hb⟩)
  obtain ⟨x, hx, hmin⟩ :=
    wf _ (fun _ hy => ((mem_sep dn).mp hy).1) hne
  obtain ⟨hxa, hbad⟩ := (mem_sep dn).mp hx
  apply hbad
  apply step x hxa
  intro y hy hr
  apply Classical.byContradiction
  intro hny
  exact hmin y ((mem_sep dn).mpr ⟨hy, hny⟩) hr

theorem Ord.induction (ho : Ord h) (p : V → Prop) (dp : D₁ p)
    (step : ∀ x, x ∈ h → (∀ y, y ∈ x → p y) → p x) :
    ∀ x, x ∈ h → p x :=
  (mem_wfOn h).induction p dp
    (fun x hx ih => step x hx (fun y hy => ih y (ho.mem_trans hx hy) hy))

private theorem ord_comp_step (hx : Ord x) (hy : Ord y)
    (ihx : ∀ u, u ∈ x → u ∈ y ∨ u = y ∨ y ∈ u)
    (ihy : ∀ v, v ∈ y → x ∈ v ∨ x = v ∨ v ∈ x) :
    x ∈ y ∨ x = y ∨ y ∈ x := by
  classical
  by_cases hxy : x ∈ y
  · exact Or.inl hxy
  by_cases hyx : y ∈ x
  · exact Or.inr (Or.inr hyx)
  refine Or.inr (Or.inl (ext ?_))
  intro z
  constructor
  · intro hz
    rcases ihx z hz with h | h | h
    · exact h
    · subst z; exact False.elim (hyx hz)
    · exact False.elim (hyx (hx.mem_trans hz h))
  · intro hz
    rcases ihy z hz with h | h | h
    · exact False.elim (hxy (hy.mem_trans hz h))
    · subst z; exact False.elim (hxy hz)
    · exact h

theorem WFOn.of_measure (a : V) (R : V → V → Prop) (f : V → V)
    (df : T₁ f) (_ho : ∀ x, x ∈ a → Ord (f x))
    (hl : ∀ x, x ∈ a → ∀ y, y ∈ a → R x y → f x ∈ f y) : WFOn a R := by
  intro s hs hn
  obtain ⟨x, hx⟩ := exists_mem hn
  have hf : f x ∈ repl s f := (mem_repl df).mpr ⟨x, hx, rfl⟩
  obtain ⟨m, hm, hmin⟩ := foundation (neEmpty_of_mem hf)
  obtain ⟨y, hy, rfl⟩ := (mem_repl df).mp hm
  exact ⟨y, hy, fun z hz hzy => hmin (f z)
    (hl z (hs z hz) y (hs y hy) hzy) ((mem_repl df).mpr ⟨z, hz, rfl⟩)⟩

theorem WFOn.sub {R S : V → V → Prop} (wf : WFOn a R)
    (hba : b ⊆ a) (hsub : ∀ x, x ∈ b → ∀ y, y ∈ b → S x y → R x y) :
    WFOn b S := by
  intro s hs hn
  obtain ⟨x, hx, hm⟩ := wf s (fun z hz => hba z (hs z hz)) hn
  exact ⟨x, hx, fun y hy h => hm y hy (hsub y (hs y hy) x (hs x hx) h)⟩

theorem defTransSet : D₁ (TransSet (V := V)) := by
  intro Γ x dx
  exact DP.all (p := fun i y => y ∈ x i → y ⊆ x i)
    (.imp (.mem .last dx.old) (DT.last.sub dx.old))

theorem defOrd : D₁ (Ord (V := V)) := by
  intro Γ x dx
  exact .and (defTransSet dx)
    (DP.all (p := fun i y => y ∈ x i → TransSet y)
      (.imp (.mem .last dx.old) (defTransSet .last)))

theorem defWFOn {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.2 i.1.2)) :
    DP Γ (fun i => WFOn (A i) (S i)) := by
  apply DP.all
  apply DP.imp (DT.last.sub da.old)
  apply DP.imp (DT.last.ne (.par ∅))
  apply DP.ex
  apply DP.and (.mem .last DT.last.old)
  apply DP.all
  apply DP.imp (.mem .last DT.last.old.old)
  apply DP.neg
  exact ds.move (Δ := Γ.more.more.more) (f := fun i => ((i.1.1.1, i.1.2), i.2))
    (Weaken.more (Weaken.more (Γ := Γ) (Δ := Γ.more) (f := Prod.fst)
      (fun x h => .inr ⟨x,h,rfl⟩)))

theorem defWFOn_fixed {S : V → V → Prop} (ds : D₂ S) :
    D₁ (fun a => WFOn a S) := by
  intro Γ A da
  exact defWFOn (S := fun _ => S) da (ds .last DT.last.old)

private theorem ord_comp_def (y : V) :
    D₁ (fun x => ∀ v, v ∈ Bk.succ y → x ∈ v ∨ x = v ∨ v ∈ x) := by
  intro Γ x dx
  apply DP.all
  exact .imp (.mem .last (.par _))
    (.or (.mem dx.old .last) (.or (.eq dx.old .last) (.mem .last dx.old)))

theorem Ord.trichotomy (hx : Ord x) (hy : Ord y) : x ∈ y ∨ x = y ∨ y ∈ x := by
  refine hx.succ.induction (fun u => ∀ v, v ∈ Bk.succ y → u ∈ v ∨ u = v ∨ v ∈ u)
    (ord_comp_def y) ?_ x (self_mem_succ x) y (self_mem_succ y)
  intro a ha iha
  have da : D₁ (fun v => a ∈ v ∨ a = v ∨ v ∈ a) := by
    intro Γ v dv
    exact .or (.mem (.par _) dv) (.or (.eq (.par _) dv) (.mem dv (.par _)))
  apply hy.succ.induction (fun v => a ∈ v ∨ a = v ∨ v ∈ a) da
  intro b hb ihb
  exact ord_comp_step (hx.succ.mem ha) (hy.succ.mem hb)
    (fun u hu => iha u hu b hb) ihb

theorem Ord.subset_iff (hx : Ord x) (hy : Ord y) :
    x ⊆ y ↔ x ∈ y ∨ x = y := by
  constructor
  · intro hxy
    rcases hx.trichotomy hy with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (mem_not_self y (hxy y h))
  · rintro (h | rfl)
    · exact hy.mem_subset h
    · exact fun _ hz => hz

theorem Ord.of_not_mem (hx : Ord x) (hy : Ord y) (hn : y ∉ x) : x ⊆ y := by
  apply (hx.subset_iff hy).mpr
  rcases hx.trichotomy hy with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hn h)

theorem Ord.succ_mem_of_mem (hx : Ord x) (hy : Ord y) (hxy : x ∈ y) :
    Bk.succ x ∈ Bk.succ y := by
  apply mem_succ.mpr
  apply (hx.succ.subset_iff hy).mp
  intro z hz
  rcases mem_succ.mp hz with h | rfl
  · exact hy.mem_trans hxy h
  · exact hxy

theorem TransSet_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DP Γ (fun i => TransSet (u i)) := defTransSet du

theorem Ord_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DP Γ (fun i => Ord (u i)) := defOrd du

theorem WFOn_df {Γ : Ctx V} {A : Γ.I → V} {S : Γ.I → V → V → Prop}
    (da : DT Γ A)
    (ds : DP Γ.more.more (fun i => S i.1.1 i.1.2 i.2)) :
    DP Γ (fun i => WFOn (A i) (S i)) := by
  apply defWFOn da
  apply ds.move (Δ := Γ.more.more) (f := fun i => ((i.1.1, i.2), i.1.2))
  rintro _ (rfl | ⟨w, hw, rfl⟩)
  · exact .inr ⟨Prod.snd, .inl rfl, rfl⟩
  · rcases hw with rfl | ⟨z, hz, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, .inr ⟨z, hz, rfl⟩, rfl⟩

theorem Ord.subset_mem (ho : Ord x) (hz : Ord z) (hyx : y ∈ x)
    (hzy : z ⊆ y) : z ∈ x := by
  rcases (hz.subset_iff (ho.mem hyx)).mp hzy with h | rfl
  · exact ho.mem_trans hyx h
  · exact hyx

theorem Ord.mem_of_subset_ne (hx : Ord x) (hy : Ord y)
    (hxy : x ⊆ y) (hne : x ≠ y) : x ∈ y :=
  ((hx.subset_iff hy).mp hxy).resolve_right hne

theorem Ord.succ_inj (hx : Ord x) (hy : Ord y) (he : Bk.succ x = Bk.succ y) : x = y := by
  rw [← hx.un_succ, he, hy.un_succ]

theorem Ord.minimal {s : V} (ho : Ord h) (hs : s ⊆ h) (hn : s ≠ ∅) :
    ∃ x, x ∈ s ∧ ∀ y, y ∈ s → x ⊆ y := by
  obtain ⟨x, hx, hm⟩ := foundation hn
  exact ⟨x, hx, fun y hy => (ho.mem (hs x hx)).of_not_mem
    (ho.mem (hs y hy)) (fun h => hm y h hy)⟩

theorem succ_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => succ (u i)) :=
  un_df (up_df du (up_df du du))

theorem defSucc : T₁ (succ (V := V)) := by exact (fun {Γ} {x} a => succ_df a)

end

end Bk
