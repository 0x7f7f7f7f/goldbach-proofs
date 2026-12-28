import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Recursion

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def InductiveSet (a : V) : Prop :=
  (∅ : V) ∈ a ∧ ∀ n, n ∈ a → succ n ∈ a

def LeastInductive (a : V) : Prop :=
  InductiveSet a ∧ ∀ b, InductiveSet b → a ⊆ b

theorem InductiveSet_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DP Γ (fun i => InductiveSet (a i)) := by
  unfold InductiveSet
  exact (DP.and (DP.mem (DT.par ∅) da) (DP.all (DP.imp (DP.mem DT.last (DT.old da)) (DP.mem (succ_df DT.last) (DT.old da)))))

theorem LeastInductive_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DP Γ (fun i => LeastInductive (a i)) := by
  unfold LeastInductive
  exact (DP.and (InductiveSet_df da) (DP.all (DP.imp (InductiveSet_df DT.last) (DT.sub (DT.old da) DT.last))))

def omega (V : Type) [ZF V] : V := desc LeastInductive

private theorem exists_least_inductive (V : Type) [ZF V] :
    ∃ w : V, LeastInductive w := by
  obtain ⟨a, hz, hs⟩ := ZF.infinity (V := V)
  have ha : InductiveSet a := by
    refine ⟨hz, ?_⟩
    intro n hn
    obtain ⟨y, hy, hmem⟩ := hs n hn
    have e : y = succ n := ext (fun z => (hmem z).trans mem_succ.symm)
    exact e ▸ hy
  let P := fun n : V => ∀ b : V, InductiveSet b → n ∈ b
  have dp : D₁ P := by unfold P; exact (fun {Γ} {x} a => DP.all (DP.imp (InductiveSet_df DT.last) (DP.mem (DT.old a) DT.last)))
  refine ⟨sep a P, ⟨?_, ?_⟩, ?_⟩
  · exact (mem_sep dp).mpr ⟨ha.1, fun b hb => hb.1⟩
  · intro n hn
    obtain ⟨h, hp⟩ := (mem_sep dp).mp hn
    exact (mem_sep dp).mpr ⟨ha.2 n h, fun b hb => hb.2 n (hp b hb)⟩
  · intro b hb n hn
    exact ((mem_sep dp).mp hn).2 b hb

theorem LeastInductive.unique {a b : V} (ha : LeastInductive a)
    (hb : LeastInductive b) : a = b :=
  ext fun z => ⟨ha.2 b hb.1 z, hb.2 a ha.1 z⟩

theorem omega_least (V : Type) [ZF V] : LeastInductive (omega V) := by
  obtain ⟨w, hw⟩ := exists_least_inductive V
  unfold omega
  rw [desc_eq hw (fun _ h => h.unique hw)]
  exact hw

theorem omega_eq_iff {a : V} : a = omega V ↔ LeastInductive a :=
  ⟨fun e => e.symm ▸ omega_least V, fun h => h.unique (omega_least V)⟩

theorem empty_mem_omega : (∅ : V) ∈ omega V := (omega_least V).1.1

theorem succ_mem_omega {n : V} (hn : n ∈ omega V) : succ n ∈ omega V :=
  (omega_least V).1.2 n hn

theorem omega_subset {a : V} (ha : InductiveSet a) : omega V ⊆ a :=
  (omega_least V).2 a ha

theorem omega_induction (p : V → Prop) (dp : D₁ p)
    (h0 : p ∅) (hs : ∀ n, n ∈ omega V → p n → p (succ n)) :
    ∀ n, n ∈ omega V → p n := by
  have ha : InductiveSet (sep (omega V) p) := by
    refine ⟨(mem_sep dp).mpr ⟨empty_mem_omega,h0⟩, ?_⟩
    intro n hn
    obtain ⟨hm, hp⟩ := (mem_sep dp).mp hn
    exact (mem_sep dp).mpr ⟨succ_mem_omega hm, hs n hm hp⟩
  exact fun n hn => ((mem_sep dp).mp (omega_subset ha n hn)).2

theorem ord_of_mem_omega {n : V} (hn : n ∈ omega V) : Ord n :=
  omega_induction (fun m => Ord m) (by exact (fun {Γ} {x} a => Ord_df a)) ord_empty (fun _ _ h => h.succ) n hn

theorem ord_omega : Ord (omega V) := by
  constructor
  · apply omega_induction (fun n => n ⊆ omega V) (by exact (fun {Γ} {x} a => DT.sub a (DT.par (omega V))))
    · intro z hz
      exact False.elim (not_mem_empty z hz)
    · intro n hn ih z hz
      exact (mem_succ.mp hz).elim (ih z) (fun e => e.symm ▸ hn)
  · exact fun _ hn => (ord_of_mem_omega hn).1

theorem omega_zero_or_succ {n : V} (hn : n ∈ omega V) :
    n = ∅ ∨ ∃ k, k ∈ omega V ∧ n = succ k :=
  omega_induction (fun m => m = ∅ ∨ ∃ k, k ∈ omega V ∧ m = succ k)
    (by exact (fun {Γ} {x} a => DP.or (DP.eq a (DT.par ∅)) (DP.ex (DP.and (DP.mem DT.last (DT.par (omega V))) (DP.eq (DT.old a) (succ_df DT.last)))))) (.inl rfl) (fun m hm _ => .inr ⟨m,hm,rfl⟩) n hn

theorem omega_fixed {p : V → V} (dp : T₁ p) (h0 : p ∅ = ∅)
    (hs : ∀ n, n ∈ omega V → p (succ n) = succ (p n)) :
    ∀ n, n ∈ omega V → p n = n :=
  omega_induction (fun m => p m = m) (by exact (fun {Γ} {x} a => DP.eq (dp a) a)) h0
    (fun n hn ih => (hs n hn).trans (congrArg succ ih))

theorem DT.instantiate {Γ : Ctx V} {f : Γ.I → V → V} {x : Γ.I → V}
    (df : DT Γ.more (fun i => f i.1 i.2)) (dx : DT Γ x) :
    DT Γ (fun i => f i (x i)) := by
  refine DT.unique (p := fun i y => ∃ z, z = x i ∧ y = f i z) ?_ ?_
  · apply DP.ex
    exact .and (.eq .last dx.old.old) (.eq DT.last.old df.skip)
  · intro i y
    exact ⟨by rintro ⟨z, rfl, h⟩; exact h, fun h => ⟨x i,rfl,h⟩⟩

def omegaStep (x : V) (f : V → V) (n g : V) : V :=
  ifSet (n = ∅) x (f (app g (un n)))

def omegaRec (x : V) (f : V → V) : V :=
  recGraph (omega V) (fun u v => u ∈ v) (omegaStep x f)

theorem omegaStep_df {Γ : Ctx V} {X N G : Γ.I → V} {F : Γ.I → V → V}
    (dx : DT Γ X) (df : DT Γ.more (fun i => F i.1 i.2))
    (dn : DT Γ N) (dg : DT Γ G) :
    DT Γ (fun i => omegaStep (X i) (F i) (N i) (G i)) :=
  ifSet_df (.eq dn (.par ∅)) dx
    (DT.instantiate (f := F) df (app_df dg (un_df dn)))

theorem omegaRec_df {Γ : Ctx V} {X : Γ.I → V} {F : Γ.I → V → V}
    (dx : DT Γ X) (df : DT Γ.more (fun i => F i.1 i.2)) :
    DT Γ (fun i => omegaRec (X i) (F i)) := by
  unfold omegaRec
  apply recGraph_df
  · exact .par _
  · exact .mem DT.last.old .last
  · exact omegaStep_df (Γ := Γ.more.more) (F := fun i => F i.1.1)
      dx.old.old df.skip.skip DT.last.old .last

theorem omegaStep_local (x : V) (f : V → V) :
    PredLocal (omega V) (fun u v => u ∈ v) (omegaStep x f) := by
  intro n hn g k e
  unfold omegaStep
  rcases omega_zero_or_succ hn with h | ⟨m,hm,h⟩
  · subst n
    rw [ifSet_pos rfl, ifSet_pos rfl]
  · subst n
    rw [(ord_of_mem_omega hm).un_succ]
    have he : app g m = app k m := by
      unfold app
      exact congrArg desc (funext fun z => propext (e m hm (self_mem_succ m) z))
    rw [he]

variable {x n c : V} {f : V → V}

theorem defOmegaStep (x : V) (df : T₁ f) : T₂ (omegaStep x f) := by
  unfold omegaStep
  exact (fun {Γ} {x_1 y} a a_1 => ifSet_df (DP.eq a (DT.par ∅)) (DT.par x) (df (app_df a_1 (un_df a))))

theorem omegaRec_eq (df : T₁ f) (hn : n ∈ omega V) :
    app (omegaRec x f) n = omegaStep x f n (omegaRec x f) :=
  (mem_wfOn (omega V)).rec_eq (by exact (fun {Γ} {x y} a a_1 => DP.mem a a_1)) (defOmegaStep x df)
    (omegaStep_local x f) hn

theorem omegaRec_zero (df : T₁ f) : app (omegaRec x f) ∅ = x := by
  rw [omegaRec_eq df empty_mem_omega, omegaStep, ifSet_pos rfl]

theorem omegaRec_succ (df : T₁ f) (hn : n ∈ omega V) :
    app (omegaRec x f) (succ n) = f (app (omegaRec x f) n) := by
  rw [omegaRec_eq df (succ_mem_omega hn), omegaStep,
    ifSet_neg (neEmpty_of_mem (self_mem_succ n)), (ord_of_mem_omega hn).un_succ]

theorem omegaRec_closed (df : T₁ f) (hx : x ∈ c)
    (hstep : ∀ y, y ∈ c → f y ∈ c) :
    ∀ n, n ∈ omega V → app (omegaRec x f) n ∈ c := by
  apply omega_induction (fun n => app (omegaRec x f) n ∈ c) (by exact (fun {Γ} {x_1} a => DP.mem (app_df (DT.par (omegaRec x f)) a) (DT.par c)))
  · rw [omegaRec_zero df]; exact hx
  · intro n hn h
    rw [omegaRec_succ df hn]
    exact hstep _ h

theorem omegaRec_fun (df : T₁ f) (hx : x ∈ c)
    (hstep : ∀ y, y ∈ c → f y ∈ c) :
    IsFun (omegaRec x f) (omega V) c := by
  have d : D₂ (fun u v : V => u ∈ v) := by exact (fun {Γ} {x y} a a_1 => DP.mem a a_1)
  have dval : T₁ (recVal (omega V) (fun u v => u ∈ v) (omegaStep x f)) :=
    defRecVal _ d (defOmegaStep x df)
  apply isFun_graph dval
  intro n hn
  rw [← app_recGraph d (defOmegaStep x df) hn]
  exact omegaRec_closed df hx hstep n hn

theorem omegaRec_unique {g : V} (df : T₁ f) (hg : IsFun g (omega V) c)
    (h0 : app g ∅ = x)
    (hs : ∀ n, n ∈ omega V → app g (succ n) = f (app g n)) :
    g = omegaRec x f := by
  have d : D₂ (fun u v : V => u ∈ v) := by exact (fun {Γ} {x y} a a_1 => DP.mem a a_1)
  have dval : T₁ (recVal (omega V) (fun u v => u ∈ v) (omegaStep x f)) :=
    defRecVal _ d (defOmegaStep x df)
  have hv : ∀ n, n ∈ omega V → app g n = app (omegaRec x f) n := by
    apply omega_induction (fun n => app g n = app (omegaRec x f) n) (by exact (fun {Γ} {x_1} a => DP.eq (app_df (DT.par g) a) (app_df (DT.par (omegaRec x f)) a)))
    · rw [h0, omegaRec_zero df]
    · intro n hn ih
      rw [hs n hn, omegaRec_succ df hn, ih]
  apply ext
  intro u
  rw [hg.mem, omegaRec, recGraph, mem_graph dval]
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [he, hv n hn]
    exact congrArg (op n) (app_recGraph d (defOmegaStep x df) hn)
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [he, hv n hn]
    exact congrArg (op n) (app_recGraph d (defOmegaStep x df) hn).symm

end

end Bk
