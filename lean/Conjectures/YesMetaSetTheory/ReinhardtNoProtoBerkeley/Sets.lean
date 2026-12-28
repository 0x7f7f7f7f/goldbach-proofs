import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Def

namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {a b x y z : V}

theorem ext (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := ZF.extensionality h
theorem foundation (h : x ≠ ∅) : ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x := ZF.regular h
@[simp] theorem not_mem_empty (x : V) : x ∉ (∅ : V) := ZF.empty_ax x
theorem exists_mem (h : x ≠ ∅) : ∃ y, y ∈ x := by
  obtain ⟨y, hy, _⟩ := foundation h
  exact ⟨y, hy⟩

def up (x y : V) : V := Classical.choose (ZF.pairing x y)
def un (x : V) : V := Classical.choose (ZF.union_ax x)
def pow (x : V) : V := Classical.choose (ZF.power x)
def op (x y : V) := up (up x x) (up x y)

theorem mem_up : z ∈ up x y ↔ z = x ∨ z = y := Classical.choose_spec (ZF.pairing x y) z
theorem mem_un : z ∈ un x ↔ ∃ y, y ∈ x ∧ z ∈ y := Classical.choose_spec (ZF.union_ax x) z
theorem mem_pow : z ∈ pow x ↔ z ⊆ x := Classical.choose_spec (ZF.power x) z

theorem elem_iff {p : V → Prop} (h : ∀ z, z ∈ x ↔ p z) :
    (∀ z, z ∈ y ↔ p z) ↔ y = x := by
  constructor
  · exact fun g => ext fun z => (g z).trans (h z).symm
  · exact fun e => e.symm ▸ h

section
variable {Γ : Ctx V} {u v : Γ.I → V}
theorem up_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => up (u i) (v i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ z = u i ∨ z = v i) ?_ ?_
  · exact (DP.all (DP.iff (DP.mem DT.last (DT.old DT.last)) (DP.or (DP.eq DT.last (DT.old (DT.old hu))) (DP.eq DT.last (DT.old (DT.old hv))))))
  · exact fun _ _ => elem_iff fun _ => mem_up
theorem un_df (hu : DT Γ u) : DT Γ (fun i => un (u i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ ∃ y, y ∈ u i ∧ z ∈ y) ?_ ?_
  · exact (DP.all (DP.iff (DP.mem DT.last (DT.old DT.last)) (DP.ex (DP.and (DP.mem DT.last (DT.old (DT.old (DT.old hu)))) (DP.mem (DT.old DT.last) DT.last)))))
  · exact fun _ _ => elem_iff fun _ => mem_un
theorem pow_df (hu : DT Γ u) : DT Γ (fun i => pow (u i)) := by
  refine DT.unique (p := fun i w => ∀ z, z ∈ w ↔ z ⊆ u i) ?_ ?_
  · exact (DP.all (DP.iff (DP.mem DT.last (DT.old DT.last)) (DT.sub DT.last (DT.old (DT.old hu)))))
  · exact fun _ _ => elem_iff fun _ => mem_pow
theorem op_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => op (u i) (v i)) :=
  up_df (up_df hu hu) (up_df hu hv)
end

def ifSet (p : Prop) (u v : V) : V :=
  @ite V p (Classical.propDecidable p) u v
omit [ZF V] in
theorem ifSet_pos {p : Prop} (hp : p) : ifSet p x y = x := ite_eq_left hp
omit [ZF V] in
theorem ifSet_neg {p : Prop} (hp : ¬p) : ifSet p x y = y := ite_eq_right hp
theorem ifSet_df {Γ : Ctx V} {p : Γ.I → Prop} {u v : Γ.I → V}
    (hp : DP Γ p) (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => ifSet (p i) (u i) (v i)) := by
  refine DT.unique (p := fun i w => (p i ∧ w = u i) ∨ (¬ p i ∧ w = v i)) ?_ ?_
  · exact (DP.or (DP.and (DP.old hp) (DP.eq DT.last (DT.old hu))) (DP.and (DP.neg (DP.old hp)) (DP.eq DT.last (DT.old hv))))
  · intro i w
    by_cases h : p i
    · simp [ifSet, h]
    · simp [ifSet, h]

def desc (p : V → Prop) : V := by
  classical
  exact if h : ∃ x : V, ∀ y : V, p y ↔ y = x then Classical.choose h else ∅

theorem desc_eq {p : V → Prop} (h : p x) (u : ∀ y, p y → y = x) : desc p = x := by
  have a : ∃ v, ∀ y, p y ↔ y = v := ⟨x, fun y => ⟨u y, fun e => e.symm ▸ h⟩⟩
  unfold desc
  rw [dite_eq_left a]
  exact ((Classical.choose_spec a x).mp h).symm

theorem DP.skip {Γ : Ctx V} {p : Γ.more.I → Prop} (h : DP Γ.more p) :
    DP Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

theorem desc_df {Γ : Ctx V} {p : Γ.I → V → Prop}
    (hp : DP Γ.more (fun i => p i.1 i.2)) :
    DT Γ (fun i => desc (p i)) := by
  let E := fun i w => ∀ z, p i z ↔ z = w
  have hE : DP Γ.more (fun i => E i.1 i.2) :=
    DP.all (p := fun i : Γ.more.I => fun z => p i.1 z ↔ z = i.2)
      (hp.skip.iff (.eq .last DT.last.old))
  have hEx : DP Γ (fun i => ∃ z, E i z) := DP.ex (p := E) hE
  refine DT.unique (p := fun i w => E i w ∨ (¬(∃ z, E i z) ∧ w = ∅)) ?_ ?_
  · exact hE.or (hEx.old.neg.and (.eq .last (.par ∅)))
  · intro i w
    by_cases h : ∃ z, E i z
    · obtain ⟨z,hz⟩ := h
      have u : desc (p i) = z := desc_eq ((hz z).mpr rfl) fun y => (hz y).mp
      rw [u]
      exact ⟨fun a => a.elim (fun hw => (hz w).mp ((hw w).mpr rfl))
        (fun l => (l.1 ⟨z,hz⟩).elim), fun e => Or.inl (e.symm ▸ hz)⟩
    · unfold E at *
      rw [desc, dite_eq_right h]
      exact ⟨fun a => a.elim (fun e => (h ⟨w,e⟩).elim) And.right, fun e => .inr ⟨h,e⟩⟩

def sep (a : V) (p : V → Prop) := desc fun b : V => ∀ z, z ∈ b ↔ z ∈ a ∧ p z
def repl (a : V) (f : V → V) := desc fun b : V => ∀ z, z ∈ b ↔ ∃ x, x ∈ a ∧ z = f x
def app (g x : V) := desc fun y : V => op x y ∈ g
def graph (a : V) (f : V → V) := repl a (fun x => op x (f x))
def cap (a b : V) := sep a (fun z => z ∈ b)
def diff (a b : V) := sep a (fun z => z ∉ b)

theorem mem_sep {p : V → Prop} (d : D₁ p) : z ∈ sep a p ↔ z ∈ a ∧ p z := by
  obtain ⟨b,h⟩ := ZF.separate a p d
  rw [sep,desc_eq h (fun _ => (elem_iff h).mp)]
  exact h z

theorem mem_repl {f : V → V} (d : T₁ f) : z ∈ repl a f ↔ ∃ x, x ∈ a ∧ z = f x := by
  obtain ⟨b,h⟩ := ZF.replace a f d
  rw [repl,desc_eq h (fun _ => (elem_iff h).mp)]
  exact h z

theorem mem_cap : z ∈ cap a b ↔ z ∈ a ∧ z ∈ b := mem_sep (by exact (fun {Γ} {x} a => DP.mem a (DT.par b)))
theorem mem_diff : z ∈ diff a b ↔ z ∈ a ∧ z ∉ b := mem_sep (by exact (fun {Γ} {x} a => DP.neg (DP.mem a (DT.par b))))

theorem DT.skip {Γ : Ctx V} {p : Γ.more.I → V} (h : DT Γ.more p) :
    DT Γ.more.more (fun i => p (i.1.1, i.2)) := by
  apply h.move (f := fun i : Γ.more.more.I => (i.1.1, i.2))
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,Or.inr ⟨_,hx,rfl⟩,rfl⟩

section
variable {Γ : Ctx V} {u v : Γ.I → V}
theorem sep_df {p : Γ.I → V → Prop} (hu : DT Γ u)
    (hp : DP Γ.more (fun i => p i.1 i.2)) : DT Γ (fun i => sep (u i) (p i)) := by
  unfold sep
  apply desc_df
  apply DP.all
  exact DP.iff (.mem .last DT.last.old) (.and (.mem .last hu.old.old) hp.skip)

theorem repl_df {f : Γ.I → V → V} (hu : DT Γ u)
    (hf : DT Γ.more (fun i => f i.1 i.2)) : DT Γ (fun i => repl (u i) (f i)) := by
  unfold repl
  apply desc_df
  apply DP.all
  apply DP.iff
  · exact (DP.mem DT.last (DT.old DT.last))
  · apply DP.ex
    exact .and (.mem .last hu.old.old.old) (.eq DT.last.old hf.skip.skip)

theorem app_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => app (u i) (v i)) := by
  unfold app
  exact (desc_df (DP.mem (op_df (DT.old hv) DT.last) (DT.old hu)))
theorem graph_df {f : Γ.I → V → V} (hu : DT Γ u)
    (hf : DT Γ.more (fun i => f i.1 i.2)) : DT Γ (fun i => graph (u i) (f i)) := by
  unfold graph
  apply repl_df hu
  exact op_df DT.last hf

theorem cap_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => cap (u i) (v i)) := by
  unfold cap
  exact (sep_df hu (DP.mem DT.last (DT.old hv)))
theorem diff_df (hu : DT Γ u) (hv : DT Γ v) : DT Γ (fun i => diff (u i) (v i)) := by
  unfold diff
  exact (sep_df hu (DP.neg (DP.mem DT.last (DT.old hv))))
end

theorem op_inj {a b c d : V} (h : op a b = op c d) : a = c ∧ b = d := by
  have pick {u v s t : V} (e : up u v = up s t) : u = s ∨ u = t :=
    mem_up.mp (e ▸ (mem_up.mpr (Or.inl rfl) : u ∈ up u v))
  have pick' {u v s t : V} (e : up u v = up s t) : v = s ∨ v = t :=
    mem_up.mp (e ▸ (mem_up.mpr (Or.inr rfl) : v ∈ up u v))
  have ha : a = c := by
    rcases pick h with e|e
    · exact (pick e).elim id id
    · exact ((pick e.symm).elim id id).symm
  subst c
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    rcases pick' h with e|e
    · exact Or.inl ((pick' e).elim id id)
    · exact pick' e
  rcases hb with rfl|e
  · rcases pick' h.symm with e|e <;> exact ((pick' e).elim id id).symm
  · exact e

theorem op_inj_iff {a b c d : V} : op a b = op c d ↔ a = c ∧ b = d :=
  ⟨op_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem mem_graph {f : V → V} (d : T₁ f) :
    z ∈ graph a f ↔ ∃ x, x ∈ a ∧ z = op x (f x) :=
  mem_repl (f := fun x => op x (f x)) (by exact (fun {Γ} {x} a => op_df a (d a)))

theorem op_mem_graph {f : V → V} (d : T₁ f) :
    op x y ∈ graph a f ↔ x ∈ a ∧ y = f x := by
  rw [mem_graph d]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨rfl,rfl⟩ := op_inj h
    exact ⟨hz,rfl⟩
  · exact fun ⟨h,e⟩ => ⟨x,h,congrArg (op x) e⟩

theorem app_graph {f : V → V} (d : T₁ f) (hx : x ∈ a) :
    app (graph a f) x = f x := by
  unfold app
  exact desc_eq ((op_mem_graph d).mpr ⟨hx,rfl⟩)
    fun _ h => ((op_mem_graph d).mp h).2

def IsFun (g a b : V) : Prop :=
  g = graph a (app g) ∧ ∀ x, x ∈ a → app g x ∈ b

theorem IsFun_df {Γ : Ctx V} {g a b : Γ.I → V}
    (hg : DT Γ g) (ha : DT Γ a) (hb : DT Γ b) :
    DP Γ (fun i => IsFun (g i) (a i) (b i)) := by
  unfold IsFun
  exact (DP.and (DP.eq hg (graph_df ha (app_df (DT.old hg) DT.last))) (DP.all (DP.imp (DP.mem DT.last (DT.old ha)) (DP.mem (app_df (DT.old hg) DT.last) (DT.old hb)))))

variable {g : V}
theorem IsFun.app (hf : IsFun g a b) (hx : x ∈ a) : app g x ∈ b := hf.2 x hx

theorem IsFun.mem (hf : IsFun g a b) : z ∈ g ↔ ∃ x, x ∈ a ∧ z = op x (Bk.app g x) :=
  Iff.trans (show z ∈ g ↔ z ∈ graph a (Bk.app g) by exact iff_of_eq (congrArg (fun f => z ∈ f) hf.1))
    (mem_graph (by exact (fun {Γ} {x} a => app_df (DT.par g) a)))

theorem IsFun.op_mem (hf : IsFun g a b) : op x y ∈ g ↔ x ∈ a ∧ y = Bk.app g x :=
  Iff.trans (iff_of_eq (congrArg (fun f => op x y ∈ f) hf.1)) (op_mem_graph (by exact (fun {Γ} {x} a => app_df (DT.par g) a)))

theorem IsFun.ext {g' b' : V} (h : IsFun g a b) (h' : IsFun g' a b')
    (e : ∀ x, x ∈ a → Bk.app g x = Bk.app g' x) : g = g' := by
  apply Bk.ext
  intro z
  rw [h.mem,h'.mem]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,he.trans (congrArg (op u) (e u hu))⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,he.trans (congrArg (op u) (e u hu).symm)⟩

theorem isFun_graph {f : V → V} (d : T₁ f) (h : ∀ x, x ∈ a → f x ∈ b) :
    IsFun (graph a f) a b := by
  constructor
  · apply ext
    intro z
    rw [mem_graph d,mem_graph (by exact (fun {Γ} {x} a_1 => app_df (DT.par (graph a f)) a_1))]
    constructor <;> rintro ⟨x,hx,he⟩ <;>
      exact ⟨x,hx,by simpa only [app_graph d hx] using he⟩
  · intro x hx
    rw [app_graph d hx]
    exact h x hx

def bin (a b : V) := un (up a b)
theorem mem_bin : z ∈ bin a b ↔ z ∈ a ∨ z ∈ b := by
  simp only [bin,mem_un,mem_up]
  constructor
  · rintro ⟨y,(rfl|rfl),hy⟩
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩

theorem bin_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => bin (u i) (v i)) := un_df (up_df hu hv)

theorem op_mem_pow (h : x ∈ a) (k : y ∈ a) : op x y ∈ pow (pow a) := by
  apply mem_pow.mpr
  intro w hw
  rcases mem_up.mp hw with rfl|rfl
  · apply mem_pow.mpr
    intro z hz
    rcases mem_up.mp hz with rfl|rfl <;> exact h
  · apply mem_pow.mpr
    intro z hz
    rcases mem_up.mp hz with rfl|rfl
    · exact h
    · exact k

def funcs (a b : V) := sep (pow (pow (pow (bin a b)))) (fun f => IsFun f a b)

theorem funcs_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DT Γ (fun i => funcs (u i) (v i)) := by
  unfold funcs
  exact (sep_df (pow_df (pow_df (pow_df (bin_df hu hv)))) (IsFun_df DT.last (DT.old hu) (DT.old hv)))

theorem mem_funcs : g ∈ funcs a b ↔ IsFun g a b := by
  unfold funcs
  rw [mem_sep (by exact (fun {Γ} {x} a_1 => IsFun_df a_1 (DT.par a) (DT.par b)))]
  refine ⟨And.right, fun hg => ⟨mem_pow.mpr ?_, hg⟩⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hg.mem.mp hz
  exact op_mem_pow (mem_bin.mpr (Or.inl hu)) (mem_bin.mpr (Or.inr (hg.app hu)))

end
end Bk
