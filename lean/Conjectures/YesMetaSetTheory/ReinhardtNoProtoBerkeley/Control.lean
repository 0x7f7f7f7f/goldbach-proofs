import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Embeddings

namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {j M e a b x y U : V}

theorem op_parts (h : TransSet M) (ho : op x y ∈ M) : x ∈ M ∧ y ∈ M :=
  up_parts h (up_parts h ho).2

theorem Fragment.op_map (s : Fragment M j) (h : TransSet M) (ho : op x y ∈ M) :
    app j (op x y) = op (app j x) (app j y) := by
  have hu := up_parts h ho
  exact (s.unordered ho).trans (by rw [s.unordered hu.1,s.unordered hu.2]; rfl)

theorem Fragment.op_fixed (s : Fragment M j) (h : TransSet M)
    (ho : op x y ∈ M) (he : app j (op x y) = op x y) :
    app j x = x ∧ app j y = y :=
  op_inj ((s.op_map h ho).symm.trans he)

theorem Fragment.maps (s : Fragment M j) (h : TransSet M)
    (ha : a ∈ M) (hx : x ∈ a) : app j x ∈ app j a :=
  (s.preserves (h a ha x hx) ha).mp hx

theorem Fragment.graph_eval {f g : V → V} (s : Fragment M j) (h : TransSet M)
    (hf : T₁ f) (hg : T₁ g) (ht : graph a f ∈ M)
    (he : app j (graph a f) = graph b g) (hx : x ∈ a) :
    app j (f x) = g (app j x) ∧ app j x ∈ b ∧ f x ∈ M := by
  have ho : op x (f x) ∈ graph a f := (op_mem_graph hf).mpr ⟨hx,rfl⟩
  have hoM := h _ ht _ ho
  have hi := s.maps h ht ho
  rw [he, s.op_map h hoM, op_mem_graph hg] at hi
  exact ⟨hi.2,hi.1,(op_parts h hoM).2⟩

def Control (P : V → Prop) : Prop :=
  ∃ a : V, ∀ {M j : V}, TransSet M → Fragment M j → a ∈ M → app j a = a → P j

variable {P Q : V → Prop}
theorem Control.imply (hp : Control P) (k : ∀ j, P j → Q j) : Control Q := by
  obtain ⟨a,h⟩ := hp
  exact ⟨a,fun {_ j} hM s ha he => k j (h hM s ha he)⟩

theorem Control.and (hp : Control P) (hq : Control Q) : Control (fun j => P j ∧ Q j) := by
  obtain ⟨a,fa⟩ := hp
  obtain ⟨b,fb⟩ := hq
  refine ⟨op a b,?_⟩
  intro M j h s hz he
  have hz' := op_parts h hz
  have he' := s.op_fixed h hz he
  exact ⟨fa h s hz'.1 he'.1,fb h s hz'.2 he'.2⟩

theorem control_fixed (a : V) : Control (fun j => app j a = a) :=
  ⟨a,fun _ _ _ h => h⟩

theorem control_closed (a : V) : Control (fun j => ∀ x, x ∈ a → app j x ∈ a) := by
  refine ⟨a,?_⟩
  intro M j h s ha he x hx
  exact he ▸ s.maps h ha hx

theorem control_mem (a : V) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ a → (x ∈ y ↔ app j x ∈ app j y)) := by
  refine ⟨a,?_⟩
  intro M j h s ha _ x hx y hy
  exact s.preserves (h _ ha _ hx) (h _ ha _ hy)

theorem control_eq (a : V) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ a → (x = y ↔ app j x = app j y)) := by
  refine ⟨a,?_⟩
  intro M j h s ha _ x hx y hy
  exact s.injective (h _ ha _ hx) (h _ ha _ hy)

theorem control_op1 (a : V) (f : V → V) (hf : T₁ f) :
    Control (fun j => ∀ x, x ∈ a → app j (f x) = f (app j x)) := by
  refine ⟨graph a f,?_⟩
  intro M j h s ht he x hx
  exact (s.graph_eval h hf hf ht he hx).1

theorem control_op2 (a b : V) (f : V → V → V) (hf : T₂ f) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b →
      app j (f x y) = f (app j x) (app j y)) := by
  let F := fun x => graph b (f x)
  have d : T₁ F := by unfold F; exact (fun {Γ} {x} a => graph_df (DT.par b) (hf (DT.old a) DT.last))
  refine ⟨graph a F,?_⟩
  intro M j h s ht he x hx y hy
  obtain ⟨ei,_,hi⟩ := s.graph_eval h d d ht he hx
  exact (s.graph_eval (f:=f x) (g:=f (app j x)) h (by exact (fun {Γ} {x_1} a => hf (DT.par x) a)) (by exact (fun {Γ} {x_1} a => hf (DT.par (app j x)) a)) hi ei hy).1

theorem control_op3 (a b c : V) (f : V → V → V → V) (hf : T₃ f) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b → ∀ z, z ∈ c →
      app j (f x y z) = f (app j x) (app j y) (app j z)) := by
  let F := fun x y => graph c (f x y)
  let G := fun x => graph b (F x)
  have d : T₁ G := by unfold G F; exact (fun {Γ} {x} a => graph_df (DT.par b) (graph_df (DT.par c) (hf (DT.old (DT.old a)) (DT.old DT.last) DT.last)))
  have d' : T₂ F := by unfold F; exact (fun {Γ} {x y} a a_1 => graph_df (DT.par c) (hf (DT.old a) (DT.old a_1) DT.last))
  refine ⟨graph a G,?_⟩
  intro M j h s ht he x hx y hy z hz
  obtain ⟨e₁,_,h₁⟩ := s.graph_eval h d d ht he hx
  obtain ⟨e₂,_,h₂⟩ := s.graph_eval (f:=F x) (g:=F (app j x)) h
    (fun hx => d' (.par _) hx) (fun hx => d' (.par _) hx) h₁ e₁ hy
  exact (s.graph_eval (f:=f x y) (g:=f (app j x) (app j y)) h
    (by exact (fun {Γ} {x_1} a => hf (DT.par x) (DT.par y) a)) (by exact (fun {Γ} {x_1} a => hf (DT.par (app j x)) (DT.par (app j y)) a)) h₂ e₂ hz).1

def flag (P : Prop) : V := ifSet P (up ∅ ∅) ∅

theorem flag_df {Γ : Ctx V} {r : Γ.I → Prop} (d : DP Γ r) :
    DT Γ (fun i => flag (r i)) := by unfold flag; exact (ifSet_df d (DT.par (up ∅ ∅)) (DT.par ∅))

theorem flag_iff {P Q : Prop} (h₀ : app j ∅ = ∅)
    (h₁ : app j (up ∅ ∅) = up ∅ ∅)
    (h : app j (flag P) = flag Q) : P ↔ Q := by
  have ne : up (∅ : V) ∅ ≠ ∅ := neEmpty_of_mem (mem_up.mpr (Or.inl rfl))
  unfold flag at h
  by_cases hp : P <;> by_cases hq : Q <;>
    simp [hp,hq,ifSet,h₀,h₁,ne,Ne.symm ne] at *

theorem control_pred1 (a : V) (r : V → Prop) (hr : D₁ r) :
    Control (fun j => ∀ x, x ∈ a → (r x ↔ r (app j x))) := by
  have c := control_op1 a (fun x => flag (V := V) (r x)) (by exact (fun {Γ} {x} a => flag_df (hr a)))
  exact ((c.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx => flag_iff h.1.2 h.2 (h.1.1 x hx)

theorem control_pred2 (a b : V) (r : V → V → Prop) (hr : D₂ r) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b →
      (r x y ↔ r (app j x) (app j y))) := by
  have c := control_op2 a b (fun x y => flag (V := V) (r x y)) (by exact (fun {Γ} {x y} a a_1 => flag_df (hr a a_1)))
  exact ((c.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx y hy => flag_iff h.1.2 h.2 (h.1.1 x hx y hy)

theorem control_pred3 (a b c : V) (r : V → V → V → Prop) (hr : D₃ r) :
    Control (fun j => ∀ x, x ∈ a → ∀ y, y ∈ b → ∀ z, z ∈ c →
      (r x y z ↔ r (app j x) (app j y) (app j z))) := by
  have p := control_op3 a b c (fun x y z => flag (V := V) (r x y z)) (by exact (fun {Γ} {x y z} a a_1 a_2 => flag_df (hr a a_1 a_2)))
  exact ((p.and (control_fixed ∅)).and (control_fixed (up ∅ ∅))).imply
    fun _ h x hx y hy z hz => flag_iff h.1.2 h.2 (h.1.1 x hx y hy z hz)

end
end Bk
