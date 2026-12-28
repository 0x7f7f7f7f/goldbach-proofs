import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.FirstOrder

namespace Bk
variable {V : Type} [ZF V]
variable {Γ Δ : Ctx V} {x y : Γ.I → V} {p q : Γ.I → Prop}

def Weaken (Γ Δ : Ctx V) (f : Δ.I → Γ.I) :=
  ∀ x, Γ.var x → Δ.var (fun i => x (f i))

omit [ZF V] in
theorem Weaken.more {f : Δ.I → Γ.I} (h : Weaken Γ Δ f) :
    Weaken Γ.more Δ.more (fun i => (f i.1, i.2)) := by
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨_,h _ hx,rfl⟩

mutual
theorem DT.move {Γ : Ctx V} {x : Γ.I → V} (hx : DT Γ x) {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    DT Δ (fun i => x (f i)) :=
  match hx with
  | .par c => .par c
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun i v => e (f i) v)

theorem DP.move {Γ : Ctx V} {p : Γ.I → Prop} (hp : DP Γ p) {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    DP Δ (fun i => p (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .ex a => .ex (a.move hf.more)
  | .all a => .all (a.move hf.more)
end

theorem DT.last : DT Γ.more (fun i => i.2) := .var (.inl rfl)
theorem DT.old (h : DT Γ x) : DT Γ.more (fun i => x i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem DP.old (h : DP Γ p) : DP Γ.more (fun i => p i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x,hx,rfl⟩

theorem DP.congr (hp : DP Γ p) (e : ∀ i, p i ↔ q i) : DP Γ q := by
  rw [← funext fun i => propext (e i)]; exact hp

theorem DT.sub (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ⊆ y i) :=
  DP.all (p := fun i z => z ∈ x i → z ∈ y i)
    (.imp (.mem .last hx.old) (.mem .last hy.old))

theorem DT.ne (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ≠ y i) :=
  .neg (.eq hx hy)

theorem DT.notMem (hx : DT Γ x) (hy : DT Γ y) : DP Γ (fun i => x i ∉ y i) :=
  .neg (.mem hx hy)

end Bk
