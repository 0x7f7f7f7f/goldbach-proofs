namespace Bk

structure Ctx (V : Type) where
  I : Type
  var : (I → V) → Prop

variable {V : Type}

def Ctx.more (Γ : Ctx V) : Ctx V where
  I := Γ.I × V
  var x := x = Prod.snd ∨ ∃ y, Γ.var y ∧ x = fun i => y i.1

def Ctx.nil (V : Type) : Ctx V where
  I := Unit
  var _ := False

section Syntax
variable [Membership V V]

mutual
inductive DT : (Γ : Ctx V) → (Γ.I → V) → Prop
| par {Γ : Ctx V} (x : V) : DT Γ (fun _ => x)
| var {Γ : Ctx V} {x} : Γ.var x → DT Γ x
| unique {Γ : Ctx V} {f} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) →
    (∀ i y, p i y ↔ y = f i) → DT Γ f

inductive DP : (Γ : Ctx V) → (Γ.I → Prop) → Prop
| mem {Γ : Ctx V} {x y} : DT Γ x → DT Γ y → DP Γ (fun i => x i ∈ y i)
| eq {Γ : Ctx V} {x y} : DT Γ x → DT Γ y → DP Γ (fun i => x i = y i)
| neg {Γ : Ctx V} {p} : DP Γ p → DP Γ (fun i => ¬ p i)
| and {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ∧ q i)
| or {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ∨ q i)
| imp {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i → q i)
| iff {Γ : Ctx V} {p q} : DP Γ p → DP Γ q → DP Γ (fun i => p i ↔ q i)
| all {Γ : Ctx V} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) → DP Γ (fun i => ∀ x, p i x)
| ex {Γ : Ctx V} {p : Γ.I → V → Prop} :
    DP Γ.more (fun i => p i.1 i.2) → DP Γ (fun i => ∃ x, p i x)
end

def D₁ (p : V → Prop) := ∀ {Γ : Ctx V} {x}, DT Γ x → DP Γ (fun i => p (x i))
def D₂ (p : V → V → Prop) := ∀ {Γ : Ctx V} {x y}, DT Γ x → DT Γ y → DP Γ (fun i => p (x i) (y i))
def D₃ (p : V → V → V → Prop) := ∀ {Γ : Ctx V} {x y z}, DT Γ x → DT Γ y → DT Γ z → DP Γ (fun i => p (x i) (y i) (z i))
def T₁ (f : V → V) := ∀ {Γ : Ctx V} {x}, DT Γ x → DT Γ (fun i => f (x i))
def T₂ (f : V → V → V) := ∀ {Γ : Ctx V} {x y}, DT Γ x → DT Γ y → DT Γ (fun i => f (x i) (y i))
def T₃ (f : V → V → V → V) := ∀ {Γ : Ctx V} {x y z}, DT Γ x → DT Γ y → DT Γ z → DT Γ (fun i => f (x i) (y i) (z i))
end Syntax

class ZF (V : Type) extends Membership V V where
  extensionality : ∀ {x y : V}, (∀ z : V, z ∈ x ↔ z ∈ y) → x = y
  empty : V
  empty_ax : ∀ z : V, z ∉ empty
  pairing : ∀ x y : V, ∃ u : V, ∀ z : V, z ∈ u ↔ z = x ∨ z = y
  union_ax : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∀ w : V, w ∈ z → w ∈ x
  infinity : ∃ a : V, empty ∈ a ∧ ∀ x : V, x ∈ a →
    ∃ y : V, y ∈ a ∧ ∀ z : V, z ∈ y ↔ z ∈ x ∨ z = x
  regular : ∀ {x : V}, x ≠ empty → ∃ y : V, y ∈ x ∧ ∀ z : V, z ∈ y → z ∉ x
  separate : ∀ (a : V) (p : V → Prop), D₁ p → ∃ b : V, ∀ z : V, z ∈ b ↔ z ∈ a ∧ p z
  replace : ∀ (a : V) (f : V → V), T₁ f → ∃ b : V, ∀ z : V, z ∈ b ↔ ∃ x : V, x ∈ a ∧ z = f x

instance [ZF V] : EmptyCollection V := ⟨ZF.empty⟩
instance [ZF V] : HasSubset V := ⟨fun x y => ∀ z : V, z ∈ x → z ∈ y⟩

end Bk
