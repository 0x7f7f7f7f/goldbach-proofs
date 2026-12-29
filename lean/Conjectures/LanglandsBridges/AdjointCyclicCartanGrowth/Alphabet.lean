import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Piece
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
open EIC
namespace ACG

abbrev Letter := Root ⊕ I

def degree : Letter → ℤ := Sum.elim (fun a => ht a.val) (fun _ => 0)
def cost (x : Letter) := (degree x).natAbs ^ 2
def top : Letter → L := Sum.elim Subtype.val e
def bot : Letter → L := Sum.elim Subtype.val (fun i => -e i)

def precedes (a b : L) : Prop :=
  b ≤ a ∧ (Nonneg b ∨ Nonneg (-a) ∨ (∃ i, 0 < a i ∧ b i < 0) ∨ 0 < ip a b)

def Std : Letter → Letter → Prop
  | .inl a, .inl b => precedes a.val b.val
  | .inl a, .inr i => 0 < a.val i
  | .inr i, .inl b => b.val i < 0
  | .inr _, .inr _ => False

variable (K : Type) [Field K]

def basisV : Letter → Space K
  | .inl a => rv K a.val
  | .inr i => cor K (e i)

def axis : Letter → Module.Dual K (Space K)
  | .inl a => { toFun v := v.2 a, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  | .inr i => { toFun v := v.1 i, map_add' := by intros; rfl, map_smul' := by intros; rfl }

def prodV (w : List Letter) (v : Space K) := (w.map fun x => axis K x v).prod

def pairV (x y : Letter) (v : ↥(Cone K)) := axis K x v.val * axis K y v.val

def high (w : ℕ) : Submodule K (↥(Cone K) → K) :=
  Submodule.span K {f | ∃ x y : Letter, w < cost x + cost y ∧ f = pairV K x y}

def straight : Prop :=
  ∀ x y, ¬ Std x y → ¬ Std y x → pairV K x y ∈ high K (cost x + cost y)

end ACG
