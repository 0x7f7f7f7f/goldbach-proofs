import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common

noncomputable section
open scoped Classical
namespace ERL

abbrev O (k : Type) := PowerSeries k
abbrev F (k : Type) [Field k] := FractionRing (O k)

variable {k : Type} [Field k]

def inc (k : Type) [Field k] := algebraMap (O k) (F k)
instance frac_char [CharP k 3] : CharP (F k) 3 :=
  charP_of_injective_ringHom
    ((inc k).comp (PowerSeries.C (R := k))).injective 3

def tau (k : Type) [Field k] : F k := inc k PowerSeries.X
def Intg (z : F k) : Prop := ∃ a : O k, z = inc k a
def Level (n : ℤ) (z : F k) : Prop := Intg (tau k ^ (-n) * z)
def Exact (n : ℤ) (z : F k) : Prop := Level n z ∧ ¬ Level (n+1) z
def Integral (v : Space (F k)) : Prop :=
  (∀ i, Intg (v.1 i)) ∧ ∀ a, Rt a → Intg (coord v a)
def Same (g h : Op (F k)) := ∀ v, Integral (g v) ↔ Integral (h v)
def Compact (g : Op (F k)) := ∀ v, Integral (g v) ↔ Integral v

def psi (c : O k) : Space (F k) := f (F k) + inc k c • rv (F k) beta
def fieldAt (S : Finset L) (c : O k) (l : L → O k) : Space (F k) :=
  psi c + rad S (inc k ∘ l)
def InLat (m : L) (n : L → F k) := ∀ a : L, out a → Level (ip m a) (n a)
def Small (m : L) := (∀ i : Fin 6, 0 ≤ ip m (e i.castSucc)) ∧ ip m beta ≤ 1

def tor {K : Type} [Field K] (a : L) (z : K) : Op K where
  toFun v := (v.1, fun b => z ^ ip a b.val * v.2 b)
  map_add' _ _ := Prod.ext rfl (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (funext fun _ => mul_left_comm _ _ _)

def dil (k : Type) [Field k] (m : L) : Op (F k) := tor (-m) (tau k)

end ERL
