import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

abbrev U := J ⊕ J

def uid : U → P := Sum.elim j (fun i => j i + 16)
def pack {A : Type} (v : U → A) (z s : A) (i : P) : A :=
  if h : i.val < 16 then v (.inl ⟨i.val, h⟩)
  else if h' : i.val < 32 then v (.inr ⟨i.val-16, by omega⟩)
  else if i = 32 then z else s

@[simp] theorem uid_inl (i : J) : uid (.inl i) = j i := rfl
@[simp] theorem uid_inr (i : J) : uid (.inr i) = j i + 16 := rfl

variable {K A : Type} [Field K]

def uvar (i : U) : O K := X (uid i)
abbrev chi : O K := X 32
abbrev leg : O K := X 33
def axisIdeal (x : O K) : Ideal (O K) := Ideal.span (Set.range uvar ∪ {x})
def onLine (f : O K) : O K := subst (pack 0 0 leg) f
def probe (v : U → K) (c : K) (f : O K) : O K :=
  subst (pack (fun i => chi * C (v i)) (chi * C c) leg) f

def quad {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    (B : Matrix ι ι R) (x : ι → R) : R := ∑ i, ∑ j, B i j * x i * x j
def mixed {R : Type} [CommRing R] (x : U → R) : R := ∑ i : J, x (.inl i) * x (.inr i)
def form {R : Type} [CommRing R] (B : Matrix U U R) (a : U → R) (d : R)
    (x : U → R) (t : R) : R :=
  quad B x + (∑ i, a i * x i) * t + d * t ^ 2

theorem uid_values : (∀ i : J, (j i).val = i.val ∧ (j i + 16).val = i.val + 16) := by
  decide

theorem pack_uid (v : U → A) (z s : A) (i : U) : pack v z s (uid i) = v i := by
  rcases i with i|i
  · simp [uid, pack, (uid_values i).1, i.isLt]
  · have h := i.isLt
    simp [uid, pack, (uid_values i).2, show ¬(i.val + 16 < 16) by omega,
      show i.val + 16 < 32 by omega]

@[simp] theorem pack_chi (v : U → A) (z s : A) : pack v z s 32 = z := by simp [pack]
@[simp] theorem pack_leg (v : U → A) (z s : A) : pack v z s 33 = s := by simp [pack]

theorem coverP (i : P) : (∃ j, uid j = i) ∨ i = 32 ∨ i = 33 := by
  revert i
  decide

end EMF
