import Conjectures.LanglandsBridges.HighestRootCommonFibres.Data
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Weyl

noncomputable section
open scoped Classical
namespace HRC
open EIC (L I Rt Op Space x coord ip weyl ht)
open ERL (F O Intg inc tau)

variable {n : ℕ} {k : Type} [Field k] {K : Type} [Field K]

def tor (a : L) (z : K) : Op K where
  toFun v := (v.1, fun b => z ^ ip a b.val * v.2 b)
  map_add' _ _ := Prod.ext rfl (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (funext fun _ => mul_left_comm _ _ _)

def scale (k : Type) [Field k] (a : L) : Op (F k) := tor (-a) (tau k)

def rep (a : L) (z : K) : Op K := x a z * x (-a) z⁻¹ * x a z

def reg (v : Space (F k)) : Prop :=
  (∀ i, Intg (v.1 i)) ∧ ∀ b : L, Rt b → Intg (coord v b)

def same (g h : Op (F k)) : Prop := ∀ v, reg (g v) ↔ reg (h v)

def Kgrp (k : Type) [Field k] : Submonoid (Op (F k)) :=
  Submonoid.closure {g | ∃ a : L, Rt a ∧ ∃ z : F k, Intg z ∧ g = x a z}

def up (k : Type) [Field k] (l : List I) : Submonoid (Op (F k)) :=
  Submonoid.closure {g | ∃ a : L, Rt a ∧ ht (weyl l a) < 0 ∧ ∃ z : F k, g = x a z}

def Agroup (n : ℕ) (k : Type) [Field k] : Submonoid (Op (F k)) :=
  Submonoid.closure {g | ∃ a b : Fin n, a ≠ b ∧ ∃ z : F k, Intg z ∧ g = x (Aroot a b) z}

abbrev E (n : ℕ) (k : Type) := Fin n × Fin n × O k
abbrev T (n : ℕ) (k : Type) := List (List (E n k))
abbrev G (k : Type) := List (List (L × O k) × Bool)

def good (q : ℕ) (w : G k) : Prop :=
  w.length = q ∧ ∀ p ∈ w, ∀ b ∈ p.1, Rt b.1

def flag (q : ℕ) (h : T n k) : Prop :=
  h.length = q ∧ ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1

def row (v : Fin n → F k) (p : E n k) : Fin n → F k :=
  Function.update v p.1 (v p.1 + inc k p.2.2 * v p.2.1)

def small (h : T n k) (v : Fin n → F k) : Fin n → F k :=
  h.foldl (fun (z : Fin n → F k) (l : List (E n k)) (j : Fin n) =>
    (if j.val = 0 then (tau k)⁻¹ else (1 : F k)) * (l.foldl row z) j) v

def equal (h l : T n k) : Prop := ∀ v : Fin n → F k,
  (∀ j, Intg (small h v j)) ↔ ∀ j, Intg (small l v j)

def incRow (p : E n k) : L × F k :=
  (Aroot p.1 p.2.1, if p.1 < p.2.1 then inc k p.2.2 else -(inc k p.2.2))

def word (l : List (L × K)) : Op K :=
  l.foldl (fun g p => x p.1 p.2 * g) 1

def large (q : ℕ) (i : Fin n) (h : T n k) : Op (F k) :=
  h.foldl (fun g l => scale k (beta i) * word (l.map incRow) * g)
    (scale k (q • delta i))

def path (q : ℕ) (i : Fin n) (w : G k) : Op (F k) :=
  w.foldl (fun g p => scale k (if p.2 then theta else 0) *
    word (p.1.map (fun b => (b.1, inc k b.2))) * g) (scale k (q • delta i))

end HRC
