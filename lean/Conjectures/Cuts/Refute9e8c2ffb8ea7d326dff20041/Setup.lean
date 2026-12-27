import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.S1P751HxUnitObject

/- Binary cuts, pointed representations, sections and weighted lengths. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

/-- Binary increment of the filtration, indexed by a natural threshold. -/
def stepCut (A : L) (F : ℕ → L) : ℕ → ℕ → L
  | 0, 0 => A
  | 0, _ + 1 => ⊥
  | _ + 1, 0 => A
  | t + 1, k + 1 => stepCut A F t (k+1) ⊔ (stepCut A F t k ⊓ F t)

structure Pattern where
  D : P751.Std.Flat
  F : ℕ → L
  sub (i : ℕ) : F i ≤ D.val
  v : V
  hv : v ∈ D.val
  ne : v ≠ 0
  t : ℕ
  k : ℕ
  kt : k ≤ t
  run : v ∈ stepCut D.val F t k
  universal (B : L) (Y : ℕ → L) (inside : ∀ i, Y i ≤ B) (x : V) :
    x ∈ stepCut B Y t k →
      ∃ f : E, f v = x ∧ (∀ a ∈ D.val, f a ∈ B) ∧
        ∀ i < t, ∀ a ∈ F i, f a ∈ Y i
  rigid (f : E) (fix : f v = v) (map : ∀ a ∈ D.val, f a ∈ D.val)
    (good : ∀ i < t, ∀ a ∈ F i, f a ∈ F i) :
    ∀ a ∈ D.val, ∃ b ∈ D.val, f b = a

def Pattern.mark (p : Pattern) (i : ℕ) : L :=
  if i < p.t then p.F i else Submodule.span ℚ ({p.v} : Set V)

structure Challenge (p : Pattern) where
  B : P751.Std.Flat
  Y : ℕ → L
  sub (i : ℕ) : Y i ≤ B.val
  size : finrank ℚ B.val ≤ (p.t + 2) * finrank ℚ p.D.val
  π : E
  lift (U : L) (h : U ≤ p.D.val) (small : finrank ℚ U < finrank ℚ p.D.val) :
    ∃ σ : E, ∀ x ∈ U, σ x ∈ B.val ∧ π (σ x) = x ∧
      ∀ i, x ∈ p.mark i → σ x ∈ Y i
  gap (x : V) : x ∈ stepCut B.val Y p.t p.k → x ∈ Y p.t → π x ≠ p.v

def Bounded {G : Scale} (u x : ℕ → G.R) : Prop :=
  ∃ c : G.R, 0 ≤ c ∧ ∀ n, 0 ≤ x n ∧ x n ≤ c * u n

structure Weighting (G : Scale) (u : ℕ → G.R) where
  w : ℕ → G.R
  pos (n : ℕ) : 0 < w n
  mass : (ℕ → G.R) → G.R
  unit : mass u = 1
  zero : mass (fun _ => 0) = 0
  add {x y : ℕ → G.R} : Bounded u x → Bounded u y →
    mass (fun n => x n + y n) = mass x + mass y
  mono {x y : ℕ → G.R} : Bounded u x → Bounded u y →
    (∀ n, x n ≤ y n) → mass x ≤ mass y
  detect (s : Obs G) {x y : ℕ → G.R} : Bounded u x → Bounded u y →
    (∀ n, x n ≤ y n) →
    (s.Vanish (mass y - mass x) ↔ ∀ n, s.Vanish (w n * (y n - x n)))
  global {I : Obj.{0}} [Testable I] (x : I → ℕ → G.R) (c : G.R) (hc : 0 ≤ c)
    (b : ∀ i n, 0 ≤ x i n ∧ x i n ≤ c * u n)
    (g : ∀ n, Global (I := I) (fun i => x i n)) :
    Global (I := I) (fun i => mass (x i))

end WriteObstruction

end
