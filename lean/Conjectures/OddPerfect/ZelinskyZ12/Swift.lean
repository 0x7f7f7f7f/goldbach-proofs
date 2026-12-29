import Conjectures.OddPerfect.ZelinskyZ12.Maps

-- SPDX-License-Identifier: Apache-2.0

namespace Zed12.Swift
noncomputable section

open Grid Cost Arc Axes Gate

/- Unroll the short binary searches at fixed depths. The arithmetic forms
   below are proved equivalent to the general search for every input. -/
def A5 (a b q : ℕ) := Nat.mul (Nat.mul (Nat.mul 15 a) b) q
def C5 (a b q : ℕ) := Nat.mul (Nat.mul (Nat.mul 16 (Nat.sub a 1)) (Nat.sub b 1)) (Nat.sub q 1)
def lead (a b q : ℕ) := Nat.sub (C5 a b q) (A5 a b q)
def low (a b i j u : ℕ) := higher (Nat.add i 1) (Nat.div (Nat.add (C5 a b j) u) (lead a b j))
def high (a b i v : ℕ) := Nat.div (Nat.add (C5 a b i) v) (lead a b i)
def bottom (a b i j v : ℕ) :=
  Nat.add (Nat.div (Nat.mul (A5 a b i) (Nat.add (C5 a b j) v)) (Nat.mul (lead a b j) v)) 1
def top (a b i j u : ℕ) :=
  Nat.add (Nat.div (Nat.mul (A5 a b j) (Nat.add (C5 a b i) u)) (Nat.mul (lead a b i) u)) 2

def guess4 (p t : ℕ) : ℕ :=
  let i1 := cond (Nat.ble t (Nat.pow p 8)) 0 8
  let i2 := cond (Nat.ble t (Nat.pow p (Nat.add i1 4))) i1 (Nat.add i1 4)
  let i3 := cond (Nat.ble t (Nat.pow p (Nat.add i2 2))) i2 (Nat.add i2 2)
  let i4 := cond (Nat.ble t (Nat.pow p (Nat.add i3 1))) i3 (Nat.add i3 1)
  i4

noncomputable def value4 (lo hi a b : ℕ) : ℕ :=
  let e := Nat.add (guess4 b (Nat.mul 2 lo)) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

def guess5 (p t : ℕ) : ℕ :=
  let i1 := cond (Nat.ble t (Nat.pow p 16)) 0 16
  let i2 := cond (Nat.ble t (Nat.pow p (Nat.add i1 8))) i1 (Nat.add i1 8)
  let i3 := cond (Nat.ble t (Nat.pow p (Nat.add i2 4))) i2 (Nat.add i2 4)
  let i4 := cond (Nat.ble t (Nat.pow p (Nat.add i3 2))) i3 (Nat.add i3 2)
  let i5 := cond (Nat.ble t (Nat.pow p (Nat.add i4 1))) i4 (Nat.add i4 1)
  i5

noncomputable def value5 (lo hi a b : ℕ) : ℕ :=
  let e := Nat.add (guess5 b (Nat.mul 2 lo)) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

def guess6 (p t : ℕ) : ℕ :=
  let i1 := cond (Nat.ble t (Nat.pow p 32)) 0 32
  let i2 := cond (Nat.ble t (Nat.pow p (Nat.add i1 16))) i1 (Nat.add i1 16)
  let i3 := cond (Nat.ble t (Nat.pow p (Nat.add i2 8))) i2 (Nat.add i2 8)
  let i4 := cond (Nat.ble t (Nat.pow p (Nat.add i3 4))) i3 (Nat.add i3 4)
  let i5 := cond (Nat.ble t (Nat.pow p (Nat.add i4 2))) i4 (Nat.add i4 2)
  let i6 := cond (Nat.ble t (Nat.pow p (Nat.add i5 1))) i5 (Nat.add i5 1)
  i6

noncomputable def value6 (lo hi a b : ℕ) : ℕ :=
  let e := Nat.add (guess6 b (Nat.mul 2 lo)) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

def guess7 (p t : ℕ) : ℕ :=
  let i1 := cond (Nat.ble t (Nat.pow p 64)) 0 64
  let i2 := cond (Nat.ble t (Nat.pow p (Nat.add i1 32))) i1 (Nat.add i1 32)
  let i3 := cond (Nat.ble t (Nat.pow p (Nat.add i2 16))) i2 (Nat.add i2 16)
  let i4 := cond (Nat.ble t (Nat.pow p (Nat.add i3 8))) i3 (Nat.add i3 8)
  let i5 := cond (Nat.ble t (Nat.pow p (Nat.add i4 4))) i4 (Nat.add i4 4)
  let i6 := cond (Nat.ble t (Nat.pow p (Nat.add i5 2))) i5 (Nat.add i5 2)
  let i7 := cond (Nat.ble t (Nat.pow p (Nat.add i6 1))) i6 (Nat.add i6 1)
  i7

noncomputable def value7 (lo hi a b : ℕ) : ℕ :=
  let e := Nat.add (guess7 b (Nat.mul 2 lo)) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

def guess8 (p t : ℕ) : ℕ :=
  let i1 := cond (Nat.ble t (Nat.pow p 128)) 0 128
  let i2 := cond (Nat.ble t (Nat.pow p (Nat.add i1 64))) i1 (Nat.add i1 64)
  let i3 := cond (Nat.ble t (Nat.pow p (Nat.add i2 32))) i2 (Nat.add i2 32)
  let i4 := cond (Nat.ble t (Nat.pow p (Nat.add i3 16))) i3 (Nat.add i3 16)
  let i5 := cond (Nat.ble t (Nat.pow p (Nat.add i4 8))) i4 (Nat.add i4 8)
  let i6 := cond (Nat.ble t (Nat.pow p (Nat.add i5 4))) i5 (Nat.add i5 4)
  let i7 := cond (Nat.ble t (Nat.pow p (Nat.add i6 2))) i6 (Nat.add i6 2)
  let i8 := cond (Nat.ble t (Nat.pow p (Nat.add i7 1))) i7 (Nat.add i7 1)
  i8

noncomputable def value8 (lo hi a b : ℕ) : ℕ :=
  let e := Nat.add (guess8 b (Nat.mul 2 lo)) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

noncomputable def closed (a b lo hi q₀ q₁ y₀ y₁ z₀ z₁ w₀ w₁ : ℕ) : Bool :=
  let v0 := value8 lo hi 3 3
  let v1 := value7 lo hi 5 5
  let v2 := value7 lo hi a a
  let v3 := value6 lo hi b b
  let v4 := value5 lo hi q₀ q₁
  let v5 := value5 lo hi y₀ y₁
  let v6 := value4 lo hi z₀ z₁
  let v7 := value4 lo hi w₀ w₁
  Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add v0 v1) v2) v3) v4) v5) v6) v7)
    (lower (lower (lower (lower (lower (lower (lower (Nat.mul (Nat.sub 3 1) v0)
    (Nat.mul (Nat.sub 5 1) v1))
    (Nat.mul (Nat.sub a 1) v2))
    (Nat.mul (Nat.sub b 1) v3))
    (Nat.mul (Nat.sub q₁ 1) v4))
    (Nat.mul (Nat.sub y₁ 1) v5))
    (Nat.mul (Nat.sub z₁ 1) v6))
    (Nat.mul (Nat.sub w₁ 1) v7))) (Nat.mul 3 scale)

noncomputable def close (n a b lo hi q₀ q₁ y₀ y₁ p B m M : ℕ) : Bool :=
  let x := zLow n hi p m y₀
  let X := zHigh n lo B M
  let u := wLow lo B x X
  let U := wHigh hi p x
  let v0 := value8 lo hi 3 3
  let v1 := value7 lo hi 5 5
  let v2 := value7 lo hi a a
  let v3 := value6 lo hi b b
  let v4 := value5 lo hi q₀ q₁
  let total := Nat.add (Nat.add (Nat.add (Nat.add v0 v1) v2) v3) v4
  let inc := lower (lower (Nat.mul 2 v0) (Nat.mul 4 v1)) (Nat.mul (Nat.sub a 1) v2)
  Bool.or (Nat.ble (Nat.add hi 1) (Nat.mul (Nat.mul 4 (Nat.mul p (Nat.sub m 2))) m))
    (Bool.or (Nat.ble (Nat.add total inc) (Nat.mul 3 (Nat.div scale 2))) <| Bool.or (Nat.ble (Nat.add X 1) x)
      (Bool.or (Nat.ble (Nat.add U 1) u)
        (closed a b lo hi q₀ q₁ y₀ y₁ x X u U)))

noncomputable def prism (n a b i j l r u v : ℕ) :=
  let L := low a b i j u
  let H := high a b i v
  let p := Nat.mul (A5 a b i) L
  let B := Nat.mul (A5 a b j) H
  let m := bottom a b i j v
  let M := top a b i j u
  Bool.or (Nat.ble (Nat.add H 1) L)
    (Bool.or (Nat.ble (Nat.add (radiusQ B M) 1) l)
      (close n a b l r i j L H p B m M))

def cap (a b i j l u v : ℕ) :=
  let B := Nat.mul (A5 a b j) (high a b i v)
  Alpha.top u (Nat.add B v) B l

def boxes (a b steps : ℕ) (f : ℕ → ℕ) (probe : Probe) : Test := fun l r i j u v =>
  let x := f i
  let t := f j
  let c := cap a b x t l u v
  Bool.or (prism steps a b x t l r u v)
    (Bool.or (Nat.beq c 0) (probe l r i j u v c))

def solver (a b : ℕ) (f : ℕ → ℕ)
    (data n depth chart m count cutoff eta scale steps : ℕ) : Test :=
  boxes a b steps f (Skim.small a b 256 f
    (inspect a b f data n depth chart m count cutoff eta scale))


def seek (p t : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun i => i)
    (fun m next i =>
      let j := Nat.add i (Nat.shiftLeft 1 m)
      next (cond (Nat.ble t (Nat.pow p j)) i j))

theorem seek_eq (p t n i : ℕ) : seek p t n i = Cost.search p t n i := by
  induction n generalizing i with
  | zero => rfl
  | succ m ih =>
    let j := Nat.add i (Nat.shiftLeft 1 m)
    change seek p t m (cond (Nat.ble t (p^j)) i j) =
      Cost.search p t m (cond (Nat.ble (p^j + 1) t) j i)
    rw [ih]
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split_ifs <;> first | rfl | omega

theorem value4_eq (l r a b : ℕ) : value4 l r a b = Cost.value l r a b 4 := by
  unfold value4 Cost.value
  rw [← seek_eq]
  rfl

theorem value5_eq (l r a b : ℕ) : value5 l r a b = Cost.value l r a b 5 := by
  unfold value5 Cost.value
  rw [← seek_eq]
  rfl

theorem value6_eq (l r a b : ℕ) : value6 l r a b = Cost.value l r a b 6 := by
  unfold value6 Cost.value
  rw [← seek_eq]
  rfl

theorem value7_eq (l r a b : ℕ) : value7 l r a b = Cost.value l r a b 7 := by
  unfold value7 Cost.value
  rw [← seek_eq]
  rfl

theorem value8_eq (l r a b : ℕ) : value8 l r a b = Cost.value l r a b 8 := by
  unfold value8 Cost.value
  rw [← seek_eq]
  rfl


theorem closed_eq (a b l r i j x y z w u v : ℕ) :
    closed a b l r i j x y z w u v = Cost.closed a b l r i j x y z w u v := by
  simp only [closed, Cost.closed, value4_eq, value5_eq, value6_eq, value7_eq, value8_eq]

theorem value_max (l r a b j : ℕ) : Cost.value l r a b j ≤ scale/2 := by
  unfold Cost.value
  rw [lower_eq]
  exact min_le_left _ _

theorem cheap (a b l r i j x y z w u v : ℕ)
    (h : Cost.value l r 3 3 8 + Cost.value l r 5 5 7 + Cost.value l r a a 7 +
        Cost.value l r b b 6 + Cost.value l r i j 5 +
      lower (lower (2 * Cost.value l r 3 3 8) (4 * Cost.value l r 5 5 7))
        ((a-1)*Cost.value l r a a 7) ≤ 3*(scale/2)) :
    Cost.closed a b l r i j x y z w u v = true := by
  have h₁ := value_max l r x y 5
  have h₂ := value_max l r z w 4
  have h₃ := value_max l r u v 4
  let p := lower (lower (2 * Cost.value l r 3 3 8) (4 * Cost.value l r 5 5 7))
        ((a-1)*Cost.value l r a a 7)
  have hf (a₀ b₀ c₀ d₀ e₀ : ℕ) :
      lower (lower (lower (lower (lower p a₀) b₀) c₀) d₀) e₀ ≤ p := by
    simp only [lower_eq]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  unfold Cost.closed
  apply Nat.ble_eq.mpr
  refine (Nat.add_le_add_left (hf _ _ _ _ _) _).trans ?_
  unfold p
  have hadd (s t : ℕ) : Nat.add s t = s+t := rfl
  have hmul (s t : ℕ) : Nat.mul s t = s*t := rfl
  simp only [hadd, hmul]
  omega

theorem close_eq (n a b l r i j x y p B m M : ℕ) :
    close n a b l r i j x y p B m M = Arc.close n a b l r i j x y p B m M := by
  simp only [close, Arc.close, value8_eq, value7_eq, value6_eq, value5_eq, closed_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  refine ⟨fun h => ?_, Or.inr⟩
  rcases h with h | h
  · rw [Bool.or_eq_true, Bool.or_eq_true]
    exact Or.inr (Or.inr (cheap _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ble_eq.mp h)))
  · exact h

theorem prism_eq (n a b i j l r u v : ℕ) :
    prism n a b i j l r u v = Axes.prism n a b i j l r u v := by
  simp only [prism, Axes.prism, close_eq]

  rfl

theorem solver_eq (a b : ℕ) (f : ℕ → ℕ)
    (data n depth chart m count cutoff eta scale steps : ℕ) :
    solver a b f data n depth chart m count cutoff eta scale steps =
      Gate.solver a b f data n depth chart m count cutoff eta scale steps := by
  funext l r i j u v
  simp only [solver, Gate.solver, boxes, Grid.boxes, prism_eq]
  rfl

theorem finish {a b p x t data n chart count : ℕ} {f : ℕ → ℕ}
    (hv : Grid.check a b f p x t = true)
    (ha : Skim.Panel a b f p 256)
    (hb : Bank.Certified a b f data 0 n) (hg : Grants a b f chart 0 count)
    (depth m cutoff eta scale steps rounds budget : ℕ)
    (hx : 64 < x ∧ 1 < f 0 ∧ 0 < Axes.lead a b (f 0))
    (hr : run a b f p rounds budget (solver a b f data n depth chart m count cutoff
      eta scale steps) = true) : Void a b x t := by
  rw [solver_eq] at hr
  exact Gate.finish hv ha hb hg depth m cutoff eta scale steps rounds budget hx hr

end
end Zed12.Swift
