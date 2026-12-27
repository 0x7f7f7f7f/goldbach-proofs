import Conjectures.GaussianBeal.FourPrimePair.Cert

namespace Gaussian47

def radius (r : ℕ) : ℕ :=
  if r ≤ 11 then 25 else if r ≤ 13 then 15 else if r ≤ 17 then 8 else
  if r ≤ 19 then 6 else if r ≤ 23 then 4 else if r ≤ 31 then 3 else
  if r ≤ 47 then 2 else 1

def coord (n i j : ℕ) : GaussianInt := ⟨(i:ℤ) - n, (j:ℤ) - n⟩

def entry (q r : ℕ) (c : GaussianInt) : Bool :=
  if 2 ≤ c.norm.natAbs ∧ c.norm.natAbs ^ r < 2^103 then check q r c else true

def row (q r i : ℕ) : Bool :=
  G33.spanB (fun j => entry q r (coord (radius r) i j)) 0 (2*radius r + 1)

def grid (q r : ℕ) : Bool := G33.spanB (row q r) 0 (2*radius r + 1)

def batch (r : ℕ) : Bool :=
  if 11 ≤ r ∧ Nat.Prime r then
    G33.spanB (fun q => if 7 ≤ q ∧ Nat.Prime q then grid q r else true) 0 (r+1)
  else true


theorem concat {f : ℕ → Bool} {i m n : ℕ} (h : G33.spanB f i m = true)
    (k : G33.spanB f (i+m) n = true) : G33.spanB f i (m+n) = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [G33.spanB, Bool.and_eq_true] at k
    rw [Nat.add_succ, G33.spanB, Bool.and_eq_true, ← Nat.add_assoc i m n]
    exact ⟨k.1, ih k.2⟩

def square (n : ℕ) (P : GaussianInt → Bool) : Bool :=
  G33.spanB (fun i => G33.spanB (fun j => P (coord n i j)) 0 (2*n+1)) 0 (2*n+1)

def sept (t : GaussianInt) : Bool :=
  if 1 ≤ t.norm.natAbs ∧ t.norm.natAbs ≤ 18 then
    square 1 (fun u => if u.norm.natAbs = 1 then check 7 7 (t^4 * u) else true)
  else true

theorem coords {n : ℕ} {z : GaussianInt} (h : z.norm.natAbs < (n+1)^2) :
    ∃ i j : ℕ, i < 2*n+1 ∧ j < 2*n+1 ∧ coord n i j = z := by
  have hz : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring
  have hm : z.re^2 + z.im^2 < ((n : ℤ)+1)^2 := by
    have h1 : z.norm.natAbs < ((n : ℤ)+1)^2 := by exact_mod_cast h
    omega
  have hr : -(n:ℤ) ≤ z.re ∧ z.re ≤ n ∧ -(n:ℤ) ≤ z.im ∧ z.im ≤ n := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  refine ⟨(z.re+n).toNat, (z.im+n).toNat, by omega, by omega, ?_⟩
  apply Zsqrtd.ext <;> simp only [coord] <;> omega

theorem useSquare {n : ℕ} {P : GaussianInt → Bool} (h : square n P = true)
    {z : GaussianInt} (hz : z.norm.natAbs < (n+1)^2) : P z = true := by
  obtain ⟨i,j,hi,hj,rfl⟩ := coords hz
  unfold square at h
  have k := G33.readSpan h (Nat.zero_le i) (by omega)
  exact G33.readSpan k (Nat.zero_le j) (by omega)

end Gaussian47
