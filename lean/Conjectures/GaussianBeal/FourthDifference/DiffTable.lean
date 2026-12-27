import Conjectures.GaussianBeal.FourthDifference.DiffFactor

namespace QuartDiff
open GaussianBealOdd Twin

variable {a b c x y u e s t : G} {p : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
abbrev Gate := ℕ × ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (p : ℕ) (g : Gate) : Bool :=
  decide (0 < g.1) && spanB (fun i => g.2.testBit ((4*i^p) % g.1)) 0 g.1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def fail (gs : List Gate) (v : ℕ) : Bool :=
  gs.any fun g => !(g.2.testBit (v % g.1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem valid_pow {gs : List Gate} (ok : gs.all (valid p) = true) (n : ℕ) :
    fail gs (4*n^p) = false := by
  by_contra! h
  obtain ⟨g,hg,hh⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false h)
  have hv := List.all_eq_true.mp ok g hg
  rw [valid,Bool.and_eq_true] at hv
  have hq : 0 < g.1 := of_decide_eq_true hv.1
  have ht := readSpan (i:=n % g.1) hv.2 (by omega) (by simpa using Nat.mod_lt n hq)
  change g.2.testBit ((4*(n % g.1)^p) % g.1) = true at ht
  have hm : (4*(n % g.1)^p) % g.1=(4*n^p) % g.1 := by
    rw [Nat.mul_mod,Nat.mul_mod 4 (n^p),← Nat.pow_mod]
  rw [hm] at ht
  simp only [ht,Bool.not_true] at hh
  contradiction

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def grid (r : ℕ) : List G :=
  (List.range (2*r+1)).flatMap fun (i : ℕ) =>
    (List.range (2*r+1)).map fun (j : ℕ) => ⟨(i:ℤ)-r,(j:ℤ)-r⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def imageOf (p : ℕ) (x : G) : G × ℕ :=
  ((x^p)^2,N x ^ p)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def pool (p : ℕ) : List (G × ℕ) :=
  (((grid 10).filter fun x => decide (N x % 2 = 1) && decide (N x^p < 2^32))).map (imageOf p)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem mem_pool (hp : 5 ≤ p) (h : N x^p < 2^32) (o : N x % 2 = 1) :
    imageOf p x ∈ pool p := by
  have hc : N x ≤ 100 := by
    by_contra! hh
    have ht := (Nat.pow_le_pow_left hh 5).trans (Nat.pow_le_pow_right (by omega : 0 < N x) hp)
    exact (show ¬(101:ℕ)^5 < 2^32 by decide) (ht.trans_lt h)
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := coord_bound x 10 (by norm_num;omega) (by decide)
  have hm : x ∈ grid 10 := by
    unfold grid
    apply List.mem_flatMap.mpr
    refine ⟨(x.re+10).toNat,?_,?_⟩
    · rw [List.mem_range];omega
    apply List.mem_map.mpr
    refine ⟨(x.im+10).toNat,?_,?_⟩
    · rw [List.mem_range];omega
    apply Zsqrtd.ext <;> dsimp <;> omega
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hm,
    by simp only [o,decide_true,decide_eq_true h,Bool.and_self]⟩,rfl⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def weight (i j : G × ℕ) : ℕ := N (i.1+j.1)*i.2*j.2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def test (gs : List Gate) (i j : G × ℕ) : Bool :=
  let v := weight i j
  decide (i.1=j.1) || decide (v=0) || (fail gs v && fail gs (16*v))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def good (p : ℕ) (gs : List Gate) : Bool :=
  gs.all (valid p) && (pool p).all fun i => (pool p).all fun j => test gs i j

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem excludes {gs : List Gate} (ok : good p gs = true) (hp : 5 ≤ p)
    (ox : N x % 2=1) (oy : N y % 2=1) (hx : N x^p<2^32) (hy : N y^p<2^32)
    (ne : (x^p)^2 ≠ (y^p)^2) (he : e=1 ∨ e=ram)
    (eq : N e^4 * weight (imageOf p x) (imageOf p y) = 4 * N a^p)
    (ha : 2 ≤ N a) : False := by
  rw [good,Bool.and_eq_true] at ok
  obtain ⟨h1,h2⟩ := ok
  have f := List.all_eq_true.mp (List.all_eq_true.mp h2 _ (mem_pool hp hx ox)) _ (mem_pool hp hy oy)
  dsimp only [test] at f
  have hne : (imageOf p x).1 ≠ (imageOf p y).1 := ne
  have hv : weight (imageOf p x) (imageOf p y) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at eq
    have pos : 0 < 4*N a^p := by
      have : 0 < N a := by omega
      positivity
    omega
  simp only [decide_eq_false hne,decide_eq_false hv,Bool.false_or,Bool.and_eq_true] at f
  have k := valid_pow h1 (N a)
  rcases he with rfl|rfl
  · rw [show N 1^4=1 by decide,one_mul] at eq
    rw [←eq,f.1] at k
    contradiction
  · rw [show N ram^4=16 by decide] at eq
    rw [←eq,f.2] at k
    contradiction

end QuartDiff
