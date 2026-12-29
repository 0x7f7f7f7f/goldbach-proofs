import Conjectures.TriangleLogSaving.Hd03.BandGrid
import Conjectures.TriangleLogSaving.Hd03.Duality
import Conjectures.TriangleLogSaving.Hd03.WalkSetup

-- GraphDef
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

open Filter

abbrev Slot := ℕ × ℕ
abbrev Edge := Slot × Slot
abbrev Vertex := Bool × ℕ × ℕ

def val (x : Slot) := x.1*x.2

def code (h : Slot → ℕ) (x : Slot) := (x.1,h x)

def sign (h : Slot → ℕ) (x : Slot) : ℝ := if h x = 1 then 1 else -1

def pos (h g : Slot → ℕ) (e : Edge) : Prop := sign h e.1 = sign g e.2

def src (h g : Slot → ℕ) (e : Edge) : Vertex :=
  if pos h g e then (true,code h e.1) else (false,code g e.2)

def dst (h g : Slot → ℕ) (e : Edge) : Vertex :=
  if pos h g e then (false,code g e.2) else (true,code h e.1)

structure Fits (Y X : ℕ) (h : Slot → ℕ) (x : Slot) : Prop where
  prime : x.1.Prime
  low : X^3 ≤ val x
  high : val x ≤ 8*X^3
  bound : x.2 ≤ 4*X
  shape : (h x = 1 ∧ Box.Rough (Y^187500001) x.2) ∨
    ((h x).Prime ∧ h x ≤ Y^187000000 ∧
      ∃ u, x.2 = h x * u ∧ Box.Rough (Y^187500001) u)

def Admissible (Y X n : ℕ) (h g : Slot → ℕ) (e : Edge) : Prop :=
  Fits Y X h e.1 ∧ Fits Y X g e.2 ∧
  X^2*Y^3 ≤ e.1.1 ∧ e.1.1 ≤ X^2*Y^4 ∧
  X^2*Y ≤ e.2.1 ∧ e.2.1 ≤ X^2*Y^2 ∧
  val e.1 + val e.2 = n

def Supply : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop,
  let Y : ℕ := 2^s
  let X : ℕ := Y^1000000000
  ∃ n ∈ Icc (2*X^3) (16*X^3), Even n ∧
    ∃ (h g : Slot → ℕ) (F : Finset Edge), (∀ e ∈ F, Admissible Y X n h g e) ∧
      Flow.Balanced F (src h g) (dst h g) ∧ c*(X:ℝ)^3 ≤ (s:ℝ)^2*F.card

end HD03.Graph
end
end

-- GraphBlocks
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

/-- An interval of heads has one coefficient distribution, independent of the prime. -/
structure Blocks (Y X Z B M s e : ℕ) (c : ℝ) where
  index : Fin s
  D : Fin s → ℝ
  primes : Fin s → Finset ℕ
  aux : ∀ i, Band.Packet Y X Z B M s (D i) c
  disj : ∀ i j, i ≠ j → Disjoint (primes i) (primes j)
  top : ∀ i, D i ≤ X
  bot : ∀ i, 1 ≤ D i
  sizes : ∀ i, (X:ℝ)^3 ≤ 10000000000*(s:ℝ)*(primes i).card*D i
  bounds : ∀ i, ∀ p ∈ primes i, p.Prime ∧ X^2*Y^e ≤ p ∧ p ≤ X^2*Y^(e+1) ∧
    X^2 ≤ p ∧ p ≤ X^2*Y^6 ∧ (X:ℝ)^3 ≤ p*D i ∧ (p:ℝ)*D i ≤ 2*(X:ℝ)^3

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

def cells (i : Fin s) : Finset Slot := b.primes i ×ˢ (b.aux i).S

def points : Finset Slot := univ.biUnion b.cells

def choose (p : ℕ) : Fin s :=
  if h : ∃ i, p ∈ b.primes i then h.choose else b.index

def tag (x : Slot) : ℕ := (b.aux (b.choose x.1)).h x.2

def wt (x : Slot) : ℝ := (b.aux (b.choose x.1)).w x.2

def delta (x : Slot) : ℝ := sign b.tag x * b.wt x

theorem idx {i : Fin s} {p : ℕ} (hp : p ∈ b.primes i) : b.choose p = i := by
  have hh : ∃ j, p ∈ b.primes j := ⟨i,hp⟩
  rw [choose,dite_eq_left hh]
  exact Classical.byContradiction (fun hn => disjoint_left.mp (b.disj _ _ hn) hh.choose_spec hp)

theorem tag_eq {i : Fin s} {p : ℕ} (hp : p ∈ b.primes i) (a : ℕ) :
    b.tag (p,a) = (b.aux i).h a := congrArg (fun j => (b.aux j).h a) (b.idx hp)

theorem wt_eq {i : Fin s} {p : ℕ} (hp : p ∈ b.primes i) (a : ℕ) :
    b.wt (p,a) = (b.aux i).w a := congrArg (fun j => (b.aux j).w a) (b.idx hp)

theorem mem {x : Slot} (hx : x ∈ b.points) :
    x.1 ∈ b.primes (b.choose x.1) ∧ x.2 ∈ (b.aux (b.choose x.1)).S := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨hp,ha⟩ := mem_product.mp hi
  rw [b.idx hp]
  exact ⟨hp,ha⟩

theorem mem_of {i : Fin s} {p a : ℕ} (hp : p ∈ b.primes i) (ha : a ∈ (b.aux i).S) :
    (p,a) ∈ b.points := mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨hp,ha⟩⟩

theorem weight {x : Slot} (hx : x ∈ b.points) : 0 ≤ b.wt x ∧ b.wt x ≤ 1 :=
  (b.aux _).bound _ (b.mem hx).2

theorem signed {x : Slot} (hx : x ∈ b.points) : |b.delta x| ≤ 1 := by
  rw [delta,abs_mul,abs_of_nonneg (b.weight hx).1]
  unfold sign
  split <;> simpa using (b.weight hx).2

theorem total {A : Type} [AddCommMonoid A] (f : Slot → A) :
    (∑ x ∈ b.points, f x) = ∑ i, ∑ p ∈ b.primes i, ∑ a ∈ (b.aux i).S, f (p,a) := by
  rw [points,sum_biUnion]
  · simp only [cells,sum_product]
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (b.disj i j hij)
    (mem_product.mp hx).1 (mem_product.mp hy).1

end Blocks

end HD03.Graph
end
end

-- GraphFit
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

theorem details {x : Slot} (hx : x ∈ b.points) :
    x.1.Prime ∧ X^2*Y^e ≤ x.1 ∧ x.1 ≤ X^2*Y^(e+1) ∧
    X^2 ≤ x.1 ∧ x.1 ≤ X^2*Y^6 ∧ (X:ℝ)^3 ≤ x.1*b.D (b.choose x.1) ∧
      (x.1:ℝ)*b.D (b.choose x.1) ≤ 2*(X:ℝ)^3 :=
  b.bounds _ _ (b.mem hx).1

theorem small {x : Slot} (hx : x ∈ b.points) : 1 ≤ x.2 ∧ x.2 ≤ 4*X := by
  have ha := (b.aux _).rangeA _ (b.mem hx).2
  have h1 := (b.bot _).trans ha.1
  have h2 := ha.2.trans (mul_le_mul_of_nonneg_left (b.top _) (by norm_num))
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem scale {x : Slot} (hx : x ∈ b.points) : X^3 ≤ val x ∧ val x ≤ 8*X^3 := by
  have ha := (b.aux _).rangeA _ (b.mem hx).2
  obtain ⟨_,_,_,_,_,hlo,hhi⟩ := b.details hx
  refine ⟨?_,?_⟩
  · have hl := hlo.trans (mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg x.1))
    unfold val
    exact_mod_cast hl
  · have h1 := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg x.1)
    have hh : (x.1:ℝ)*x.2 ≤ 8*(X:ℝ)^3 := by linarith
    unfold val
    exact_mod_cast hh

theorem fits (hz : Z = Y^187500001) {x : Slot} (hx : x ∈ b.points) : Fits Y X b.tag x := by
  refine ⟨(b.details hx).1,(b.scale hx).1,(b.scale hx).2,(b.small hx).2,?_⟩
  rw [← hz]
  exact (b.aux _).shape _ (b.mem hx).2

theorem inj (hx : 5 ≤ X) : Set.InjOn val ↑b.points := by
  intro x ha y hb heq
  have hp := (b.details ha).1
  have hq := (b.details hb).1
  have hl := (b.details ha).2.2.2.1
  have hs : y.2 < x.1 := by
    have hu := (b.small hb).2
    nlinarith
  have hd : x.1 ∣ y.1*y.2 := by rw [show y.1*y.2 = val x from heq.symm]; exact dvd_mul_right _ _
  have he : x.1 = y.1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd).resolve_right
    (fun h => hs.not_ge (Nat.le_of_dvd (b.small hb).1 h)))
  unfold val at heq
  rw [← he] at heq
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp.pos heq)

theorem count (hx : 5 ≤ X) : b.points.card ≤ 8*X^3 := by
  have hf : Set.MapsTo val ↑b.points ↑(Icc 1 (8*X^3)) := by
    intro x h
    exact mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by omega : 1 ≤ X)).trans (b.scale h).1,(b.scale h).2⟩
  simpa [Nat.card_Icc] using card_le_card_of_injOn val hf (b.inj hx)

theorem odd (hx : 5 ≤ X) (hz : 2 ≤ Z) {x : Slot} (ha : x ∈ b.points) (ht : b.tag x = 1) :
    Odd (val x) := by
  obtain ⟨hp,_,_,hl,_⟩ := b.details ha
  have ho := hp.odd_of_ne_two (by nlinarith)
  have hs := (b.aux _).shape _ (b.mem ha).2
  have hr : Box.Rough Z x.2 := hs.elim And.right
    (fun h => False.elim (h.1.ne_one ht))
  refine ho.mul (Nat.not_even_iff_odd.mp ?_)
  intro h
  exact (not_lt.mpr hz) (hr 2 Nat.prime_two (even_iff_two_dvd.mp h))

theorem tag_rule (hz : Y^187000000 ≤ Z) (hy : 1 ≤ Y)
    {x : Slot} (hx : x ∈ b.points) : b.tag x ∈ Icc 1 Z ∧ b.tag x ∣ x.2 := by
  have h1 : 1 ≤ Z := (Nat.one_le_pow _ _ hy).trans hz
  change (b.aux (b.choose x.1)).h x.2 ∈ Icc 1 Z ∧ (b.aux (b.choose x.1)).h x.2 ∣ x.2
  rcases (b.aux _).shape _ (b.mem hx).2 with h|⟨hp,hh,u,he,_⟩
  · rw [h.1]
    exact ⟨mem_Icc.mpr ⟨le_rfl,h1⟩,one_dvd _⟩
  · exact ⟨mem_Icc.mpr ⟨hp.pos,hh.trans hz⟩,u,he⟩

end Blocks

end HD03.Graph
end
end

-- GraphLower
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)


def heavy := b.points.filter fun x => b.tag x = 1

def baseMass : ℝ := ∑ x ∈ b.heavy, b.wt x

theorem mass_nonneg : 0 ≤ b.baseMass :=
  sum_nonneg fun _ hx => (b.weight (mem_filter.mp hx).1).1

theorem mass_eq : b.baseMass =
    ∑ i, ((b.primes i).card:ℝ) *
      ∑ a ∈ (b.aux i).S.filter (fun a => (b.aux i).h a = 1), (b.aux i).w a := by
  rw [baseMass,heavy,sum_filter,b.total]
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_filter]
  exact sum_congr rfl (fun a _ => by rw [b.tag_eq hp,b.wt_eq hp])

theorem mass_lower (hc : 0 < c) (hs : 0 < s) :
    (c/10000000000)*(X:ℝ)^3 ≤ (s:ℝ)*b.baseMass := by
  have bound (i : Fin s) : c*(X:ℝ)^3 ≤
      10000000000*(s:ℝ)^2 * (((b.primes i).card:ℝ) *
      ∑ a ∈ (b.aux i).S.filter (fun a => (b.aux i).h a = 1), (b.aux i).w a) := by
    have h1 := mul_le_mul_of_nonneg_left (b.sizes i) hc.le
    have h2 := mul_le_mul_of_nonneg_left (b.aux i).lower
      (show 0 ≤ 10000000000*(s:ℝ)*(b.primes i).card by positivity)
    linarith
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,← b.mass_eq] at h
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < 10000000000*s by positivity)).mp
  linarith

end Blocks

end HD03.Graph
end
end

-- GraphSize
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

structure Size (Y X Z B M s P : ℕ) : Prop where
  y : 10000000000 ≤ Y
  x : 5 ≤ X
  slow : 1 ≤ s
  shigh : s ≤ Y
  z : Z = Y^187500001
  zbig : Y^187000000 ≤ Z
  zlow : 2 ≤ Z
  b : B = Y^10000
  blow : 0 < B
  bsmall : B < P
  m : M = Y^100000
  mlow : 0 < M
  r : Y^3000 ≤ X
  zr : Z*Y^3000 ≤ X
  rb : (Y^3000)^3 ≤ B
  lower : 32*X^3 ≤ P
  upper : P ≤ 64*X^3
  div : ∀ d ≤ 4*X, d.divisors.card ≤ Y
  harm : (∑ h ∈ Icc 1 Z, (h:ℝ)⁻¹) ≤ (Y:ℝ)^2

def keys (X Y Z : ℕ) := Icc 1 (X^2*Y^6) ×ˢ Icc 1 Z

def size (z : ℕ × ℕ) := (z.2:ℝ)

theorem key_pos (k) (hk : k ∈ keys X Y Z) : 0 < size k := by
  have hv := (mem_Icc.mp (mem_product.mp hk).2).1
  unfold size
  exact_mod_cast (show 0 < k.2 from hv)

theorem key_sum (a : Size Y X Z B M s P) :
    (∑ k ∈ keys X Y Z, (size k)⁻¹) ≤ (X:ℝ)^2 * (Y:ℝ)^8 := by
  rw [keys,sum_product]
  simp only [size, sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left a.harm (by positivity)).trans_eq ?_
  ring

end HD03.Graph
end
end

-- GraphHarm
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

theorem harmonics (k : ℕ) :
    (∑ h ∈ Icc 1 (2^k:ℕ), (h:ℝ)⁻¹) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let K : ℕ := 2^k
    have hk : 0 < K := by unfold K; positivity
    have hK : (0:ℝ) < K := by positivity
    have hh : Icc 1 (2^(k+1)) = Icc 1 K ∪ Ioc K (K*2) := by
      rw [pow_succ]
      ext x
      simp only [mem_Icc,mem_union,mem_Ioc]
      change 1 ≤ x ∧ x ≤ K*2 ↔ _
      omega
    have hd : Disjoint (Icc 1 K) (Ioc K (K*2)) :=
      disjoint_left.mpr fun i hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
    have htail : ∑ i ∈ Ioc K (K*2), (i:ℝ)⁻¹ ≤ 1 := by
      have hu := sum_le_sum (s:=Ioc K (K*2)) (fun i hi =>
        inv_anti₀ hK (show (K:ℝ) ≤ i by exact_mod_cast (mem_Ioc.mp hi).1.le))
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show K*2 - K = K by omega,mul_inv_cancel₀ hK.ne'] at hu
      exact hu
    rw [hh,sum_union hd,Nat.cast_succ]
    exact add_le_add ih htail

theorem harmonics_budget (hy : 10000000000 ≤ Y) (h : Y = 2^s) :
    (∑ i ∈ Icc 1 (Y^187500001), (i:ℝ)⁻¹) ≤ (Y:ℝ)^2 := by
  have hs : (s:ℝ) ≤ Y := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le.trans_eq h.symm
  have hb : (10000000000:ℝ) ≤ Y := by exact_mod_cast hy
  have he : Y^187500001 = 2^(s*187500001) := by rw [h,pow_mul]
  rw [he]
  refine (harmonics _).trans ?_
  push_cast
  nlinarith

end HD03.Graph
end
end
