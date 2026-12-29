import Conjectures.TriangleLogSaving.Hd01.Slabs
import Conjectures.TriangleLogSaving.Hd01.Factors
import Conjectures.TriangleLogSaving.Hd01.CommonSlope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Frame
section
open Finset Filter Real
noncomputable section
namespace HD01


def third (z u v : ℕ) := 3*u+(z-1)*v
def fourth (z u v : ℕ) := 2*u+z*v
def center (z u v : ℕ) := 3*(z+2)*(3*u+z*v)

structure Frame (X Z z u v : ℕ) : Prop where
  xpos : 0 < X
  zmin : 4 ≤ Z
  zlo : Z ≤ z
  zhi : z ≤ 2*Z
  zmod : z % 4 = 1
  urange : slab X 1 u
  vrange : slab X Z v

namespace Frame

variable {X Z z u v : ℕ} (f : Frame X Z z u v)
include f

theorem zone : 1 ≤ z := le_trans (le_trans (by decide) f.zmin) f.zlo

theorem ub : X ≤ u ∧ u ≤ 2*X := by
  simpa only [one_mul] using And.intro f.urange.1 f.urange.2.1

theorem vb : X ≤ z*v ∧ z*v ≤ 4*X := by
  refine ⟨f.vrange.1.trans (Nat.mul_le_mul_right _ f.zlo),?_⟩
  refine (Nat.mul_le_mul_right _ f.zhi).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 f.vrange.2.1).trans_eq (by ring)

theorem thirds : X ≤ third z u v ∧ third z u v ≤ 10*X := by
  have := f.ub
  have := f.vb
  have := Nat.mul_le_mul_right v (Nat.sub_le z 1)
  unfold third
  omega

theorem fourths : X ≤ fourth z u v ∧ fourth z u v ≤ 8*X := by
  have := f.ub
  have := f.vb
  unfold fourth
  omega

theorem normal : Z*X ≤ center z u v ∧ center z u v ≤ 75*Z*X := by
  have hm : X ≤ 3*u+z*v ∧ 3*u+z*v ≤ 10*X := by have := f.vb; have := f.ub; omega
  have hzl := f.zlo
  have hzu := f.zhi
  have hz := f.zmin
  refine ⟨Nat.mul_le_mul (by omega) hm.1,?_⟩
  calc
    _ ≤ (3*(z+2))*(10*X) := Nat.mul_le_mul_left _ hm.2
    _ = (3*(z+2)*10)*X := by ring
    _ ≤ 75*Z*X := Nat.mul_le_mul_right _ (by omega)

theorem lower : X ≤ center z u v :=
  (Nat.le_mul_of_pos_left X (by have := f.zmin; omega : 0 < Z)).trans f.normal.1

theorem parity : Odd z ∧ Odd (z+2) ∧ Odd u ∧ Odd v ∧ Odd (third z u v) ∧
    Odd (fourth z u v) ∧ 4 ∣ center z u v := by
  have hz := f.zmod
  have hu := f.urange.2.2
  have hv := f.vrange.2.2
  have hzv : z*v % 4 = 1 := by rw [Nat.mul_mod, hz,hv]
  have hsub : (z-1)*v + v = z*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.zone]
  unfold third fourth center
  refine ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    dvd_mul_of_dvd_right (by omega) _⟩

theorem sum_last :
    3*z*third z u v + 9*fourth z u v = center z u v := by
  let a := z-1
  have hz : z = a+1 := (Nat.sub_add_cancel f.zone).symm
  change 3*z*(3*u+a*v) + 9*(2*u+z*v) = 3*(z+2)*(3*u+z*v)
  rw [hz]
  ring

theorem sum_other : 3*(z+2)*third z u v + 3*(z+2)*v = center z u v := by
  have ht : (z-1)*v + v = z*v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel f.zone]
  unfold third center
  rw [← mul_add, add_assoc, ht]

end Frame

end HD01
end
end

-- Part
section
open Finset Filter Real
noncomputable section
namespace HD01


/-- A coordinate realized as a small multiplier times a specified large prime. -/
structure Part (Y : ℕ) (S : Finset ℕ) (a b m : ℕ) where
  t : ℕ
  r : ℕ
  p : ℕ
  h : ℕ
  ht : t ∈ S
  bandp : p ∈ band Y b (b+4)
  pkt : Packet Y t r p h
  value : t*r*p*h = m

namespace Part
variable {Y P : ℕ} {S : Finset ℕ} {a b m : ℕ}

theorem exists_of_pos [Fact P.Prime] (hp : P ≤ Y^2001) (rd : RangeData Y S a b)
    (x : ZMod P) (hv : 0 < mults (products Y S a b) x) :
    Nonempty (Part Y S a b x.val) := by
  obtain ⟨w,hw,hz,hdiv⟩ := mults_mem_iff.mp hv
  obtain ⟨t,ht,r,hr,p,hpp,rfl⟩ := mem_products.mp hw
  obtain ⟨h,hh⟩ := hdiv
  have hp' : 0 < h := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hh
    exact hz hh)
  exact ⟨⟨t,r,p,h,ht,hpp,rd.packet ht hr hpp hp'
    ((le_of_eq hh.symm).trans (x.val_lt.le.trans hp)),hh.symm⟩⟩

variable (c : Part Y S a b m)

def seed := c.t * c.r * c.h

theorem seed_mul : c.seed * c.p = m := by
  rw [seed,mul_right_comm]
  exact c.value

theorem prime : c.p.Prime := c.pkt.pp
theorem lower : Y^b < c.p := (mem_band.mp c.bandp).2.1
theorem upper : c.p ≤ Y^(b+4) := (mem_band.mp c.bandp).2.2
theorem seed_pos : 0 < c.seed :=
  Nat.mul_pos (Nat.mul_pos c.pkt.base.pos c.pkt.rp.pos) c.pkt.hpos
include c
theorem seed_odd (hm : Odd m) : Odd c.seed := by
  rw [← c.seed_mul] at hm
  exact (Nat.odd_mul.mp hm).1

theorem divides : c.p ∣ m := ⟨c.seed, c.seed_mul.symm.trans (mul_comm _ _)⟩

theorem other (hy : 2 ≤ Y) {q : ℕ} (hq : q.Prime) (hl : Y^1376 < q)
    (hne : q ≠ c.p) : ¬ q ∣ m := by
  rw [← c.seed_mul]
  intro hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact hl.not_ge ((Nat.le_of_dvd c.seed_pos hd).trans (c.pkt.smaller hy))
  exact hne ((Nat.prime_dvd_prime_iff_eq hq c.prime).mp hd)

end Part

theorem slice_of_light {P Y A a b : ℕ} [Fact P.Prime] {D : Finset ℕ}
    {x : ZMod P} (hp : 0 < light Y A D a b x) :
    slab (Y^2000) A x.val ∧ 0 < mults (products Y D a b) x := by
  have hh : 0 ≤ mass D := sum_nonneg (by intros; positivity)
  have hv : 0 < slice (Y^2000) A (products Y D a b) x := by
    by_contra! hv
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hv) hh)
  unfold slice at hv
  split at hv
  · exact ⟨by assumption,hv⟩
  · exact (lt_irrefl _ hv).elim

end HD01
end
end

-- Support
section
open Finset Filter Real
noncomputable section
namespace HD01


variable {Y Z d P z u v : ℕ} [Fact P.Prime] {D : Finset ℕ}

def Parts (Y z u v : ℕ) (D : Finset ℕ) : Prop :=
  Nonempty (Part Y D 400 1456 u) ∧ Nonempty (Part Y D 480 1376 v) ∧
  Nonempty (Part Y {1} 520 1456 (third z u v)) ∧
  Nonempty (Part Y {1} 600 1376 (fourth z u v))

theorem Sample.extract (h : Sample Y Z d P z D) (x : ZMod P × ZMod P)
    (hx : x ∈ pool Y Z z D) :
    Frame (Y^2000) Z z x.1.val x.2.val ∧ Parts Y z x.1.val x.2.val D := by
  have s := h.scale
  obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hx
  obtain ⟨hu,h1'⟩ := slice_of_light h1
  obtain ⟨hv,h2'⟩ := slice_of_light h2
  have f : Frame (Y^2000) Z z x.1.val x.2.val :=
    ⟨s.ypow _,s.z,h.low,h.high,h.cong,hu,hv⟩
  have u3 : (3*x.1 + (z-1 : ZMod P)*x.2).val = third z x.1.val x.2.val := by
    have ht : ((third z x.1.val x.2.val : ℕ) : ZMod P) = 3*x.1 + (z-1 : ZMod P)*x.2 := by
      simp only [third,Nat.cast_add,Nat.cast_mul,Nat.cast_sub f.zone,Nat.cast_one,
        Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [← ht, ZMod.val_natCast_of_lt (s.mod_lt _ (f.thirds.2.trans
      (Nat.mul_le_mul_right _ (by decide))))]
  have u4 : (2*x.1 + (z : ZMod P)*x.2).val = fourth z x.1.val x.2.val := by
    have ht : ((fourth z x.1.val x.2.val : ℕ) : ZMod P) = 2*x.1 + (z : ZMod P)*x.2 := by
      simp only [fourth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [← ht, ZMod.val_natCast_of_lt (s.mod_lt _ (f.fourths.2.trans
      (Nat.mul_le_mul_right _ (by decide))))]
  refine ⟨f,Part.exists_of_pos s.plarge ?_ _ h1',Part.exists_of_pos s.plarge ?_ _ h2',?_,?_⟩
  · exact RangeData.sparse s.hy s.dlow s.dup h.divs
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact RangeData.sparse s.hy s.dlow s.dup h.divs
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← u3]
    exact Part.exists_of_pos s.plarge (RangeData.dense s.hy
      (by decide) (by decide) (by decide) (by decide) (by decide)) _ h3
  · rw [← u4]
    exact Part.exists_of_pos s.plarge (RangeData.dense s.hy
      (by decide) (by decide) (by decide) (by decide) (by decide)) _ h4

end HD01
end
end

-- RFrame
section
open Finset

noncomputable section
namespace HD01

/-- Four indices, ordered as the corners 00, 01, 10, 11. -/
structure Rect (ι : Type) where
  a : ι
  b : ι
  c : ι
  e : ι

namespace Rect
variable {ι : Type}

def In (q : Rect ι) (S : Finset ι) : Prop :=
  q.a ∈ S ∧ q.b ∈ S ∧ q.c ∈ S ∧ q.e ∈ S

def pts (q : Rect ι) : Finset ι := by
  classical
  exact {q.a, q.b, q.c, q.e}

theorem mem_pts {q : Rect ι} {i : ι} :
    i ∈ q.pts ↔ i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.e := by
  classical
  simp [pts]

theorem In.subset {q : Rect ι} {S : Finset ι} (h : q.In S) : q.pts ⊆ S := by
  intro i hi
  rcases mem_pts.mp hi with rfl | rfl | rfl | rfl
  exact h.1
  exact h.2.1
  exact h.2.2.1
  exact h.2.2.2

theorem In.mono {q : Rect ι} {S T : Finset ι} (h : q.In S) (hs : S ⊆ T) : q.In T :=
  ⟨hs h.1, hs h.2.1, hs h.2.2.1, hs h.2.2.2⟩

theorem card_pts (q : Rect ι) : q.pts.card ≤ 4 := by
  classical
  unfold pts
  refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
  simpa using card_le_two (a := q.c) (b := q.e)

def Sep (Q : Finset (Rect ι)) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint q.pts r.pts

theorem pack (G : Rect ι → Prop) (S : Finset ι) :
    ∃ (Q : Finset (Rect ι)) (R : Finset ι),
      (∀ q ∈ Q, q.In S ∧ G q) ∧ Sep Q ∧ R ⊆ S ∧
      (∀ q, q.In R → ¬ G q) ∧ S.card ≤ R.card + 4 * Q.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ q, q.In S ∧ G q
    · obtain ⟨q,hq,hg⟩ := h
      have ha : q.a ∈ q.pts := mem_pts.mpr (.inl rfl)
      have hlt : S \ q.pts ⊂ S :=
        ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh hq.1)).2 ha⟩
      obtain ⟨Q,R,hQ,hsep,hR,hr,hcard⟩ := ih _ hlt
      have hdis (r : Rect ι) (hr : r ∈ Q) : Disjoint q.pts r.pts := by
        exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hQ r hr).1.subset hy)).2 hx
      have hnot : q ∉ Q := fun he => disjoint_left.mp (hdis q he) ha ha
      refine ⟨insert q Q, R, ?_, ?_, Subset.trans hR hlt.1, hr, ?_⟩
      · intro r hr'
        rcases mem_insert.mp hr' with rfl | h'
        · exact ⟨hq,hg⟩
        · exact ⟨(hQ r h').1.mono hlt.1, (hQ r h').2⟩
      · intro r hr' w hw hne
        rcases mem_insert.mp hr' with rfl | h' <;> rcases mem_insert.mp hw with rfl | hw'
        · exact (hne rfl).elim
        · exact hdis _ hw'
        · exact (hdis _ h').symm
        · exact hsep _ h' _ hw' hne
      · rw [card_insert_of_notMem hnot]
        rw [card_sdiff_of_subset hq.subset] at hcard
        have := q.card_pts
        omega
    · exact ⟨∅, S, by simp, by simp [Sep], Subset.rfl, fun q hq hg => h ⟨q,hq,hg⟩, by simp⟩

end Rect
end HD01
end
end

-- RCount
section
open Finset
noncomputable section
namespace HD01.Grid

/-- Labels at distance less than g from i. -/
def close (T : Finset ℕ) (g : ℝ) (i : ℕ) : Finset ℕ :=
  T.filter fun j => |(i:ℝ) - j| < g

def Full (w : ℕ → ℕ → ℝ) (i j k l : ℕ) : Prop :=
  0 < w i k ∧ 0 < w i l ∧ 0 < w j k ∧ 0 < w j l

variable {T : Finset ℕ} {g N m B : ℝ} {w : ℕ → ℕ → ℝ}

private theorem few (hT : (T.card : ℝ) ≤ N)
    (hc : ∀ i ∈ T, ((close T g i).card : ℝ) ≤ m)
    (hw : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ w i j ∧ w i j ≤ B)
    (hx : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, Full w i j k l →
      |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g)
    {k l : ℕ} (hk : k ∈ T) (hl : l ∈ T) :
    (∑ i ∈ T, w i k * w i l) ≤ (if l ∈ close T g k then N else m) * B^2 := by
  let s := T.filter fun i => 0 < w i k ∧ 0 < w i l
  have hs (i) (hi : i ∈ s) := mem_filter.mp hi
  have bound : (s.card:ℝ) ≤ (if l ∈ close T g k then N else m) := by
    split
    · exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hT
    · rename_i ha
      rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
      · rw [he,card_empty,Nat.cast_zero]
        exact le_trans (Nat.cast_nonneg _) (hc k hk)
      have hsub : s ⊆ close T g i := by
        intro j hj
        refine mem_filter.mpr ⟨(hs j hj).1, ?_⟩
        exact (hx i (hs i hi).1 j (hs j hj).1 k hk l hl
          ⟨(hs i hi).2.1,(hs i hi).2.2,(hs j hj).2⟩).resolve_right
          (fun h => ha (mem_filter.mpr ⟨hl,h⟩))
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hc i (hs i hi).1)
  calc
    _ = ∑ i ∈ s, w i k * w i l := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro i hi hn
      have hn' : ¬ (0 < w i k ∧ 0 < w i l) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      by_cases hp : 0 < w i k
      · rw [le_antisymm (le_of_not_gt (fun h => hn' ⟨hp,h⟩)) (hw i hi l hl).1, mul_zero]
      · rw [le_antisymm (le_of_not_gt hp) (hw i hi k hk).1, zero_mul]
    _ ≤ ∑ _i ∈ s, B^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul (hw i (hs i hi).1 k hk).2 (hw i (hs i hi).1 l hl).2
        (hs i hi).2.2.le ((hs i hi).2.1.le.trans (hw i (hs i hi).1 k hk).2)
    _ = (s.card:ℝ)*B^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (sq_nonneg _)

theorem bound (hT : (T.card : ℝ) ≤ N)
    (hc : ∀ i ∈ T, ((close T g i).card : ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (hb : 0 ≤ B)
    (hw : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ w i j ∧ w i j ≤ B)
    (hx : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, Full w i j k l →
      |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g)
    {a : ℝ} (ha : 0 ≤ a) (hma : 2 * m ≤ a^2 * N) :
    (∑ i ∈ T, ∑ k ∈ T, w i k) ≤ a * N^2 * B := by
  have inner (k : ℕ) (hk : k ∈ T) :
      (∑ l ∈ T, ∑ i ∈ T, w i k * w i l) ≤ (m * N + N * m) * B^2 := by
    calc
      _ ≤ ∑ l ∈ T, ((if l ∈ close T g k then N else 0) + m) * B^2 := by
        refine sum_le_sum fun l hl => (few hT hc hw hx hk hl).trans ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        split <;> simp [hm]
      _ = (((close T g k).card:ℝ) * N + T.card * m) * B^2 := by
        rw [← sum_mul,sum_add_distrib, ← sum_filter,
          filter_mem_eq_inter, inter_eq_right.mpr (show close T g k ⊆ T from filter_subset _ _),sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact hc k hk
  have hs : (∑ i ∈ T, (∑ k ∈ T, w i k)^2) ≤ N * ((m*N + N*m) * B^2) := by
    calc
      _ = ∑ k ∈ T, ∑ l ∈ T, ∑ i ∈ T, w i k * w i l := by
        simp_rw [sq, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
      _ ≤ ∑ _k ∈ T, (m*N + N*m) * B^2 := sum_le_sum inner
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun i => ∑ j ∈ T, w i j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := cs
    _ ≤ N * (N * ((m*N + N*m) * B^2)) :=
      mul_le_mul hT hs (sum_nonneg (fun _ _ => sq_nonneg _)) hn
    _ = 2*m * (N^3 * B^2) := by ring
    _ ≤ a^2 * N * (N^3 * B^2) := mul_le_mul_of_nonneg_right hma (by positivity)
    _ = _ := by ring

end HD01.Grid
end
end

-- RApply
section
open Finset
noncomputable section
namespace HD01.Grid

variable {ι κ : Type}

def Pattern (r c : ι → ℕ) (g : ℝ) (q : Rect ι) : Prop :=
  r q.a = r q.b ∧ r q.c = r q.e ∧ c q.a = c q.c ∧ c q.b = c q.e ∧
  g ≤ (r q.c : ℝ) - r q.a ∧ g ≤ (c q.b : ℝ) - c q.a

def Same (f : ι → κ) (q : Rect ι) : Prop :=
  f q.b = f q.a ∧ f q.c = f q.a ∧ f q.e = f q.a

def part (s : Finset ι) (r c : ι → ℕ) (i j : ℕ) :=
  (s.filter fun x => r x = i).filter fun x => c x = j

theorem mem_part {s : Finset ι} {r c : ι → ℕ} {i j : ℕ} {x : ι} :
    x ∈ part s r c i j ↔ (x ∈ s ∧ r x = i) ∧ c x = j := by simp only [part,mem_filter]

private theorem get_rect (s : Finset ι) (r c : ι → ℕ) (g : ℝ)
    (hx : ∀ q, q.In s → ¬ Pattern r c g q)
    {i j k l : ℕ}
    (hf : Full (fun i j => ((part s r c i j).card:ℝ)) i j k l) :
    |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g := by
  have pick (i j : ℕ) (h : 0 < ((part s r c i j).card:ℝ)) :
      ∃ y ∈ s, r y = i ∧ c y = j := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp h)
    exact ⟨y,(mem_part.mp hy).1.1,(mem_part.mp hy).1.2,(mem_part.mp hy).2⟩
  obtain ⟨x00,h00,h0,hk⟩ := pick _ _ hf.1
  obtain ⟨x01,h01,h1,hl⟩ := pick _ _ hf.2.1
  obtain ⟨x10,h10,h2,hk'⟩ := pick _ _ hf.2.2.1
  obtain ⟨x11,h11,h3,hl'⟩ := pick _ _ hf.2.2.2
  by_contra! h
  rcases le_abs.mp h.1 with hA | hA <;> rcases le_abs.mp h.2 with hB | hB
  · apply hx ⟨x11,x10,x01,x00⟩ ⟨h11,h10,h01,h00⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and] using And.intro hA hB
  · apply hx ⟨x10,x11,x00,x01⟩ ⟨h10,h11,h00,h01⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB
  · apply hx ⟨x01,x00,x11,x10⟩ ⟨h01,h00,h11,h10⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB
  · apply hx ⟨x00,x01,x10,x11⟩ ⟨h00,h01,h10,h11⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB

theorem card_fibres {S : Finset ι} {T : Finset κ} [DecidableEq κ]
    {r : ι → κ} (hs : ∀ x ∈ S, r x ∈ T) :
    (S.card:ℝ) = ∑ i ∈ T, ((S.filter fun x => r x = i).card:ℝ) := by
  exact_mod_cast card_eq_sum_card_fiberwise hs

theorem unfilled {T : Finset ℕ} {g N m a B : ℝ} {S : Finset ι} {r c : ι → ℕ}
    (ht : (T.card:ℝ) ≤ N) (hc : ∀ i ∈ T, ((close T g i).card:ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (ha : 0 ≤ a) (hma : 2*m ≤ a^2*N)
    (hr : ∀ x ∈ S, r x ∈ T ∧ c x ∈ T) (hb : 0 ≤ B)
    (hw : ∀ i ∈ T, ∀ j ∈ T, ((part S r c i j).card:ℝ) ≤ B)
    (hx : ∀ q, q.In S → ¬ Pattern r c g q) :
    (S.card:ℝ) ≤ a * N^2 * B := by
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, ((part S r c i j).card:ℝ) := by
      rw [card_fibres (r := r) (T := T) (fun x h => (hr x h).1)]
      refine sum_congr rfl fun i _ => card_fibres (r := c) ?_
      exact fun x h => (hr x (mem_filter.mp h).1).2
    _ ≤ _ := bound ht hc hn hm hb (fun i hi j hj => ⟨Nat.cast_nonneg _, hw i hi j hj⟩)
      (fun _ _ _ _ _ _ _ _ => get_rect S r c g hx) ha hma

end HD01.Grid
end
end

-- RPack
section
open Finset
noncomputable section
namespace HD01.Grid

variable {ι κ : Type} [DecidableEq κ]

/-- A weighted packing bound. The capacities can depend on the whole profile. -/
theorem collect {S : Finset ι} {r c : ι → ℕ} {f : ι → κ}
    {T : Finset ℕ} {F : Finset κ} {g N m a : ℝ} {B : κ → ℝ}
    (ht : (T.card:ℝ) ≤ N) (hc : ∀ i ∈ T, ((close T g i).card:ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (ha : 0 ≤ a) (hma : 2*m ≤ a^2*N)
    (hr : ∀ x ∈ S, r x ∈ T ∧ c x ∈ T)
    (hf : ∀ x ∈ S, f x ∈ F) (hb : ∀ u ∈ F, 0 ≤ B u)
    (hw : ∀ u ∈ F, ∀ i ∈ T, ∀ j ∈ T,
      ((part (S.filter fun x => f x = u) r c i j).card:ℝ) ≤ B u) :
    ∃ Q : Finset (Rect ι), (∀ q ∈ Q, q.In S ∧ Pattern r c g q ∧ Same f q) ∧
      Rect.Sep Q ∧ (S.card:ℝ) ≤ a * N^2 * (∑ u ∈ F, B u) + 4 * Q.card := by
  classical
  obtain ⟨Q,R,hQ,hsep,hr',hnone,hs⟩ := Rect.pack (fun q => Pattern r c g q ∧ Same f q) S
  refine ⟨Q,hQ,hsep,?_⟩
  have hrem (u) (hu : u ∈ F) :
      ((R.filter fun x => f x = u).card:ℝ) ≤ a * N^2 * B u := by
    refine unfilled ht hc hn hm ha hma
      (fun x h => hr x (hr' (mem_filter.mp h).1)) (hb u hu) ?_ ?_
    · intro i hi j hj
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hw u hu i hi j hj)
      exact filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _ hr'))
    · intro q hq hpa
      have h₀ := (mem_filter.mp hq.1).2
      refine hnone q (hq.mono (filter_subset _ _)) ⟨hpa, ?_⟩
      exact ⟨(mem_filter.mp hq.2.1).2.trans h₀.symm,
        (mem_filter.mp hq.2.2.1).2.trans h₀.symm,
        (mem_filter.mp hq.2.2.2).2.trans h₀.symm⟩
  have hrest : (R.card:ℝ) ≤ a * N^2 * (∑ u ∈ F, B u) := by
    rw [card_fibres (T := F) (r := f) (fun x h => hf x (hr' h)), mul_sum]
    exact sum_le_sum hrem
  exact le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ (R.card:ℝ) + 4 * Q.card)
    (add_le_add_left hrest _)

end HD01.Grid
end
end
