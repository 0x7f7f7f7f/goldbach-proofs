import Conjectures.OddPerfect.ZelinskyZ12First103.GenCell
import Conjectures.OddPerfect.ZelinskyZ12First103.Box

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

open Screen103
namespace Z12Gen
open Z12Reduce

def Rect.trim (b : Rect) : Rect :=
  { b with y0 := 2*(b.y0/2)+1, y1 := 2*((b.y1-1)/2)+1 }

def ranges (F : Param) (b : Rect) (c : Hull) : List (ℕ × ℕ) :=
  [(3,3),(5,5),(F.c,F.c),(F.d,F.d),(F.x,F.x),(b.y0,b.y1),(c.ul,c.uh),(c.vl,c.vh)]

def capW (F : Param) (b : Rect) (c : Hull) :=
  (F.A b.y1*(c.uh-1)-F.k)/(max 1 c.vl)

def viable (F : Param) (b : Rect) (c : Hull) : Bool :=
  let top := capW F b c
  decide (c.ul ≤ c.uh ∧ c.vl ≤ c.vh ∧ 0 < top ∧
      F.A b.y0*(c.ul-1) ≤ (2*((top-1)/2)+1)*c.vh+F.k)

def checkCell (F : Param) (b : Rect) : Bool :=
  let c := b.enclose F
  if b.y0 ≤ b.y1 ∧ viable F b c = true then
    checkBox 200000000000 b.lo b.hi (ranges F b c)
  else true

variable {F : Param} {n y u v : ℕ} {b : Rect}

theorem trim_holds (h : b.Holds y n) (ho : Odd y) : b.trim.Holds y n := by
  simp only [Rect.trim,Rect.Holds] at h ⊢
  obtain ⟨k,hk⟩ := ho
  omega

private theorem viable_of (s : Case F n y u v) (h : b.Holds y (rad n))
    {c : Hull} (hc : c.Holds u v) : viable F b c = true := by
  obtain ⟨ul,uh,vl,vh⟩ := hc
  have hvpos := s.yp.pos.trans_le (s.yu.trans s.uv)
  have hwh : F.W y u ≤ capW F b c := by
    unfold capW
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le (le_max_left _ _))).mpr
    have hw := Nat.mul_le_mul_left (F.W y u) (max_le (show 1 ≤ v from hvpos) vl)
    have hhh := s.eq.le.trans (Nat.mul_le_mul (A_mono h.2.1)
      (Nat.sub_le_sub_right uh 1))
    omega
  have hodd := s.wOdd
  obtain ⟨k,hk⟩ := hodd
  have htop : F.W y u ≤ 2*((capW F b c-1)/2)+1 := by omega
  unfold viable
  dsimp only
  apply decide_eq_true
  refine ⟨ul.trans uh,vl.trans vh,by omega,?_⟩
  exact (Nat.mul_le_mul (A_mono h.1) (Nat.sub_le_sub_right ul 1)).trans
    (s.eq.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul htop vh) _))

theorem checkCell_sound (s : Case F n y u v) (h : b.Holds y (rad n))
    (hy : F.B < b.y0) (hc : checkCell F b = true) : False := by
  have hv := enclose_sound s h hy
  have ht := viable_of s h hv
  obtain ⟨hul,huh,hvl,hvh⟩ := hv
  unfold checkCell at hc
  dsimp only at hc
  rw [ite_eq_left ⟨h.1.trans h.2.1,ht⟩] at hc
  have hbox : List.Forall₂ inBox (F.support y u v) (ranges F b (b.enclose F)) :=
    .cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩
      (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨h.1,h.2.1⟩
        (.cons ⟨hul,huh⟩ (.cons ⟨hvl,hvh⟩ .nil)))))))
  exact screen_box s.n2 s.prim rfl s.bad s.gap s.primes s.nodup hbox h.2.2.1 h.2.2.2
    (by decide : 0 < 200000000000) hc

inductive Plan
  | drop
  | keep
  | Y (m : ℕ) (left right : Plan)
  | R (m : ℕ) (left right : Plan)

def check (F : Param) (boxes : List Rect) : Plan → Rect → Bool
  | .drop,b => checkCell F b.trim
  | .keep,b => boxes.any fun c =>
      decide (c.y0 ≤ b.trim.y0 ∧ b.trim.y1 ≤ c.y1 ∧ c.lo ≤ b.lo ∧ b.hi ≤ c.hi)
  | .Y m l r,b => check F boxes l {b with y1 := min b.y1 m} &&
      check F boxes r {b with y0 := max b.y0 (m+1)}
  | .R m l r,b => check F boxes l {b with hi := min b.hi m} &&
      check F boxes r {b with lo := max b.lo (m+1)}

variable {boxes : List Rect} {t : Plan}

theorem check_sound (s : Case F n y u v) (h : b.Holds y (rad n))
    (hy : F.B < b.y0) (hc : check F boxes t b = true) : ∃ c ∈ boxes, c.Holds y (rad n) := by
  induction t generalizing b with
  | drop =>
    have ht : F.B < b.trim.y0 := by simp only [Rect.trim]; omega
    exact (checkCell_sound s (trim_holds h s.yo) ht hc).elim
  | keep =>
    rw [check] at hc
    obtain ⟨c,hm,hc⟩ := List.any_eq_true.mp hc
    have ht := of_decide_eq_true hc
    have h' := trim_holds h s.yo
    exact ⟨c,hm,ht.1.trans h'.1,h'.2.1.trans ht.2.1,ht.2.2.1.trans h.2.2.1,
      h.2.2.2.trans ht.2.2.2⟩
  | Y m l r ihl ihr =>
    rw [check, Bool.and_eq_true] at hc
    by_cases ht : y ≤ m
    · apply ihl _ (by exact hy) hc.1
      simp only [Rect.Holds] at h ⊢
      omega
    · apply ihr _ (hy.trans_le (le_max_left _ _)) hc.2
      simp only [Rect.Holds] at h ⊢
      omega
  | R m l r ihl ihr =>
    rw [check, Bool.and_eq_true] at hc
    by_cases ht : rad n ≤ m
    · apply ihl _ (by exact hy) hc.1
      simp only [Rect.Holds] at h ⊢
      omega
    · apply ihr _ (by exact hy) hc.2
      simp only [Rect.Holds] at h ⊢
      omega

def root (F : Param) : Rect := ⟨F.B+1,3*F.B,F.K*F.B^3,324*F.K*F.B^7⟩

theorem restrict (hf : Valid F) (hc : check F boxes t (root F) = true)
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,F.c,F.d,F.x,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,F.c,F.d,F.x,y,u,v].Pairwise (· < ·)) :
    ∃ r ∈ boxes, r.y0 ≤ y ∧ y ≤ r.y1 ∧ r.lo ≤ rad n ∧ rad n ≤ r.hi := by
  have s := case_of hf hn ho hk hpr hb hl hord
  exact check_sound s (b := root F) (root_bounds s) (Nat.lt_succ_self F.B) hc

end Z12Gen

end Conjectures.OddPerfect.ZelinskyZ12First103
