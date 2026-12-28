import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Sound

namespace Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
namespace Z11Compact
open Z11

private theorem eq_choose_row {α : Type} (n m : Nat) (x y : α) :
    (bif Nat.beq n m then x else y) = (if n = m then x else y) := by
  by_cases h : n = m
  · rw [ite_eq_left h, Nat.beq_eq.mpr h]; rfl
  rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]; rfl

theorem gap_ok {P a b x : Nat} (hc : gap P a b = true)
    (hp : x.Prime) (hx : 16 < x) (ho : Odd x) (hg : 3 % Nat.gcd P (x-1) = 0)
    (hl : a ≤ x) (hu : x < b) : False := by
  have h : ∀ k d j : Nat, jump P d k j = true → ∀ i, j ≤ i → i < d → drop P (2*i+1) = true := by
    intro k d
    induction k with
    | zero =>
      intro j ht i h1 h2
      rw [jump,Nat.ble_eq] at ht
      omega
    | succ k ih =>
      intro j ht i h1 h2
      rw [jump,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at ht
      rcases ht with ht|⟨hf,hr⟩
      · omega
      rcases eq_or_lt_of_le h1 with rfl|hle
      · exact hf
      exact ih _ hr i hle h2
  obtain ⟨i,rfl⟩ := ho
  have bad := h 700 (b/2) (a/2) hc i (by omega) (by omega)
  rw [drop_off hp hx hg] at bad
  contradiction

def Field (P T m : Nat) := Odd P ∧ Even T ∧ 4 ≤ T ∧ P < T ∧ 16 ≤ m

def Block (P T m r a b : Nat) :=
  ∀ x, a ≤ x → x < b → ∀ xs, Field P T m → ¬tailOK P T m (r+3) (x::xs)

theorem Block.join {P T m r a b c : Nat} (h : Block P T m r a b) (g : Block P T m r b c) :
    Block P T m r a c := by
  intro x ha hc
  by_cases h' : x < b
  · exact h x ha h'
  · exact g x (not_lt.mp h') hc

theorem gap_block {P T m r a b : Nat} (hc : gap P a b = true) : Block P T m r a b := by
  rintro x hl hu xs ⟨hp,ht,hT,hpt,hm⟩ hs
  obtain ⟨_,_,_,hg,_⟩ := step_bounds (r:=r+1) hp ht hT hpt (by omega) hs
  obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
  exact gap_ok hc hx (by omega) ho hg hl hu

theorem scan_block {P T m k a b c : Nat} (hc : scan P T b k a c = true) :
    Block P T m 0 a b := by
  induction k generalizing a c with
  | zero => contradiction
  | succ k ih =>
    rw [scan,eq_choose_row] at hc
    split at hc
    · exact gap_block hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hleft,hpoint⟩,hright⟩ := hc
    intro x ha hb
    rcases lt_trichotomy x (Nat.add a (Nat.mod c 2048)) with h|h|h
    · exact gap_block hleft x ha h
    · subst x
      rintro xs ⟨hp,ht,hT,hpt,hm⟩ hs
      obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds (r:=1) hp ht hT hpt (by omega) hs
      obtain ⟨_,ho,hmx⟩ := hs.2.1 _ List.mem_cons_self
      exact point_ok hpoint (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by change 0 < _ - 1;omega))) hlt (by omega) hrest
    · exact ih hright x h hb

theorem Ys.block {P T m a b : Nat} (hc : Ys P T a b) : Block P T m 0 a b := by
  induction hc with
  | join _ _ hl hr => exact hl.join hr
  | @leaf a b cs h =>
    induction cs generalizing a with
    | nil =>
      rw [batch,Nat.ble_eq] at h
      intro x ha hb
      omega
    | cons c cs ih =>
      rw [batch,Bool.and_eq_true] at h
      intro x ha hb
      rcases lt_or_ge x (a+1200) with ht|ht
      · exact scan_block h.1 x ha (lt_min hb ht)
      exact ih h.2 x ht hb

theorem Block.sufficient {P T m r : Nat} (hc : Block P T m r (start m T (T-P)) (finish (r+1) P T))
    (hf : Field P T m) (xs : List Nat) : ¬tailOK P T m (r+3) xs := by
  intro hs
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨hp,ht,hT,hpt,hm⟩ := hf
    obtain ⟨hl,hu,_⟩ := step_bounds (r:=r+1) hp ht hT hpt (by omega) hs
    exact hc x hl hu xs ⟨hp,ht,hT,hpt,hm⟩ hs

theorem Xs.block {P T m a b : Nat} (hc : Xs P T a b) : Block P T m 1 a b := by
  induction hc with
  | join _ _ hl hr => exact hl.join hr
  | hole h => exact gap_block h
  | @step a x h g =>
    intro u ha hu
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hl|rfl
    · exact gap_block h u ha hl
    rintro xs ⟨hp,ht,hT,hpt,hm⟩ hs
    obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds (r:=2) hp ht hT hpt (by omega) hs
    obtain ⟨_,ho,hmx⟩ := hs.2.1 _ List.mem_cons_self
    exact Block.sufficient (m:=u) g.block ⟨hp.mul ho,ht.mul_right _,hT.trans
      (Nat.le_mul_of_pos_right _ (by omega)),hlt,by omega⟩ xs hrest


open Zed08

theorem exclude {a b x y u v : ℕ} (s : Xs 70635 70656 a b)
    (hx : a ≤ x) (hx' : x < b) (hm : 277 < x)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (px : x.Prime) (py : y.Prime) (pu : u.Prime) (pv : v.Prime) :
    70635*x*y*u*v ≠ 70656*(x-1)*(y-1)*(u-1)*(v-1)+3 := by
  intro he
  apply s.block (m:=277) x hx hx' [y,u,v] (by unfold Field; decide)
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hpr : i.Prime := by rcases hi with rfl|rfl|rfl|rfl <;> assumption
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
      mul_one,← mul_assoc]
    exact he

end Z11Compact

end Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
