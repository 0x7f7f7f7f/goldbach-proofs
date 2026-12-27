import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.WideRowsProof
import Conjectures.OddPerfect.ZelinskyZ12First313.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace SmallRows
open Z12Pair Zed08

def baseP (c d : ℕ) := 15*c*d
def baseT (c d : ℕ) := 16*(c-1)*(d-1)

end SmallRows
namespace WideRows
open SmallRows

theorem hit {P T y u v t p : ℕ}
    (ht : T = t) (hp : P = 3*p) (hl : 1 < p) (hg : Nat.gcd p 3 = 1)
    (hy : 512 < y) (hu : y < u) (huv : u < v)
    (hpy : y.Prime) (hpu : u.Prime) (hpv : v.Prime)
    (hgy : Nat.gcd P (y-1) ∣ 3)
    (he : P*y*u*v = T*(y-1)*(u-1)*(v-1)+3) : Hit t p y := by
  have hgc : Nat.gcd (y-1) p = 1 := by
    apply Nat.eq_one_of_dvd_one
    have hd := Nat.gcd_dvd_right (y-1) p
    have hh := Nat.dvd_gcd (dvd_trans hd (show p ∣ P by rw [hp]; exact dvd_mul_left p 3))
      (Nat.gcd_dvd_left (y-1) p)
    have hs := Nat.dvd_gcd hd (dvd_trans hh hgy)
    rwa [hg] at hs

  let base := t*(y-1)
  let k := correction base
  let a := base*k/3
  let q := p*y*k
  let d := a-q
  let w := d*u-a
  have hk : 0 < k ∧ k ≤ 3 := by unfold k correction; split <;> omega
  have hpy' : 1 < p*y := hl.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < y))
  have hp0 : k < q := by
    unfold q
    exact lt_of_eq_of_lt (Nat.one_mul k).symm (Nat.mul_lt_mul_of_pos_right hpy' hk.1)
  have hq : P*y*k = 3*q := by rw [hp];unfold q;ring
  have ha : T*(y-1)*k = 3*a := by
    rw [ht]
    change base*k = 3*(base*k/3)
    unfold k correction
    split <;> omega
  change P*y*u*v = T*(y-1)*(u-1)*(v-1)+3 at he
  have eq : q*u*v = a*(u-1)*(v-1)+k := by
    have h : 3*q*u*v = 3*a*(u-1)*(v-1)+3*k := by
      rw [← hq,← ha]
      linear_combination k*he
    simp only [mul_assoc] at h ⊢
    omega
  have hlt : q*u < a*(u-1) := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right (v-1) hh
    rw [Nat.mul_sub_one (q*u) v] at hm
    have hm' := Nat.le_mul_of_pos_right q hpu.one_lt.le
    have := Nat.le_mul_of_pos_right (q*u) hpv.one_lt.le
    omega
  have hq' : q < a := Nat.lt_of_mul_lt_mul_right
    (hlt.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have h₁ : a < d*u := by
    unfold d
    rw [Nat.sub_mul]
    rw [Nat.mul_sub_one] at hlt
    omega
  have h₂ : w*(d*v-a) = q*a-d*k :=
    Zed08.pairProduct (d:=k) hq' h₁ hpu hpv huv
      (by rw [← mul_assoc,← mul_assoc]; exact eq)
  have hd : a-q = d := rfl
  have h₃ : w*v+k = a*(u-1) := by
    unfold w
    zify [show 1 ≤ u by omega, show 1 ≤ v by omega,h₁.le,hq'.le] at eq hd ⊢
    linear_combination -u*v*hd - eq
  have hw : w < a := by
    refine Nat.lt_of_mul_lt_mul_right (show w*v < a*v from ?_)
    exact lt_of_lt_of_le (by omega : w*v < a*(u-1))
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans huv.le))
  have hwp : 0 < w := Nat.sub_pos_of_lt h₁
  have hdp : 0 < d := Nat.sub_pos_of_lt hq'
  have hw' : w+a = d*u := Nat.sub_add_cancel h₁.le
  have hdiv : (a*(u-1)-k)/w = v := by
    rw [← h₃,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hwp]
  have gu : Nat.gcd u (Z12Fast.intervalProduct 9 0) = 1 := by
    rw [interval_eq]
    exact (hpu.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hpu (by omega))).gcd_eq_one
  have gv : Nat.gcd v (Z12Fast.intervalProduct 9 0) = 1 := by
    rw [interval_eq]
    exact (hpv.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hpv (by omega))).gcd_eq_one
  have good : reject k a d w = false := by
    change (Nat.ble 1 ((w+a) % d) ||
      (Nat.ble 2 (Nat.gcd ((w+a)/d) (Z12Fast.intervalProduct 9 0)) ||
       Nat.ble 2 (Nat.gcd ((a*((w+a)/d-1)-k)/w) (Z12Fast.intervalProduct 9 0)))) = false
    rw [hw',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hdp,hdiv,gu,gv]
    rfl
  have hzp : 0 < d*v-a :=
    Nat.sub_pos_of_lt (h₁.trans (Nat.mul_lt_mul_of_pos_left huv hdp))
  exact ⟨⟨hy,hpy,hgc⟩,h₂ ▸ Nat.mul_pos hwp hzp,w,hw,⟨d*v-a,h₂.symm⟩,good⟩

def Certifies (c d x t p l b : ℕ) :=
  let P := baseP c d*x
  let T := baseT c d*(x-1)
  T = t ∧ P = 3*p ∧ 1 < p ∧ Nat.gcd p 3 = 1 ∧
  512 < l ∧ l ≤ max (x+1) (T/(T-P)+1) ∧ (3*T-1)/(T-P) < b

end WideRows
namespace SmallRows
open Z12Pair Zed08

def Span (c d lo hi : ℕ) :=
  ∀ x : ℕ, lo ≤ x → x < hi → x.Prime → 3 % Nat.gcd (baseP c d) (x-1) = 0 →
    ∀ y u v : ℕ, x < y → y < u → u < v → y.Prime → u.Prime → v.Prime →
      let P := baseP c d*x
      let T := baseT c d*(x-1)
      max (x+1) (T/(T-P)+1) ≤ y → y ≤ (3*T-1)/(T-P) →
      Nat.gcd P (y-1) ∣ 3 → P*y*u*v ≠ T*(y-1)*(u-1)*(v-1)+3

theorem Span.join {c d lo hi m : ℕ} (h : Span c d lo m) (g : Span c d m hi) :
    Span c d lo hi := by
  intro x ha hb
  rcases lt_or_ge x m with H|H
  · exact h x ha H
  exact g x H hb

theorem Span.empty {c d lo hi : ℕ} (_hl : 512 < lo) (_hr : hi ≤ lo+2^10)
    (h : ∀ x ∈ Finset.Ico lo hi, x.Prime → 3 % Nat.gcd (baseP c d) (x-1) ≠ 0) :
    Span c d lo hi := by
  intro x hx hy hpx hg
  exact (h x (Finset.mem_Ico.mpr ⟨hx,hy⟩) hpx hg).elim

theorem Span.wide {c d x t p a b : ℕ}
    (h : WideRows.Certifies c d x t p a b) (r : WideRows.Chain t p a b) :
    Span c d x (x+1) := by
  intro i hi hj _ _ y u v _ hu huv hpy hpu hpv _ _ h₁ h₂ hgy he
  obtain rfl : i = x := by omega
  obtain ⟨ht,hp,hl,hg,hy',ha,hb⟩ := h
  exact r.sound y (ha.trans h₁) (h₂.trans_lt hb)
    (WideRows.hit ht hp hl hg (hy'.trans_le (ha.trans h₁)) hu huv hpy hpu hpv hgy he)

theorem Span.exclude {c d lo hi x y u v : ℕ} (s : Span c d lo hi)
    (hp : Odd (baseP c d)) (ht : Even (baseT c d)) (hpt : baseP c d < baseT c d)
    (ht' : 2 ≤ baseT c d) (hm : 256 < lo)
    (hx : lo ≤ x) (hx' : x < hi) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (px : x.Prime) (py : y.Prime) (pu : u.Prime) (pv : v.Prime) :
    baseP c d*x*y*u*v ≠ baseT c d*(x-1)*(y-1)*(u-1)*(v-1)+3 := by
  intro he
  have hs : Tail (baseP c d) (baseT c d) 256 4 [x,y,u,v] := by
    refine ⟨?_,?_,rfl,?_⟩
    · simp [List.pairwise_cons]
      omega
    · intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have hpr : p.Prime := by rcases h with rfl|rfl|rfl|rfl <;> assumption
      exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
    · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
        mul_one,← mul_assoc]
      exact he
  obtain ⟨_,_,hpx,hg,hs'⟩ := step_bounds (n:=2) hp ht hpt ht' (by decide) hs
  have hxo := px.odd_of_ne_two (by omega)
  have hT := ht'.trans (Nat.le_mul_of_pos_right (baseT c d) (show 0 < x-1 by omega))
  obtain ⟨hl,hr,_,hgy,_⟩ := step_bounds (n:=1) (hp.mul hxo) (ht.mul_right _) hpx hT (by omega) hs'
  refine s x hx hx' px hg y u v hxy hyu huv py pu pv
    (max_le hxy (Nat.div_lt_of_lt_mul hl)) ?_ (Nat.dvd_of_mod_eq_zero hgy) he
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpx)).mpr
  rw [mul_comm]
  omega

end SmallRows

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
