import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Compact
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.PC157Sound
import Conjectures.OddPerfect.ZelinskyZ08.Tree

namespace Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
namespace Z11
open Zed08
def tailOK (P T m r : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p ∧ m < p) ∧
    l.length = r ∧ P * l.prod = T * mProd l + 3
lemma step_bounds {P T m r x : ℕ} {xs : List ℕ}
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 3 ≤ m)
    (h : tailOK P T m (r+2) (x::xs)) :
    max (m+1) (T/(T-P)+1) ≤ x ∧ x < ((r+2)*T-1)/(T-P)+1 ∧
    P*x < T*(x-1) ∧ 3 % Nat.gcd P (x-1) = 0 ∧ tailOK (P*x) (T*(x-1)) x (r+1) xs := by
  obtain ⟨hs,hp',hl,he⟩ := h
  obtain ⟨hx,hxo,hmx⟩ := hp' x List.mem_cons_self
  obtain ⟨hmin,hs'⟩ := List.pairwise_cons.mp hs
  have hne : xs ≠ [] := by intro hh; simp [hh] at hl
  have hlow := lowerNext hp ht (by omega) hxo (by omega) hmin hne (by omega)
  have hup := upperNext hpt (x := x) (qs := x::xs)
      (by intro p hy; rcases List.mem_cons.mp hy with rfl|hy
          · exact le_rfl
          · exact (hmin _ hy).le) hx.pos (by omega)
  rw [hl] at hup
  rw [List.prod_cons,mProd_cons,← mul_assoc,← mul_assoc] at he
  refine ⟨max_le hmx (Nat.div_lt_of_lt_mul hlow),?_,?_,?_,hs',?_,by simpa using hl,he⟩
  · apply Nat.succ_le_succ
    apply (Nat.le_div_iff_mul_le (by omega : 0 < T-P)).mpr
    rw [mul_comm]
    omega
  · rw [Nat.sub_mul] at hlow
    rw [Nat.mul_sub_one]
    omega
  · apply Nat.mod_eq_zero_of_dvd
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right P (x-1)) T
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (mProd xs))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) x) _
  · intro p hy
    have hu := hp' p (List.mem_cons_of_mem _ hy)
    exact ⟨hu.1,hu.2.1,hmin p hy⟩
lemma pair_sum {P T x y : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3) :
    T*(x+y) = (T-P)*(x*y)+T+3 := by
  zify [hp.le, hx.le, hy.le] at he ⊢
  linear_combination he
lemma upper_by_y {P T x y r : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (he : P*x*y = T*(x-1)*(y-1)+3) (hx' : T < (T-P)*x)
    (hr : r ≤ y) (hr' : T < (T-P)*r) :
    x ≤ T*r / ((T-P)*r-T) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hr')).mpr
  have hs := pair_sum hp hx hy he
  have h := Nat.mul_le_mul_left ((T-P)*x-T) hr
  zify [hp.le,hr'.le,hx'.le] at h hs ⊢
  linarith only [h, hs, Nat.cast_nonneg (α := ℤ) T]
end Z11
/- Adapted from Z12Halt79 and the upstream Z11 classification. -/
namespace Z11Compact
open Z11
open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Z12Fast (smallPc digitPow parts validate unpack)
private theorem le_choose {α : Type} (n m : Nat) (x y : α) :
    (bif Nat.ble n m then x else y) = (if n ≤ m then x else y) := by
  by_cases h : n ≤ m
  · rw [ite_eq_left h, Nat.ble_eq.mpr h]; rfl
  rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)]; rfl

private theorem eq_choose {α : Type} (n m : Nat) (x y : α) :
    (bif Nat.beq n m then x else y) = (if n = m then x else y) := by
  by_cases h : n = m
  · rw [ite_eq_left h, Nat.beq_eq.mpr h]; rfl
  rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]; rfl

private theorem cond_and (u v : Bool) : (u && v) = (bif u then v else false) := by
  cases u <;> rfl

theorem interval_eq (n k : Nat) : Z12Fast.intervalProduct n k = Zed08.intervalProduct n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [Z12Fast.intervalProduct,Zed08.intervalProduct,ih,ih]

private theorem small_eq (n : Nat) : smallPc n = Zed08.smallPc n := by
  unfold smallPc Zed08.smallPc
  simp only [cond_and,le_choose,interval_eq]
  rfl

private theorem digit_eq (m n a k : Nat) : digitPow m n a k = Zed08.digitPow m n a k := by
  induction n generalizing a k with
  | zero => rfl
  | succ n ih => rw [digitPow,Zed08.digitPow,ih]; rfl

private theorem parts_eq (test : Nat → Nat → Bool) (m k a c : Nat) :
    parts test m k a c = PC157.parts test m k a c := by
  induction k generalizing a c with
  | zero => rfl
  | succ k ih =>
    rw [parts,PC157.parts]
    simp only [le_choose,eq_choose,digit_eq,ih]
    rfl

private theorem validate_eq (k p c : Nat) : validate k p c = PC157.validate k p c := by
  induction k generalizing p c with
  | zero => exact small_eq p
  | succ k ih =>
    have h : validate k = PC157.validate k := by funext a b;exact ih a b
    rw [validate,le_choose,small_eq,parts_eq,h,PC157.validate]

private theorem choose_cond {α : Type} (b : Bool) (x y : α) :
    (bif b then x else y) = (if b = true then x else y) := by
  cases b <;> rfl

private theorem unpack_eq (k c : Nat) : unpack k c = PC157.unpack k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [unpack,PC157.unpack]
    simp only [le_choose,eq_choose,validate_eq,ih]
    rw [choose_cond]
    rfl


theorem walk_sound {m a d n w u : ℕ} {ps : List ℕ}
    (hs : ∀ p ∈ ps, p.Prime) (hc : walk m a d ps n w = true)
    (hu : u ∣ n) (hh : w*u < a) (he : reject m a d (w*u) = false) (hn : 0 < n) : False := by
  have step (n w u : ℕ) (hf : u ∣ n) (hp : 0 < n) (hl : w*u < a) :
      ¬ a ≤ w := by
    have := Nat.le_mul_of_pos_right w (Nat.pos_of_dvd_of_pos hf hp)
    omega
  induction ps generalizing n w u with
  | nil =>
    have hhi := step n w u hu hn hh
    rw [walk] at hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
    rcases hc with h|⟨rfl,h⟩
    · exact hhi h
    rw [Nat.eq_one_of_dvd_one hu,Nat.mul_one] at he
    exact Bool.noConfusion (he.symm.trans h)
  | cons p ps ih =>
    have hhi := step n w u hu hn hh
    rw [walk] at hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
    rcases hc with h|⟨⟨hmod,h1⟩,h2⟩
    · exact hhi h
    have hp := hs p List.mem_cons_self
    have ht : ∀ q ∈ ps, q.Prime := fun _ hq => hs _ (List.mem_cons_of_mem _ hq)
    have heq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have hpos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) hp.pos
    by_cases hpu : p ∣ u
    · obtain ⟨x,rfl⟩ := hpu
      rw [← Nat.mul_assoc] at hh he
      have hx : x ∣ n/p := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [heq])
      exact ih ht h2 hx hh he hpos
    · have hx : u ∣ n/p := (hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left
        (by rwa [heq])
      exact ih ht h1 hx hh he hpos

lemma half_congruent {P T x y s : ℕ} (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (he : P*x*y = T*(x-1)*(y-1)+3)
    (hs : (T*2)*s % (T-P) = (T+3) % (T-P)) :
    (x+y)/2 ≡ s [MOD (T-P)/Nat.gcd (T-P) (T*2)] := by
  have hc : 2*((x+y)/2) = x+y := by
    obtain ⟨u,hu⟩ := ox
    obtain ⟨v,hv⟩ := oy
    omega
  have hu : (T*2)*((x+y)/2) ≡ (T*2)*s [MOD T-P] := by
    change (T*2)*((x+y)/2) % (T-P) = (T*2)*s % (T-P)
    rw [mul_assoc,hc,pair_sum hp hx hy he,add_assoc, Nat.add_mod,
      Nat.mul_mod_right,zero_add,Nat.mod_mod,hs]
  exact Nat.ModEq.cancel_left_div_gcd (Nat.sub_pos_of_lt hp) hu

theorem composite_off {x : Nat} (hp : x.Prime) (hx : 16 < x) : composite x = false := by
  have gd (k : Nat) (hk : 2^k < x) : Nat.gcd x (Z12Fast.intervalProduct k 0) = 1 := by
    rw [interval_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hp (by simpa using hk))).gcd_eq_one
  unfold composite
  simp only [le_choose]
  split
  · rw [gd 4 (by norm_num; omega)]; rfl
  split
  · rw [gd 8 (by norm_num; omega)]; rfl
  · rw [gd 10 (by norm_num; omega)]; rfl

theorem drop_off {x P : Nat} (hp : x.Prime) (hx : 16 < x)
    (hg : 3 % Nat.gcd P (x-1) = 0) : drop P x = false := by
  change (Nat.ble 1 (3 % Nat.gcd P (x-1)) || composite x) = false
  rw [hg, composite_off hp hx]
  rfl

theorem direct_ok {T D h k a x : Nat} (hc : direct T D h k a = true)
    (hl : a ≤ x) (hu : x ≤ h) (ha : Odd a) (hx : Odd x)
    (hd : D*x-T ∣ T*(x-1)-3) : False := by
  induction k generalizing a with
  | zero => rw [direct,Nat.ble_eq] at hc; omega
  | succ k ih =>
    rw [direct,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true,Nat.ble_eq] at hc
    rcases hc with hc|⟨hfirst,hrest⟩
    · omega
    by_cases he : a = x
    · subst a
      change 1 ≤ (T*(x-1)-3) % (D*x-T) at hfirst
      rw [Nat.mod_eq_zero_of_dvd hd] at hfirst
      omega
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hx
    exact ih (a:=a+2) hrest (by omega) ⟨i+1,by omega⟩

theorem bySum_ok {P T m x y s : Nat}
    (hb : bySum m T (T-P) s = true)
    (hp : P < T) (hx : 1 < x) (hy : 1 < y)
    (ox : Odd x) (oy : Odd y) (he : P*x*y = T*(x-1)*(y-1)+3)
    (hx' : T < (T-P)*x) (hu : x ≤ (2*T-1)/(T-P)) (hxy : x < y)
    (hl : start m T (T-P) ≤ x) (hd : (T-P)*x-T ∣ T*(x-1)-3) : False := by
  rw [bySum,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hb
  obtain ⟨⟨hc,hs⟩,hr⟩ := hb
  have hcon := half_congruent hp hx hy ox oy he (s:=s) hc
  have hs1 : s ≤ (x+y)/2 := by
    let M := (T-P) / Nat.gcd (T-P) (T*2)
    change ((x+y)/2) % M = s % M at hcon
    rw [Nat.mod_eq_of_lt (show s < M from hs)] at hcon
    exact le_trans hcon.ge (Nat.mod_le _ _)
  have hcap : x ≤ raised T (T-P) s := by
    unfold raised
    simp only [le_choose]
    split
    · rename_i ha
      refine le_min hu (upper_by_y hp hx hy he hx' ?_ ha)
      change max s (2*s - (2*T-1)/(T-P)) ≤ y
      omega
    · exact hu
  refine direct_ok hr ?_ hcap ⟨_,rfl⟩ ox hd
  change 2*(start m T (T-P)/2)+1 ≤ x
  obtain ⟨k,hk⟩ := ox
  omega

theorem point_ok {P T m c : Nat} {xs : List Nat}
    (hc : point P T m c = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 16 ≤ m)
    (hs : tailOK P T m 2 xs) : False := by
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨hl,hu,hlt,_,hrest⟩ := step_bounds hp ht hT hpt (by omega) hs
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
    obtain ⟨hy,hoy,hxy⟩ := hrest.2.1 y List.mem_cons_self
    obtain ⟨hx,hox,hmx⟩ := hs.2.1 x List.mem_cons_self
    have he := hrest.2.2.2
    simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
      show Zed08.mProd [] = 1 by rfl] at he
    have hx' : T < (T-P)*x := by
      rw [Nat.sub_mul]
      rw [Nat.mul_sub_one] at hlt
      omega
    let w := (T-P)*x-T
    have hw : 0 < w := Nat.sub_pos_of_lt hx'
    have hD : 0 < T-P := Nat.sub_pos_of_lt hpt
    have hwx : w+T = (T-P)*x := Nat.sub_add_cancel hx'.le
    have heq : T*(x-1)-3 = w*y := by
      unfold w
      rw [Nat.mul_sub_one] at he
      rw [Nat.sub_mul T P, Nat.sub_right_comm, ← Nat.mul_sub_one, Nat.sub_mul]
      have := Nat.le_mul_of_pos_right (T*(x-1)) hy.pos
      omega
    rw [point,eq_choose] at hc
    split at hc
    · exact bySum_ok hc hpt hx.one_lt hy.one_lt hox hoy he hx'
        (Nat.le_of_lt_succ hu) hxy hl ⟨y,heq⟩
    have hfac : w*((T-P)*y-T)=P*T-(T-P)*3 :=
      Zed08.pairProduct hpt hx' hx hy hxy (by rw [← mul_assoc,← mul_assoc]; exact he)
    have hsmall : w < T := by
      refine Nat.lt_of_mul_lt_mul_right (show w*y < T*y from ?_)
      rw [← heq]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    have hn : 0 < P*T-(T-P)*3 := by
      rw [← hfac]
      exact Nat.mul_pos hw (Nat.sub_pos_of_lt (hx'.trans (Nat.mul_lt_mul_of_pos_left hxy hD)))
    have hh : reject m T (T-P) w = false := by
      change (Nat.ble 1 ((w+T) % (T-P)) ||
        (Nat.ble ((w+T)/(T-P)) m || Nat.ble ((T*((w+T)/(T-P)-1)-3)/w) ((w+T)/(T-P)) ||
        Nat.ble 1 ((T*((w+T)/(T-P)-1)-3) % w) || composite ((w+T)/(T-P)) ||
        composite ((T*((w+T)/(T-P)-1)-3)/w))) = false
      rw [hwx,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hD,heq,
        Nat.mul_mod_right,Nat.mul_div_cancel_left _ hw,composite_off hx (by omega),
        composite_off hy (by omega)]
      rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (not_le_of_gt hmx)),
          Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (not_le_of_gt hxy))]
      rfl
    simp only [unpack_eq] at hc
    exact walk_sound (PC157.unpack_sound _ _) hc (show w ∣ P*T-(T-P)*3 from ⟨_,hfac.symm⟩)
      (by simpa) (by simpa) hn

end Z11Compact

end Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
