import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Run
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.PC157Sound

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
namespace Z12Halt79
theorem walk_sound {a d n w u : ℕ} {ps : List ℕ}
    (hs : ∀ p ∈ ps, p.Prime) (hc : walk a d ps n w = true)
    (hu : u ∣ n) (hh : w*u < a) (he : reject a d (w*u) = false) (hn : 0 < n) : False := by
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
end Z12Halt79
namespace Z12Summit
open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Z12Fast (smallPc digitPow parts validate unpack)
open Z12Halt79 (walk reject walk_sound)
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


def Eligible (y : ℕ) := 65536 < y ∧ y.Prime ∧ Nat.gcd (y-1) 27874645 = 1

def Hit (x y : ℕ) :=
  let a := 90112*(x-1)*(y-1)
  let p := 90015*x*y
  let d := a-p
  let n := p*a-d*3
  Eligible y ∧ 0 < n ∧ ∃ w : ℕ, w < a ∧ w ∣ n ∧ reject a d w = false

def Clear (x a b : ℕ) : Prop := ∀ y, a ≤ y → y < b → ¬ Hit x y

theorem Clear.join {x a b c : ℕ} (h : Clear x a b) (g : Clear x b c) : Clear x a c := by
  intro y ha hc
  rcases lt_or_ge y b with h'|h'
  · exact h y ha h'
  · exact g y h' hc

theorem point_sound {x y c : ℕ} (hc : point x y c = true) : ¬ Hit x y := by
  rintro ⟨_,hn,w,hw,hv,hd⟩
  unfold point at hc
  simp only [unpack_eq] at hc
  exact walk_sound (PC157.unpack_sound _ _) hc hv (by simpa) (by simpa) hn

set_option maxHeartbeats 6000000 in
private theorem sieve_dvd : Z12Fast.smallPrimeProduct ∣ Z12Fast.intervalProduct 16 0 := by
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

private theorem drop_sound {i : Nat} (h : dropOdd i = true) : ¬ Eligible (2*i+1) := by
  rintro ⟨hy,hp,hg⟩
  have h₁ : Nat.gcd (2*i+1) (Z12Fast.intervalProduct 8 0) = 1 := by
    rw [interval_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hp (by omega))).gcd_eq_one
  have h₂ : Nat.gcd (2*i+1) Z12Fast.smallPrimeProduct = 1 := by
    have hd : Z12Fast.smallPrimeProduct ∣ Zed08.intervalProduct 16 0 :=
      interval_eq 16 0 ▸ sieve_dvd
    exact ((hp.coprime_iff_not_dvd.mpr
      (Zed08.primeAvoidsInterval hp (by omega))).of_dvd_right hd).gcd_eq_one
  rw [dropOdd,Bool.or_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq] at h
  change (2 ≤ Nat.gcd (2*i+1-1) 27874645 ∨ 2 ≤ Nat.gcd (2*i+1) (Z12Fast.intervalProduct 8 0)) ∨
    2 ≤ Nat.gcd (2*i+1) Z12Fast.smallPrimeProduct at h
  omega
private theorem jump_sound {b k a i : Nat} (h : jump b k a = true)
    (hl : a ≤ i) (hr : i < b) : ¬ Eligible (2*i+1) := by
  induction k generalizing a with
  | zero => rw [jump,Nat.ble_eq] at h; omega
  | succ k ih =>
    rw [jump,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at h
    rcases h with h | ⟨hd,h⟩
    · omega
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact drop_sound hd
    exact ih h hlt


private theorem gap_sound {x a b : Nat} (h : gap a b = true) : Clear x a b := by
  rintro y ha hb ⟨he,_⟩
  obtain ⟨i,rfl⟩ := he.2.1.odd_of_ne_two (by have := he.1; omega)
  exact jump_sound (a:=a/2) (b:=b/2) (k:=1024) h (by omega) (by omega) he

theorem scan_clear {x a h k c : Nat} (hc : scan x h k a c = true) : Clear x a h := by
  induction k generalizing a c with
  | zero => contradiction
  | succ k ih =>
    rw [scan,eq_choose] at hc
    split at hc
    · exact gap_sound hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hs,hp⟩,ht⟩ := hc
    intro e ha he
    rcases lt_trichotomy e (Nat.add a (Nat.mod c 2048)) with h|h|h
    · exact gap_sound hs _ ha h
    · subst e
      exact point_sound hp
    exact ih ht _ h he

theorem Verified.clear {x a b : Nat} (hc : Verified x a b) : Clear x a b := by
  obtain ⟨cs,h⟩ := hc
  induction cs generalizing a with
  | nil =>
    rw [batch,Nat.ble_eq] at h
    intro e ha hb
    omega
  | cons c cs ih =>
    rw [batch,Bool.and_eq_true] at h
    intro y ha hy
    rcases lt_or_ge y (a+2000) with ht|ht
    · exact scan_clear h.1 y ha (lt_min hy ht)
    exact ih h.2 y ht hy


theorem Chain.sound {x a b : ℕ} (h : Chain x a b) : Clear x a b := by
  induction h with
  | leaf v => exact v.clear
  | join _ _ l r => exact l.join r

end Z12Summit
namespace Z12Right
variable {u v : ℕ}
theorem strict_gap {P T : ℕ} (hp : 3 < P) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : P*u*v = T*(u-1)*(v-1)+3) : P < T ∧ T < (T-P)*u := by
  have hlt : P*u < T*(u-1) := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right (v-1) hh
    rw [Nat.mul_sub_one (P*u) v] at hm
    have hl := Nat.le_mul_of_pos_right P hu
    have := Nat.le_mul_of_pos_right (P*u) hv
    omega
  have hl : P < T := Nat.lt_of_mul_lt_mul_right
    (hlt.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  rw [Nat.sub_mul]
  rw [Nat.mul_sub_one] at hlt
  omega
end Z12Right

namespace Z12Summit
open Z12Halt79 (reject)
variable {y u v : ℕ}

theorem exclude {l h : ℕ} (c : Chain 929 l h) (hl : l ≤ y) (hh : y < h)
    (hy : 65536 < y) (py : y.Prime) (hpu : u.Prime) (hpv : v.Prime)
    (hyu : y < u) (huv : u < v) (hg : Nat.gcd 83623935 (y-1) ∣ 3) :
    83623935*y*u*v ≠ 83623936*(y-1)*(u-1)*(v-1)+3 := by
  intro eq
  apply c.sound y hl hh
  have hc : Nat.gcd (y-1) 27874645 = 1 := by
    apply Nat.eq_one_of_dvd_one
    have hd := Nat.gcd_dvd_right (y-1) 27874645
    have hh := Nat.dvd_gcd (dvd_trans hd (by decide : 27874645 ∣ 83623935))
      (Nat.gcd_dvd_left (y-1) 27874645)
    exact Nat.dvd_gcd hd (dvd_trans hh hg)
  let a := 83623936*(y-1)
  let p := 83623935*y
  let d := a-p
  let w := d*u-a
  have hp0 : 3 < p := lt_of_lt_of_le (by decide : 3 < 83623935)
    (Nat.le_mul_of_pos_right 83623935 (by omega : 0 < y))
  have he : p*u*v = a*(u-1)*(v-1)+3 := eq
  obtain ⟨hp,h₁⟩ := Z12Right.strict_gap hp0 hpu.one_lt.le hpv.one_lt.le he
  have h₂ : w*(d*v-a) = p*a-d*3 :=
    Zed08.pairProduct hp h₁ hpu hpv huv
      (by rw [← mul_assoc,← mul_assoc];exact he)
  change a < d*u at h₁
  have hd : a-p = d := rfl
  have h₃ : w*v+3 = a*(u-1) := by
    unfold w
    have hu := hpu.one_lt
    have hv := hpv.one_lt
    zify [show 1 ≤ u by omega, show 1 ≤ v by omega,h₁.le,hp.le] at he hd ⊢
    linear_combination -u*v*hd - he
  have hw : w < a := by
    refine Nat.lt_of_mul_lt_mul_right (show w*v < a*v from ?_)
    exact lt_of_lt_of_le (by omega : w*v < a*(u-1))
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans huv.le))
  have hwp : 0 < w := Nat.sub_pos_of_lt h₁
  have hdp : 0 < d := Nat.pos_of_mul_pos_right (Nat.zero_le a |>.trans_lt h₁)
  have hw' : w+a = d*u := Nat.sub_add_cancel h₁.le
  have hdiv : (a*(u-1)-3)/w = v := by
    rw [← h₃,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hwp]
  have hug := hyu
  have hvg := huv
  have gu : Nat.gcd u (Z12Fast.intervalProduct 16 0) = 1 := by
    rw [interval_eq]
    exact (hpu.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hpu (by omega))).gcd_eq_one
  have gv : Nat.gcd v (Z12Fast.intervalProduct 16 0) = 1 := by
    rw [interval_eq]
    exact (hpv.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hpv (by omega))).gcd_eq_one
  have good : reject a d w = false := by
    change (Nat.ble 1 ((w+a) % d) ||
      (Nat.ble 2 (Nat.gcd ((w+a)/d) (Z12Fast.intervalProduct 16 0)) ||
       Nat.ble 2 (Nat.gcd ((a*((w+a)/d-1)-3)/w) (Z12Fast.intervalProduct 16 0)))) = false
    rw [hw',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hdp,hdiv,gu,gv]
    rfl
  have hzp : 0 < d*v-a :=
    Nat.sub_pos_of_lt (h₁.trans (Nat.mul_lt_mul_of_pos_left huv hdp))
  exact ⟨⟨hy,py,hc⟩,h₂ ▸ Nat.mul_pos hwp hzp,w,hw,⟨d*v-a,h₂.symm⟩,good⟩
end Z12Summit

end Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1
