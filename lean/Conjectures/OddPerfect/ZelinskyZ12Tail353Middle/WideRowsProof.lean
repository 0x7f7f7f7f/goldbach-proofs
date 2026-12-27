import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.WideRowsRun
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.PC157Sound

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle

/-! Direct arithmetic checker. The order and prime certificate lemmas are
adapted from Z12Halt79 and the Zed08 package. The factor 3 is cancelled whenever the
coefficient of the shifted product is divisible by 3. -/
namespace WideRows
open Z12Fast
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



def Eligible (p y : ℕ) := 512 < y ∧ y.Prime ∧ Nat.gcd (y-1) p = 1

def Hit (t p y : ℕ) :=
  let base := t*(y-1)
  let k := correction base
  let a := base*k/3
  let q := p*y*k
  let d := a-q
  let n := q*a-d*k
  Eligible p y ∧ 0 < n ∧ ∃ w : ℕ, w < a ∧ w ∣ n ∧ reject k a d w = false

def Clear (t p a b : ℕ) : Prop := ∀ y, a ≤ y → y < b → ¬ Hit t p y

theorem Clear.join {t p a b c : ℕ} (h : Clear t p a b) (g : Clear t p b c) :
    Clear t p a c := by
  intro y ha hc
  rcases lt_or_ge y b with h'|h'
  · exact h y ha h'
  · exact g y h' hc

theorem walk_sound {k a d n w u : ℕ} {ps : List ℕ}
    (hs : ∀ p ∈ ps, p.Prime) (hc : walk k a d ps n w = true)
    (hu : u ∣ n) (hh : w*u < a) (he : reject k a d (w*u) = false) (hn : 0 < n) : False := by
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


theorem point_sound {t p y c : ℕ} (hc : point t p y c = true) : ¬ Hit t p y := by
  rintro ⟨_,hn,w,hw,hv,hd⟩
  unfold point at hc
  simp only [unpack_eq] at hc
  exact walk_sound (PC157.unpack_sound _ _) hc hv (by simpa) (by simpa) hn

private theorem drop_sound {p i : Nat} (h : dropOdd p i = true) : ¬ Eligible p (2*i+1) := by
  rintro ⟨hy,hp,hg⟩
  have h₁ : Nat.gcd (2*i+1) (Z12Fast.intervalProduct 9 0) = 1 := by
    rw [interval_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hp (by omega))).gcd_eq_one
  have h₂ (hh : 4097 ≤ 2*i+1) : Nat.gcd (2*i+1) (Z12Fast.intervalProduct 12 0) = 1 := by
    rw [interval_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Zed08.primeAvoidsInterval hp (by omega))).gcd_eq_one
  simp only [dropOdd,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
  change (2 ≤ Nat.gcd (2*i+1-1) p ∨ 2 ≤ Nat.gcd (2*i+1) (Z12Fast.intervalProduct 9 0)) ∨
    4097 ≤ 2*i+1 ∧ 2 ≤ Nat.gcd (2*i+1) (Z12Fast.intervalProduct 12 0) at h
  rcases h with h|⟨h,q⟩
  · omega
  have := h₂ h
  omega

private theorem jump_sound {p b k a i : Nat} (h : jump p b k a = true)
    (hl : a ≤ i) (hr : i < b) : ¬ Eligible p (2*i+1) := by
  induction k generalizing a with
  | zero => rw [jump,Nat.ble_eq] at h; omega
  | succ k ih =>
    rw [jump,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at h
    rcases h with h | ⟨hd,h⟩
    · omega
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact drop_sound hd
    exact ih h hlt

private theorem gap_sound {t p a b : Nat} (h : gap p a b = true) : Clear t p a b := by
  rintro y ha hb ⟨he,_⟩
  obtain ⟨i,rfl⟩ := he.2.1.odd_of_ne_two (by have := he.1; omega)
  exact jump_sound (a:=a/2) (b:=b/2) (k:=512) h (by omega) (by omega) he

theorem scan_clear {t p a h k c : Nat} (hc : scan t p h k a c = true) : Clear t p a h := by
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

theorem Chain.sound {t p a b : ℕ} (h : Chain t p a b) : Clear t p a b := by
  induction h with
  | leaf v => exact scan_clear v.choose_spec
  | join _ _ l r => exact l.join r

end WideRows

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
