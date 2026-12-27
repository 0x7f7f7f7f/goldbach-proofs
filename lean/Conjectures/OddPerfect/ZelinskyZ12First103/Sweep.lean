import Conjectures.OddPerfect.ZelinskyZ12First313.Divisor

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! Every odd y in a closed window is checked. A word may give a gcd
obstruction, a proper divisor of y, or a verified last-pair certificate.
A wrong untrusted certificate cannot remove a genuine solution. -/
namespace Z12Sweep
open Z12Divisor

def Possible (A B y : ℕ) : Prop :=
  y.Prime ∧ Odd y ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ y < u ∧ u < v ∧
    A*y < B*(y-1) ∧ B*(y-1) < (B*(y-1)-A*y)*u ∧
    A*y*u*v = B*(y-1)*(u-1)*(v-1)+1

def Clear (A B a b : ℕ) : Prop :=
  ∀ y, a ≤ y → y ≤ b → Possible A B y → False

theorem join {A B a b c : ℕ} (ha : Clear A B a b) (hb : Clear A B b c) :
    Clear A B a c := by
  intro y h₁ h₂ h
  rcases le_total y b with h'|h'
  · exact ha _ h₁ h' h
  · exact hb _ h' h₂ h

def word (A B y k c : ℕ) : Bool :=
  if k = 0 then Nat.gcd A (y-1) != 1
  else if k < 8192 then 1 < k && k < y && y % k == 0
  else skip (A*y) (B*(y-1)) 1 y (c % 2^(k-8192))

theorem word_sound {A B y k c : ℕ} (h : Possible A B y)
    (hw : word A B y k c = true) : False := by
  obtain ⟨hyp,_,u,v,hu,hv,hyu,huv,hpt,ht,he⟩ := h
  unfold word at hw
  split at hw
  · have hd : Nat.gcd A (y-1) ∣ 1 := by
      have h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right A (y-1)) B
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₁ (u-1)) (v-1))).mp
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A (y-1)) _) _) _
    exact (bne_iff_ne.mp hw) (Nat.eq_one_of_dvd_one hd)
  split at hw
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
    rcases hyp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hw.2) with e|e <;> omega
  exact skip_sound hw hpt hu hv huv hyu ht he

def block (A B top : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, a, data =>
    let k := data % 16384
    let c := data / 16384
    top < 2*a+1 || (word A B (2*a+1) k c &&
      block A B top t (a+1) (c / 2^(k-8192)))

theorem block_sound {A B top t a data i : ℕ}
    (h : block A B top t a data = true) (hi : a ≤ i) (hi' : i < a+t)
    (ht : 2*i+1 ≤ top) (hp : Possible A B (2*i+1)) : False := by
  induction t generalizing a data with
  | zero => omega
  | succ t ih =>
    rw [block] at h
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
    rcases h with h|⟨hw,hr⟩
    · omega
    rcases hi.eq_or_lt with he|he
    · subst a
      exact word_sound hp hw
    exact ih hr he (by omega)

def sweep (A B top : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (top < 2*a+1)
  | a, c::cs => block A B top 32 a c && sweep A B top (a+32) cs

theorem sweep_sound {A B top i : ℕ} (hp : Possible A B (2*i+1))
    (ht : 2*i+1 ≤ top) {a : ℕ} {data : List ℕ}
    (h : sweep A B top a data = true) (hi : a ≤ i) : False := by
  induction data generalizing a with
  | nil =>
    rw [sweep,decide_eq_true_eq] at h
    omega
  | cons c cs ih =>
    rw [sweep,Bool.and_eq_true] at h
    rcases lt_or_ge i (a+32) with hi'|hi'
    · exact block_sound h.1 hi hi' ht hp
    exact ih h.2 hi'

theorem certify {A B a b : ℕ} (data : List ℕ)
    (h : sweep A B b (a/2) data = true) : Clear A B a b := by
  intro y ha hb hp
  obtain ⟨i,hi⟩ := hp.2.1
  subst y
  exact sweep_sound hp hb h (by omega)

end Z12Sweep

end Conjectures.OddPerfect.ZelinskyZ12First103
