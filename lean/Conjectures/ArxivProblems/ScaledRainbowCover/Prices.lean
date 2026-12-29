import Conjectures.ArxivProblems.RainbowCoverAndChores
import Mathlib.Data.Nat.Choose.Central

/- The four-color calculation uses the events of PartitionCuts.Cover.
   We retain the exponential margin to pay for an extra factor z. -/
open Finset
namespace PartitionCuts.Cover.Scaled

private lemma slow (h : ℕ) (hh : 18 ≤ h) :
    (h+1)^2 * 5^h ≤ 20 * 6^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 5,pow_succ 6]
    calc
      _ = (n+2)^2 * 5 * 5^n := by ring
      _ ≤ (n+1)^2 * 6 * 5^n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((n+1)^2 * 5^n) * 6 := by ring
      _ ≤ _ := by rw [← mul_assoc 20]; exact Nat.mul_le_mul_right _ ih

private lemma ratio {a b p q : ℕ} (hab : a ≤ b) (hpq : p ≤ q) :
    b^p*a^q ≤ b^q*a^p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [pow_add,pow_add]
  calc
    _ ≤ b^p*(a^p*b^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))
    _ = _ := by ring

private lemma power_comparison (d a b : ℕ) (hb : b ≤ d)
    (ha : 3*a+b ≤ d+6 ∨ 16*a ≤ d) :
    8^(4*d) * 2^(48*d) * 4^(48*b) * 3^(48*a) ≤
      9^48 * 5^(4*d) * 3^(48*(d+b)) := by
  rcases ha with h|h
  · have m := Nat.pow_le_pow_left (by decide : 8^4*2^48 ≤ 5^4*3^32) d
    have n := Nat.pow_le_pow_left (by decide : 4^48 ≤ 3^64) b
    simp only [mul_pow,← pow_mul] at m n
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul m n)).trans ?_
    calc
      _ = 5^(4*d)*3^(32*d+64*b+48*a) := by ring
      _ ≤ 5^(4*d)*3^(96+48*(d+b)) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [show (9:ℕ) = 3^2 by decide]; ring
  · have m := Nat.pow_le_pow_left (by decide : 8^4*2^48*4^48 ≤ 5^4*3^93) d
    simp only [mul_pow,← pow_mul] at m
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^(48*d) by positivity)
    have n := ratio (by decide : 3 ≤ 4) (by omega : 48*b ≤ 48*d)
    calc
      _ = 8^(4*d)*2^(48*d)*(4^(48*b)*3^(48*d))*3^(48*a) := by ring
      _ ≤ 8^(4*d)*2^(48*d)*(4^(48*d)*3^(48*b))*3^(48*a) := by gcongr
      _ = (8^(4*d)*2^(48*d)*4^(48*d))*3^(48*b+48*a) := by ring
      _ ≤ (5^(4*d)*3^(93*d))*3^(48*b+48*a) := Nat.mul_le_mul_right _ m
      _ = 5^(4*d)*3^(93*d+48*b+48*a) := by ring
      _ ≤ 5^(4*d)*3^(96+48*(d+b)+48*d) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [show (9:ℕ) = 3^2 by decide]; ring

private lemma exponential (d a b h : ℕ) (hh : 12*h ≤ d) (hb : b ≤ d)
    (ha : 3*a+b ≤ d+6 ∨ 16*a ≤ d) :
    8^h * 2^d * 4^b * 3^a ≤ 9*5^h*3^(d+b) := by
  apply (Nat.pow_le_pow_iff_left (n:=48) (by decide)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^(4*d) by positivity)
  have m := ratio (by decide : 5 ≤ 8) (by omega : 48*h ≤ 4*d)
  calc
    _ = (8^(48*h)*5^(4*d))*(2^(48*d)*4^(48*b)*3^(48*a)) := by ring
    _ ≤ (8^(4*d)*5^(48*h))*(2^(48*d)*4^(48*b)*3^(48*a)) := Nat.mul_le_mul_right _ m
    _ = (8^(4*d)*2^(48*d)*4^(48*b)*3^(48*a))*5^(48*h) := by ring
    _ ≤ (9^48*5^(4*d)*3^(48*(d+b)))*5^(48*h) :=
      Nat.mul_le_mul_right _ (power_comparison d a b hb ha)
    _ = _ := by ring

theorem short_price (d z a b w : ℕ) (hd : 224 ≤ d) (hz : z^2 ≤ d+1)
    (hb : b ≤ d) (ha : 3*a+b ≤ d+6 ∨ 16*a ≤ d)
    (hw : a+w ≤ d+(b+d/12)) :
    z*(d+d/12)*4^(a+w) ≤ 2340*2^d*3^w := by
  let h := d/12
  have hh : 18 ≤ h := by unfold h; omega
  have hh' : d+1 ≤ 12*(h+1) := by unfold h; omega
  have hz' : z ≤ h+1 := by nlinarith
  have cost : z*(d+h)*5^h ≤ 260*6^h := by
    calc
      _ ≤ ((h+1)*(13*(h+1)))*5^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul hz' (by omega))
      _ = 13*((h+1)^2*5^h) := by ring
      _ ≤ 13*(20*6^h) := Nat.mul_le_mul_left _ (slow h hh)
      _ = _ := by ring
  have he := exponential d a b h (by unfold h; omega) hb ha
  have h₁ : 6^h * 4^(d+b+h) * 3^a ≤ 9*2^d*5^h*3^(d+b+h) := by
    have hu := Nat.mul_le_mul_right (2^d*3^h) he
    rw [show (4:ℕ) = 2^2 by decide,show (6:ℕ) = 2*3 by decide]
    rw [show (4:ℕ) = 2^2 by decide,show (8:ℕ) = 2^3 by decide] at hu
    convert hu using 1 <;> (try simp only [mul_pow, ← pow_mul]) <;> ring
  have hr := ratio (by decide : 3 ≤ 4) (by unfold h; omega : a+w ≤ d+b+h)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^h * 3^(d+b+h) * 3^a by positivity)
  change z*(d+h)*4^(a+w)*(5^h*3^(d+b+h)*3^a) ≤ _
  calc
    _ = (z*(d+h)*5^h)*(4^(a+w)*3^(d+b+h))*3^a := by ring
    _ ≤ (260*6^h)*(4^(d+b+h)*3^(a+w))*3^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul cost hr)
    _ = (6^h*4^(d+b+h)*3^a)*(260*3^(a+w)) := by ring
    _ ≤ (9*2^d*5^h*3^(d+b+h))*(260*3^(a+w)) := Nat.mul_le_mul_right _ h₁
    _ = _ := by ring

private lemma center_even (k : ℕ) :
    (2*k+1) * (k.centralBinom)^2 ≤ 4^(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
    calc
      _ = (2*(k+1)+1)*((k+1)*(k+1).centralBinom)^2 := by ring
      _ = ((2*k+3)*4*(2*k+1))*((2*k+1)*k.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((k+1)^2*16)*4^(2*k) := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [show 2*(k+1)=2*k+2 by omega,pow_add]; ring

private lemma center (c : ℕ) :
    (c+1) * (c.choose (c/2))^2 ≤ 4^c := by
  obtain ⟨k,hk⟩|⟨k,hk⟩ := Nat.even_or_odd c
  · rw [show c = 2*k by omega,show 2*k/2 = k by omega]
    exact center_even k
  rw [show c = 2*k+1 by omega,show (2*k+1)/2 = k by omega]
  have he : (k+1).centralBinom = 2 * (2*k+1).choose k := by
    rw [Nat.centralBinom_eq_two_mul_choose,show 2*(k+1) = 2*k+1+1 by omega,
      Nat.choose_succ_succ']
    have e := Nat.choose_symm (n:=2*k+1) (k:=k) (by omega)
    rw [show 2*k+1-k = k+1 by omega] at e
    omega
  have h := center_even (k+1)
  rw [he,show 2*(k+1) = 2*k+1+1 by omega,pow_succ 4] at h
  nlinarith

theorem scaled_layer (c z m : ℕ) (hz : z^2 ≤ 16*c)
    (hm : m ≤ c.choose (c/2) ∨ m ≤ 2^(c/2)) : z*m ≤ 4*2^c := by
  have hs : (c+1) * m^2 ≤ 4^c := by
    rcases hm with h|h
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans (center c)
    have h' := Nat.pow_le_pow_left h 2
    rw [← pow_mul] at h'
    refine (Nat.mul_le_mul (show c+1 ≤ 2^c from Nat.lt_two_pow_self) (h'.trans
      (Nat.pow_le_pow_right (by decide) (by omega : c/2*2 ≤ c)))).trans_eq ?_
    rw [← mul_pow, show (2:ℕ)*2=4 by decide]
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [mul_pow,mul_pow,← pow_mul, mul_comm c 2,pow_mul 2]
  have h : z^2 ≤ 16*(c+1) := by omega
  exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 16 hs)

end PartitionCuts.Cover.Scaled
