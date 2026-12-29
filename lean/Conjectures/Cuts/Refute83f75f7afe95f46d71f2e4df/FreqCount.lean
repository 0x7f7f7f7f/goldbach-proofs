import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqRat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem card_short_excl (D : Finset ℕ) (i : ZMod P) (a : ℤ) (q Q T B : ℕ)
    (hq : 0 < q) (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hB : 2*B ≤ Q) (hT : 0 < T)
    (hd : ∀ b ∈ D, b ≤ B ∧ ¬ q ∣ b ∧ close i T b) :
    D.card * T ≤ 4*(B+q) := by
  let L := 2*q/T
  let R := (Icc (-(L : ℤ)) (L : ℤ)).erase 0
  have hr : R.card = 2*L := by
    have hm : (0 : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ) :=
      mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg L), Int.natCast_nonneg L⟩
    unfold R
    rw [card_erase_of_mem hm, Int.card_Icc]
    omega
  have hc : D.card ≤ ((range (B/q+1)) ×ˢ R).card := by
    refine card_le_card_of_injOn _ ?_ (residue_inj i a q hq ha).injOn
    intro b hb
    obtain ⟨hb',hn,hh⟩ := hd b hb
    have hres := residue_short i a q Q T b ha hap ((Nat.mul_le_mul_left 2 hb').trans hB) hn hh
    have hres' : (residue i a q b).natAbs ≤ L := (Nat.le_div_iff_mul_le hT).mpr hres
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb')), ?_⟩
    exact mem_erase.mpr ⟨residue_ne i a q b ha hn, mem_Icc.mpr (by dsimp; omega)⟩
  rw [card_product, card_range, hr] at hc
  have hl : L*T ≤ 2*q := Nat.div_mul_le_self _ _
  calc
    _ ≤ ((B/q+1)*(2*L))*T := Nat.mul_le_mul_right T hc
    _ = (B/q+1)*2*(L*T) := by ring
    _ ≤ (B/q+1)*2*(2*q) := Nat.mul_le_mul_left _ hl
    _ = 4*((B/q)*q+q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private theorem card_short_mult (D : Finset ℕ) (q T B : ℕ) (hq : 1 < q)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ q ∣ b ∧
      ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p) : D.card * T ≤ B := by
  rcases D.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · simp [h]
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have ht : T ≤ q := ((hd b hb).2.2.2 p hp (hpq.trans (hd b hb).2.2.1)).trans
    (Nat.le_of_dvd (by omega) hpq)
  have hc : D.card ≤ (Icc 1 (B/q)).card := by
    refine card_le_card_of_injOn (fun n : ℕ => n/q) ?_ ?_
    · intro n hn
      obtain ⟨hn0,hn1,hn2,_⟩ := hd n hn
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
        (by rw [one_mul]; exact Nat.le_of_dvd hn0 hn2), Nat.div_le_div_right hn1⟩
    · intro n hn m hm he
      have he' := congrArg (fun l : ℕ => l*q) he
      change n/q*q=m/q*q at he'
      rwa [Nat.div_mul_cancel (hd n hn).2.2.1, Nat.div_mul_cancel (hd m hm).2.2.1] at he'
  have hc' : D.card ≤ B/q := by simpa using hc
  exact (Nat.mul_le_mul hc' ht).trans (Nat.div_mul_le_self _ _)

theorem card_close (D : Finset ℕ) (i : ZMod P) (a : ℤ) (q Q T B : ℕ)
    (hq : 1 < q) (hq' : q ≤ Q) (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hB : 2*B ≤ Q) (hT : 0 < T)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p) :
    (D.filter (close i T)).card * T ≤ 9*Q := by
  let E := D.filter (close i T)
  have he := card_short_excl (E.filter (fun b => ¬ q ∣ b)) i a q Q T B
    (by omega) ha hap hB hT (by
      intro b hb
      obtain ⟨hb0,hb1⟩ := mem_filter.mp hb
      obtain ⟨hd0,hc⟩ := mem_filter.mp hb0
      exact ⟨(hd b hd0).2.1,hb1,hc⟩)
  have hm := card_short_mult (E.filter (fun b => q ∣ b)) q T B hq (by
    intro b hb
    obtain ⟨hb0,hb1⟩ := mem_filter.mp hb
    obtain ⟨h1,h2,h3⟩ := hd b (mem_filter.mp hb0).1
    exact ⟨h1,h2,hb1,h3⟩)
  change E.card * T ≤ _
  rw [← card_filter_add_card_filter_not (fun b => q ∣ b), add_mul]
  omega

end Freq

end EG02
