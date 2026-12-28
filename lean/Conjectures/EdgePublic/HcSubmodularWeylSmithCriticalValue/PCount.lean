import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

private def depthP (p d n : ℕ) : ℕ :=
  ((List.range n).filter (fun a => decide ((d+1) * p^a < n))).length

private lemma mem_depth {p : ℕ} (hp : p.Prime) (d n a : ℕ) :
    a < depthP p d n ↔ (d+1) * p^a < n := by
  have hcard : depthP p d n = #((range n).filter fun b => (d+1)*p^b < n) := by
    unfold depthP
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    simp [List.toFinset_filter, List.toFinset_range]
  rw [hcard]
  constructor
  · intro h
    by_contra! hn
    have hsub : ((range n).filter fun b => (d+1)*p^b < n) ⊆ range a := by
      intro b hb
      apply mem_range.mpr
      by_contra! hab
      exact (not_lt_of_ge (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hab))))
        (mem_filter.mp hb).2
    exact h.not_ge ((card_le_card hsub).trans_eq (card_range _))
  · intro h
    have han : a < n := (Nat.lt_pow_self hp.one_lt).trans_le
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans h.le)
    have hsub : range (a+1) ⊆ ((range n).filter fun b => (d+1)*p^b < n) := by
      intro b hb
      have hba := Nat.le_of_lt_succ (mem_range.mp hb)
      exact mem_filter.mpr ⟨mem_range.mpr (hba.trans_lt han),
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hba)).trans_lt h⟩
    simpa using card_le_card hsub

private lemma uniqueP {p : ℕ} (hp : p.Prime) (x a : ℕ) (hx : ¬p ∣ x) :
    (x*p^a).factorization p = a := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  rw [Nat.factorization_mul hx0 (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hx, Nat.factorization_pow_self hp, zero_add]

private lemma countP {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    (∑ d ∈ range n with ¬p ∣ d+1, (depthP p d n - e)) = (n - 1) / p^e := by
  let S := ((range n).filter fun d => ¬p ∣ d+1).sigma
    (fun d => range (depthP p d n - e))
  have mem (d a : ℕ) : (⟨d,a⟩ : Σ _ : ℕ, ℕ) ∈ S ↔
      d < n ∧ ¬p ∣ d+1 ∧ (d+1)*p^a*p^e < n := by
    simp only [S, mem_sigma, mem_filter, mem_range, Nat.lt_sub_iff_add_lt,
      mem_depth hp, pow_add, mul_assoc, and_assoc]
  have hc : #S = #(Icc 1 ((n-1)/p^e)) := by
    apply card_bij (fun x _ => (x.1+1)*p^x.2)
    · rintro ⟨d,a⟩ hx
      have hl := ((mem d a).mp hx).2.2
      exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos _),
        (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by dsimp; omega)⟩
    · rintro ⟨d,a⟩ hx ⟨f,b⟩ hy heq
      change (d+1)*p^a = (f+1)*p^b at heq
      have ha := uniqueP hp _ a ((mem d a).mp hx).2.1
      rw [heq, uniqueP hp _ b ((mem f b).mp hy).2.1] at ha
      subst b
      have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) heq
      congr 1; omega
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      have h3 := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp h2
      have h4 : 0 < x*p^e := Nat.mul_pos h1 (pow_pos hp.pos _)
      obtain ⟨a,y,hy,hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : x ≠ 0) p hp.ne_one
      rw [mul_comm] at hx'
      have hyx : y ≤ x := hx' ▸ Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      have hxn := Nat.le_mul_of_pos_right x (pow_pos hp.pos e)
      have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
      refine ⟨⟨y-1,a⟩, (mem _ _).mpr ?_, ?_⟩
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ y), ← hx']
        exact ⟨by omega, hy, by omega⟩
      · dsimp
        rw [Nat.sub_add_cancel (by omega : 1 ≤ y), ← hx']
  simpa [S, card_sigma, Nat.card_Icc] using hc

theorem count (r p:ℕ) (hp:p.Prime) (e:Fin r → ℕ) (n:ℕ) :
    (∑ d ∈ Finset.range n, if p ∣ d+1 then 0 else
          ∑ j, (((List.range n).filter
            (fun a => decide ((d+1) * p^a < n))).length - e j)) =
    ∑ j, (n - 1) / p^(e j) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => countP hp n (e j)

end Weyl
end
