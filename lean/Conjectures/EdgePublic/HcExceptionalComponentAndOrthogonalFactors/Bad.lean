import Mathlib

namespace ExFactor

private theorem small {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : d < p) :
    p.Coprime d :=
  hp.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (Nat.le_of_dvd hd h)

theorem bad : (by
  classical
  exact (let valid := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then 1≤n else if k=1 then 2≤n else if k=2 then 3≤n
 else if k=3 then 4≤n else n=(if k=4 then 6 else if k=5 then 7
 else if k=6 then 8 else if k=7 then 4 else 2)
 let edge := fun (k:Fin 9) (i j:ℕ) =>
 if k=3 then (i=0 ∧ (j=1 ∨ j=2 ∨ j=3)) ∨ ((3 ≤ i) ∧ j=i+1)
 else if k=4 ∨ k=5 ∨ k=6 then
 (i=0 ∧ (j=1 ∨ j=2 ∨ j=4)) ∨ (i=2 ∧ j=3) ∨ ((4 ≤ i) ∧ j=i+1)
 else j=i+1
 let _C := fun (k:Fin 9) (n:ℕ) => fun i j:Fin n =>
 if i=j then (2:ℤ) else if edge k i j ∨ edge k j i then
 if (k=1 ∧ i.val+1=j.val ∧ j.val=n-1) ∨
 (k=2 ∧ j.val+1=i.val ∧ i.val=n-1) ∨ (k=7 ∧ i.val=1 ∧ j.val=2)
 then -2 else if k=8 ∧ i.val=0 ∧ j.val=1 then -3 else -1 else 0
 let det := fun (k:Fin 9) (n:ℕ) =>
 if k=0 then n+1 else if k=1 ∨ k=2 ∨ k=5 then 2
 else if k=3 then 4 else if k=4 then 3 else 1
 let ord := fun (k:Fin 9) (n:ℕ) => if k=0 then (n+1).factorial
 else if k=1 ∨ k=2 then 2^n*n.factorial else if k=3 then 2^(n-1)*n.factorial
 else if k=4 then 51840 else if k=5 then 2903040 else if k=6 then 696729600
 else if k=7 then 1152 else 12
 (∀ (p m:ℕ) [Fact p.Prime] (k:Fin m → Fin 9) (n:Fin m → ℕ),
 5≤p → (∀ i,valid (k i) (n i)) → (∑ i,n i)≤2*p-3 →
 let bad := Finset.univ.filter fun i => p ∣ det (k i) (n i)
 bad.card≤1 ∧ (∀ i∈bad,k i=0 ∧ n i=p-1) ∧
 (∀ b∈bad,(∑ i∈Finset.univ.erase b,n i)≤p-2 ∧
 Nat.Coprime p (∏ i∈Finset.univ.erase b,ord (k i) (n i)) ∧
 Nat.Coprime p (∏ i∈Finset.univ.erase b,det (k i) (n i))) ∧
 ∀ (Γ:Type) (move:Γ → Equiv.Perm (Fin m)),
 (∀ g i,k (move g i)=k i ∧ n (move g i)=n i) →
 ∀ g b,b∈bad → move g b=b))) := by
  intro valid _edge _C det ord p m hp k n h5 hv hr bad
  have prime : p.Prime := hp.out
  have typeA (i : Fin m) (hi : i ∈ bad) : k i = 0 ∧ n i = p - 1 := by
    have hd : p ∣ det (k i) (n i) := (Finset.mem_filter.mp hi).2
    have hn : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    by_cases hk : k i = 0
    · simp only [det, hk, ite_true] at hd
      have := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _) hd (by omega)
      exact ⟨hk, by omega⟩
    · have hb : 0 < det (k i) (n i) ∧ det (k i) (n i) ≤ 4 := by
        unfold det
        simp only [hk, ite_false]
        split_ifs <;> omega
      have := Nat.le_of_dvd hb.1 hd
      omega
  have rest (b : Fin m) (hb : b ∈ bad) : ∑ i ∈ Finset.univ.erase b, n i ≤ p - 2 := by
    have := (typeA b hb).2
    have := Finset.add_sum_erase Finset.univ n (Finset.mem_univ b)
    omega
  have low (b : Fin m) (hb : b ∈ bad) (i : Fin m) (hi : i ∈ Finset.univ.erase b) :
      n i ≤ p - 2 :=
    (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans (rest b hb)
  have uniq (a : Fin m) (ha : a ∈ bad) (b : Fin m) (hb : b ∈ bad) : a = b := by
    by_contra h
    have := low b hb a (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
    have := (typeA a ha).2
    omega
  have cop (j : Fin 9) (r : ℕ) (hj : valid j r) (hl : r ≤ p - 2) :
      p.Coprime (ord j r) := by
    have h2 : p.Coprime 2 := small prime (by decide) (by omega)
    have h3 : p.Coprime 3 := small prime (by decide) (by omega)
    have hf := prime.coprime_factorial_of_lt (show r < p by omega)
    fin_cases j <;> norm_num [valid, ord] at hj ⊢
    · exact prime.coprime_factorial_of_lt (by omega)
    · exact (h2.pow_right _).mul_right hf
    · exact (h2.pow_right _).mul_right hf
    · exact (h2.pow_right _).mul_right hf
    · have c5 : p.Coprime 5 := small prime (by decide) (by omega)
      rw [show 51840 = 2^7 * 3^4 * 5 by norm_num]
      exact ((h2.pow_right _).mul_right (h3.pow_right _)).mul_right c5
    · have c5 : p.Coprime 5 := small prime (by decide) (by omega)
      have c7 : p.Coprime 7 := small prime (by decide) (by omega)
      rw [show 2903040 = 2^10 * 3^4 * 5 * 7 by norm_num]
      exact (((h2.pow_right _).mul_right (h3.pow_right _)).mul_right c5).mul_right c7
    · have c5 : p.Coprime 5 := small prime (by decide) (by omega)
      have c7 : p.Coprime 7 := small prime (by decide) (by omega)
      rw [show 696729600 = 2^14 * 3^5 * 5^2 * 7 by norm_num]
      exact (((h2.pow_right _).mul_right (h3.pow_right _)).mul_right
        (c5.pow_right _)).mul_right c7
    · rw [show 1152 = 2^7 * 3^2 by norm_num]
      exact (h2.pow_right _).mul_right (h3.pow_right _)
    · rw [show 12 = 2^2 * 3 by norm_num]
      exact (h2.pow_right _).mul_right h3
  refine ⟨Finset.card_le_one.mpr uniq, typeA, ?_, ?_⟩
  · intro b hb
    refine ⟨rest b hb, Nat.Coprime.prod_right (fun i hi =>
      cop _ _ (hv i) (low b hb i hi)), Nat.Coprime.prod_right ?_⟩
    intro i hi
    exact prime.coprime_iff_not_dvd.mpr fun hd =>
      (Finset.mem_erase.mp hi).1
        (uniq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩) b hb)
  · intro Γ move hs g b hb
    apply uniq _ _ b hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [(hs g b).1, (hs g b).2]
    exact (Finset.mem_filter.mp hb).2

end ExFactor
