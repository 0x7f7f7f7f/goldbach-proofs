import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

private theorem quick_pow_mod_aux {R : Type*} [Monoid R] (a : R) (e m : ℕ) (hm : a^m=1) : a^e = a^(e % m) := by
  nth_rw 1 [← Nat.mod_add_div e m]
  rw [pow_add,pow_mul,hm,one_pow,mul_one]

private theorem quick_smallPrime : ∀ p : Fin 43, Nat.Prime p.val → p.val≠3 → p.val≠11 → (p.val % 8=1 ∨ p.val % 8=3) → p.val=17 ∨ p.val=19 ∨ p.val=41 := by decide
private theorem quick_period17 : (-2 : ZMod 17)^8=1 := by decide
private theorem quick_period19 : (-2 : ZMod 19)^9=1 := by decide
private theorem quick_period41 : (-2 : ZMod 41)^20=1 := by decide
private theorem quick_reject17 : ∀ r : Fin 8, r.val % 2=1 → (-2:ZMod 17)^r.val≠1 := by decide
private theorem quick_reject19 : ∀ r : Fin 9, r.val % 3=2 → (-2:ZMod 19)^r.val≠1 := by decide
private theorem quick_reject41 : ∀ r : Fin 20, r.val % 2=1 → (-2:ZMod 41)^r.val≠1 := by decide

theorem Conjectures.ArxivProblems.EvenBandBlockingSetPrimeStructureSplitBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 8 = 1 ∨ ℓ % 8 = 3)) ∧ 43 ^ L.card ≤ 3 ^ (B + 1) + 1 ∧ ∀ Y : ℕ, L.card ≤ (Y / 4 + 2) + (L.filter (fun ℓ => Y < ℓ)).card ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ (B + 1) + 1) := by
  classical
  intro t B L ht hbound hL
  let e := 6*t-1
  let M := 2^e+1
  have he : e+1=6*t := by dsimp [e]; omega
  have hepos : 0<e := by dsimp [e]; omega
  have heodd : Odd e := ⟨3*t-1, by dsimp [e]; omega⟩
  have he2 : e % 3=2 := by dsimp [e]; omega
  have hM0 : M ≠ 0 := by positivity
  have hMbound : M ≤ 3^(B+1)+1 := by
    rw [←he,pow_succ] at hbound
    dsimp [M]
    omega
  have hLsub : L ⊆ M.primeFactors := by
    intro p hp
    rw [hL] at hp
    have h := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h.2.1,(Nat.mem_divisors.mp h.1).1,hM0⟩
  have hs : ∀ p ∈ L, 43≤p ∧ (p % 8=1 ∨ p % 8=3) := by
    intro p hp
    have hp' := hp
    rw [hL] at hp'
    have hpinfo := (Finset.mem_filter.mp hp').2
    have hprime := hpinfo.1
    have h3 := hpinfo.2.1
    have h11 := hpinfo.2.2.1
    have hdvd : p ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hp').1).1
    have hcast : ((2:ZMod p)^e+1)=0 := by
      have hz := (ZMod.natCast_eq_zero_iff M p).2 hdvd
      simpa [M] using hz
    have hp2 : p≠2 := by
      intro H; subst p
      have hzero : (2:ZMod 2)^e = 0 := by
        rw [show (2:ZMod 2)=0 by decide,zero_pow (by omega)]
      rw [hzero,zero_add] at hcast
      exact one_ne_zero hcast
    have hpow : (-2:ZMod p)^e=1 := by
      rw [heodd.neg_pow]
      linear_combination -hcast
    letI : Fact p.Prime := ⟨hprime⟩
    have hsq : IsSquare (-2:ZMod p) := by
      refine ⟨(-2:ZMod p)^((e+1)/2), ?_⟩
      rw [←pow_add,show (e+1)/2+(e+1)/2=e+1 by obtain ⟨u,hu⟩:=heodd; omega,pow_succ,hpow,one_mul]
    have hmod := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    refine ⟨?_,hmod⟩
    by_contra! hsmall
    have hpCases : p=17 ∨ p=19 ∨ p=41 := quick_smallPrime ⟨p,hsmall⟩ hprime h3 h11 hmod
    obtain rfl|rfl|rfl := hpCases
    · have h := (quick_pow_mod_aux (-2:ZMod 17) e 8 quick_period17).symm.trans hpow
      have hn : (e % 8) % 2=1 := by obtain ⟨u,hu⟩:=heodd; omega
      exact quick_reject17 ⟨e % 8,Nat.mod_lt _ (by decide)⟩ hn h
    · have h := (quick_pow_mod_aux (-2:ZMod 19) e 9 quick_period19).symm.trans hpow
      have hn : (e % 9) % 3=2 := by omega
      exact quick_reject19 ⟨e % 9,Nat.mod_lt _ (by decide)⟩ hn h
    · have h := (quick_pow_mod_aux (-2:ZMod 41) e 20 quick_period41).symm.trans hpow
      have hn : (e % 20) % 2=1 := by obtain ⟨u,hu⟩:=heodd; omega
      exact quick_reject41 ⟨e % 20,Nat.mod_lt _ (by decide)⟩ hn h
  have hprod : ∀ (S : Finset ℕ), S ⊆ L → ∀ A : ℕ, (∀ p∈S,A≤p) → A^S.card ≤ 3^(B+1)+1 := by
    intro S hS A hA
    calc
      A^S.card = ∏ p∈S,A := by simp
      _ ≤ ∏ p∈S,p := Finset.prod_le_prod' hA
      _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) ((Finset.prod_dvd_prod_of_subset S M.primeFactors id (hS.trans hLsub)).trans (Nat.prod_primeFactors_dvd M))
      _ ≤ _ := hMbound
  refine ⟨hs,hprod L (by simp) 43 (fun p hp => (hs p hp).1),?_⟩
  intro Y
  refine ⟨?_, hprod _ (Finset.filter_subset _ _) _ (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)⟩
  have hcard : (L.filter (fun p => ¬ Y<p)).card ≤ Y/4+2 := by
    rw [←Finset.card_range (Y/4+2)]
    apply Finset.card_le_card_of_injOn (fun p : ℕ => 2*(p/8)+(if p % 8=1 then 0 else 1))
    · intro p hp
      have hle := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_coe, Finset.mem_range]
      split_ifs <;> omega
    · intro a ha b hb hab
      have ha' := (hs a (Finset.mem_filter.mp ha).1).2
      have hb' := (hs b (Finset.mem_filter.mp hb).1).2
      change 2*(a/8)+(if a % 8=1 then 0 else 1) = 2*(b/8)+(if b % 8=1 then 0 else 1) at hab
      split_ifs at hab <;> omega
  have hc := Finset.card_filter_add_card_filter_not (s:=L) (fun p => Y<p)
  omega

