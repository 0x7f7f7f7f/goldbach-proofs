import Mathlib

theorem Conjectures.PaperProblems.GiugaPrimeSetCharacterization : (∀ S : Finset ℕ, (∀ x ∈ S, Nat.Prime x) → ((∃ v : ℕ, 0 < v ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ)) ↔ (∀ p ∈ S, p ∣ (∏ x ∈ S, x) / p - 1) ∧ (∏ x ∈ S, (x : ℚ))⁻¹ < ∑ x ∈ S, (x : ℚ)⁻¹)) := by
  classical
  intro S h
  let P := ∏ x ∈ S, x
  let t := fun i => ∏ x ∈ S.erase i,x
  let M := ∑ i ∈ S, t i
  have hp : 0 < P := Finset.prod_pos fun i u => (h i u).pos
  have ht (i) (u : i ∈ S) : i * t i = P := Finset.mul_prod_erase S (fun x => x) u
  have l (i) (u : i ∈ S) : 1 ≤ t i := Finset.prod_pos fun x b => (h x (Finset.mem_of_mem_erase b)).pos
  have eq : (∑ x ∈ S, (x : ℚ)⁻¹) * (P : ℚ) = (M : ℚ) := by
    unfold M
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i u
    rw [← ht i u,Nat.cast_mul,inv_mul_cancel_left₀ (by exact_mod_cast (h i u).ne_zero : (i:ℚ) ≠ 0)]
  have p0 : (0:ℚ) < P := by exact_mod_cast hp
  have z : (∏ x ∈ S, (x : ℚ))⁻¹ < ∑ x ∈ S, (x : ℚ)⁻¹ ↔ 1 < M := by
    rw [← Nat.cast_prod,← mul_lt_mul_iff_left₀ p0, inv_mul_cancel₀ p0.ne',eq]
    norm_cast
  have E (i) (u : i ∈ S) (m : 1 < M) : i ∣ P / i - 1 ↔ i ∣ M-1 := by
    have f : i ∣ ∑ j ∈ S.erase i,t j := by
      apply Finset.dvd_sum
      intro j b
      exact Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase b).symm,u⟩)
    have y : M = ∑ j ∈ S.erase i,t j + t i := (Finset.sum_erase_add S t u).symm
    rw [← ht i u,Nat.mul_div_cancel_left _ (h i u).pos,y,Nat.add_sub_assoc (l i u),Nat.dvd_add_right f]
  have r (v : ℕ) : (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ↔ M = v*P+1 := by
    rw [← Nat.cast_prod,← mul_left_inj' p0.ne',sub_mul,eq,inv_mul_cancel₀ p0.ne',sub_eq_iff_eq_add]
    norm_cast
  rw [z]
  constructor
  · rintro ⟨v,b,e⟩
    have w := (r v).mp e
    have m : 1 < M := by have := Nat.mul_pos b hp;omega
    refine ⟨fun i u => (E i u m).mpr ?_,m⟩
    rw [w,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) u) _
  · rintro ⟨d,m⟩
    have aux (U : Finset ℕ) (a : U ⊆ S) : (∏ x ∈ U,x) ∣ M-1 := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i U hi ih =>
        obtain ⟨u,v⟩ := Finset.insert_subset_iff.mp a
        have c : Nat.Coprime i (∏ x ∈ U,x) := Nat.Coprime.prod_right fun j b => (Nat.coprime_primes (h i u) (h j (v b))).mpr (fun e => hi (e.symm ▸ b))
        rw [Finset.prod_insert hi]
        exact c.mul_dvd_of_dvd_of_dvd ((E i u m).mp (d i u)) (ih v)
    obtain ⟨v,w⟩ := aux S (Finset.Subset.refl _)
    change M-1 = P*v at w
    refine ⟨v,?_,(r v).mpr (by rw [mul_comm];omega)⟩
    by_contra! b
    rw [show v = 0 by omega,mul_zero] at w
    omega
