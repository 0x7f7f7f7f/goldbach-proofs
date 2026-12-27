import Mathlib

theorem Conjectures.Goldbach.JointshiftSupportFloor : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  exact ∀ n : ℕ, 4 ≤ n → Even n → 0 < Y n → ∀ A : Finset ℕ, ok n A →
    let U := (B n).biUnion fun x => A.image fun a => x+a
    (b n)^2 ≤ ((U.card:ℝ)/n) * ((n:ℝ)*F n A/((A.card:ℝ)*Y n)^2 + b n/10)) := by
  classical
  intro Ev miss Y B b F ok cheap n hn _ y A h U
  let w := fun z a : ℕ => ∑ x ∈ B n, if z = x+a then (1:ℝ) else 0
  let t := fun z => ∑ a ∈ A, w z a
  have mem (x a) (u : x ∈ B n) (v : a ∈ A) : x+a ∈ U := Finset.mem_biUnion.mpr ⟨x,u,Finset.mem_image_of_mem _ v⟩
  have s : ∑ z ∈ U, t z = (A.card:ℝ)*(B n).card := by
    unfold t w
    rw [Finset.sum_comm]
    have d (a) (v : a ∈ A) : (∑ z ∈ U, ∑ x ∈ B n, if z=x+a then (1:ℝ) else 0) = ((B n).card:ℝ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,mul_one]
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => if_pos (mem x a hx v))];simp
    rw [Finset.sum_congr rfl d]
    simp
  have pair (a c : ℕ) (v : a ∈ A) : ∑ z ∈ U, w z a * w z c =
      ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a=uv.2+c).card:ℝ) := by
    rw [Finset.card_filter,Finset.sum_product]
    push_cast
    unfold w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',if_pos (mem x a hx v)]
  have diag (a : ℕ) (v : a ∈ A) : ∑ z ∈ U, w z a * w z a = ((B n).card:ℝ) := by
    rw [pair a a v,Finset.card_filter,Finset.sum_product]
    simp
  have s2 : ∑ z ∈ U, t z ^ 2 = F n A + (A.card:ℝ)*(B n).card := by
    unfold t F
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [show (A.card:ℝ)*(B n).card = ∑ _a ∈ A, ((B n).card:ℝ) by simp,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm,← Finset.sum_erase_add _ _ ha,diag _ ha]
    exact congrArg (· + ((B n).card:ℝ)) (Finset.sum_congr rfl fun c _ => by simpa only [mul_comm] using pair a c ha)
  have z := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) t
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,s,s2] at z
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have g : 10*(n:ℝ) ≤ (A.card:ℝ)*Y n := h.2
  have a : 0 < (A.card:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (A.card:ℝ)*Y n) y.le
  change (((B n).card:ℝ) / Y n)^2 ≤ _ * (_ + (((B n).card:ℝ) / Y n)/10)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left z p.le,mul_le_mul_of_nonneg_left g (show 0 ≤ (U.card:ℝ)*(A.card:ℝ)*(B n).card by positivity)]
