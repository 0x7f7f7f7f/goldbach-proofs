import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Base

/-! 按素因子逐个筛去倍数，互素计数的误差至多是二的不同素因子数次方。 -/

open Finset Real
namespace DM02
noncomputable section

def cleared (S : Finset ℕ) (X : ℕ) :=
  (Icc 1 X).filter (fun n => ∀ p ∈ S, ¬p ∣ n)

def coprimeSet (M X : ℕ) :=
  (Icc 1 X).filter (fun n => M.Coprime n)

def density (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)

def proportion (M : ℕ) : ℝ := (M.totient:ℝ)/M

variable {p M : ℕ} {S : Finset ℕ}

theorem cleared_factors (hm : 0 < M) (X : ℕ) :
    cleared M.primeFactors X = coprimeSet M X := by
  ext n
  simp only [cleared,coprimeSet,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · exact fun h => Nat.coprime_of_dvd (fun q hq hd =>
      h q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm.ne'⟩))
  · intro hc q hq hd
    obtain ⟨h,hd',_⟩ := Nat.mem_primeFactors.mp hq
    exact h.ne_one ((hc.of_dvd_left hd').eq_one_of_dvd hd)

theorem cleared_step (hp : p.Prime) (hs : ∀ q ∈ S, q.Prime) (hn : p ∉ S) (X : ℕ) :
    (cleared (insert p S) X).card + (cleared S (X/p)).card = (cleared S X).card := by
  have hp' := hp.pos
  have he : cleared (insert p S) X = (cleared S X).filter (fun n => ¬p ∣ n) := by
    ext
    simp [cleared,and_assoc,and_left_comm,and_comm]
  have ht : (cleared S (X/p)).card = ((cleared S X).filter (fun n => p ∣ n)).card := by
    refine card_bij' (fun j _ => p*j) (fun n _ => n/p) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj,hg⟩ := mem_filter.mp hj
      have hr := (Nat.le_div_iff_mul_le hp').mp (mem_Icc.mp hj).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp' (mem_Icc.mp hj).1,
        by rwa [mul_comm]⟩,?_⟩,dvd_mul_right _ _⟩
      intro q hq hd
      have hne : q ≠ p := fun e => hn (e ▸ hq)
      exact hg q hq (((Nat.coprime_primes (hs q hq) hp).mpr hne).dvd_of_dvd_mul_left hd)
    · intro n hn'
      obtain ⟨hn',hd⟩ := mem_filter.mp hn'
      obtain ⟨hn',hg⟩ := mem_filter.mp hn'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos
        (Nat.le_of_dvd (mem_Icc.mp hn').1 hd) hp',Nat.div_le_div_right (mem_Icc.mp hn').2⟩,?_⟩
      exact fun q hq h => hg q hq (h.trans (Nat.div_dvd_of_dvd hd))
    · exact fun _ _ => Nat.mul_div_cancel_left _ hp'
    · exact fun _ hn' => Nat.mul_div_cancel' (mem_filter.mp hn').2
  rw [he,ht,add_comm,card_filter_add_card_filter_not]

theorem density_bounds (hs : ∀ q ∈ S, q.Prime) : 0 ≤ density S ∧ density S ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ S) : 0 ≤ 1 - (p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).one_le))
  refine ⟨prod_nonneg h,?_⟩
  clear hs
  unfold density
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h' := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    exact (mul_le_of_le_one_left (prod_nonneg h') (sub_le_self _ (by positivity))).trans (ih h')

theorem density_factors (hm : 0 < M) : density M.primeFactors = proportion M := by
  have h := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors M)
  push_cast at h
  unfold proportion
  rw [eq_div_iff (by positivity),mul_comm]
  exact h.symm

theorem cleared_estimate (hs : ∀ q ∈ S, q.Prime) (X : ℕ) :
    |((cleared S X).card:ℝ) - X*density S| ≤ 2^S.card-1 := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [cleared,density]
  | @insert p S hn ih =>
    have hs' : ∀ q ∈ S, q.Prime := fun _ hq => hs _ (mem_insert_of_mem hq)
    have hp := hs p (mem_insert_self _ _)
    have hp' := hp.pos
    have h := cleared_step hp hs' hn X
    have hcast : ((cleared (insert p S) X).card:ℝ) + (cleared S (X/p)).card =
        (cleared S X).card := by exact_mod_cast h
    have ht : density (insert p S) = (1-(p:ℝ)⁻¹)*density S := prod_insert hn
    have hf : (X:ℝ)/p - ↑(X/p:ℕ) ≤ 1 := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_comm,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ X hp').le
    have hf' := mul_le_mul_of_nonneg_right hf (density_bounds hs').1
    have hf'' := mul_nonneg (sub_nonneg.mpr
      (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=p))) (density_bounds hs').1
    rw [div_eq_mul_inv] at hf' hf''
    obtain ⟨h1,h2⟩ := abs_le.mp (ih hs' X)
    obtain ⟨h3,h4⟩ := abs_le.mp (ih hs' (X/p))
    rw [ht,card_insert_of_notMem hn,pow_succ]
    exact abs_le.mpr ⟨by linarith,by linarith [(density_bounds hs').2]⟩

theorem coprime_estimate (hm : 0 < M) (X : ℕ) :
    |((coprimeSet M X).card:ℝ) - X*proportion M| ≤ 2^M.primeFactors.card := by
  have h := cleared_estimate (S:=M.primeFactors) (fun _ hq => Nat.prime_of_mem_primeFactors hq) X
  rw [cleared_factors hm,density_factors hm] at h
  linarith

end
end DM02
