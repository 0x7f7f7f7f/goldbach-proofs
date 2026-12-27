import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Divisors

/- Discrete phases suffice. Even products of four integers from the short
box have exponents strictly below the order of the cyclic group. -/

noncomputable section
namespace Annulus.Random
open Finset

variable {T : ℝ}

def avg (T : ℝ) (f : Toss T → ℂ) : ℂ :=
  (∑ draw, f draw) / Fintype.card (Toss T)

theorem order_pos (T : ℝ) : 0 < order T := by unfold order; omega

theorem size (T : ℝ) : Fintype.card (Toss T) = (order T)^(primes T).card := by
  simp [Toss]

lemma size_pos (T : ℝ) : 0 < Fintype.card (Toss T) := by
  rw [size]; exact pow_pos (order_pos T) _

lemma avg_prod (T : ℝ) (g : ↥(primes T) → Fin (order T) → ℂ) :
    avg T (fun draw => ∏ p, g p (draw p)) =
      ∏ p, (∑ i, g p i) / (order T : ℂ) := by
  rw [avg,← Fintype.prod_sum g,prod_div_distrib,size]
  simp

lemma avg_const (T : ℝ) (z : ℂ) : avg T (fun _ => z) = z := by
  have h : (Fintype.card (Toss T) : ℂ) ≠ 0 := by exact_mod_cast (size_pos T).ne'
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

lemma avg_smul (T : ℝ) (z : ℂ) (f : Toss T → ℂ) :
    avg T (fun draw => z * f draw) = z * avg T f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma avg_sum {α : Type} (T : ℝ) (S : Finset α) (f : α → Toss T → ℂ) :
    avg T (fun draw => ∑ i ∈ S, f i draw) = ∑ i ∈ S, avg T (f i) := by
  simp only [avg]
  rw [sum_comm,sum_div]

private lemma mean_power {j : ℕ} (hj : j ≠ 0) (hj' : j < order T) :
    ∑ i : Fin (order T), root T i ^ j = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / order T)
  have hz : IsPrimitiveRoot z (order T) :=
    Complex.isPrimitiveRoot_exp _ (order_pos T).ne'
  have hroot (i : Fin (order T)) : root T i ^ j = (z^j)^i.val := by
    have hi : root T i = z^i.val := by
      unfold root e z
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [hi,← pow_mul,← pow_mul,Nat.mul_comm]
  simp_rw [hroot]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z^j)^i)]
  refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr
    (hz.pow_ne_one_of_pos_of_lt hj hj'))
  rw [geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self]

private lemma mean_cancel_lt {a b : ℕ} (ha : a < order T) (hb : b < a) :
    ∑ i : Fin (order T), (root T i ^ a * star (root T i ^ b)) = 0 := by
  have hroot (i : Fin (order T)) : root T i * star (root T i) = 1 := by
    unfold root
    rw [← e_neg,← e_add,add_neg_cancel]
    simp [e]
  refine (sum_congr rfl ?_).trans (mean_power (T := T) (j := a-b) (by omega) (by omega))
  intro i _
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hb.le,pow_add]
  rw [mul_assoc,star_pow,← mul_pow,hroot,one_pow,mul_one]

lemma mean_cancel {a b : ℕ} (ha : a < order T) (hb : b < order T) (hne : a ≠ b) :
    ∑ i : Fin (order T), (root T i ^ a * star (root T i ^ b)) = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · simpa only [star_sum,star_mul,star_star,star_zero] using congrArg star (mean_cancel_lt hb h)
  · exact mean_cancel_lt ha h

structure InBox (T : ℝ) (k n : ℕ) : Prop where
  pos : 0 < n
  outside : ∀ p, p ∉ primes T → n.factorization p = 0
  small : ∀ p ∈ primes T, n.factorization p ≤ k * N T

lemma InBox.one {n : ℕ} (hn : n ∈ Icc 1 (N T)) : InBox T 1 n := by
  refine ⟨(mem_Icc.mp hn).1,fun _ => small_no_factor hn,?_⟩
  intro p hp
  rw [one_mul]
  exact factor_small (mem_Icc.mp hn).2 (in_primes.mp hp).1

lemma InBox.mul {k l m n : ℕ} (hm : InBox T k m) (hn : InBox T l n) :
    InBox T (k+l) (m*n) := by
  refine ⟨Nat.mul_pos hm.pos hn.pos,?_,?_⟩
  · intro p hp
    rw [Nat.factorization_mul hm.pos.ne' hn.pos.ne',Finsupp.add_apply,
      hm.outside p hp,hn.outside p hp,add_zero]
  · intro p hp
    rw [Nat.factorization_mul hm.pos.ne' hn.pos.ne',Finsupp.add_apply,add_mul]
    exact Nat.add_le_add (hm.small p hp) (hn.small p hp)

theorem avg_orthogonal {m n : ℕ} (hm : InBox T 4 m) (hn : InBox T 4 n) :
    avg T (fun draw => chip draw m * star (chip draw n)) = if m=n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    have he (draw : Toss T) : chip draw m * star (chip draw m) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,chip_norm]
      norm_num
    simp only [he,ite_true,avg_const]
  rw [ite_eq_right_iff.mpr (fun he => (h he).elim)]
  have hne : ∃ p : ↥(primes T), m.factorization p.val ≠ n.factorization p.val := by
    by_contra! he
    have eq : m.factorization = n.factorization := by
      ext p
      by_cases hp : p ∈ primes T
      · exact he ⟨p,hp⟩
      · rw [hm.outside p hp,hn.outside p hp]
    exact h (Nat.eq_of_factorization_eq' hm.pos.ne' hn.pos.ne' eq)
  obtain ⟨p,hp⟩ := hne
  let g (q : ↥(primes T)) (i : Fin (order T)) :=
    root T i ^ m.factorization q.val * star (root T i ^ n.factorization q.val)
  have he (draw : Toss T) : chip draw m * star (chip draw n) = ∏ q, g q (draw q) := by
    simp only [chip,star_prod,g,prod_mul_distrib]
  simp only [he]
  rw [avg_prod T g]
  apply prod_eq_zero (mem_univ p)
  have h1 := hm.small p.val p.property
  have h2 := hn.small p.val p.property
  unfold g
  rw [mean_cancel (T := T) (by unfold order; omega) (by unfold order; omega) hp,zero_div]

end Annulus.Random
