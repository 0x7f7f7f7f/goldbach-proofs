import Mathlib
import Conjectures.PaperProblems.PoissonCharlierIntegralZeros

/-!
# The Poisson–Charlier Jacobi matrix with a free terminal weight

Matthias Baur, arXiv:2612.37513, Proposition 5.2, motivates the
case of a doubled final squared weight. The ordinary weight is related
to Ait-Haddou, arXiv:1804.09972v2, Remark 4.2. Here the last squared
weight can be any positive real number, independently of the mean.

We reuse the approved Charlier arithmetic, lifting and spectral
comparison results. The classification below concerns finite matrices.
No boundary value counting theorem is used in this matrix proof.
-/

noncomputable section

namespace Baur
open Polynomial Finset PCIntegral PCIntegral.Lifting

variable {R : Type*} [CommRing R]

/-- An additive change z in the last squared weight. -/
def perturb (n : ℕ) (z t : R) : R[X] :=
  charlierPoly (-t) n - C z * charlierPoly (-t) (n-2)

theorem perturb_eq (m : ℕ) (z t : R) :
    perturb (m+2) z t =
      (X - C t - ((m+1:ℕ) : R[X])) * charlierPoly (-t) (m+1) -
        C ((((m+1:ℕ) : R) * t) + z) * charlierPoly (-t) m := by
  rw [perturb, charlierPoly_recurrence, Nat.add_sub_cancel]
  simp only [map_mul, map_add, map_neg, map_natCast]
  ring

theorem perturb_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (z t : R) :
    (perturb n z t).map f = perturb n (f z) (f t) := by
  simp only [perturb, Polynomial.map_sub, charlierPoly_map, Polynomial.map_mul, map_C, map_neg]

theorem map_perturb {n t : ℕ} {z : ℤ} (r : Fin n → ℤ)
    (hf : perturb n z (t : ℤ) = ∏ i, (X - C (r i))) (S : Type*) [CommRing S] :
    perturb n (z : S) (t : S) = ∏ i, (X - C (r i : S)) := by
  simpa only [perturb_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Int.cast_natCast, show ∀ z : ℤ, Int.castRingHom S z = (z : S) from fun _ => rfl] using
      congrArg (Polynomial.map (Int.castRingHom S)) hf

theorem trace {n : ℕ} {c t : ℝ} (hn : 2 ≤ n) (r : Fin n → ℤ)
    (hf : perturb n c t = ∏ i, (X - C (r i : ℝ))) :
    ∑ i, (r i : ℝ) = n*t + ∑ i ∈ range n, (i : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := prod_X_sub_C_coeff_card_pred univ (fun i => (r i : ℝ)) (by simp)
    have hdeg : (charlierPoly (-t) (n+1-2)).natDegree < n := by
      rw [(charlierPoly_monic _ _).2]
      omega
    rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← hf, perturb, coeff_sub,
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, trace_coeff_real] at h
    linarith

theorem rational {n : ℕ} {c t : ℝ} (hn : 2 ≤ n) (r : Fin n → ℤ)
    (hf : perturb n c t = ∏ i, (X - C (r i : ℝ))) : ∃ v : ℚ, (v : ℝ) = t := by
  let v : ℚ := ((∑ i, r i : ℤ) - (∑ i ∈ range n, i : ℕ)) / (n : ℚ)
  refine ⟨v, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  dsimp [v]
  push_cast
  rw [div_eq_iff hn']
  linarith [trace hn r hf]

/-- A monic trinomial with an integral constant term and only one
other lower term gives a convenient rational-root criterion. -/
theorem integral_power {n k : ℕ} (hk : k < n) (c z : ℤ) {x : ℝ} (v : ℚ)
    (hv : (v : ℝ) = x) (he : x^n + c*x^k = z) :
    ∃ a : ℤ, (a : ℝ) = x := by
  have hi : IsIntegral ℤ v := by
    refine ⟨X^n + (C c * X^k - C z), monic_X_pow_add ?_, ?_⟩
    · apply lt_of_le_of_lt degree_le_natDegree
      suffices (C c * X^k - C z).natDegree < n by exact_mod_cast this
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; omega)
      · rw [natDegree_C]
        omega
    · apply Rat.cast_injective (α := ℝ)
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_sub, eval₂_mul, eval₂_C,
        algebraMap_int_eq, show ∀ z : ℤ, Int.castRingHom ℚ z = (z : ℚ) from fun _ => rfl]
      push_cast
      rw [hv]
      linarith
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have ha' : (a : ℚ) = v := ha
  refine ⟨a, ?_⟩
  simpa only [Rat.cast_intCast, hv] using congrArg (Rat.cast (K := ℝ)) ha'

section

variable {p : ℕ} [Fact p.Prime]

/-- Each p with p+2 ≤ n divides every integral splitting parameter. -/
theorem prime_dvd {n t : ℕ} {c : ℤ} (hp : p+2 ≤ n) (r : Fin n → ℤ)
    (hf : perturb n c (t : ℤ) = ∏ i, (X - C (r i))) : p ∣ t := by
  have hpr : p.Prime := Fact.out
  let a : ZMod p := -(t : ZMod p)
  have hd : charlierPoly a p ∣ ∏ i, (X - C (r i : ZMod p)) := by
    rw [← map_perturb r hf, perturb]
    exact dvd_sub (charlier_prime_dvd _ (by omega))
      (dvd_mul_of_dvd_right (charlier_prime_dvd _ (by omega)) _)
  have hs : (∏ i, (X - C (r i : ZMod p))).Splits :=
    Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hs' := hs.of_dvd (monic_prod_X_sub_C _ _).ne_zero hd
  have hdg : (charlierPoly a p).degree ≠ 0 := by
    intro e
    have hh := natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    rw [(charlierPoly_monic _ _).2] at hh
    exact hpr.ne_zero hh
  obtain ⟨x, hx⟩ := hs'.exists_eval_eq_zero hdg
  have he : (descPochhammer (ZMod p) p).eval x = 0 := by
    simpa only [ZMod.natCast_zmod_val] using
      descPochhammer_eval_natCast_of_lt (R := ZMod p) (ZMod.val_lt x)
  rw [charlierPoly, eval_finsetSum, sum_range_succ, eval_C_mul, he, mul_zero, add_zero,
    sum_eq_single_of_mem 0 (mem_range.mpr hpr.pos)] at hx
  · have hz : a^p = 0 := by simpa using hx
    exact (ZMod.natCast_eq_zero_iff _ _).mp (neg_eq_zero.mp (eq_zero_of_pow_eq_zero hz))
  · intro j hj hj0
    have hz : (p.choose j : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hpr.dvd_choose_self hj0 (mem_range.mp hj))
    simp [hz]

end

/-- Lift the lower n-k slots simultaneously by one more power of p. -/
theorem match_slots {n k p e : ℕ} (hp : p.Prime) (hp' : 3 ≤ p)
    (hn : n ≤ 2*p) (he : 0 < e) (r : Fin n → ℤ)
    (hslot : ∀ a, a < n-k → ∃ i, r i ≡ (a : ℤ) [ZMOD (p : ℤ)^(e+1)]) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (σ i).val < n-k →
      r i ≡ ((σ i).val : ℤ) [ZMOD (p : ℤ)^(e+1)] := by
  let s := univ.filter fun a : Fin n => a.val < n-k
  have hchoice (a : Fin n) :
      ∃ i : Fin n, a ∈ s → r i ≡ (a.val : ℤ) [ZMOD (p : ℤ)^(e+1)] := by
    by_cases h : a ∈ s
    · obtain ⟨i,hi⟩ := hslot a.val (mem_filter.mp h).2
      exact ⟨i,fun _ => hi⟩
    exact ⟨a,fun ha => (h ha).elim⟩
  choose f hf' using hchoice
  have hlt : n < p^(e+1) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hp.pos (show 2 ≤ e+1 by omega))
    rw [sq]
    exact hn.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)
  have hinj : Set.InjOn f (s : Set (Fin n)) := by
    intro a ha b hb heq
    have h := hf' a ha
    rw [heq] at h
    have he' := h.symm.trans (hf' b hb)
    rw [← Nat.cast_pow, Int.natCast_modEq_iff] at he'
    exact Fin.ext (he'.eq_of_lt_of_lt (a.isLt.trans hlt) (b.isLt.trans hlt))
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq (by simp)
    (show s.image f ⊆ univ from subset_univ _) hinj
  let τ : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have hlift (a : Fin n) (ha : a ∈ s) : r (τ a) ≡ (a.val : ℤ) [ZMOD (p : ℤ)^(e+1)] := by
    change r (g a).val ≡ (a.val : ℤ) [ZMOD (p : ℤ)^(e+1)]
    rw [hg a ha]
    exact hf' a ha
  refine ⟨τ.symm, fun i hi => ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    hlift (τ.symm i) (mem_filter.mpr ⟨mem_univ _, hi⟩)

/-- A residue class avoiding zero and divisible by p has absolute value
at least p. The short interval leaves just one such value, and the
unmatched positions cannot absorb its total in a zero-sum sequence. -/
theorem imbalance {n M p L : ℕ} {m t : ℤ}
    (hn : M < n) (hshort : 2*(L : ℤ) < m)
    (hgap : L < p ∨ M*L < (n-M)*p)
    (hpm : (p : ℤ) ∣ m) (hpt : (p : ℤ) ∣ t) (hnt : ¬m ∣ t)
    (B : Finset (Fin n)) (hb : B.card ≤ M) (D : Fin n → ℤ)
    (hs : ∑ i, D i = 0) (hL : ∀ i, |D i| ≤ L)
    (hc : ∀ i ∈ Bᶜ, t ≡ D i [ZMOD m]) : False := by
  have hcard : Bᶜ.card + B.card = n := by simp
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Bᶜ.card by omega)
  have hci := hc i hi
  have hne : D i ≠ 0 := by
    intro he
    rw [he, Int.modEq_zero_iff_dvd] at hci
    exact hnt hci
  have hd : (p : ℤ) ∣ D i := by simpa using dvd_add (hpm.trans hci.dvd) hpt
  have hlow : (p : ℤ) ≤ |D i| := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
  have hbudget : B.card * L < Bᶜ.card * p := by
    rcases hgap with h | h
    · have := hL i
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right L hb)
      (h.trans_le (Nat.mul_le_mul_right p (by omega : n-M ≤ Bᶜ.card)))
  have heq (j : Fin n) (hj : j ∈ Bᶜ) : D j = D i := by
    by_contra h
    have hd' : m ∣ D j - D i := (hci.symm.trans (hc j hj)).dvd
    have hl := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ((dvd_abs _ _).mpr hd')
    have hu : |D j - D i| ≤ 2 * (L : ℤ) := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith [hL j, hL i]
    omega
  have hsum : (Bᶜ.card : ℤ) * D i = -∑ j ∈ B, D j := by
    rw [← sum_compl_add_sum B] at hs
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hle : (Bᶜ.card : ℤ) * p ≤ (B.card : ℤ) * L := by
    calc
      _ ≤ (Bᶜ.card : ℤ) * |D i| := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = |(Bᶜ.card : ℤ) * D i| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ Bᶜ.card)]
      _ = |∑ j ∈ B, D j| := by rw [hsum, abs_neg]
      _ ≤ ∑ j ∈ B, |D j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ B, (L : ℤ) := sum_le_sum (fun j _ => hL j)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  exact (not_le_of_gt hbudget) (by exact_mod_cast hle)

/-- Weak spectral bounds suffice. The permutation need not be involutive. -/
def Paired {n : ℕ} (r : Fin n → ℤ) (t : ℕ) :=
  ∃ τ : Equiv.Perm (Fin n), (Even n → ∀ i, τ i ≠ i) ∧
    ∀ i, 2*(t : ℤ) ≤ r i + r (τ i) ∧ r i + r (τ i) ≤ 2*t + 2*(n-1 : ℕ)

theorem perturb_obstruction {n k p t : ℕ} {c : ℤ} (hn : 2*k < n)
    (hn2 : 2 ≤ n) (ht : 0 < t)
    (r : Fin n → ℤ) (hf : perturb n c (t : ℤ) = ∏ i, (X - C (r i)))
    (hp : p.Prime) (hp' : 3 ≤ p) (hpt : p ∣ t) (hbound : n ≤ 2*p)
    (hshort : 4*(n-1) < p^2) (hgap : 2*(n-1) < p ∨
      2*k*(2*(n-1)) < (n-2*k)*p)
    (hlift : ∀ e, 0 < e → p^e ∣ t → ∀ a, a < n-k →
      ∃ i, r i ≡ (a : ℤ) [ZMOD (p : ℤ)^(e+1)])
    (hpair : Paired r t) : False := by
  let e := t.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd ht.ne' hpt
  have hd : p^e ∣ t := (hp.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl
  have hnd : ¬p^(e+1) ∣ t := Nat.pow_succ_factorization_not_dvd ht.ne' hp
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide : 0 < 2) h)
  have hnt : ¬(p : ℤ)^(e+1) ∣ 2*(t : ℤ) := by
    intro h
    exact hnd ((hcop.pow_left _).dvd_of_dvd_mul_left (by exact_mod_cast h))
  obtain ⟨σ, hm⟩ := match_slots hp hp' hbound he r (hlift e he hd)
  obtain ⟨τ, _, hτ⟩ := hpair
  let bad (g : Equiv.Perm (Fin n)) := univ.filter fun i => n-k ≤ (g i).val
  have hbad (g : Equiv.Perm (Fin n)) : (bad g).card ≤ k := by
    have hi : (bad g).card ≤ (Ico (n-k) n).card := by
      apply card_le_card_of_injOn (fun i => (g i).val)
      · exact fun i h => mem_Ico.mpr ⟨(mem_filter.mp h).2, (g i).isLt⟩
      · exact fun _ _ _ _ heq => g.injective (Fin.ext heq)
    rw [Nat.card_Ico] at hi
    omega
  let B : Finset (Fin n) := bad σ ∪ bad (τ.trans σ)
  have hb : B.card ≤ 2*k :=
    (card_union_le _ _).trans ((Nat.add_le_add (hbad _) (hbad _)).trans (by omega))
  let D (i : Fin n) : ℤ := (σ i).val + ((σ (τ i)).val : ℤ) - (r i + r (τ i) - 2*t)
  have hs : ∑ i, D i = 0 := by
    have hσ : ∑ i : Fin n, ((σ i).val : ℤ) = ∑ j ∈ range n, (j : ℤ) := by
      rw [Equiv.sum_comp σ (fun j => (j.val : ℤ))]
      exact Fin.sum_univ_eq_sum_range (fun j => (j : ℤ)) n
    have hr : ∑ i, r i = (n : ℤ)*t + ∑ j ∈ range n, (j : ℤ) := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      exact trace hn2 r (map_perturb r hf ℝ)
    simp only [D, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    rw [Equiv.sum_comp τ (fun j => ((σ j).val : ℤ)), Equiv.sum_comp τ r, hσ, hr]
    ring
  let L := 2*(n-1)
  have hshort' : 2*(L : ℤ) < (p : ℤ)^(e+1) := by
    have h1 : 2*L < p^(e+1) :=
      lt_of_lt_of_le (by dsimp [L]; omega : 2*L < p^2)
        (Nat.pow_le_pow_right hp.pos (by omega))
    exact_mod_cast h1
  have hL (i : Fin n) : |D i| ≤ L := by
    have := hτ i
    have := (σ i).isLt
    have := (σ (τ i)).isLt
    dsimp [D, L]
    rw [abs_le]
    omega
  apply imbalance hn hshort' hgap
    (dvd_pow_self _ (Nat.succ_ne_zero e))
    (dvd_mul_of_dvd_right (by exact_mod_cast hpt : (p : ℤ) ∣ t) _) hnt B hb D hs hL
  intro i hi
  have h := mem_compl.mp hi
  simp only [B, bad, mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at h
  have hpair' := (hm i h.1).add (hm (τ i) h.2)
  apply Int.modEq_iff_dvd.mpr
  convert hpair'.dvd using 1
  dsimp [D]
  ring

end Baur
end


/-!
Pairing from a finite Jacobi recurrence. This separates the arbitrary
edge sequence from the final specialization. The row sums and sign
normalization follow the approved PCJacobi construction for Poisson–Charlier polynomials.
The spectral comparison is PCPair.paired from that development.
-/

noncomputable section

namespace Baur.Jacobi
open Polynomial Finset PCIntegral
open scoped InnerProductSpace

def A (q : ℕ) (w : ℕ → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (i.val : ℝ) else 0) +
    (if j.val + 1 = i.val then w i.val else 0) +
    (if i.val + 1 = j.val then w j.val else 0)

theorem symmetric (q : ℕ) (w : ℕ → ℝ) : (A q w).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases h : i = j
  · rw [h]
  · simp only [A, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
    rw [add_comm]

theorem opposite (q : ℕ) (w : ℕ → ℝ) :
    A q (-w) = (2 : ℝ) • PCJacobi.D q - A q w := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, PCJacobi.D, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [A]
    ring
  simp only [A, Matrix.of_apply, Pi.neg_apply, ite_eq_right h]
  split_ifs <;> ring

private theorem row_lower {q : ℕ} (u w : ℕ → ℝ) (hu : u 0 = 0) (i : Fin q) :
    (∑ j : Fin q, (if j.val + 1 = i.val then u i.val else 0) * w j.val) =
      u i.val * w (i.val - 1) := by
  by_cases h : i.val = 0
  · simp [h, hu]
  let j : Fin q := ⟨i.val-1, by omega⟩
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left (show j.val + 1 = i.val by dsimp [j]; omega)]
  · intro a _ e
    have he : a.val + 1 ≠ i.val := fun ha => e (Fin.ext (by dsimp [j]; omega))
    rw [ite_eq_right he, zero_mul]
  · simp

private theorem row_upper {q : ℕ} (u w : ℕ → ℝ) (i : Fin q) (hw : w q = 0) :
    (∑ j : Fin q, (if i.val + 1 = j.val then u j.val else 0) * w j.val) =
      u (i.val + 1) * w (i.val + 1) := by
  by_cases h : i.val + 1 < q
  · let j : Fin q := ⟨i.val + 1, h⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show i.val + 1 = j.val from rfl)]
    · intro a _ e
      have he : i.val + 1 ≠ a.val := fun ha => e (Fin.ext ha.symm)
      rw [ite_eq_right he, zero_mul]
    · simp
  · rw [show i.val + 1 = q by omega, hw, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right (Ne.symm a.isLt.ne), zero_mul]

theorem A_apply {q : ℕ} (u w : ℕ → ℝ) (hu : u 0 = 0) (hw : w q = 0) (i : Fin q) :
    ((A q u).toEuclideanLin (WithLp.toLp 2 (fun j : Fin q => w j.val))) i =
      (i.val : ℝ) * w i.val + u i.val * w (i.val - 1) +
      u (i.val + 1) * w (i.val + 1) := by
  change (∑ j : Fin q, A q u i j * w j.val) = _
  simp only [A, Matrix.of_apply, add_mul, Finset.sum_add_distrib, row_lower u w hu,
    row_upper u w i hw]
  simp [ite_mul]

def normal (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => w (i+1) * normal w i

/-- The last zero of any finite monic Jacobi recurrence gives an
eigenvector of its symmetric matrix. Signed square roots are allowed. -/
theorem eigen {n : ℕ} (hn : 0 < n) (w f : ℕ → ℝ) (x : ℝ)
    (hw : w 0 = 0) (hp : ∀ i, w (i+1) ≠ 0)
    (h0 : f 0 = 1) (h1 : f 1 = x) (hz : f n = 0)
    (hr : ∀ i, i+2 ≤ n →
      f (i+2) = (x-((i+1:ℕ):ℝ))*f (i+1) - (w (i+1))^2*f i) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ (A n w).toEuclideanLin v = x • v := by
  let g (k : ℕ) := f k / normal w k
  have up (i : ℕ) : w (i+1)*g (i+1) = f (i+1) / normal w i := by
    dsimp only [g]
    rw [normal, ← mul_div_assoc, mul_div_mul_left _ _ (hp i)]
  have down (i : ℕ) : w (i+1)*g i = (w (i+1))^2*f i / normal w (i+1) := by
    dsimp only [g]
    rw [normal, sq, mul_assoc, mul_div_mul_left _ _ (hp i), mul_div_assoc]
  have recu (i : ℕ) (hi : i < n) :
      (i : ℝ)*g i + w i * g (i-1) + w (i+1) * g (i+1) = x * g i := by
    rw [up]
    cases i with
    | zero => simp [hw, g, normal, h0, h1]
    | succ i =>
      rw [Nat.succ_sub_one, down, hr i (by omega)]
      dsimp only [g]
      ring
  have hg : g n = 0 := by simp [g, hz]
  refine ⟨WithLp.toLp 2 (fun i : Fin n => g i.val), ?_, ?_⟩
  · intro h
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp [g, h0, normal] at h'
  · ext i
    exact (A_apply w g hw hg i).trans (recu i.val i.isLt)

/-- Paired bounds use only the recurrence and the fact that the
diagonal consists of 0, ..., n-1. -/
theorem paired {n t : ℕ} (hn : 0 < n) (w : ℕ → ℝ)
    (hw : w 0 = 0) (hp : ∀ i, w (i+1) ≠ 0)
    (r : Fin n → ℤ) (hi : Function.Injective r)
    (hf : ∀ j, ∃ f : ℕ → ℝ, f 0 = 1 ∧ f 1 = (r j : ℝ)-t ∧ f n = 0 ∧
      ∀ i, i+2 ≤ n → f (i+2) =
        ((r j : ℝ)-t-((i+1:ℕ):ℝ))*f (i+1) - (w (i+1))^2*f i) : Paired r t := by
  let σ := Tuple.sort r
  let μ := fun i => (r (σ i) : ℝ) - t
  have hm : StrictMono μ := by
    intro i j hij
    apply sub_lt_sub_right
    have hl : r (σ i) ≤ r (σ j) := Tuple.monotone_sort r hij.le
    exact_mod_cast lt_of_le_of_ne hl ((hi.comp σ.injective).ne hij.ne)
  have eig (u : ℕ → ℝ) (hu : u 0 = 0) (hu' : ∀ i, u (i+1) ≠ 0)
      (hs : ∀ i, (u i)^2 = (w i)^2) (i : Fin n) :
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ (A n u).toEuclideanLin v = μ i • v := by
    obtain ⟨f, h0, h1, hz, hr⟩ := hf (σ i)
    exact eigen hn u f (μ i) hu hu' h0 h1 hz (fun i hh => by rw [hs]; exact hr i hh)
  have hb (i : Fin n) : 0 ≤ μ i + μ i.rev ∧ μ i + μ i.rev ≤ 2 * ((n:ℝ)-1) := by
    refine PCPair.paired finrank_euclideanSpace_fin
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetric n w))
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetric n (-w))) hm
      (eig w hw hp (fun _ => rfl))
      (eig (-w) (by simp [hw]) (by simpa using hp) (by simp)) ?_ i
    intro v
    rw [opposite, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, real_inner_smul_right]
    have hd := PCJacobi.D_bound v
    constructor <;> linarith only [hd.1, hd.2]
  refine ⟨(σ.symm.trans Fin.revPerm).trans σ, ?_, ?_⟩
  · rintro ⟨k, hk⟩ i h
    have hrev : (σ.symm i).rev = σ.symm i := σ.injective (h.trans (σ.apply_symm_apply i).symm)
    have hv := congrArg Fin.val hrev
    rw [Fin.val_rev] at hv
    omega
  · intro i
    have h := hb (σ.symm i)
    dsimp [μ] at h
    rw [σ.apply_symm_apply] at h
    change 2*(t:ℤ) ≤ r i + r (σ (σ.symm i).rev) ∧ r i + r (σ (σ.symm i).rev) ≤
      2*t + 2*(n-1 : ℕ)
    have h' : 2*(t : ℝ) ≤ r i + (r (σ (σ.symm i).rev) : ℝ) ∧
        (r i:ℝ) + r (σ (σ.symm i).rev) ≤ 2*t + 2*((n-1:ℕ):ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      constructor <;> linarith
    exact_mod_cast h'

/-- Specialization with a single modified weight. -/
theorem perturb_paired {n t : ℕ} {z : ℝ} (hn : 2 ≤ n) (ht : 0 < t)
    (hc : 0 < ((n-1 : ℕ) : ℝ)*t + z) (r : Fin n → ℤ) (hi : Function.Injective r)
    (hr : ∀ j, (perturb n z (t : ℝ)).eval (r j : ℝ) = 0) : Paired r t := by
  let w (i : ℕ) := Real.sqrt ((i : ℝ)*t + if i = n-1 then z else 0)
  have pos (i : ℕ) : 0 < (((i+1:ℕ) : ℝ)*t + if i+1 = n-1 then z else 0) := by
    split
    · next h => rw [h]; exact hc
    · positivity
  refine paired (by omega) w (by simp [w, show 0 ≠ n-1 by omega])
    (fun i => (Real.sqrt_pos_of_pos (pos i)).ne') r hi ?_
  intro j
  let f (i : ℕ) := if i = n then (perturb n z (t : ℝ)).eval (r j : ℝ)
    else (charlierPoly (-(t : ℝ)) i).eval (r j : ℝ)
  have h0 : charlierPoly (-(t : ℝ)) 0 = 1 := by simp [charlierPoly]
  refine ⟨f, by simp [f, h0, show 0 ≠ n by omega], ?_, by simp [f, hr], ?_⟩
  · simp [f, show 1 ≠ n by omega, charlierPoly_succ, h0, sub_eq_add_neg]
  intro i hh
  have hw : w (i+1)^2 = (((i+1:ℕ) : ℝ)*t + if i+1 = n-1 then z else 0) :=
    Real.sq_sqrt (pos i).le
  simp only [f, ite_eq_right (show i+1 ≠ n by omega), ite_eq_right (show i ≠ n by omega), hw]
  by_cases h : i+2 = n
  · rw [ite_eq_left h, ite_eq_left (show i+1 = n-1 by omega), ← h, perturb_eq]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_natCast]
  · rw [ite_eq_right h, ite_eq_right (show i+1 ≠ n-1 by omega), charlierPoly_recurrence]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_natCast]
    ring

def W (P Q : ℝ[X]) (x : ℝ) :=
  (derivative P).eval x * Q.eval x - (derivative Q).eval x * P.eval x

theorem wr_step (P Q : ℝ[X]) (x a b : ℝ) :
    W ((X-C a)*P - C b*Q) P x = P.eval x ^ 2 + b * W P Q x := by
  simp [W, derivative_mul]
  ring

theorem wr_pos (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < W (charlierPoly (-t) (m+1)) (charlierPoly (-t) m) x := by
  induction m with
  | zero =>
    have h0 : charlierPoly (-t) 0 = 1 := by simp [charlierPoly]
    simp [W, charlierPoly_succ, h0]
  | succ m ih =>
    have h : charlierPoly (-t) (m+2) =
        (X-C (t+(m+1 : ℕ)))*charlierPoly (-t) (m+1) -
          C (((m+1:ℕ):ℝ)*t)*charlierPoly (-t) m := by
      rw [charlierPoly_recurrence]
      simp only [map_neg, map_mul, map_add, map_natCast]
      ring
    rw [h, wr_step]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) ih)

theorem injective {n : ℕ} {t z : ℝ} (hn : 2 ≤ n) (ht : 0 < t)
    (hc : 0 < ((n-1 : ℕ) : ℝ)*t + z) (r : Fin n → ℤ)
    (hf : perturb n z t = ∏ i, (X - C (r i : ℝ))) : Function.Injective r := by
  have hw (x : ℝ) : 0 < W (perturb n z t) (charlierPoly (-t) (n-1)) x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m+2-1=m+1 by omega] at hc ⊢
    rw [perturb_eq, ← C_eq_natCast, sub_sub, ← map_add, wr_step]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (wr_pos m ht x))
  intro i j hij
  by_contra hne
  have hx : (perturb n z t).eval (r i : ℝ) = 0 := by
    rw [hf, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hd : (derivative (perturb n z t)).eval (r i : ℝ) = 0 := by
    rw [hf, derivative_prod_finset, eval_finsetSum]
    apply sum_eq_zero
    intro a _
    rw [eval_mul, eval_prod]
    apply mul_eq_zero_of_left
    by_cases ha : i = a
    · exact prod_eq_zero (mem_erase.mpr ⟨ha ▸ Ne.symm hne, mem_univ j⟩) (by simp [hij])
    · exact prod_eq_zero (mem_erase.mpr ⟨ha, mem_univ i⟩) (by simp)
  have := hw (r i : ℝ)
  simp [W, hx, hd] at this

end Baur.Jacobi
end

noncomputable section

namespace Baur
open Polynomial Finset PCIntegral

def Integral (n : ℕ) (P : ℝ[X]) : Prop :=
  ∃ r : Fin n → ℤ, P = ∏ i, (X - C (r i : ℝ))

end Baur
end


/-!
Free terminal weight in high degree. This branch allows an arbitrary
real change of the last squared weight. It uses four exceptional slots,
instead of the two slots needed for a change by an integer multiple of t.
-/

noncomputable section
namespace Baur
open Polynomial Finset PCIntegral PCIntegral.Lifting

private theorem first_difference (a : ℝ) (n : ℕ) :
    (charlierPoly a n).eval 1 - (charlierPoly a n).eval 0 =
      n*a^(n-1) := by
  induction n with
  | zero => simp [charlierPoly]
  | succ n ih =>
    rw [charlierPoly_eval_zero] at ih
    rw [charlierPoly_eval_zero, charlierPoly_succ, eval_add, eval_mul, eval_X, eval_comp,
      eval_sub, eval_X, Polynomial.eval_one, sub_self, charlierPoly_eval_zero, eval_C_mul,
      show (charlierPoly a n).eval 1 = n*a^(n-1) + a^n by linarith]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      push_cast
      ring

/-- If a is rational and 2 a^n = d a - e with d and e integers, first
clear denominators for 2 a, then rule out an odd numerator by parity. -/
theorem remove_two {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (v : ℚ) (hv : (v : ℝ) = a)
    (d e : ℤ) (he : 2*a^n = d*a-e) : ∃ b : ℤ, (b : ℝ) = a := by
  let k := n-2
  have hk : n = k+2 := by unfold k; omega
  let c : ℤ := -(2^k*d)
  let z : ℤ := -(2^(k+1)*e)
  have eq : (2*a)^n + (c : ℝ)*(2*a)^1 = z := by
    dsimp [c,z]
    push_cast
    rw [mul_pow, show (2:ℝ)^n = 2^k*4 by rw [hk, pow_add]; norm_num, pow_succ]
    linear_combination 2*2^k*he
  obtain ⟨u, hu⟩ := integral_power (by omega : 1 < n) c z (2*v)
    (by push_cast; rw [hv]) eq
  have hi : u^n + c*u = z := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hu]
    simpa using eq
  have hc : (2:ℤ) ∣ c := by
    rw [show c = -(2^k*d) from rfl, dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hz : (2:ℤ) ∣ z := by
    rw [show z = -(2^(k+1)*e) from rfl, dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hd : (2:ℤ) ∣ u^n := by
    rw [show u^n = z-c*u by linarith]
    exact dvd_sub hz (dvd_mul_of_dvd_left hc _)
  obtain ⟨b,hb⟩ := Int.prime_two.dvd_of_dvd_pow hd
  refine ⟨b, ?_⟩
  rw [hb, Int.cast_mul, Int.cast_ofNat] at hu
  linarith

/-- In degrees at least three both parameters become integral. -/
theorem free_parameters {n : ℕ} {t z : ℝ} (hn : 3 ≤ n) (ht : 0 < t) (r : Fin n → ℤ)
    (hf : perturb n z t = ∏ i, (X - C (r i : ℝ))) :
    ∃ u : ℕ, 0 < u ∧ t = u ∧ ∃ v : ℤ, z = v := by
  obtain ⟨v,hv⟩ := rational (by omega) r hf
  let b : ℤ := ∏ i, -r i
  let d : ℤ := (∏ i, (1-r i)) - b
  have h0 : (-t)^n - z*(-t)^(n-2) = b := by
    have h := congrArg (Polynomial.eval 0) hf
    simpa only [perturb, eval_sub, eval_mul, eval_C, charlierPoly_eval_zero,
      eval_prod, eval_X, zero_sub, b, Int.cast_prod, Int.cast_neg] using h
  have h1 : (n : ℝ)*(-t)^(n-1) - z*((n-2:ℕ):ℝ)*(-t)^(n-3) = d := by
    have h := congrArg (fun P : ℝ[X] => P.eval 1 - P.eval 0) hf
    simp only [perturb, eval_sub, eval_mul, eval_C, eval_prod, eval_X, zero_sub] at h
    have h' := first_difference (-t) (n-2)
    rw [show n-2-1 = n-3 by omega] at h'
    dsimp [d,b]
    push_cast
    linear_combination h - first_difference (-t) n + z*h'
  have he : 2*(-t)^n = (d : ℝ)*(-t) - (((n-2:ℕ):ℤ)*b : ℤ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← h0, ← h1, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    rw [show (-t)^n = (-t)^(n-1)*(-t) by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      show (-t)^(n-2) = (-t)^(n-3)*(-t) by rw [← pow_succ, show n-3+1=n-2 by omega]]
    ring
  obtain ⟨a,ha⟩ := remove_two hn (-v) (by rw [Rat.cast_neg, hv]) d _ he
  have hap : 0 < -a := by exact_mod_cast (show (0 : ℝ) < -a by linarith)
  let u := (-a).toNat
  have hu : t = (u : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hap.le, Int.cast_neg]
    linarith
  refine ⟨u, by unfold u; omega, hu, ?_⟩
  let G : ℤ[X] := charlierPoly (-(u : ℤ)) n - ∏ i, (X - C (r i))
  have hg : G.map (Int.castRingHom ℝ) = C z * charlierPoly (-t) (n-2) := by
    simp only [G, Polynomial.map_sub, charlierPoly_map, Int.cast_neg, Polynomial.map_prod,
      map_X, map_C, show ∀ z : ℤ, Int.castRingHom ℝ z = (z : ℝ) from fun _ => rfl,
      Int.cast_natCast, ← hu, ← hf]
    unfold perturb
    ring
  have hm := (charlierPoly_monic (-t) (n-2)).1.coeff_natDegree
  rw [(charlierPoly_monic _ _).2] at hm
  have hc := congrArg (fun P : ℝ[X] => P.coeff (n-2)) hg
  rw [coeff_map, coeff_C_mul, hm, mul_one] at hc
  exact ⟨G.coeff (n-2), hc.symm⟩

private def tailPoly {p : ℕ} (n : ℕ) (z : ZMod p) :=
  (X - C ((n-2:ℕ) : ZMod p)) * (X - C ((n-1:ℕ) : ZMod p)) - C z

private theorem factor_mod {p : ℕ} (n : ℕ) (hn : 2 ≤ n) (z : ZMod p) :
    perturb n z 0 = (∏ i ∈ range (n-2), (X-C (i : ZMod p))) * tailPoly n z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [perturb, neg_zero, charlierPoly_zero, charlierPoly_zero, tailPoly,
    ← desc_prod, Nat.add_sub_cancel, show m+2-1=m+1 by omega,
    descPochhammer_succ_right, descPochhammer_succ_right, C_eq_natCast, C_eq_natCast]
  ring

/-- The residual quadratic has at most two roots counted at any point,
and at most one at n-5 because the derivative there equals -7. -/
private theorem count_tail {n p a : ℕ} [Fact p.Prime] (hp : 7 < p) (z : ZMod p) :
    (tailPoly n z).roots.count (a : ZMod p) ≤ 2 ∧
    (n = a+5 → (tailPoly n z).roots.count (a : ZMod p) ≤ 1) := by
  constructor
  · refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans ?_)
    unfold tailPoly
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · rw [natDegree_X_sub_C, natDegree_X_sub_C]
    · simp
  · rintro rfl
    rw [count_roots]
    by_contra! h
    have hh := isRoot_iterate_derivative_of_lt_rootMultiplicity h
    change (derivative (tailPoly (a+5) z)).eval (a : ZMod p) = 0 at hh
    have hn : (7 : ZMod p) ≠ 0 := by
      intro he
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 7)
        ((ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using he)))
    apply hn
    simp only [tailPoly, derivative_sub, derivative_mul, derivative_X, derivative_C,
      eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero,
      show a+5-2=a+3 by omega, show a+5-1=a+4 by omega] at hh
    push_cast at hh
    linear_combination -hh

/-- For the free last weight the first n-4 residues still lift. -/
theorem free_slot {n t p e a : ℕ} {z : ℤ} (hp : p.Prime) (hp' : 7 < p)
    (hn : n ≤ 2*p) (he : 0 < e) (hd : p^e ∣ t) (r : Fin n → ℤ)
    (hf : perturb n z (t : ℤ) = ∏ i, (X - C (r i))) (ha : a < n-4) :
    ∃ i, r i ≡ (a : ℤ) [ZMOD (p : ℤ)^(e+1)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D (i : Fin n) := (a : ZMod p) = (r i : ZMod p)
  let m := (univ.filter D).card
  let u := ((range (n-2)).filter fun i : ℕ => (a : ZMod p) = (i : ZMod p)).card
  let v := (tailPoly n (z : ZMod p)).roots.count (a : ZMod p)
  have hpt : p ∣ t := (dvd_pow_self _ he.ne').trans hd
  have hh := map_perturb r hf (ZMod p)
  rw [(ZMod.natCast_eq_zero_iff t p).mpr hpt, factor_mod _ (by omega)] at hh
  have hr := congrArg Polynomial.roots hh.symm
  have hne := (monic_prod_X_sub_C (fun i => (r i : ZMod p)) univ).ne_zero
  rw [roots_mul (by rw [hh]; exact hne), roots_linear, roots_linear] at hr
  have hm : m = u+v := by
    have hc := congrArg (Multiset.count (a : ZMod p)) hr
    rw [Multiset.count_add, Multiset.count_map, Multiset.count_map] at hc
    exact hc
  have hu : u ≤ 2 ∧ (a < p → n-2 ≤ a+p → u ≤ 1) := size_mod (by omega)
  have hv : v ≤ 2 ∧ (n = a+5 → v ≤ 1) := count_tail hp' _
  have hmw : m ≤ n-2-a := by
    by_cases h : n = a+5
    · have := hv.2 h
      omega
    omega
  have hex (h : m = n-2-a) : p ∣ (n-2).choose a * a.factorial := by
    by_cases hpa : p ≤ a
    · exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpa) _
    have hu' := hu.2 (by omega) (by omega)
    by_cases h5 : n = a+5
    · have := hv.2 h5
      omega
    omega
  have hp1 := eval_power (q := n) (a := a) (by omega) he hd (by omega : m ≤ n-a) (by omega)
  have hp2 := eval_power (q := n-2) (a := a) (by omega) he hd hmw hex
  have hprod : (p : ℤ)^(e*m+1) ∣ (perturb n z (t : ℤ)).eval a := by
    rw [perturb, eval_sub, eval_mul, eval_C]
    exact dvd_sub hp1 (dvd_mul_of_dvd_right hp2 _)
  rw [hf, eval_prod] at hprod
  simp only [eval_sub, eval_X, eval_C] at hprod
  have hd' (i : Fin n) (h : (p : ℤ) ∣ (a : ℤ) - r i) : D i := by
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (Int.modEq_iff_dvd.mpr h).symm
  obtain ⟨i, _, hi⟩ := one_factor (Nat.prime_iff_prime_int.mp hp) e
    (fun i => (a : ℤ) - r i) D hd' univ hprod
  exact ⟨i, Int.modEq_iff_dvd.mpr hi⟩

theorem free_arithmetic {n t : ℕ} {z : ℤ} (hn : 25 ≤ n) (ht : 0 < t)
    (r : Fin n → ℤ) (hf : perturb n z (t : ℤ) = ∏ i, (X - C (r i)))
    (hpair : Paired r t) : False := by
  have h : ∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧ p+2 ≤ n ∧ n ≤ 2*p := by
    by_cases h46 : n ≤ 46
    · exact ⟨23, by decide, by omega⟩
    obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul ((n-1)/2) (by omega)
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨p, hp, by omega⟩
  obtain ⟨p, hp, hlo, hu, hlt⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  refine perturb_obstruction (k := 4) (by omega) (by omega) ht r hf hp (by omega)
    (prime_dvd hu r hf) hlt ?_ ?_ ?_ hpair
  · nlinarith [Nat.mul_le_mul_right p hlo, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · right
    exact lt_of_lt_of_le (by omega : 8*(2*(n-1)) < (n-8)*23) (Nat.mul_le_mul_left _ hlo)
  · exact fun _ he hd _ ha => free_slot hp (by omega) hlt he hd r hf ha

/-- Arbitrary real change of the terminal squared weight, independently
of the flux, under the sole condition that the new weight is positive. -/
theorem free_large {n : ℕ} {t z : ℝ} (hn : 25 ≤ n) (ht : 0 < t)
    (hz : 0 < ((n-1 : ℕ) : ℝ)*t + z) : ¬Integral n (perturb n z t) := by
  rintro ⟨r,hf⟩
  obtain ⟨u,hu,rfl,v,rfl⟩ := free_parameters (by omega) ht r hf
  have hi := Jacobi.injective (by omega) ht hz r hf
  apply free_arithmetic (z := v) hn hu r
  · apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa only [perturb_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      Int.cast_natCast, show ∀ z : ℤ, Int.castRingHom ℝ z = (z : ℝ) from fun _ => rfl] using hf
  · apply Jacobi.perturb_paired (by omega) hu hz r hi
    intro i
    rw [hf, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)

/-- In degree three the exceptional terminal weight is t itself.
The odd gap is 2m+1 and the three roots are t+1 and t+1 ± (2m+1). -/
theorem free_three {t z : ℝ} (ht : 0 < t) (hb : 0 < 2*t+z) :
    Integral 3 (perturb 3 z t) ↔
      z = -t ∧ ∃ m : ℕ, 0 < m ∧ t = 2*(m : ℝ)*(m+1) := by
  have h0 : charlierPoly (-t) 0 = 1 := by simp [charlierPoly]
  have hv (y : ℝ) : (perturb 3 z t).eval (t+y) =
      y*(y-1)*(y-2) - t*(y-2) - (2*t+z)*y := by
    rw [perturb_eq 1, charlierPoly_recurrence 0, charlierPoly_succ _ 0]
    simp [h0]
    ring
  constructor
  · rintro ⟨r,hf⟩
    obtain ⟨u,_,hu,_⟩ := free_parameters (by decide) ht r hf
    have ha (a : ℤ) :
        0 ≤ (perturb 3 z t).eval (a : ℝ) * (perturb 3 z t).eval ((a : ℝ)+1) := by
      rw [hf, eval_prod, eval_prod, ← prod_mul_distrib]
      refine prod_nonneg fun i _ => ?_
      simp only [eval_sub, eval_X, eval_C]
      by_cases h : r i ≤ a
      · exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr h)
          (by exact_mod_cast sub_nonneg.mpr (by omega : r i ≤ a+1))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by exact_mod_cast sub_nonpos.mpr (by omega : a ≤ r i))
          (by exact_mod_cast sub_nonpos.mpr (by omega : a+1 ≤ r i))
    have h1 := ha u
    have h2 := ha (u+1)
    rw [Int.cast_natCast, ← hu, hv 1] at h1
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ← hu, show t+1+1=t+2 by ring,
      hv 1, hv 2] at h2
    have h00 := hv 0
    rw [add_zero] at h00
    rw [h00] at h1
    have hz : z = -t := by
      rcases lt_trichotomy z (-t) with h | h | h
      · nlinarith only [h2, mul_pos hb (sub_pos.mpr h)]
      · exact h
      · nlinarith only [h1, mul_pos ht (sub_pos.mpr h)]
    have hi := Jacobi.injective (by decide) ht (by norm_num; exact hb : 0 < ((3-1:ℕ):ℝ)*t+z) r hf
    have hh : ∃ i, (r i : ℝ) ≠ t+1 := by
      by_contra! h
      exact hi.ne (by decide : (0 : Fin 3) ≠ 1) (Int.cast_injective ((h 0).trans (h 1).symm))
    obtain ⟨i,hi'⟩ := hh
    let d : ℤ := r i - u - 1
    have hd : (d : ℝ) = (r i : ℝ)-t-1 := by simp [d,hu]
    have hd0 : (d : ℝ) ≠ 0 := by rw [hd]; intro h; apply hi'; linarith
    have hroot : (perturb 3 z t).eval (t+((d : ℝ)+1)) = 0 := by
      rw [hd, show t+((r i : ℝ)-t-1+1)=r i by ring, hf, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [hv, hz] at hroot
    have he : (d : ℝ)^2 = 1+2*t := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (d : ℝ)*((d : ℝ)^2-(1+2*t))=0 from ?_)).resolve_left hd0
      linear_combination hroot
    have hs : (d.natAbs : ℝ)^2 = 1+2*t := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, he]
    have hu' : d.natAbs^2 = 1+2*u := by rw [hu] at hs; exact_mod_cast hs
    have ho : Odd d.natAbs := by
      apply Nat.not_even_iff_odd.mp
      intro h
      have h' := h.pow_of_ne_zero (by decide : 2 ≠ 0)
      rw [hu'] at h'
      obtain ⟨k,hk⟩ := h'
      omega
    obtain ⟨m,hm⟩ := ho
    rw [hm] at hs
    push_cast at hs
    refine ⟨hz, m, ?_, by nlinarith⟩
    by_contra! h
    rw [show m=0 by omega] at hs
    norm_num at hs
    linarith
  · rintro ⟨rfl,m,_,hm⟩
    let u : ℤ := 2*m*(m+1)
    let a : ℤ := 2*m+1
    refine ⟨![u+1,u+1-a,u+1+a], ?_⟩
    rw [Fin.prod_univ_three, perturb_eq 1, charlierPoly_recurrence 0, charlierPoly_succ _ 0, h0, hm]
    simp [u, a, map_ofNat]
    ring

end Baur
end


/-! Square classes for the positive rational solutions in the quartic
descent, followed by local tests at 5 and 3. -/

namespace Baur.Descent

lemma clear_num {x : ℚ} (hx : 0 < x) :
    (x.num.natAbs : ℚ) = x*x.den := by
  rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr hx), Rat.mul_den_eq_num]

/-- The squarefree part of numerator times denominator divides the
constant coefficient. The two coprime witnesses need only have a square
product, which is enough for both local tests. -/
theorem square_class {x : ℚ} (hx : 0 < x) (a : ℤ) (c : ℕ)
    (y : ℚ) (hy : y^2 = x*(x^2+a*x+c)) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ c ∧ (∃ q : ℚ, x = d*q^2) ∧
      ∃ u v r w : ℤ, IsCoprime u v ∧ u*v = r^2 ∧
        (d:ℤ)*u^2 + a*u*v + (c/d : ℕ)*v^2 = w^2 := by
  let A := x.num.natAbs
  let B := x.den
  have hA : (A : ℚ) = x*B := clear_num hx
  have hB : 0 < B := x.den_pos
  have hA' : 0 < A := by exact_mod_cast (show (0 : ℚ) < A by rw [hA]; positivity)
  have hAB : IsCoprime (A : ℤ) B := Nat.isCoprime_iff_coprime.mpr x.reduced
  obtain ⟨e, d, hed, hd⟩ := exists_sq_mul_squarefree (A*B)
  have he : e ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide),zero_mul] at hed
    exact (Nat.mul_pos hA' hB).ne hed
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne_zero
  let P : ℤ := (A:ℤ)^2 + a*A*B + c*(B:ℤ)^2
  have hE : (e:ℤ)^2*d = A*(B:ℤ) := by exact_mod_cast hed
  have hY : y^2*(B:ℚ)^4 = (e:ℚ)^2*d*P := by
    rw [hy, show (e:ℚ)^2*d = (A:ℚ)*B by exact_mod_cast hed]
    unfold P
    push_cast
    rw [hA]
    ring
  have hsq : IsSquare ((d : ℤ)*P) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y*(B:ℚ)^2/e, ?_⟩
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination -hY
  obtain ⟨w, hw⟩ := hsq.exists_sq
  have hdw := (Int.squarefree_natCast.mpr hd).isRadical 2 w
    (show (d:ℤ) ∣ w^2 by rw [← hw]; exact dvd_mul_right _ _)
  obtain ⟨W,rfl⟩ := hdw
  have hP : P = (d:ℤ)*W^2 := by
    apply mul_left_cancel₀ hd'
    rw [hw]
    ring
  have hp : IsCoprime P B := by
    have h := (hAB.mul_left hAB).add_mul_left_left (a*A+c*(B:ℤ))
    convert h using 1
    unfold P
    ring
  have hdB : IsCoprime (d:ℤ) B :=
    hp.of_isCoprime_of_dvd_left ⟨_,hP⟩
  have hdA : (d : ℤ) ∣ A := by
    apply hdB.dvd_of_dvd_mul_left
    rw [mul_comm, ← hE]
    exact dvd_mul_left _ _
  obtain ⟨U,hU⟩ := hdA
  have hc : (d : ℤ) ∣ c := by
    apply (hdB.mul_right hdB).dvd_of_dvd_mul_left
    refine ⟨W^2 - (d:ℤ)*U^2 - a*U*B, ?_⟩
    unfold P at hP
    rw [hU] at hP
    linear_combination hP
  have hdc : d ∣ c := by exact_mod_cast hc
  refine ⟨d, hd, hdc, ⟨(e:ℚ)/B, ?_⟩, U, B, e, W, ?_, ?_, ?_⟩
  · have h : (e:ℚ)^2*d = (A:ℚ)*B := by exact_mod_cast hed
    rw [hA] at h
    field_simp
    linear_combination -h
  · exact hAB.of_isCoprime_of_dvd_left (by rw [hU]; exact dvd_mul_left _ _)
  · apply mul_left_cancel₀ hd'
    rw [← mul_assoc, ← hU, ← hE, mul_comm]
  · have h : (d:ℤ)*((c/d:ℕ):ℤ) = c := by exact_mod_cast Nat.mul_div_cancel' hdc
    apply mul_left_cancel₀ hd'
    rw [← hP]
    unfold P
    rw [hU]
    linear_combination (B:ℤ)^2*h

private theorem not_both {u v : ℤ} (h : IsCoprime u v) (p : ℕ) [Fact p.Prime] :
    (u : ZMod p) ≠ 0 ∨ (v : ZMod p) ≠ 0 := by
  by_contra! h0
  obtain ⟨x,y,he⟩ := h
  have h' := congrArg (fun z : ℤ => (z : ZMod p)) he
  push_cast at h'
  simp [h0] at h'

private theorem at_five (u v r w : ZMod 5) (hu : u ≠ 0 ∨ v ≠ 0)
    (h : u*v = r^2) : 3*u^2+22*u*v+27*v^2 ≠ w^2 := by
  revert u v r w
  decide +kernel

private theorem at_three (d k u v r w : ZMod 3) (hu : u ≠ 0 ∨ v ≠ 0)
    (hd : (d=2 ∧ k=80) ∨ (d=5 ∧ k=32)) (h : u*v = r^2) :
    d*u^2+ -(44*u*v)+k*v^2 ≠ w^2 := by
  revert d k u v r w
  decide +kernel

theorem positive_square {x y : ℚ} (hx : 0 < x) (he : y^2 = x*(x^2+22*x+81)) :
    ∃ r : ℚ, 0 < r ∧ x = r^2 := by
  obtain ⟨d, hd, hc, ⟨q,hq⟩, u,v,r,w,hco,hr,hw⟩ :=
    square_class hx 22 81 y (by push_cast; exact he)
  have H : d = 1 ∨ d = 3 := by
    have h : ∀ i : Fin 82, Squarefree i.val → i.val ∣ 81 → i.val = 1 ∨ i.val = 3 := by
      decide +kernel
    exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hc)⟩ hd hc
  rcases H with rfl | rfl
  · simp only [Nat.cast_one, one_mul] at hq
    refine ⟨|q|, abs_pos.mpr (by intro H; simp [H] at hq; exact hx.ne' hq), ?_⟩
    rwa [sq_abs]
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hu := not_both hco 5
    have hr' := congrArg (fun z : ℤ => (z : ZMod 5)) hr
    have hw' := congrArg (fun z : ℤ => (z : ZMod 5)) hw
    norm_num at hr' hw'
    exact (at_five u v r w hu hr' hw').elim

theorem partner_class {x y : ℚ} (hx : 0 < x)
    (he : y^2 = x*(x^2-44*x+160)) :
    (∃ r : ℚ, x = r^2) ∨ (∃ r : ℚ, x = 10*r^2) := by
  obtain ⟨d, hd, hc, ⟨q,hq⟩, u,v,r,w,hco,hr,hw⟩ :=
    square_class hx (-44) 160 y (by push_cast; rw [he]; ring)
  have H : d = 1 ∨ d = 10 ∨ d = 2 ∨ d = 5 := by
    have h : ∀ i : Fin 161, Squarefree i.val → i.val ∣ 160 →
        i.val = 1 ∨ i.val = 10 ∨ i.val = 2 ∨ i.val = 5 := by decide +kernel
    exact h ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hc)⟩ hd hc
  have hu := not_both hco 3
  have hr' := congrArg (fun z : ℤ => (z : ZMod 3)) hr
  have hw' := congrArg (fun z : ℤ => (z : ZMod 3)) hw
  rcases H with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨q,by simpa using hq⟩
  · exact Or.inr ⟨q,by simpa using hq⟩
  · norm_num at hr' hw'
    exact (at_three 2 80 u v r w hu (Or.inl ⟨rfl,rfl⟩) hr' hw').elim
  · norm_num at hr' hw'
    exact (at_three 5 32 u v r w hu (Or.inr ⟨rfl,rfl⟩) hr' hw').elim

end Baur.Descent


/-! A rational preimage for the elementary quartic descent. -/

namespace Baur.Descent

private theorem large_square {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (h : s^2 = r^4+22*r^2+81) :
    ∃ L ρ : ℚ, 40 < L ∧ 0 < ρ ∧ (ρ = r ∨ ρ*r = 9) ∧
      (∃ l : ℚ, L=l^2) ∧ (L-4)*(L-40) = 4*ρ^2*L := by
  let u := 2*(r^2+11+s)
  let v := 2*(r^2+11-s)
  have hp : u*v = 160 := by unfold u v; linear_combination -4*h
  have hu : 40 < u := by
    have h1 : r^2+9 < s := by
      nlinarith [show 0 < r^2 by positivity]
    unfold u
    linarith [sq_nonneg r]
  have hv : 0 < v := pos_of_mul_pos_right (by rw [hp]; norm_num) (by linarith)
  have hv4 : v < 4 := by nlinarith
  have eu : (u-4)*(u-40) = 4*r^2*u := by unfold u; linear_combination 4*h
  have ev : (v-4)*(v-40) = 4*r^2*v := by unfold v; linear_combination 4*h
  have hc : (2*r*u)^2 = u*(u^2-44*u+160) := by linear_combination -u*eu
  rcases partner_class (by linarith : 0 < u) hc with hsq | ⟨w, hw⟩
  · exact ⟨u,r,hu,hr,Or.inl rfl,hsq,eu⟩
  have hw' : w ≠ 0 := by rintro rfl; norm_num at hw; linarith
  have hsq : v = (4/w)^2 := by
    rw [hw] at hp
    field_simp
    linear_combination hp/10
  let L := 4*(40-v)/(4-v)
  have hpos : 0 < 4-v := by linarith
  have hL : 40 < L := by
    apply (lt_div_iff₀ hpos).mpr
    linarith
  refine ⟨L, 9/r, hL, by positivity, Or.inr (div_mul_cancel₀ _ hr.ne'), ?_, ?_⟩
  · refine ⟨4*r*(4/w)/(4-v), ?_⟩
    rw [div_pow, mul_pow, ← hsq]
    unfold L
    field_simp
    linear_combination ev
  · have ha : L-4 = 144/(4-v) := by unfold L; field_simp; ring
    have hb : L-40 = 36*v/(4-v) := by unfold L; field_simp; ring
    rw [ha,hb]
    unfold L
    field_simp
    linear_combination -1296*ev

/-- Every positive rational solution has a positive preimage. The
involutions needed here are explicit identities of rational functions. -/
theorem child {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (h : s^2 = r^4+22*r^2+81) :
    ∃ q z ρ : ℚ, 0 < q ∧ 0 < z ∧ z^2 = q^4+22*q^2+81 ∧
      (ρ=r ∨ ρ*r=9) ∧ q^4-81 = 2*q*z*ρ := by
  obtain ⟨L,ρ,hL,hρ,hc,⟨l,hl⟩,he⟩ := large_square hr hs h
  let a := |l|
  have ha : 0 < a := abs_pos.mpr (by rintro rfl; norm_num at hl; linarith)
  have ha2 : a^2 = L := by rw [hl]; exact sq_abs _
  let x := (L-22+2*ρ*a)/2
  have hx : 0 < x := by unfold x; linarith [mul_pos hρ ha]
  have hf : x^2+22*x+81 = L*x := by
    unfold x
    linear_combination -he/4 + ρ^2*ha2
  have hsq : (a*x)^2 = x*(x^2+22*x+81) := by rw [hf,mul_pow,ha2]; ring
  obtain ⟨q,hq,hq2⟩ := positive_square hx hsq
  refine ⟨q,a*q,ρ,hq,mul_pos ha hq,?_,hc,?_⟩
  · rw [mul_pow, ha2]
    rw [hq2] at hf
    linear_combination -hf
  · have ht : x^2-81 = 2*x*a*ρ := by
      have hx' : 2*x = L-22+2*ρ*a := by unfold x; ring
      linear_combination x*hx' - hf
    rw [hq2] at ht
    linear_combination ht

end Baur.Descent


/-! Descend by ordinary rational height. A gcd dividing A² suffices.
The real proof of the terminal quartic only needs no_positive_point. -/

namespace Baur.Descent

private theorem odd_test (a b c : Fin 16) (h : ¬(a.val % 2=0 ∧ b.val % 2=0))
    (he : c.val^2 % 16 = (a.val^4 + 22*a.val^2*b.val^2 + 81*b.val^4) % 16) :
    a.val^4 % 2 ≠ (81*b.val^4) % 2 := by
  revert a b c
  decide +kernel

private theorem odd_num {A B C : ℕ} (hab : A.Coprime B)
    (h : C^2 = A^4+22*A^2*B^2+81*B^4) :
    ¬ (2:ℤ) ∣ (A:ℤ)^4-81*(B:ℤ)^4 := by
  intro hN
  have h1 : 81*B^4 ≡ A^4 [MOD 2] := by
    rw [Nat.modEq_iff_dvd]
    exact_mod_cast hN
  have hb : ¬(A % 2=0 ∧ B % 2=0) := by
    rintro ⟨a,b⟩
    have H := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr a) (Nat.dvd_iff_mod_eq_zero.mpr b)
    rw [hab.gcd_eq_one] at H
    omega
  apply odd_test ⟨A % 16, by omega⟩ ⟨B % 16, by omega⟩ ⟨C % 16, by omega⟩
  · dsimp
    omega
  · dsimp
    have hm (x : ℕ) : x % 16 ≡ x [MOD 16] := by unfold Nat.ModEq; rw [Nat.mod_mod]
    exact ((hm C).pow 2).trans ((show C^2 ≡ A^4+22*A^2*B^2+81*B^4 [MOD 16] by rw [h]).trans
      ((((hm A).pow 4).add ((((hm A).pow 2).mul_left 22).mul ((hm B).pow 2))).add
        (((hm B).pow 4).mul_left 81)).symm)
  · dsimp
    have hm (x : ℕ) : x % 16 ≡ x [MOD 2] := by unfold Nat.ModEq; omega
    exact ((hm A).pow 4).trans (h1.symm.trans (((hm B).pow 4).mul_left 81).symm)

private theorem five_not_dvd {A B C : ℕ} (hab : A.Coprime B)
    (h : C^2 = A^4+22*A^2*B^2+81*B^4) : ¬5 ∣ C := by
  intro hc
  have h5 : Nat.Prime 5 := by decide
  have heq : (A^2+11*B^2)^2 = C^2+40*B^4 := by rw [h]; ring
  have ht : 5 ∣ A^2+11*B^2 := by
    apply h5.dvd_of_dvd_pow (n := 2)
    rw [heq]
    exact dvd_add (dvd_pow hc (by decide)) (dvd_mul_of_dvd_left (by decide) _)
  have h40 : 25 ∣ 40*B^4 := by
    rw [Nat.dvd_add_iff_right (show 25 ∣ C^2 from pow_dvd_pow_of_dvd hc 2), ← heq]
    exact pow_dvd_pow_of_dvd ht 2
  have h8 : 5 ∣ 8*B^4 := by
    rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 5), ← mul_assoc]
    exact h40
  have hb := h5.dvd_of_dvd_pow ((h5.dvd_mul.mp h8).resolve_left (by decide))
  have ha : 5 ∣ A := h5.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_pow hb (by decide : 2 ≠ 0)) 11)).mpr ht)
  have := Nat.dvd_gcd ha hb
  rw [hab.gcd_eq_one] at this
  omega

private theorem common {p A B C : ℕ} (hp : p.Prime) (hab : A.Coprime B)
    (h : C^2 = A^4+22*A^2*B^2+81*B^4)
    (hN : (p:ℤ) ∣ (A:ℤ)^4-81*(B:ℤ)^4) (hD : p ∣ 2*A*B*C) : p = 3 := by
  have hp2 : p ≠ 2 := by rintro rfl; exact odd_num hab h (by simpa using hN)
  have h0 : ¬(p ∣ A ∧ p ∣ B) := by
    rintro ⟨ha,hb⟩
    have := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hA (ha : p ∣ A) : p = 3 := by
    have e : (p:ℤ) ∣ 81*(B:ℤ)^4 := by
      exact (dvd_sub_right (show (p:ℤ) ∣ (A:ℤ)^4 from
        dvd_pow (by exact_mod_cast ha) (by decide))).mp hN
    have e' : p ∣ 3^4*B^4 := by exact_mod_cast (show (p:ℤ) ∣ 3^4*(B:ℤ)^4 from e)
    rcases hp.dvd_mul.mp e' with e'|e'
    · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow e')
    · exact (h0 ⟨ha,hp.dvd_of_dvd_pow e'⟩).elim
  have hb : ¬p ∣ B := by
    intro hb
    have e : (p:ℤ) ∣ (A:ℤ)^4 := (dvd_sub_left
      (dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast hb : (p:ℤ) ∣ B) (by decide)) 81)).mp hN
    exact h0 ⟨hp.dvd_of_dvd_pow (by exact_mod_cast e : p ∣ A^4), hb⟩
  rcases hp.dvd_mul.mp hD with hd|hc
  · have hd' := (hp.dvd_mul.mp hd).resolve_right hb
    exact hA ((hp.dvd_mul.mp hd').resolve_left
      (fun e => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)))
  have hm : (p : ℤ) ∣ 360*36*(B:ℤ)^8 := by
    have hc' : (p:ℤ) ∣ (C:ℤ)^2 := dvd_pow (by exact_mod_cast hc) (by decide)
    have h' : (C:ℤ)^2 = (A:ℤ)^4+22*(A:ℤ)^2*(B:ℤ)^2+81*(B:ℤ)^4 := by exact_mod_cast h
    have ha := dvd_sub hc' hN
    rw [h'] at ha
    have e : (p:ℤ) ∣ (22*(A:ℤ)^2+162*(B:ℤ)^2)*(B:ℤ)^2 := by
      convert ha using 1
      ring
    have ee := dvd_mul_of_dvd_right e (22*(A:ℤ)^2-162*(B:ℤ)^2)
    have hmul := dvd_mul_of_dvd_right hN (484*(B:ℤ)^2)
    have hh := dvd_sub ee hmul
    convert dvd_mul_of_dvd_left hh ((B:ℤ)^2) using 1
    ring
  have hm' : p ∣ 12960*B^8 := by exact_mod_cast hm
  have hd := (hp.dvd_mul.mp hm').resolve_right (fun e => hb (hp.dvd_of_dvd_pow e))
  have hm2 : p=2 ∨ p=3 ∨ p=5 := by
    rw [show 12960=2^5*3^4*5 by decide] at hd
    rcases hp.dvd_mul.mp hd with h1|h1
    · rcases hp.dvd_mul.mp h1 with h2|h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h2)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1))
  rcases hm2 with h2|h3|h5
  · exact (hp2 h2).elim
  · exact h3
  · subst p
    exact (five_not_dvd hab h hc).elim

/-- The common divisor of numerator and denominator divides A².
This uniform bound removes the need to choose a preferred orientation. -/
private theorem cancellation {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hab : A.Coprime B) (h : C^2 = A^4+22*A^2*B^2+81*B^4) :
    Nat.gcd (2*A*B*C) ((A:ℤ)^4-81*(B:ℤ)^4).natAbs ∣ A^2 := by
  let D := 2*A*B*C
  let N := (A:ℤ)^4-81*(B:ℤ)^4
  let g := Nat.gcd D N.natAbs
  have hD : g ∣ D := Nat.gcd_dvd_left _ _
  have hN : (g:ℤ) ∣ N := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  have hpos : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by unfold D; positivity)).ne'
  have hg : g = 3^g.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hpos
    intro p hp hd
    exact common hp hab h ((by exact_mod_cast hd : (p:ℤ) ∣ g).trans hN) (hd.trans hD)
  let k := g.primeFactorsList.length
  change g = 3^k at hg
  change g ∣ A^2
  by_cases hk : k = 0
  · rw [hg,hk,pow_zero]
    exact one_dvd _
  have h3 : 3 ∣ g := by rw [hg]; exact dvd_pow_self _ hk
  have hA : 3 ∣ A := by
    have hN' := (by exact_mod_cast h3 : (3:ℤ) ∣ g).trans hN
    have hv : (3:ℤ) ∣ (A:ℤ)^4 :=
      (dvd_sub_left (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 81) _)).mp hN'
    exact Nat.prime_three.dvd_of_dvd_pow (by exact_mod_cast hv : 3 ∣ A^4)
  have hB : ¬3 ∣ B := by
    intro hB
    have := Nat.dvd_gcd hA hB
    rw [hab.gcd_eq_one] at this
    omega
  by_cases h9 : 9 ∣ A
  · have hk4 : k ≤ 4 := by
      by_contra! hk4
      have h243 : 243 ∣ g := by rw [hg]; exact pow_dvd_pow 3 (by omega : 5 ≤ k)
      have hn := (by exact_mod_cast h243 : (243:ℤ) ∣ g).trans hN
      have hv : (243:ℤ) ∣ (A:ℤ)^4 :=
        (by decide : (243:ℤ) ∣ 9^4).trans (pow_dvd_pow_of_dvd (by exact_mod_cast h9) _)
      have hw : (243:ℤ) ∣ 81*(B:ℤ)^4 := (dvd_sub_right hv).mp hn
      have hb' : (3:ℤ) ∣ (B:ℤ)^4 :=
        (mul_dvd_mul_iff_left (by decide : (81:ℤ) ≠ 0)).mp hw
      exact hB (Nat.prime_three.dvd_of_dvd_pow (by exact_mod_cast hb' : 3 ∣ B^4))
    rw [hg]
    exact (pow_dvd_pow 3 hk4).trans (pow_dvd_pow_of_dvd h9 2)
  have hC : 3 ∣ C := by
    apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
    rw [h]
    exact dvd_add (dvd_add (dvd_pow hA (by decide))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hA (by decide)) _) _))
      (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨a,aa⟩ := hA
  obtain ⟨c,cc⟩ := hC
  have ha' : ¬3 ∣ a := by omega
  have hc' : ¬3 ∣ c := by
    have hs : c^2 = 9*a^4+22*a^2*B^2+9*B^4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      rw [aa,cc] at h
      linear_combination h
    intro hc'
    have he : 3 ∣ 22*a^2*B^2 := by
      have := dvd_pow hc' (by decide : 2 ≠ 0)
      rw [hs] at this
      omega
    have he' := (Nat.prime_three.dvd_mul.mp he).resolve_right
      (fun hh => hB (Nat.prime_three.dvd_of_dvd_pow hh))
    exact ha' (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp he').resolve_left (by decide)))
  have hk2 : k ≤ 2 := by
    by_contra! hk2
    have h27 : 27 ∣ g := by rw [hg]; exact pow_dvd_pow 3 (by omega : 3 ≤ k)
    have hD' := h27.trans hD
    have hD2 : D = 9*(2*a*B*c) := by unfold D; rw [aa,cc]; ring
    rw [hD2] at hD'
    have h3' : 3 ∣ 2*a*B*c := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hD'
    simp only [Nat.prime_three.dvd_mul, ha', hB, hc', or_false] at h3'
    exact (by decide : ¬3 ∣ 2) h3'
  rw [hg]
  exact (pow_dvd_pow 3 hk2).trans (pow_dvd_pow_of_dvd (by omega : 3 ∣ A) 2)

private def height (r : ℚ) := max r.num.natAbs r.den

private theorem descends {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (h : s^2 = r^4+22*r^2+81) :
    ∃ q z : ℚ, 0 < q ∧ 0 < z ∧ z^2 = q^4+22*q^2+81 ∧ height q < height r := by
  obtain ⟨q,z,ρ,hq,hz,hqu,hc,he⟩ := child hr hs h
  let A := q.num.natAbs
  let B := q.den
  have ha : (A : ℚ) = q*B := clear_num hq
  have hB : 0 < B := q.den_pos
  have hA : 0 < A := by exact_mod_cast (show (0 : ℚ) < A by rw [ha]; positivity)
  let V := A^4+22*A^2*B^2+81*B^4
  have hv : (V:ℚ) = (z*(B:ℚ)^2)^2 := by
    unfold V
    push_cast
    rw [ha, mul_pow z, hqu]
    ring
  have hsq : IsSquare V := Rat.isSquare_natCast_iff.mp ⟨z*(B:ℚ)^2, by rw [hv,sq]⟩
  obtain ⟨C,hC⟩ := hsq.exists_sq
  have hC' : 0 < C := by
    have : 0 < V := by unfold V; positivity
    by_contra! hh
    rw [show C=0 by omega] at hC
    omega
  have hc' : (C:ℚ) = z*(B:ℚ)^2 := by
    rw [hC,Nat.cast_pow] at hv
    nlinarith [show 0 < (C:ℚ) by positivity,show 0 < z*(B:ℚ)^2 by positivity]
  let D := 2*A*B*C
  let N := (A:ℤ)^4-81*(B:ℤ)^4
  have hND : (N:ℚ) = D*ρ := by
    unfold N D
    push_cast
    rw [ha,hc']
    linear_combination (B:ℚ)^4*he
  have hdiv : ∃ m : ℕ, 0 < m ∧ m ≤ height r ∧ D ∣ N.natAbs*m := by
    have hnum : |(r.num:ℚ)| = r*r.den := by
      rw [abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hr), Rat.mul_den_eq_num]
    rcases hc with hc | hc
    · refine ⟨r.den, r.den_pos, le_max_right _ _, ?_⟩
      have hEq : N*(r.den:ℤ) = D*(r.num.natAbs:ℤ) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hND,hc,hnum]
        ring
      have hh := congrArg Int.natAbs hEq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
      exact ⟨_,hh⟩
    · refine ⟨r.num.natAbs, Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne', le_max_left _ _, ?_⟩
      have hEq : N*(r.num.natAbs:ℤ) = D*(9*(r.den:ℤ)) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hND,hnum]
        linear_combination (D:ℚ)*r.den*hc
      have hh := congrArg Int.natAbs hEq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
      exact ⟨_,hh⟩
  obtain ⟨m,hm0,hm,hd⟩ := hdiv
  have hbound : D ≤ A^2*height r := by
    calc
      _ ≤ Nat.gcd D N.natAbs*m := Nat.le_of_dvd (by
        have hD : 0 < D := by unfold D; positivity
        exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hD) hm0)
        (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd)
      _ ≤ _ := Nat.mul_le_mul (Nat.le_of_dvd (by positivity)
        (cancellation hA hB hC' q.reduced hC.symm)) hm
  have hcA : A^2 < C := by
    unfold V at hC
    nlinarith [show 0 < 81*B^4 by positivity, show 0 ≤ 22*A^2*B^2 by positivity]
  have hcB : B^2 < C := by
    unfold V at hC
    nlinarith [show 0 < 81*B^4 by positivity, show 0 ≤ 22*A^2*B^2 by positivity]
  have hqC : height q ^ 2 < C := by
    change max A B ^ 2 < C
    rcases le_total A B with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine ⟨q,z,hq,hz,hqu,?_⟩
  have haq : A^2*height q < D := by
    calc
      A^2*height q = A*(A*height q) := by ring
      _ ≤ A*(height q ^ 2) := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_left A B))
      _ < A*C := Nat.mul_lt_mul_of_pos_left hqC hA
      _ ≤ _ := Nat.mul_le_mul_right C (by nlinarith : A ≤ 2*A*B)
  exact lt_of_mul_lt_mul_left (haq.trans_le hbound) (by positivity)

theorem no_positive_point {x y : ℚ} (hx : 0 < x) (he : y^2 = x*(x^2+22*x+81)) : False := by
  classical
  obtain ⟨r,hr,hx'⟩ := positive_square hx he
  rw [hx'] at he
  have h1 : (|y|/r)^2 = r^4+22*r^2+81 := by
    rw [div_pow, sq_abs, he, mul_div_cancel_left₀ _ (by positivity)]
    ring
  have hs : 0 < |y|/r := by
    have : y ≠ 0 := by
      intro e
      have hp : 0 < y^2 := by rw [he]; positivity
      rw [e] at hp
      norm_num at hp
    positivity
  let P (n : ℕ) := ∃ q z : ℚ, 0 < q ∧ 0 < z ∧ z^2 = q^4+22*q^2+81 ∧ height q = n
  have hp : ∃ n, P n := ⟨height r, r, |y|/r, hr, hs, h1, rfl⟩
  obtain ⟨a,b,ha,hb,hab,hh⟩ := Nat.find_spec hp
  obtain ⟨q,z,hq,hz,hqu,hlt⟩ := descends ha hb hab
  have hmin := Nat.find_min' hp (show P (height q) from ⟨q,z,hq,hz,hqu,rfl⟩)
  omega

end Baur.Descent


/-! A common centered form for the remaining finite degrees. We retain
weak spectral inequalities throughout, treating endpoints explicitly. -/

noncomputable section
namespace Baur
open Polynomial Finset PCIntegral

private theorem opposite_bounds {n : ℕ} (x : Fin n → ℤ) (hm : Monotone x)
    (τ : Equiv.Perm (Fin n)) (l u : ℤ) (hb : ∀ i, l ≤ x i+x (τ i) ∧ x i+x (τ i) ≤ u)
    (i : Fin n) : l ≤ x i+x i.rev ∧ x i+x i.rev ≤ u := by
  constructor
  · by_contra! h
    have hc : (Iic i).card ≤ (Ioi i.rev).card := by
      apply card_le_card_of_injOn τ _ τ.injective.injOn
      intro j hj
      apply mem_Ioi.mpr
      by_contra! ht
      linarith [(hb j).1, hm (mem_Iic.mp hj), hm ht]
    rw [Fin.card_Iic, Fin.card_Ioi, Fin.val_rev] at hc
    omega
  · by_contra! h
    have hc : (Ici i).card ≤ (Iio i.rev).card := by
      apply card_le_card_of_injOn τ _ τ.injective.injOn
      intro j hj
      apply mem_Iio.mpr
      by_contra! ht
      linarith [(hb j).2, hm (mem_Ici.mp hj), hm ht]
    rw [Fin.card_Ici, Fin.card_Iio, Fin.val_rev] at hc
    omega

/-- All inputs obtained from an integral splitting, sorted once. -/
structure Spectrum (n : ℕ) where
  t : ℕ
  b : ℤ
  x : Fin n → ℤ
  ht : 0 < t
  hb : 0 < b
  inj : Function.Injective x
  fac : perturb n (b-((n-1:ℕ):ℤ)*t) (t:ℤ) = ∏ i, (X-C (x i))
  pair : ∀ i, 2*(t:ℤ) ≤ x i+x i.rev ∧ x i+x i.rev ≤ 2*t+2*(n-1:ℕ)

namespace Spectrum
variable {n : ℕ}

theorem obtain_of_integral {t z : ℝ} (hn : 3 ≤ n) (ht : 0 < t)
    (hz : 0 < ((n-1:ℕ):ℝ)*t+z) (h : Integral n (perturb n z t)) :
    Nonempty (Spectrum n) := by
  obtain ⟨r,hf⟩ := h
  obtain ⟨u,hu,rfl,v,rfl⟩ := free_parameters hn ht r hf
  have hi := Jacobi.injective (by omega) ht hz r hf
  have hp : Paired r u := by
    apply Jacobi.perturb_paired (by omega) hu hz r hi
    intro i
    rw [hf, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  obtain ⟨τ,_,hτ⟩ := hp
  let σ := Tuple.sort r
  let x := fun i => r (σ i)
  refine ⟨u, ((n-1:ℕ):ℤ)*u+v, x, hu, by exact_mod_cast hz, hi.comp σ.injective, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    unfold x
    rw [Equiv.prod_comp σ (fun i => X - C (r i))]
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa only [perturb_map, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      Int.cast_natCast, show ∀ z : ℤ, Int.castRingHom ℝ z = (z : ℝ) from fun _ => rfl] using hf
  · apply opposite_bounds x (Tuple.monotone_sort r) ((σ.trans τ).trans σ.symm)
    intro i
    simp only [x, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hτ (σ i)

variable (S : Spectrum n)

def y (i : Fin n) := S.x i - S.t

theorem bound (i : Fin n) : 0 ≤ S.y i + S.y i.rev ∧
    S.y i + S.y i.rev ≤ 2*((n-1:ℕ):ℤ) := by
  have := S.pair i
  unfold y
  omega

theorem different : Function.Injective S.y := by
  intro i j h
  unfold y at h
  exact S.inj (by omega)

theorem prime {p : ℕ} (hp : p.Prime) (hn : p+2 ≤ n) : p ∣ S.t := by
  have : Fact p.Prime := ⟨hp⟩
  exact prime_dvd hn S.x S.fac

theorem total (hn : 2 ≤ n) :
    ∑ i, S.y i = ∑ j ∈ range n, (j:ℤ) := by
  have h : ∑ i, S.x i = (n:ℤ)*S.t + ∑ j ∈ range n, (j:ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact trace hn S.x (map_perturb S.x S.fac ℝ)
  rw [show S.y = fun i => S.x i - S.t by rfl, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, h]
  ring

theorem eval_factor (a : ℤ) :
    (perturb n (S.b-((n-1:ℕ):ℤ)*S.t) (S.t:ℤ)).eval (S.t+a) =
      ∏ i, (a-S.y i) := by
  rw [S.fac, eval_prod]
  apply prod_congr rfl
  intro i _
  rw [eval_sub, eval_X, eval_C,y]
  ring

end Spectrum
end Baur
end


/-! The centered quartic. Weak pairing suffices, after eliminating the
two endpoint sums separately. The only nontrivial case reduces to the
positive rational equation excluded in Descent. -/

namespace Baur.Spectrum
open Polynomial Finset PCIntegral

private theorem endpoint {t b : ℤ} (ht : 2 ≤ t) (he : 2 ∣ t) (hb : 0 < b)
    (h : -360+486*t+90*b-77*t^2-5*b^2-26*t*b = 0) : False := by
  rcases (show t=2 ∨ t=4 ∨ 6 ≤ t by omega) with rfl|rfl|h6
  · rcases le_or_gt b 12 with hb'|hb' <;> nlinarith
  · rcases le_or_gt b 7 with hb'|hb' <;> nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right h6 hb.le]

private theorem central {t b u v m k : ℤ} (ht : 2 ≤ t)
    (hs : u+v+3*3 = 11-3*t-b) (hl : 3*u+3*v = 6-11*t-b)
    (hp : u*v=t*(b-6)) (hm : m^2=3^2-4*u) (hk : k^2=3^2-4*v) : False := by
  have hb : b = t := by linarith
  subst b
  have hd : (4*t+6)^2 - (m*k)^2 = 27 := by
    rw [mul_pow, hm, hk]
    linear_combination 36*hs - 16*hp
  have h1 : |m*k| ≤ 4*t+5 := by
    by_contra! h
    have := show 4*t+6 ≤ |m*k| by omega
    nlinarith [sq_abs (m*k)]
  have ht2 : t=2 := by
    nlinarith [abs_nonneg (m*k), sq_abs (m*k)]
  subst t
  have hv : (u-v)^2 = 68 := by
    have he : u+v = -6 := by linarith
    rw [show (u-v)^2 = (u+v)^2 - 4*(u*v) by ring, he, hp]
    norm_num
  rcases (show u-v ≤ -9 ∨ (-8 ≤ u-v ∧ u-v ≤ 8) ∨ 9 ≤ u-v by omega) with h|h|h
  · nlinarith only [h,hv]
  · nlinarith only [h.1,h.2,hv]
  · nlinarith only [h,hv]

private theorem slope_two {t b m k : ℤ} (ht : 2 ≤ t) (hb : 0 < b) (hk : k ≠ 0)
    (hm : m^2 = 4+2*t+6*b) (hg : k^2 = 4+10*t-2*b)
    (he : 3*b^2-10*b*t-5*t^2-6*(b-t)=0) : False := by
  have ht0 : 0 < t := by omega
  have hb' : 0 < 6*b-15*t := by
    by_contra! h
    nlinarith only [he, ht, hb, mul_le_mul_of_nonneg_right h hb.le]
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht0
  let x : ℚ := (6*b-15*t)/t
  have hx : 0 < x := div_pos (by exact_mod_cast hb') ht'
  have identity : 4*m^2*(6*b-15*t)*t =
      k^2*((6*b-15*t)^2+22*(6*b-15*t)*t+81*t^2) := by
    rw [hm, hg]
    linear_combination 24*(b-t)*he
  have hr : 4*(m:ℚ)^2*x = (k:ℚ)^2*(x^2+22*x+81) := by
    unfold x
    field_simp
    have hi := congrArg (fun z : ℤ => (z:ℚ)) identity
    push_cast at hi
    linear_combination hi
  apply Descent.no_positive_point (y := 2*m*x/k) hx
  field_simp
  linear_combination hr

private theorem factor_four {t b s r u v m k : ℤ}
    (ht : 2 ≤ t) (he : 2 ∣ t) (hb : 0 < b)
    (hs : 0 ≤ s) (hs3 : s ≤ 3) (hr : r = 6-s)
    (h1 : u+v+s*r = 11-3*t-b) (h2 : r*u+s*v = 6-11*t-b)
    (h3 : u*v = t*(b-6)) (hm : m^2=s^2-4*u) (hk : k^2=r^2-4*v) (hm0 : m ≠ 0) :
    False := by
  have e : (6-11*t-b-s*(11-3*t-b-s*r))*(6-11*t-b-r*(11-3*t-b-s*r)) +
      (r-s)^2*(t*(b-6)) = 0 := by
    rw [← h2, ← h1, ← h3]
    ring
  subst r
  interval_cases s
  · exact endpoint ht he hb (by linear_combination e)
  · have htb : b+2*t=6 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show t*(b+2*t-6)=0 from ?_)).resolve_left (by omega)
      linarith
    have ht2 : t=2 := by omega
    have hb2 : b=2 := by omega
    subst t b
    have hsq : m^2 = 17 := by linarith
    rcases (show m ≤ -5 ∨ (-4 ≤ m ∧ m ≤ 4) ∨ 5 ≤ m by omega) with h|h|h
    · nlinarith only [h,hsq]
    · nlinarith only [h.1,h.2,hsq]
    · nlinarith only [h,hsq]
  · exact slope_two (m:=k) ht hb hm0 (by linarith) (by linarith) (by linear_combination e)
  · exact central ht h1 h2 h3 hm hk

private theorem quartic_eval (S : Spectrum 4) (Y : ℤ) :
    (Y-S.y 0)*(Y-S.y 3)*(Y-S.y 1)*(Y-S.y 2) =
      Y^4 - 6*Y^3 + (11-3*(S.t:ℤ)-S.b)*Y^2 +
      (11*(S.t:ℤ)+S.b-6)*Y + (S.t:ℤ)*(S.b-6) := by
  have h := S.eval_factor Y
  rw [Fin.prod_univ_four] at h
  have h0 : charlierPoly (-(S.t:ℤ)) 0 = 1 := by simp [charlierPoly]
  rw [perturb_eq 2, charlierPoly_recurrence 1, charlierPoly_recurrence 0,
    charlierPoly_succ _ 0] at h
  simp only [h0, one_comp, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_one,
    eval_natCast] at h
  norm_num at h
  linear_combination -h

theorem no_four (S : Spectrum 4) : False := by
  let t := (S.t:ℤ)
  let b := S.b
  let s := S.y 0+S.y 3
  let r := S.y 1+S.y 2
  let u := S.y 0*S.y 3
  let v := S.y 1*S.y 2
  let m := S.y 0-S.y 3
  let k := S.y 1-S.y 2
  have he : 2 ∣ t := by unfold t; exact_mod_cast S.prime Nat.prime_two (by decide)
  have ht : 2 ≤ t := by
    have : 0 < t := by unfold t; exact_mod_cast S.ht
    omega
  have hs : 0 ≤ s := (S.bound 0).1
  have hr : 0 ≤ r := (S.bound 1).1
  have hsum : s+r = 6 := by
    have h := S.total (by decide)
    rw [Fin.sum_univ_four] at h
    norm_num [sum_range_succ] at h
    dsimp [s,r]
    linarith
  have hh (Y : ℤ) : (Y^2-s*Y+u)*(Y^2-r*Y+v) =
      Y^4 - 6*Y^3 + (11-3*t-b)*Y^2 + (11*t+b-6)*Y + t*(b-6) := by
    dsimp [s,r,u,v,t,b]
    linear_combination quartic_eval S Y
  have hp : u*v = t*(b-6) := by simpa using hh 0
  have ha : u+v+s*r = 11-3*t-b := by
    linarith [hh 1,hh (-1)]
  have hb : r*u+s*v = 6-11*t-b := by
    linarith [hh 1,hh (-1)]
  have hm : m^2=s^2-4*u := by dsimp [m,s,u]; ring
  have hk : k^2=r^2-4*v := by dsimp [k,r,v]; ring
  rcases le_or_gt s 3 with h|h
  · exact factor_four (r:=r) ht he S.hb hs h (by omega) ha hb hp hm hk
      (sub_ne_zero.mpr (S.different.ne (by decide)))
  · exact factor_four (u:=v) (v:=u) ht he S.hb hr (by omega) (r:=s) (by omega)
      (by linarith) (by linarith) (by rw [mul_comm]; exact hp) hk hm
      (sub_ne_zero.mpr (S.different.ne (by decide)))

end Baur.Spectrum


/-! Centering the quintic gives an integral middle root and two pairs.
Allowing both endpoints adds just two extra quadratic expressions. -/

namespace Baur.Spectrum
open Polynomial Finset PCIntegral

private def test (s r L M N : ℤ) :=
  (M+s*(L-s*r))*(M+r*(L-s*r))+(r-s)^2*N

private theorem middle_one {w s : ℤ} (hw : 1 ≤ w) (hs : 1 ≤ s) (hu : s ≤ 8) :
    test s (9-s) (20-90*w) (300*w-12) (1080*w^2-72*w) ≠ 0 := by
  intro h
  unfold test at h
  interval_cases s <;> ring_nf at h <;> nlinarith only [hw,h]

private theorem middle_two {w s : ℤ} (hw : 1 ≤ w) (hs : 0 ≤ s) (hu : s ≤ 8) :
    test s (8-s) (20-45*w) (165*w-13) (270*w^2-78*w) ≠ 0 := by
  intro h
  unfold test at h
  by_cases hw' : w=1
  · subst w
    interval_cases s <;> norm_num at h
  have hh : 2 ≤ w := by omega
  interval_cases s <;> ring_nf at h <;> nlinarith only [hh,h]

private theorem middle_three {w b : ℤ} (hw : 1 ≤ w) (hb : 0 < b)
    (h : (7*w-1)*b = 18*w*(w-1)) : w=4 ∧ b=8 := by
  have hw2 : 2 ≤ w := by
    by_contra! h1
    rw [show w=1 by omega] at h
    linarith
  let k := 18*(7*w-6)-49*b
  have he : (7*w-1)*k = 108 := by
    unfold k
    linear_combination -49*h
  have hk : 1 ≤ k := by
    by_contra! h1
    nlinarith only [hw2,h1,he]
  have hk8 : k ≤ 8 := by nlinarith only [hw2,hk,he]
  have hw' : w=4 := by interval_cases k <;> omega
  subst w
  exact ⟨rfl,by linarith⟩

private theorem pairs {w b a s r u v : ℤ} (hw : 1 ≤ w) (hb : 0 < b)
    (ha : 0 ≤ a) (ha4 : a ≤ 4) (hs : 0 ≤ s) (hs8 : s ≤ 8) (hr8 : r ≤ 8)
    (ht : s+r+a = 10)
    (h1 : u+v+s*r + a*(s+r) = 35-36*w-b)
    (h2 : -(r*u+s*v) - a*(u+v+s*r) = 228*w-50+3*b)
    (h3 : a*(u*v) = 432*w^2-144*w+12*b*w)
    (hc : a^5 - 10*a^4 + (35-36*w-b)*a^3 + (228*w-50+3*b)*a^2 +
      (108*w^2-372*w+24-2*b+18*b*w)*a -432*w^2+144*w-12*b*w = 0) : False := by
  have H (L M N : ℤ) (hL : u+v+s*r=L) (hM : -(r*u+s*v)=M) (hN : u*v=N) :
      test s r L M N = 0 := by
    unfold test
    rw [← hL, ← hM, ← hN]
    ring
  interval_cases a
  · nlinarith only [hc, hw, hb, mul_pos hb (show 0 < w by omega)]
  · have he : b = 54*w+6 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show w*(b-(54*w+6))=0 from ?_)).resolve_left (by omega)
      linarith
    subst b
    have hr : r=9-s := by omega
    subst r
    exact middle_one hw (by omega : 1 ≤ s) hs8
      (H _ _ _ (by linarith) (by linarith) (by linarith))
  · have he : b=9*w-1 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show w*(b-(9*w-1))=0 from ?_)).resolve_left (by omega)
      linarith
    subst b
    have hr : r=8-s := by omega
    subst r
    exact middle_two hw hs hs8
      (H _ _ _ (by linarith) (by linarith) (by linarith))
  · obtain ⟨rfl,rfl⟩ := middle_three hw hb (by linarith)
    have hr : r=7-s := by omega
    subst r
    have h := H (-138) 472 2240 (by linarith) (by linarith) (by linarith)
    unfold test at h
    interval_cases s <;> norm_num at h
  · nlinarith only [hc, hw, hb, mul_le_mul_of_nonneg_left hw hb.le]

private theorem quintic_eval (S : Spectrum 5) (Y : ℤ) :
    (Y-S.y 0)*(Y-S.y 4)*(Y-S.y 1)*(Y-S.y 3)*(Y-S.y 2) =
      Y^5 - 10*Y^4 + (35-6*(S.t:ℤ)-S.b)*Y^3 + (38*(S.t:ℤ)-50+3*S.b)*Y^2 +
      (3*(S.t:ℤ)^2-62*(S.t:ℤ)+24-2*S.b+3*S.b*S.t)*Y
      -12*(S.t:ℤ)^2+24*(S.t:ℤ)-2*S.b*S.t := by
  have h := S.eval_factor Y
  rw [Fin.prod_univ_succ, Fin.prod_univ_four] at h
  have h0 : charlierPoly (-(S.t:ℤ)) 0 = 1 := by simp [charlierPoly]
  rw [perturb_eq 3, charlierPoly_recurrence 2, charlierPoly_recurrence 1,
    charlierPoly_recurrence 0, charlierPoly_succ _ 0] at h
  simp only [h0, one_comp, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_one,
    eval_natCast] at h
  norm_num at h
  linear_combination -h

theorem no_five (S : Spectrum 5) : False := by
  have h2 := S.prime Nat.prime_two (by decide)
  have h3 := S.prime Nat.prime_three (by decide)
  have h6 : (6:ℤ) ∣ S.t := by omega
  obtain ⟨w,hw⟩ := h6
  have hw' : 1 ≤ w := by have := S.ht; omega
  let a := S.y 2
  let s := S.y 0+S.y 4
  let r := S.y 1+S.y 3
  let u := S.y 0*S.y 4
  let v := S.y 1*S.y 3
  let b := S.b
  have hs : 0 ≤ s ∧ s ≤ 8 := S.bound 0
  have hr : 0 ≤ r ∧ r ≤ 8 := S.bound 1
  have ha : 0 ≤ a+a ∧ a+a ≤ 8 := S.bound 2
  have hsum : s+r+a=10 := by
    have h := S.total (by decide)
    rw [Fin.sum_univ_succ, Fin.sum_univ_four] at h
    norm_num [sum_range_succ] at h
    dsimp [s,r,a]
    linarith
  have hh (Y : ℤ) : (Y^2-s*Y+u)*(Y^2-r*Y+v)*(Y-a) =
      Y^5 - 10*Y^4 + (35-36*w-b)*Y^3 + (228*w-50+3*b)*Y^2 +
      (108*w^2-372*w+24-2*b+18*b*w)*Y -432*w^2+144*w-12*b*w := by
    have h := quintic_eval S Y
    rw [hw] at h
    dsimp [s,r,u,v,a,b]
    linear_combination h
  have h0 := hh 0
  have hp := hh 1
  have hm := hh (-1)
  have hq := hh 2
  have hk := hh (-2)
  apply pairs (u:=u) (v:=v) hw' S.hb (by omega : 0 ≤ a) (by omega) hs.1 hs.2 hr.2 hsum
  · linarith only [h0,hp,hm,hq,hk]
  · linarith only [h0,hp,hm,hq,hk]
  · linarith only [h0]
  · have h := hh a
    rw [sub_self, mul_zero] at h
    exact h.symm

end Baur.Spectrum


/-! A short directed finite certificate. The two coordinates parameterize
the negatives of t and of the terminal squared weight. Truncation stores
coefficients through degree four, counting a fifth-order zero as the
whole degree. No squarefreeness over the residue field is assumed. -/

namespace Baur.Census
open Polynomial Finset PCIntegral

variable {p : ℕ}

structure Jet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def Ok (j : Jet) (P : (ZMod p)[X]) :=
  P.coeff 0 = j.a ∧ P.coeff 1 = j.b ∧ P.coeff 2 = j.c ∧
  P.coeff 3 = j.d ∧ P.coeff 4 = j.e

/-- The first five Taylor coefficients of (X+u)f+vg. -/
def step (u v : ℕ) (f g : Jet) : Jet :=
  ⟨u*f.a+v*g.a, f.a+u*f.b+v*g.b, f.b+u*f.c+v*g.c,
    f.c+u*f.d+v*g.d, f.d+u*f.e+v*g.e⟩

theorem step_ok {f g : Jet} {P Q : (ZMod p)[X]} (hf : Ok f P) (hg : Ok g Q)
    (u v : ℕ) : Ok (step u v f g) ((X+C (u: ZMod p))*P+C (v: ZMod p)*Q) := by
  obtain ⟨a,b,c,d,e⟩ := hf
  obtain ⟨a',b',c',d',e'⟩ := hg
  simp [step, Ok, add_mul, coeff_X_mul, a,b,c,d,e,a',b',c',d',e']

def row (p s y : ℕ) : ℕ → Jet × Jet
  | 0 => (⟨1,0,0,0,0⟩, ⟨y+s,1,0,0,0⟩)
  | k+1 =>
    let z := row p s y k
    (z.2, step (y+s+p-(k+1)) ((k+1)*s) z.2 z.1)

private theorem mult (s y k : ℕ) (hk : k < p) :
    (X+C ((y+s+p-(k+1):ℕ): ZMod p)) = X+C (y: ZMod p)+C (s: ZMod p)-((k+1:ℕ): (ZMod p)[X]) := by
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero, map_sub, map_add, map_natCast]
  abel

private theorem row_ok (s y k : ℕ) (hk : k < p) :
    Ok (row p s y k).1 ((charlierPoly (s: ZMod p) k).comp (X+C (y: ZMod p))) ∧
    Ok (row p s y k).2 ((charlierPoly (s: ZMod p) (k+1)).comp (X+C (y: ZMod p))) := by
  induction k with
  | zero =>
    have h0 : charlierPoly (s: ZMod p) 0 = 1 := by simp [charlierPoly]
    rw [charlierPoly_succ]
    simp only [h0, one_comp, mul_one, add_comp, X_comp, C_comp]
    simp [row, Ok, coeff_one, coeff_X]
  | succ k ih =>
    obtain ⟨hf,hg⟩ := ih (by omega)
    refine ⟨hg, ?_⟩
    have hh := step_ok hg hf (y+s+p-(k+1)) ((k+1)*s)
    rw [mult (p := p) s y k (by omega), Nat.cast_mul, map_mul, map_natCast] at hh
    rw [charlierPoly_recurrence, add_comp, mul_comp, sub_comp, add_comp, X_comp, C_comp,
      natCast_comp, mul_comp, mul_comp, natCast_comp, C_comp]
    exact hh

def last (p k s z y : ℕ) : Jet :=
  let h := row p s y k
  step (y+s+p-(k+1)) z h.2 h.1

noncomputable def poly (k s z : ℕ) : (ZMod p)[X] :=
  (X+C (s: ZMod p)-((k+1:ℕ): (ZMod p)[X]))*charlierPoly (s: ZMod p) (k+1) +
    C (z: ZMod p)*charlierPoly (s: ZMod p) k

theorem last_ok (s z y k : ℕ) (hk : k < p) :
    Ok (last p k s z y) ((poly (p := p) k s z).comp (X+C (y: ZMod p))) := by
  obtain ⟨hf,hg⟩ := row_ok (p := p) s y k hk
  have hh := step_ok hg hf (y+s+p-(k+1)) z
  rw [mult (p := p) s y k hk] at hh
  rw [poly, add_comp, mul_comp, sub_comp, add_comp, X_comp, C_comp, natCast_comp,
    mul_comp, C_comp]
  exact hh

def bound (p n : ℕ) (j : Jet) :=
  if j.a % p ≠ 0 then 0 else if j.b % p ≠ 0 then 1 else
  if j.c % p ≠ 0 then 2 else if j.d % p ≠ 0 then 3 else
  if j.e % p ≠ 0 then 4 else n

theorem bound_ok {n m : ℕ} {j : Jet} {P : (ZMod p)[X]} (hj : Ok j P)
    (hm : m ≤ n) (hd : X^m ∣ P) : m ≤ bound p n j := by
  have hz := X_pow_dvd_iff.mp hd
  obtain ⟨a,b,c,d,e⟩ := hj
  unfold bound
  split_ifs with ha hb hc hd' he
  · by_contra! h
    exact ha (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
      (a.symm.trans (hz _ h))))
  · by_contra! h
    exact hb (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
      (b.symm.trans (hz _ h))))
  · by_contra! h
    exact hc (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
      (c.symm.trans (hz _ h))))
  · by_contra! h
    exact hd' (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
      (d.symm.trans (hz _ h))))
  · by_contra! h
    exact he (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
      (e.symm.trans (hz _ h))))
  · exact hm

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def check (p k : ℕ) : Bool :=
  (List.range (p-1)).all fun i => (List.range p).all fun z =>
    decide (total (fun y => bound p (k+2) (last p k (i+1) z y)) p < k+2)

/-- A valid row excludes all splittings over the field at nonzero s.
Every alleged family of n roots exhausts its degree when sorted by
the ordinary representatives in 0,...,p-1. -/
theorem exclude [NeZero p] {k s z : ℕ} (hk : k < p) (hs : 0 < s) (hs' : s < p) (hz : z < p)
    (hcheck : check p k = true) (r : Fin (k+2) → ZMod p)
    (hf : poly (p := p) k s z = ∏ i, (X-C (r i))) : False := by
  simp only [check, List.all_eq_true, List.mem_range, decide_eq_true_iff, total_eq] at hcheck
  have hlt := hcheck (s-1) (by omega) z hz
  rw [Nat.sub_add_cancel hs] at hlt
  let fiber (y : ℕ) := univ.filter fun i => (r i).val = y
  have he : ∑ y ∈ range p, (fiber y).card = k+2 := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter]
    have hx (i : Fin (k+2)) : (r i).val < p := ZMod.val_lt _
    simp [hx]
  have hd (y : ℕ) : X^(fiber y).card ∣ (poly (p := p) k s z).comp (X+C (y: ZMod p)) := by
    rw [hf, Polynomial.prod_comp]
    have hh : X^(fiber y).card =
        ∏ i ∈ fiber y, (X-C (r i)).comp (X+C (y: ZMod p)) := by
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      have hy := (mem_filter.mp hi).2
      rw [sub_comp, X_comp, C_comp, ← hy, ZMod.natCast_zmod_val, add_sub_cancel_right]
    rw [hh]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  apply (not_le_of_gt hlt)
  calc
    _ = ∑ y ∈ range p, (fiber y).card := he.symm
    _ ≤ _ := sum_le_sum (fun y _ => bound_ok (last_ok (p := p) s z y k hk)
      ((card_le_univ _).trans (by simp)) (hd y))

end Baur.Census

namespace Baur.Spectrum
open Polynomial Finset PCIntegral Census

theorem force_by_check {k p : ℕ} [NeZero p] (S : Spectrum (k+2)) (hk : k < p)
    (cert : check p k = true) : p ∣ S.t := by
  let s := (-(S.t: ZMod p)).val
  let z := (-(S.b: ZMod p)).val
  have hs : (s: ZMod p) = -(S.t: ZMod p) := ZMod.natCast_zmod_val _
  have hz : (z: ZMod p) = -(S.b: ZMod p) := ZMod.natCast_zmod_val _
  have hfac : poly (p := p) k s z = ∏ i, (X-C (S.x i : ZMod p)) := by
    rw [← map_perturb S.x S.fac (ZMod p), poly, hs, hz, perturb_eq,
      show k+2-1=k+1 by omega, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [add_sub_cancel]
    simp only [map_neg,sub_eq_add_neg,neg_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  by_contra h
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0,Nat.cast_zero] at hs
    exact h (neg_eq_zero.mp hs.symm))
  exact exclude hk hs0 (ZMod.val_lt _) (ZMod.val_lt _) cert (fun i => S.x i) hfac

end Baur.Spectrum


/-! The 19 independent checks are small finite kernel reductions.
Each covers a single degree, allowing the reducer to release its table
before moving to the next degree. -/

namespace Baur.Census

section

set_option maxHeartbeats 3000000 in
private theorem c4 : check 23 4 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c5 : check 23 5 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c6 : check 23 6 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c7 : check 23 7 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c8 : check 23 8 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c9 : check 23 9 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c10 : check 23 10 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c11 : check 31 11 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c12 : check 31 12 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c13 : check 31 13 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c14 : check 31 14 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c15 : check 31 15 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c16 : check 31 16 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c17 : check 31 17 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c18 : check 31 18 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c19 : check 31 19 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c20 : check 31 20 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c21 : check 31 21 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem c22 : check 31 22 = true := by decide +kernel
end

theorem small {k : ℕ} (lo : 4 ≤ k) (hi : k ≤ 10) : check 23 k = true := by
  interval_cases k
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10

theorem middle {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 22) : check 31 k = true := by
  interval_cases k
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22

end Baur.Census

theorem Baur.Spectrum.twenty_three {n : ℕ} (S : Baur.Spectrum n) (lo : 6 ≤ n) (hi : n ≤ 12) :
    23 ∣ S.t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  exact S.force_by_check (by omega) (Baur.Census.small (by omega) (by omega))


theorem Baur.Spectrum.thirty_one {n : ℕ} (S : Baur.Spectrum n) (lo : 13 ≤ n) (hi : n ≤ 24) :
    31 ∣ S.t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  exact S.force_by_check (by omega) (Baur.Census.middle (by omega) (by omega))


/-! Two primes permit the ordinary four-exception imbalance estimate in
every intermediate degree, even allowing equality in both spectral
bounds. This bypasses the endpoint issue in degree sixteen. -/

namespace Baur.Spectrum

theorem paired {n : ℕ} (S : Spectrum n) : Paired S.x S.t := by
  refine ⟨⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩, ?_, S.pair⟩
  rintro ⟨a,rfl⟩ i h
  change i.rev = i at h
  have he := congrArg Fin.val h
  rw [Fin.val_rev] at he
  omega

theorem no_middle {n : ℕ} (S : Spectrum n) (lo : 9 ≤ n) (hi : n ≤ 24) : False := by
  have h : ∃ p : ℕ, p.Prime ∧ p ∣ S.t ∧
      (p = 23 ∧ n ≤ 12 ∨ p = 31 ∧ 13 ≤ n) := by
    by_cases h : n ≤ 12
    · exact ⟨23, by decide, S.twenty_three (by omega) h, Or.inl ⟨rfl,h⟩⟩
    · exact ⟨31, by decide, S.thirty_one (by omega) hi, Or.inr ⟨rfl,by omega⟩⟩
  obtain ⟨p, hp, hd, hcases⟩ := h
  refine perturb_obstruction (k := 4) (by omega) (by omega) S.ht S.x S.fac hp (by omega)
    hd (by omega) ?_ ?_ ?_ S.paired
  · rcases hcases with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num <;> omega
  · rcases hcases with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  · exact fun _ he hd' _ ha => free_slot hp (by omega) (by omega) he hd' S.x S.fac ha

end Baur.Spectrum


/-! The two slots nearest the terminal factor. We need one more
base-23 digit of selected roots. The elementary lifting argument uses
only the product of the other factors modulo 23. -/

noncomputable section
namespace Baur.Spectrum
open Polynomial Finset PCIntegral PCIntegral.Lifting

abbrev F := ZMod 23
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem red_zero (a : ℤ) : (a : F) = 0 ↔ 23 ∣ a := by
  rw [← Int.cast_zero (R := F), ZMod.intCast_eq_intCast_iff, Int.modEq_zero_iff_dvd]
  norm_num

theorem red_eq (a b : ℤ) : (a : F) = b ↔ a ≡ b [ZMOD 23] := by
  simpa using ZMod.intCast_eq_intCast_iff a b 23

private theorem leading_charlier (t : ℤ) {a q : ℕ} (ha : a ≤ q) :
    ∃ w : ℤ, (charlierPoly (-t) q).eval (a:ℤ) =
      (-t)^(q-a)*((q.choose a:ℤ)*a.factorial + t*w) := by
  rw [charlierPoly,eval_finsetSum,
    ← add_sum_erase _ _ (mem_range.mpr (by omega : a < q+1))]
  have hd : (-t)^(q-a+1) ∣
      ∑ j ∈ (range (q+1)).erase a, (C ((-t)^(q-j)*(q.choose j : ℤ)) *
        descPochhammer ℤ j).eval (a:ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    have hne := (mem_erase.mp hj).1
    rw [eval_C_mul,descPochhammer_eval_eq_descFactorial]
    by_cases h : a < j
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨v,hv⟩ := hd
  refine ⟨-v, ?_⟩
  rw [hv,eval_C_mul,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_self,pow_succ]
  ring

variable {n : ℕ} (S : Spectrum n)

/-- First nonzero possible coefficient of the full product at an
integer slot. In particular this also controls a repeated residue. -/
theorem leading {a : ℕ} (hn : 2 ≤ n) (ha : a ≤ n-2) :
    ∃ w : ℤ, (∏ i, ((a:ℤ)-S.x i)) =
      (-(S.t:ℤ))^(n-2-a)*(-S.b*((n-2).choose a:ℤ)*a.factorial + S.t*w) := by
  have hf := congrArg (Polynomial.eval (a:ℤ)) S.fac
  simp only [eval_prod,eval_sub,eval_X,eval_C] at hf
  obtain ⟨u,hu⟩ := leading_charlier S.t (show a ≤ n by omega)
  obtain ⟨v,hv⟩ := leading_charlier S.t ha
  refine ⟨(S.t:ℤ)*((n.choose a:ℤ)*a.factorial + S.t*u)
     - S.b*v + ((n-1:ℕ):ℤ)*(((n-2).choose a:ℤ)*a.factorial + S.t*v), ?_⟩
  rw [← hf,perturb,eval_sub,eval_C_mul,hu,hv,show n-a=n-2-a+2 by omega,pow_add]
  ring

def modulus := (23:ℤ)^(S.t.factorization 23 + 1)

def Lift (i : Fin n) (a s : ℤ) := S.x i ≡ a+s*S.t [ZMOD S.modulus]

theorem prime_dvd_modulus : (23:ℤ) ∣ S.modulus :=
  dvd_pow_self _ (Nat.succ_ne_zero _)

theorem scale_dvd : S.modulus ∣ (S.t:ℤ)*23 := by
  have h : 23^(S.t.factorization 23) ∣ S.t :=
    ((show Nat.Prime 23 by decide).pow_dvd_iff_le_factorization S.ht.ne').mpr le_rfl
  rw [modulus,pow_succ]
  exact mul_dvd_mul (by exact_mod_cast h) dvd_rfl

theorem scale (a : ℤ) : S.modulus ∣ (S.t:ℤ)*a ↔ (a : F) = 0 := by
  rw [red_zero]
  constructor
  · intro hd
    by_contra h
    have hp : Prime (23:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)
    have h' := hp.pow_dvd_of_dvd_mul_right _ h hd
    exact Nat.pow_succ_factorization_not_dvd S.ht.ne' (by decide : Nat.Prime 23)
      (by exact_mod_cast h')
  · intro h
    exact S.scale_dvd.trans (mul_dvd_mul dvd_rfl h)

theorem low {a : ℕ} (hi : n ≤ 8) (ht : 23 ∣ S.t) (ha : a < n-4) :
    ∃ i, S.Lift i a 0 := by
  have hp : Nat.Prime 23 := by decide
  have he := hp.factorization_pos_of_dvd S.ht.ne' ht
  have hd : 23^(S.t.factorization 23) ∣ S.t :=
    (hp.pow_dvd_iff_le_factorization S.ht.ne').mpr le_rfl
  obtain ⟨i,h⟩ := free_slot hp (by decide) (by omega) he hd S.x S.fac ha
  refine ⟨i,?_⟩
  simpa [Lift,modulus] using h

/-- At t = 0 modulo 23, the variable quadratic is the only part
remaining after removing the first n−2 linear factors. -/
theorem residue {k : ℕ} (S : Spectrum (k+2)) (ht : 23 ∣ S.t) :
    ∏ i, (X-C (S.x i:F)) = descPochhammer F k *
      ((X-C (k:F))*(X-C ((k+1:ℕ):F))-C (S.b:F)) := by
  rw [← map_perturb S.x S.fac, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff S.t 23).mpr ht, mul_zero, sub_zero,
    perturb, neg_zero, charlierPoly_zero, charlierPoly_zero, Nat.add_sub_cancel,
    descPochhammer_succ_right, descPochhammer_succ_right, C_eq_natCast, C_eq_natCast]
  ring

private theorem simple (ht : 23 ∣ S.t) (a s c : ℤ) (Q : F[X])
    (hf : (∏ i, (X-C (S.x i:F))) = (X-C (a:F))*Q)
    (hc : ∃ w : ℤ, (∏ i, (a-S.x i)) = (S.t:ℤ)*(c + S.t*w))
    (hn : Q.eval (a:F) ≠ 0) (hs : (c:F)+s*Q.eval (a:F) = 0) :
    ∃ i, S.Lift i a s := by
  have hz := congrArg (Polynomial.eval (a:F)) hf
  simp only [eval_prod,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at hz
  obtain ⟨i,hi,hi'⟩ := Finset.prod_eq_zero_iff.mp hz
  let u := ∏ j ∈ univ.erase i, (a-S.x j)
  have hu : (u:F) = Q.eval (a:F) := by
    rw [← mul_prod_erase _ _ hi, ← sub_eq_zero.mp hi'] at hf
    have hQ := mul_left_cancel₀ (X_sub_C_ne_zero (a:F)) hf
    simp only [← hQ,eval_prod,eval_sub,eval_X,eval_C,u,Int.cast_prod,Int.cast_sub]
  have hp : Prime (23:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)
  have hnu : ¬(23:ℤ) ∣ u := mt (red_zero _).mpr (hu ▸ hn)
  obtain ⟨w,hw⟩ := hc
  rw [← mul_prod_erase _ _ hi] at hw
  change (a-S.x i)*u = _ at hw
  refine ⟨i,Int.modEq_iff_dvd.mpr (hp.pow_dvd_of_dvd_mul_right _ hnu ?_)⟩
  rw [show (a+s*S.t-S.x i)*u = (S.t:ℤ)*(c + S.t*w + s*u) by linear_combination hw]
  apply (S.scale _).mpr
  push_cast
  rw [(ZMod.natCast_eq_zero_iff S.t 23).mpr ht, zero_mul,add_zero,hu]
  exact hs

private theorem fac_ne {a : ℕ} (ha : a ≤ 5) : (a.factorial:F) ≠ 0 := by
  interval_cases a <;> decide

theorem penultimate {a : ℕ} (S : Spectrum (a+4)) (ht : 23 ∣ S.t)
    (ha : a ≤ 4) (hb : (S.b:F) ≠ 6) : ∃ i, S.Lift i a 0 := by
  let Q := descPochhammer F a * (X-C ((a+1:ℕ):F)) *
    ((X-C ((a+2:ℕ):F))*(X-C ((a+3:ℕ):F))-C (S.b:F))
  have hq : Q.eval ((a:ℤ):F) = -(a.factorial:F)*(6-S.b) := by
    rw [Int.cast_natCast]
    simp only [Q,eval_mul,eval_sub,eval_X,eval_C,
      descPochhammer_eval_eq_descFactorial,Nat.descFactorial_self]
    push_cast
    ring
  apply S.simple ht a 0 0 Q
  · rw [S.residue ht, descPochhammer_succ_right, descPochhammer_succ_right,Int.cast_natCast]
    simp only [Q,C_eq_natCast]
    ring
  · obtain ⟨w,hw⟩ := S.leading (by omega) (show a ≤ a+4-2 by omega)
    rw [show a+4-2-a=2 by omega] at hw
    exact ⟨-S.b*((a+4-2).choose a:ℤ)*a.factorial + S.t*w,
      by rw [hw]; ring⟩
  · rw [hq]
    exact mul_ne_zero (neg_ne_zero.mpr (fac_ne (a := a) (by omega))) (sub_ne_zero.mpr (Ne.symm hb))
  · simp

theorem ultimate {a : ℕ} (S : Spectrum (a+3)) (ht : 23 ∣ S.t)
    (ha : a ≤ 5) (hb : (S.b:F) = 6) (s : ℤ) (hs : (2:F)*s=3*(a+1)) :
    ∃ i, S.Lift i a s := by
  let Q := descPochhammer F a *
    ((X-C ((a+1:ℕ):F))*(X-C ((a+2:ℕ):F))-C (S.b:F))
  have hq : Q.eval ((a:ℤ):F) = -(a.factorial:F)*4 := by
    rw [Int.cast_natCast]
    simp only [Q,eval_mul,eval_sub,eval_X,eval_C,
      descPochhammer_eval_eq_descFactorial,Nat.descFactorial_self,hb]
    push_cast
    ring
  apply S.simple ht a s (S.b*((a+1:ℕ):ℤ)*a.factorial) Q
  · rw [S.residue ht,descPochhammer_succ_right,Int.cast_natCast]
    simp only [Q,C_eq_natCast]
    ring
  · obtain ⟨w,hw⟩ := S.leading (by omega) (show a ≤ a+3-2 by omega)
    rw [show a+3-2-a=1 by omega,show a+3-2=a+1 by omega,Nat.choose_succ_self_right] at hw
    exact ⟨-w, by rw [hw]; ring⟩
  · rw [hq]
    exact mul_ne_zero (neg_ne_zero.mpr (fac_ne (a := a) (by omega))) (by decide)
  · rw [hq]
    push_cast
    rw [hb]
    linear_combination -2*(a.factorial:F)*hs

end Baur.Spectrum
end


/-! Opposite positions have centered sums in a short interval.
Consequently the two slopes at opposite positions must add to two.
A set of chosen lifts with incompatible slopes cannot meet its reversal. -/

noncomputable section
namespace Baur.Spectrum
open Finset

variable {n : ℕ} {S : Spectrum n} {i j : Fin n} {a b s r : ℤ}

theorem Lift.red (h : S.Lift i a s) (ht : 23 ∣ S.t) : (S.x i : F) = a := by
  have h' := (red_eq _ _).mpr (Int.ModEq.of_dvd S.prime_dvd_modulus h)
  push_cast at h'
  rwa [(ZMod.natCast_eq_zero_iff S.t 23).mpr ht,mul_zero,add_zero] at h'

theorem Lift.opposite (h : S.Lift i a s) (ht : 23 ∣ S.t) (hn : n ≤ 8)
    (h' : S.Lift i.rev b r) (hab : 0 ≤ a+b) (hab' : a+b ≤ 10) :
    (s:F)+r = 2 := by
  have hm := ((red_eq _ _).mp (h.red ht)).add ((red_eq _ _).mp (h'.red ht))
  have h2 := Int.modEq_iff_dvd.mp hm
  have hb := S.pair i
  have ht' : (23:ℤ) ∣ S.t := by exact_mod_cast ht
  have he : S.x i + S.x i.rev = a+b+2*S.t := by omega
  have hd := Int.modEq_iff_dvd.mp (Int.ModEq.add h h')
  rw [he, show a+s*S.t+(b+r*S.t)-(a+b+2*S.t) = (S.t:ℤ)*(s+r-2) by ring, S.scale] at hd
  push_cast at hd
  exact sub_eq_zero.mp hd

def slot (m u : ℕ) (i : Fin (m+1)) := if i.val < m then i.val else u
def slope (m : ℕ) (s : ℤ) (i : Fin (m+1)) := if i.val < m then (0:ℤ) else s

/-- The first m slots and one selected neighboring slot form a set
disjoint from its reversal. -/
theorem select {m : ℕ} (S : Spectrum (m+4)) (ht : 23 ∣ S.t) (hm : m ≤ 4)
    {u : ℕ} {s : ℤ} (hu : m ≤ u) (hu' : u ≤ m+1)
    (hs : (s:F) ≠ 2) (hs' : (s:F)+s ≠ 2) (hx : ∃ i, S.Lift i u s) :
    ∃ f : Fin (m+1) → Fin (m+4), Function.Injective f ∧
      Disjoint (univ.image f) (univ.image (Fin.rev ∘ f)) ∧
      ∀ i, S.Lift (f i) (slot m u i) (slope m s i) := by
  have he (i : Fin (m+1)) : ∃ j, S.Lift j (slot m u i) (slope m s i) := by
    unfold slot slope
    split_ifs with h
    · exact S.low (by omega) ht (show i.val < m+4-4 by omega)
    · exact hx
  choose f hf using he
  have hb (i : Fin (m+1)) : slot m u i ≤ 5 := by unfold slot; split <;> omega
  refine ⟨f,?_,?_,hf⟩
  · intro i j hij
    have hi := (hf i).red ht
    rw [hij,(hf j).red ht] at hi
    have hd := Int.modEq_iff_dvd.mp ((red_eq _ _).mp hi)
    apply Fin.ext
    unfold slot at hd
    split_ifs at hd <;> omega
  · apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk'
    have h := hf i
    rw [← hj] at h
    have hh := (hf j).opposite ht (by omega) h (by omega) (by have := hb i; have := hb j; omega)
    unfold slope at hh
    split_ifs at hh <;> try simp only [Int.cast_zero,zero_add,add_zero] at hh
    · exact (by decide : (0:F) ≠ 2) hh
    · exact hs hh
    · exact hs hh
    · exact hs' hh

theorem cardinal {m : ℕ} {f : Fin (m+1) → Fin (m+4)} (hi : Function.Injective f)
    (hd : Disjoint (univ.image f) (univ.image (Fin.rev ∘ f))) :
    (univ.image f ∪ univ.image (Fin.rev ∘ f)).card = (m+1)+(m+1) := by
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi,
    card_image_of_injective _ (Fin.rev_injective.comp hi),card_univ,Fintype.card_fin]

theorem no_seven_eight {m : ℕ} (S : Spectrum (m+4)) (lo : 3 ≤ m) (hi : m ≤ 4) :
    False := by
  have ht := S.twenty_three (by omega) (by omega)
  have hx : ∃ (u : ℕ) (s : ℤ), m ≤ u ∧ u ≤ m+1 ∧
      (s:F) ≠ 2 ∧ (s:F)+s ≠ 2 ∧ ∃ i, S.Lift i u s := by
    by_cases hb : (S.b:F) = 6
    · have he : m = 3 ∨ m = 4 := by omega
      rcases he with rfl | rfl
      · exact ⟨4,19,by decide,by decide,by decide,by decide,
          S.ultimate (a := 4) ht (by decide) hb 19 (by decide)⟩
      · exact ⟨5,9,by decide,by decide,by decide,by decide,
          S.ultimate (a := 5) ht (by decide) hb 9 (by decide)⟩
    · exact ⟨m,0,le_rfl,by omega,by decide,by decide,S.penultimate ht hi hb⟩
  obtain ⟨_,_,hu,hu',hs,hs',hx⟩ := hx
  obtain ⟨f,hf,hd,_⟩ := S.select ht hi hu hu' hs hs' hx
  have h := card_le_univ (univ.image f ∪ univ.image (Fin.rev ∘ f))
  rw [cardinal hf hd,Fintype.card_fin] at h
  omega

end Baur.Spectrum
end


/-! In degree six the three chosen positions and their reverses exhaust
the spectrum. Keep the elementary trace alongside the residual cubic. -/

noncomputable section
namespace Baur.Spectrum
open Polynomial Finset PCIntegral.Lifting
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- The fourth through sixth positions in the reordered product are
the reversals of the first through third, respectively. -/
structure Three (S : Spectrum 6) (a s : ℤ) where
  i : Fin 6
  j : Fin 6
  k : Fin 6
  hi : S.Lift i 0 0
  hj : S.Lift j 1 0
  hk : S.Lift k a s
  prod {R : Type} [CommMonoid R] (g : Fin 6 → R) : ∏ z, g z =
    g i*g j*g k * (g i.rev*g j.rev*g k.rev)
  sum (g : Fin 6 → ℤ) : ∑ z, g z =
    g i+g j+g k + (g i.rev+g j.rev+g k.rev)

theorem three (S : Spectrum 6) (ht : 23 ∣ S.t) {a : ℕ} {s : ℤ}
    (ha : 2 ≤ a) (ha' : a ≤ 3) (hs : (s:F) ≠ 2) (hs' : (s:F)+s ≠ 2)
    (hx : ∃ i, S.Lift i a s) : Nonempty (Three S a s) := by
  obtain ⟨f,hf,hd,h⟩ := S.select (m := 2) ht (by decide) ha ha' hs hs' hx
  have hu := eq_univ_of_card _ ((cardinal hf hd).trans (by simp))
  refine ⟨f 0,f 1,f 2,?_,?_,?_,?_,?_⟩
  · simpa [slot,slope] using h 0
  · simpa [slot,slope] using h 1
  · simpa [slot,slope] using h 2
  · intro R _ g
    rw [← hu,prod_union hd,prod_image hf.injOn,prod_image (Fin.rev_injective.comp hf).injOn,
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Function.comp_apply,mul_assoc]
  · intro g
    rw [← hu,sum_union hd,sum_image hf.injOn,sum_image (Fin.rev_injective.comp hf).injOn,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Function.comp_apply,add_assoc]

def partner (S : Spectrum 6) (i : Fin 6) (a : ℤ) :=
  S.x i + S.x i.rev - 2*S.t - a

theorem Lift.partner {S : Spectrum 6} {i : Fin 6} {a s : ℤ} (h : S.Lift i a s) :
    S.Lift i.rev (S.partner i a) (2-s) := by
  apply Int.modEq_iff_dvd.mpr
  rw [Spectrum.partner,show S.x i+S.x i.rev-2*S.t-a+(2-s)*S.t-S.x i.rev =
    S.x i-(a+s*S.t) by ring]
  exact Int.modEq_iff_dvd.mp (Int.ModEq.symm h)

namespace Three
variable {S : Spectrum 6} {a s : ℤ} (H : Three S a s)

def u := S.partner H.i 0
def v := S.partner H.j 1
def w := S.partner H.k a

theorem limits (ha : a = 2 ∨ a = 3) :
    (0 ≤ H.u ∧ H.u ≤ 10) ∧ (-1 ≤ H.v ∧ H.v ≤ 9) ∧
    (-3 ≤ H.w ∧ H.w ≤ 8) ∧ H.u+H.v+H.w = 14-a := by
  have hi := S.pair H.i
  have hj := S.pair H.j
  have hk := S.pair H.k
  have ht := S.total (by decide)
  rw [H.sum] at ht
  norm_num [sum_range_succ,y] at ht
  unfold u v w partner
  omega

theorem cubic (ht : 23 ∣ S.t) (ha : a = 2 ∨ a = 3) :
    (X-C (H.u:F))*(X-C (H.v:F))*(X-C (H.w:F)) =
      (X-C ((5-a:ℤ):F)) * ((X-4)*(X-5)-C (S.b:F)) := by
  have hp := S.residue (k := 4) ht
  rw [H.prod, H.hi.red ht,H.hj.red ht,H.hk.red ht,
      H.hi.partner.red ht,H.hj.partner.red ht,H.hk.partner.red ht] at hp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero ((0:ℤ):F))
    (X_sub_C_ne_zero ((1:ℤ):F))) (X_sub_C_ne_zero (a:F)))
  unfold u v w
  rw [hp, desc_prod]
  rcases ha with rfl | rfl <;> norm_num [prod_range_succ,map_ofNat] <;> ring

theorem has_one (ht : 23 ∣ S.t) (ha : a = 2 ∨ a = 3) (r : ℤ)
    (hr : 2 ≤ r) (hr' : r ≤ 14)
    (h : ((r:F)-((5-a:ℤ):F))*(((r:F)-4)*((r:F)-5)-S.b) = 0) :
    H.u = r ∨ H.v = r ∨ H.w = r := by
  have he := congrArg (Polynomial.eval (r:F)) (H.cubic ht ha)
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_ofNat] at he
  rw [h] at he
  obtain ⟨hu,hv,hw,hs⟩ := H.limits ha
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with (h | h) | h <;> have hd := Int.modEq_iff_dvd.mp ((red_eq _ _).mp h) <;> omega

end Three
end Baur.Spectrum
end


/-! The last degree. For the ordinary three slots a single first-order
identity also settles the repeated residue above three. In the other
case the product at two determines a necessary second-order identity. -/

noncomputable section
namespace Baur.Spectrum
open Polynomial Finset
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

namespace Three
variable {S : Spectrum 6}

private def coeff (u v w : ℤ) :=
  (3-u)*(3-v) + (3-u)*(3-w) + (3-v)*(3-w)

private theorem derivative_three (H : Three S 2 0) (ht : 23 ∣ S.t) :
    (coeff H.u H.v H.w:F) = 2-(S.b:F) := by
  have h := congrArg (fun P : F[X] => (derivative P).eval 3)
    (H.cubic ht (Or.inl rfl))
  simp only [derivative_mul,derivative_sub,derivative_C,derivative_X,derivative_ofNat,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,eval_zero,eval_ofNat] at h
  unfold coeff
  push_cast
  push_cast at h
  linear_combination h

theorem ordinary (H : Three S 2 0) (ht : 23 ∣ S.t) : False := by
  let T := (S.t:ℤ)
  let D := coeff H.u H.v H.w
  let E := 4*((3-H.u)+(3-H.v)+(3-H.w)) - 8*T
  let A := (3-S.x H.i)*(3-S.x H.j)*(3-S.x H.k)
  have hz : (3-H.u)*(3-H.v)*(3-H.w) = 0 := by
    rcases H.has_one ht (Or.inl rfl) 3 (by decide) (by decide) (by norm_num) with h|h|h <;>
      rw [h] <;> ring
  have he :
      (3-S.x H.i.rev)*(3-S.x H.j.rev)*(3-S.x H.k.rev) ≡
      T*(-2*D+T*E) [ZMOD S.modulus] := by
    have h := Int.ModEq.mul (Int.ModEq.mul
      (Int.ModEq.sub_left 3 H.hi.partner) (Int.ModEq.sub_left 3 H.hj.partner))
      (Int.ModEq.sub_left 3 H.hk.partner)
    convert h using 1
    symm
    change (3-(H.u+(2-0)*T))*(3-(H.v+(2-0)*T))*(3-(H.w+(2-0)*T)) = _
    unfold D E coeff
    linear_combination hz
  obtain ⟨w,hw⟩ := S.leading (by decide) (show 3 ≤ 6-2 by decide)
  rw [H.prod] at hw
  norm_num [Nat.choose,Nat.factorial] at hw
  have hd := Int.modEq_iff_dvd.mp (he.mul_left A)
  unfold A at hd
  rw [hw] at hd
  have hscale : S.modulus ∣ T*(A*(-2*D+T*E)+(-S.b*4*6+T*w)) := by
    convert hd using 1
    unfold A T
    ring
  have h := (S.scale _).mp hscale
  unfold A D T at h
  push_cast at h
  rw [derivative_three H ht,H.hi.red ht,H.hj.red ht,H.hk.red ht,(ZMod.natCast_eq_zero_iff S.t 23).mpr ht] at h
  norm_num at h
  have hb : (12:F)*((S.b:F)+2) = 0 := by linear_combination -h
  have hB : (S.b:F) = -2 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hb).resolve_left (by decide))
  have h14 := H.has_one ht (Or.inl rfl) 14 (by decide) (by decide) (by rw [hB]; decide)
  obtain ⟨hu,hv,hww,_⟩ := H.limits (Or.inl rfl)
  omega

/-- Remove the common power of 23 from each of two root differences.
The remaining cofactor of t is invertible in the residue field. -/
private theorem repeated {i j : Fin 6} {s r A B : ℤ}
    (hi : S.Lift i 2 s) (hj : S.Lift j 2 r)
    (h : A*(2-S.x i)*(2-S.x j) = (S.t:ℤ)^2*B) :
    (A:F)*s*r = (B:F) := by
  let d := (23:ℤ)^(S.t.factorization 23)
  have hd : d ≠ 0 := by unfold d; positivity
  have hp : Nat.Prime 23 := by decide
  have hdiv : 23^(S.t.factorization 23) ∣ S.t :=
    (hp.pow_dvd_iff_le_factorization S.ht.ne').mpr le_rfl
  obtain ⟨c,hc⟩ : d ∣ (S.t:ℤ) := by unfold d; exact_mod_cast hdiv
  have hm : S.modulus = d*23 := pow_succ _ _
  have hcu : (c:F) ≠ 0 := by
    intro hz
    have hu : S.modulus ∣ (S.t:ℤ) := by rw [hc,hm]; exact mul_dvd_mul dvd_rfl ((red_zero _).mp hz)
    exact (by decide : ((1:ℤ):F) ≠ 0) ((S.scale 1).mp (by simpa using hu))
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hi
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hj
  rw [hm,hc] at hu hv
  have he : A*(23*u-s*c)*(23*v-r*c) = c^2*B := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [hc,show 2-S.x i=d*(23*u-s*c) by linear_combination hu,
      show 2-S.x j=d*(23*v-r*c) by linear_combination hv] at h
    linear_combination h
  have h' := congrArg (fun z : ℤ => (z:F)) he
  push_cast at h'
  rw [show (23:F) = 0 by decide] at h'
  apply mul_left_cancel₀ (pow_ne_zero 2 hcu)
  linear_combination h'

theorem exceptional (H : Three S 3 6) (ht : 23 ∣ S.t) (hb : (S.b:F) = 6) : False := by
  have h2 := H.has_one ht (Or.inr rfl) 2 (by decide) (by decide) (by norm_num)
  have h7 := H.has_one ht (Or.inr rfl) 7 (by decide) (by decide) (by rw [hb]; decide)
  obtain ⟨hu,hv,hw,hs⟩ := H.limits (Or.inr rfl)
  have hc : H.u = 7 ∧ H.v = 2 ∧ H.w = 2 ∨
            H.u = 2 ∧ H.v = 7 ∧ H.w = 2 ∨
            H.u = 2 ∧ H.v = 2 ∧ H.w = 7 := by omega
  let A := (2-S.x H.i)*(2-S.x H.j)*(2-S.x H.k)
  have ha : (A:F) = -2 := by
    unfold A
    push_cast
    rw [H.hi.red ht,H.hj.red ht,H.hk.red ht]
    norm_num
  obtain ⟨z,hz⟩ := S.leading (by decide) (show 2 ≤ 6-2 by decide)
  rw [H.prod] at hz
  norm_num [Nat.choose,Nat.factorial] at hz
  let B := -(S.b*6*2)+(S.t:ℤ)*z
  have hb' : (B:F) = -72 := by
    unfold B
    push_cast
    rw [hb,(ZMod.natCast_eq_zero_iff S.t 23).mpr ht]
    ring
  have hi : S.Lift H.i.rev H.u 2 := H.hi.partner
  have hj : S.Lift H.j.rev H.v 2 := H.hj.partner
  have hk : S.Lift H.k.rev H.w (-4) := H.hk.partner
  -- The two roots over 2 have slopes (2,−4) or (2,2). The
  -- remaining factors contribute 10, forcing −80 or 40 instead of −72.
  have bad {i : Fin 6} {r : ℤ} (hi7 : (S.x i:F) = ((7:ℤ):F)) (hr : r = -4 ∨ r = 2)
      (h : ((A*(2-S.x i):ℤ):F)*((2:ℤ):F)*r = (B:F)) : False := by
    rw [Int.cast_mul,ha,Int.cast_sub,hi7,hb'] at h
    rcases hr with rfl|rfl <;> revert h <;> decide
  rcases hc with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ <;>
    rw [e] at hi <;> rw [f] at hj <;> rw [g] at hk
  · apply bad (hi.red ht) (Or.inl rfl)
    exact repeated hj hk (by unfold A B; linear_combination hz)
  · apply bad (hj.red ht) (Or.inl rfl)
    exact repeated hi hk (by unfold A B; linear_combination hz)
  · apply bad (hk.red ht) (Or.inr rfl)
    exact repeated hi hj (by unfold A B; linear_combination hz)

end Three

theorem no_six (S : Spectrum 6) : False := by
  have ht := S.twenty_three (by decide) (by decide)
  by_cases hb : (S.b:F) = 6
  · obtain ⟨H⟩ := S.three ht (a := 3) (s := 6) (by decide) (by decide) (by decide)
      (by decide) (S.ultimate ht (by decide) hb 6 (by decide))
    exact H.exceptional ht hb
  · obtain ⟨H⟩ := S.three ht (a := 2) (s := 0) (by decide) (by decide) (by decide)
      (by decide) (S.penultimate ht (by decide) hb)
    exact H.ordinary ht

end Baur.Spectrum
end


/-! Connect integral splitting to the actual spectrum. A last-row and
last-column expansion gives the monic recurrence for arbitrary real
off-diagonal entries, including either choice of each sign. -/

noncomputable section
namespace Baur.Jacobi
open Polynomial Finset PCIntegral

def shifted (n : ℕ) (t : ℝ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  t • (1 : Matrix (Fin n) (Fin n) ℝ) + A n w

theorem hermitian (n : ℕ) (t : ℝ) (w : ℕ → ℝ) : (shifted n t w).IsHermitian :=
  (Matrix.isHermitian_one.smul (show IsSelfAdjoint t by exact star_trivial _)).add (symmetric n w)

variable (t : ℝ) (w : ℕ → ℝ)

private theorem corner (n : ℕ) :
    (shifted (n+1) t w).charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (shifted n t w).charmatrix := by
  ext i j : 1
  simp [shifted,Matrix.charmatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,A]

private theorem lower {n : ℕ} (i j : Fin n) (h : j.val < i.val) :
    (shifted n t w).charmatrix i j =
      if j.val+1 = i.val then -C (w i.val) else 0 := by
  have h' : i ≠ j := by intro he; subst j; omega
  rw [Matrix.charmatrix_apply_ne _ _ _ h']
  simp [shifted,A,h',show i.val+1 ≠ j.val by omega]
  split <;> simp

private theorem upper {n : ℕ} (i j : Fin n) (h : i.val < j.val) :
    (shifted n t w).charmatrix i j =
      if i.val+1 = j.val then -C (w j.val) else 0 := by
  have h' : i ≠ j := by intro he; subst j; omega
  rw [Matrix.charmatrix_apply_ne _ _ _ h']
  simp [shifted,A,h',show j.val+1 ≠ i.val by omega]
  split <;> simp

private theorem sign (n : ℕ) : (-1:ℝ[X])^(n+n) = 1 := by
  rw [← two_mul,pow_mul]
  simp

private theorem off_minor (n : ℕ) :
    ((shifted (n+2) t w).charmatrix.submatrix Fin.castSucc
      (Fin.last n).castSucc.succAbove).det =
        -C (w (n+1)) * (shifted n t w).charpoly := by
  rw [Matrix.det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc,
    sum_eq_zero,zero_add,Fin.succAbove_last,Fin.val_last,sign,one_mul]
  · have he : (Fin.last n).castSucc.succAbove ∘ Fin.castSucc =
        (Fin.castSucc ∘ Fin.castSucc : Fin n → Fin (n+2)) := by
      ext i : 1
      rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp)]
      rfl
    rw [Matrix.submatrix_apply,Fin.succAbove_castSucc_self,upper _ _ _ _ (by simp),
      Matrix.submatrix_submatrix,he,← Matrix.submatrix_submatrix,corner,corner]
    simp [Matrix.charpoly]
  · intro i _
    rw [Matrix.submatrix_apply,Fin.succAbove_castSucc_self,upper _ _ _ _ (by simp)]
    simp [show i.val ≠ n by omega]

theorem recurrence (n : ℕ) : (shifted (n+2) t w).charpoly =
    (X-C t-((n+1:ℕ):ℝ[X])) * (shifted (n+1) t w).charpoly -
      C (w (n+1)^2) * (shifted n t w).charpoly := by
  rw [Matrix.charpoly,Matrix.det_succ_row _ (Fin.last (n+1)),
    Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    sum_eq_zero,zero_add,Fin.succAbove_last,corner,
    Fin.val_castSucc,Fin.val_last,Fin.val_last,sign,one_mul,
    show n+1+n=n+n+1 by omega,pow_succ,sign,one_mul,
    lower _ _ _ _ (by simp),off_minor,Matrix.charmatrix_apply_eq]
  · have he : shifted (n+2) t w (Fin.last (n+1)) (Fin.last (n+1)) = t+((n+1:ℕ):ℝ) := by
      simp [shifted,A]
    rw [he, map_add,map_natCast,map_pow]
    simp only [Fin.val_castSucc,Fin.val_last,ite_true,Matrix.charpoly]
    ring
  · intro i _
    rw [lower _ _ _ _ (by simp)]
    simp [show i.val ≠ n by omega]

private theorem initial (n : ℕ) (hw : ∀ i, 0 < i → i < n → w i ^ 2 = (i:ℝ)*t) :
    (shifted n t w).charpoly = charlierPoly (-t) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.charpoly,Matrix.det_fin_zero,charlierPoly]
  | one =>
    rw [Matrix.charpoly,Matrix.det_fin_one,Matrix.charmatrix_apply_eq,
      charlierPoly_succ _ 0,show charlierPoly (-t) 0 = 1 by simp [charlierPoly]]
    simp [shifted,A,sub_eq_add_neg]
  | more n h₁ h₂ =>
    rw [recurrence,h₂ (fun i hi hi' => hw i hi (by omega)),
      h₁ (fun i hi hi' => hw i hi (by omega)),hw _ (by omega) (by omega),
      charlierPoly_recurrence,map_mul,map_natCast,map_neg]
    ring

/-- Only the final squared weight is free. The signs of the off-diagonal
entries can be chosen independently. -/
theorem charpoly {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hw : ∀ i, 0 < i → i < n-1 → w i ^ 2 = (i:ℝ)*t) (hb : w (n-1)^2 = b) :
    (shifted n t w).charpoly = perturb n (b-((n-1:ℕ):ℝ)*t) t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k+2-1=k+1 by omega] at hw hb ⊢
  rw [recurrence,initial t w _ hw,initial t w _ (fun i hi hi' => hw i hi (by omega)),
      hb,perturb_eq,add_sub_cancel]

theorem integral_charpoly_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    Integral n M.charpoly ↔ ∀ r ∈ spectrum ℝ M, ∃ k : ℤ, r = k := by
  constructor
  · rintro ⟨x,hx⟩ r hr
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,IsRoot.def,hx,eval_prod] at hr
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hr
    rw [eval_sub,eval_X,eval_C] at hi
    exact ⟨x i,sub_eq_zero.mp hi⟩
  · intro hs
    choose x hx using fun i => hs _ (h.eigenvalues_mem_spectrum_real i)
    exact ⟨x, by simpa only [RCLike.ofReal_real_eq_id,id_eq,hx] using h.charpoly_eq⟩

end Baur.Jacobi
end


/-! Real Jacobi matrices with Charlier weights except for one free
positive squared weight b. No restriction on the sign of any root or
on the signs of the matrix entries off the diagonal. -/

noncomputable section
namespace Baur
open Polynomial Finset PCIntegral

/-- Uniform exclusion, in the additive normalization of the last squared weight. -/
theorem free_all {n : ℕ} {t z : ℝ} (hn : 4 ≤ n) (ht : 0 < t)
    (hz : 0 < ((n-1:ℕ):ℝ)*t+z) : ¬Integral n (perturb n z t) := by
  by_cases hl : 25 ≤ n
  · exact free_large hl ht hz
  intro h
  obtain ⟨S⟩ := Spectrum.obtain_of_integral (by omega) ht hz h
  by_cases hm : 9 ≤ n
  · exact S.no_middle hm (by omega)
  interval_cases n
  · exact S.no_four
  · exact S.no_five
  · exact S.no_six
  · exact S.no_seven_eight (m := 3) (by decide) (by decide)
  · exact S.no_seven_eight (m := 4) (by decide) (by decide)

private theorem two_form (b t : ℝ) :
    perturb 2 (b-t) t = X^2-C (2*t+1)*X+C (t*(t+1)-b) := by
  rw [perturb_eq 0, charlierPoly_succ _ 0,
    show charlierPoly (-t) 0 = 1 by simp [charlierPoly]]
  simp [map_ofNat]
  ring

/-- The lower integer eigenvalue and the integral gap in size two. -/
theorem free_two {t b : ℝ} (hb : 0 < b) :
    Integral 2 (perturb 2 (b-t) t) ↔
      ∃ (k : ℤ) (d : ℕ), 2 ≤ d ∧ 2*t+1 = 2*(k:ℝ)+d ∧ 4*b+1 = (d:ℝ)^2 := by
  rw [two_form]
  constructor
  · rintro ⟨r,hr⟩
    rw [Fin.prod_univ_two] at hr
    have h0 := congrArg (Polynomial.eval (0:ℝ)) hr
    have h1 := congrArg (Polynomial.eval (1:ℝ)) hr
    simp at h0 h1
    have hs : 2*t+1 = (r 0:ℝ)+r 1 := by linear_combination h0-h1
    have hd : 4*b+1 = ((r 1:ℝ)-r 0)^2 := by
      linear_combination (2*t+1+(r 0:ℝ)+r 1)*hs - 4*h0
    let d := (r 1-r 0).natAbs
    have he : (d:ℝ)^2 = 4*b+1 := by
      rw [hd,show (d:ℝ)=|(r 1:ℝ)-r 0| by simp [d],sq_abs]
    refine ⟨min (r 0) (r 1),d,?_,?_,he.symm⟩
    · by_contra! h
      have h' : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
      nlinarith [show (0:ℝ) ≤ d by positivity]
    · rw [hs]
      have he' : r 0 + r 1 = 2 * min (r 0) (r 1) + (d:ℤ) := by unfold d; omega
      exact_mod_cast he'
  · rintro ⟨k,d,_,hs,hd⟩
    have hp : t*(t+1)-b = (k:ℝ)*(k+d) := by
      linear_combination (2*t+1+2*(k:ℝ)+d)/4*hs - hd/4
    refine ⟨![k,k+d],?_⟩
    rw [Fin.prod_univ_two,hs,hp]
    simp [map_ofNat]
    ring

/-- Classification of all sizes with a terminal edge. -/
theorem unrestricted {n : ℕ} {t b : ℝ} (hn : 2 ≤ n) (ht : 0 < t) (hb : 0 < b) :
    Integral n (perturb n (b-((n-1:ℕ):ℝ)*t) t) ↔
      (n = 2 ∧ ∃ (k : ℤ) (d : ℕ), 2 ≤ d ∧ 2*t+1 = 2*(k:ℝ)+d ∧ 4*b+1 = (d:ℝ)^2) ∨
      (n = 3 ∧ b = t ∧ ∃ m : ℕ, 0 < m ∧ t = 2*(m:ℝ)*(m+1)) := by
  rcases eq_or_lt_of_le hn with rfl|h
  · simpa using free_two (t := t) hb
  rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl|h'
  · have he : b-2*t = -t ↔ b=t := by constructor <;> intro h <;> linarith
    have h3 := free_three (z := b-2*t) ht (by linarith)
    rw [he] at h3
    simpa using h3
  · have he := free_all (z := b-((n-1:ℕ):ℝ)*t) (by omega : 4 ≤ n) ht (by linarith)
    simp [he,show n ≠ 2 by omega,show n ≠ 3 by omega]

namespace Jacobi

/-- The direct matrix statement. Edge i connects positions i−1 and i
in zero-based indexing. Only w 1 through w (n−1) enter the matrix. -/
theorem spectrum_iff {n : ℕ} {t b : ℝ} {w : ℕ → ℝ}
    (hn : 2 ≤ n) (ht : 0 < t) (hb : 0 < b)
    (hw : ∀ i, 0 < i → i < n-1 → w i ^ 2 = (i:ℝ)*t) (hlast : w (n-1)^2 = b) :
    (∀ r ∈ spectrum ℝ (shifted n t w), ∃ k : ℤ, r = k) ↔
      (n = 2 ∧ ∃ (k : ℤ) (d : ℕ), 2 ≤ d ∧ 2*t+1 = 2*(k:ℝ)+d ∧ 4*b+1 = (d:ℝ)^2) ∨
      (n = 3 ∧ b = t ∧ ∃ m : ℕ, 0 < m ∧ t = 2*(m:ℝ)*(m+1)) := by
  rw [← integral_charpoly_iff (hermitian n t w),charpoly t w hn hw hlast]
  exact unrestricted hn ht hb

/-- For every size at least four the spectrum contains a noninteger. -/
theorem noninteger {n : ℕ} {t : ℝ} {w : ℕ → ℝ} (hn : 4 ≤ n) (ht : 0 < t)
    (hw : ∀ i, 0 < i → i < n-1 → w i ^ 2 = (i:ℝ)*t) (hlast : w (n-1) ≠ 0) :
    ∃ r ∈ spectrum ℝ (shifted n t w), ∀ k : ℤ, r ≠ k := by
  by_contra! h
  have he := (spectrum_iff (by omega : 2 ≤ n) ht (sq_pos_of_ne_zero hlast) hw rfl).mp h
  rcases he with ⟨h,_⟩|⟨h,_⟩ <;> omega

end Jacobi
end Baur
end

theorem Conjectures.PaperProblems.CharlierJacobiTerminalWeight :
  (by
  classical
  exact ∀ (n : ℕ) (t b : ℝ) (w : ℕ → ℝ), 2 ≤ n → 0 < t → 0 < b →
    (∀ i : ℕ, 0 < i → i < n-1 → w i ^ 2 = (i : ℝ)*t) →
    w (n-1)^2 = b →
    let J : Matrix (Fin n) (Fin n) ℝ := t • (1 : Matrix (Fin n) (Fin n) ℝ) +
      Matrix.of fun i j =>
        (if i = j then (i.val : ℝ) else 0) +
        (if j.val + 1 = i.val then w i.val else 0) +
        (if i.val + 1 = j.val then w j.val else 0)
    ((∀ r ∈ spectrum ℝ J, ∃ k : ℤ, r = k) ↔
      (n = 2 ∧ ∃ (k : ℤ) (d : ℕ), 2 ≤ d ∧ 2*t+1 = 2*(k:ℝ)+d ∧ 4*b+1 = (d:ℝ)^2) ∨
      (n = 3 ∧ b = t ∧ ∃ m : ℕ, 0 < m ∧ t = 2*(m:ℝ)*(m+1)))) := by
  intro n t b w hn ht hb hw hl
  exact Baur.Jacobi.spectrum_iff hn ht hb hw hl
