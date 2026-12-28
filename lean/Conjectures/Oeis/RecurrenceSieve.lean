import Mathlib

/-!
# Rare exceptions in squarefree translates of binary recurrences

Context: Z.-W. Sun, OEIS A304331 and A304333 (Fibonacci and Lucas).
Related work for powers of two includes Granville and Soundararajan
(1998), Y.-C. Sun and L. Zhao (arXiv:2609.13894, Theorem 6.2) and
A. R. Towell (doi:10.5281/zenodo.25440462, Theorem 4).
This independent proof handles the recurrence family and covers
whose allowed cardinality grows with the sample. It uses only Mathlib.

A window of indices is obtained from geometric sums and the integral
conic for successive terms. The counting argument charges one new
prime at a time, always using a common index on each residue class.
The last section converts finite bounds to a logarithmic estimate.
-/

namespace ShiftSieve

open Finset

section Windows

/-- A sum of d geometric sequences vanishing at the first d indices
vanishes at every nonnegative index. Repeated roots are allowed. -/
theorem propagation {ι : Type} (s : Finset ι) (a z : ι → ℂ)
    (h : ∀ n < s.card, ∑ i ∈ s, a i * z i ^ n = 0) :
    ∀ n : ℕ, ∑ i ∈ s, a i * z i ^ n = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    have step (n : ℕ) :
        ∑ j ∈ s, a j * (z j - z i) * z j ^ n =
          (∑ j ∈ insert i s, a j * z j ^ (n+1)) -
            z i * (∑ j ∈ insert i s, a j * z j ^ n) := by
      rw [sum_insert hi, sum_insert hi, mul_add, add_sub_add_comm, pow_succ]
      have e : a i * (z i ^ n * z i) - z i * (a i * z i ^ n) = 0 := by ring
      rw [e, zero_add, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    rw [card_insert_of_notMem hi] at h
    have t := ih (fun j => a j * (z j - z i)) fun n hn => by
      rw [step, h _ (by omega), h _ (by omega), mul_zero, sub_zero]
    intro n
    induction n with
    | zero => exact h _ (by omega)
    | succ n hn =>
      have g := t n
      rw [step, hn, mul_zero, sub_zero] at g
      exact g

/-- A test for a set of admissible indices with at most d Fourier terms. -/
def Test (d : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ a z : Fin d → ℂ, ∀ k, P k ↔ (∑ i, a i * z i ^ k) ≠ 0

/-- A family of short tests either covers all indices by zeros or misses
one of the first d^m indices. No condition on the common period. -/
theorem first_window {ι : Type} [Fintype ι] {d : ℕ} (P : ι → ℕ → Prop)
    (ht : ∀ i, Test d (P i)) (hw : ∃ k, ∀ i, P i k) :
    ∃ k < d ^ Fintype.card ι, ∀ i, P i k := by
  classical
  choose a z h using ht
  let A (u : ι → Fin d) := ∏ i, a i (u i)
  let Z (u : ι → Fin d) := ∏ i, z i (u i)
  have good (k : ℕ) : (∀ i, P i k) ↔ (∑ u, A u * Z u ^ k) ≠ 0 := by
    have e : (∏ i, ∑ j, a i j * z i j ^ k) = ∑ u, A u * Z u ^ k := by
      rw [Fintype.prod_sum (κ := fun _ : ι => Fin d)]
      exact sum_congr rfl fun u _ => by
        rw [prod_mul_distrib, prod_pow]
    rw [← e, prod_ne_zero_iff]
    simp only [h, mem_univ, forall_true_left]
  obtain ⟨j, hj⟩ := hw
  by_contra! hf
  apply (good j).mp hj
  apply propagation univ A Z _ j
  intro k hk
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hk
  exact not_not.mp (mt (good k).mpr fun g => (hf k hk).elim fun i hi => hi (g i))

theorem Test.congr {d : ℕ} {P Q : ℕ → Prop} (h : Test d P)
    (e : ∀ k, P k ↔ Q k) : Test d Q := by
  simpa only [show Q = P from funext fun k => propext (e k).symm] using h

theorem Test.always : Test 3 (fun _ => True) := by
  refine ⟨![1,0,0], ![1,1,1], fun k => ?_⟩
  simp [Fin.sum_univ_three]

theorem Test.progression {d : ℕ} {P : ℕ → Prop} (h : Test d P) (b m : ℕ) :
    Test d (fun k => P (b+m*k)) := by
  obtain ⟨a,z,h⟩ := h
  refine ⟨fun i => a i * z i ^ b, fun i => z i ^ m, fun k => ?_⟩
  simp only [h, pow_add, pow_mul, mul_assoc]

/-- Two forbidden residues modulo the same integer cost three terms,
including when the residues coincide. -/
theorem Test.two {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    Test 3 (fun k => ¬ (k ≡ x [MOD m] ∨ k ≡ y [MOD m])) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / m)
  have hw : IsPrimitiveRoot w m := Complex.isPrimitiveRoot_exp m hm.ne'
  have cut (j : ℕ) : w ^ (j % m) = w ^ j := by
    calc
      _ = w ^ (j % m + m * (j / m)) := by rw [pow_add, pow_mul, hw.pow_eq_one, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have e (k z : ℕ) : w ^ k = w ^ z ↔ k ≡ z [MOD m] := by
    rw [← cut k, ← cut z]
    exact ⟨hw.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm), fun h => congrArg (w ^ ·) h⟩
  refine ⟨![w^x * w^y, -(w^x + w^y), 1], ![1,w,w^2], fun k => ?_⟩
  have eq : w^x * w^y + -(w^x + w^y) * w^k + (w^2)^k = (w^k - w^x)*(w^k - w^y) := by
    rw [← pow_mul, mul_comm 2 k, pow_mul]
    ring
  rw [Fin.sum_univ_three]
  change _ ↔ w^x * w^y * (1:ℂ)^k + -(w^x + w^y) * w^k + 1 * (w^2)^k ≠ 0
  rw [one_pow, mul_one, one_mul, eq, ne_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero, e, e]

end Windows

def Avoid (a : ℕ → ℕ) (n : ℕ) (s : Finset ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ s, ¬ n ≡ a k [MOD p^2]

/-- When no complete obstruction exists, some short index escapes. -/
def Window (a : ℕ → ℕ) (r H : ℕ) : Prop :=
  ∀ n (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) → s.card < r →
    (∃ k, Avoid a n s k) → ∃ k < H, Avoid a n s k

/-- A fixed splitting into subsequences accommodates small exceptional
primes and parity. The number of tests does not depend on the primes. -/
theorem window_of_tests {a : ℕ → ℕ} {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (h : ∀ p : ℕ, p.Prime → ∀ n b, Test d (fun j => ¬ n ≡ a (b+m*j) [MOD p^2]))
    (r : ℕ) : Window a r (m*d^r) := by
  intro n s hp hs w
  obtain ⟨k,hk⟩ := w
  let P (p : s) (j : ℕ) := ¬ n ≡ a (k % m + m*j) [MOD p.val^2]
  obtain ⟨j,hj,e⟩ := first_window P (fun p => h p.val (hp _ p.property) n (k % m)) <| by
    refine ⟨k/m, fun p => ?_⟩
    change ¬ n ≡ a (k % m + m*(k/m)) [MOD p.val^2]
    rw [Nat.mod_add_div]
    exact hk _ p.property
  rw [Fintype.card_coe] at hj
  refine ⟨k % m+m*j, ?_, fun p hps => e ⟨p,hps⟩⟩
  have le := Nat.mul_le_mul_left m
    (Nat.le_trans (Nat.succ_le_of_lt hj) (Nat.pow_le_pow_right hd hs.le))
  rw [Nat.mul_succ] at le
  have := Nat.mod_lt k hm
  omega

end ShiftSieve

namespace ShiftSieve

open Finset

theorem square_tail {K : ℕ} (hK : 0 < K)
    (s : Finset ℕ) (hs : ∀ p ∈ s, K < p) :
    (∑ p ∈ s, 1 / (p:ℝ)^2) ≤ 1 / (K:ℝ) := by
  let f := fun j : ℕ => -(1 / ((j:ℝ) - 1))
  let m := s.sup id + K
  have sub : s ⊆ Ico (K+1) (m+1) := by
    intro p hp
    have e : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hs p hp, by unfold m; omega⟩
  calc
    _ ≤ ∑ p ∈ Ico (K+1) (m+1), 1 / (p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ p ∈ Ico (K+1) (m+1), (f (p+1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have g : 1 < (p:ℝ) := by
        have := (mem_Ico.mp hp).1
        exact_mod_cast (show 1 < p by omega)
      have d : 0 < (p:ℝ) - 1 := by linarith
      have h : 0 < (p:ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ = f (m+1) - f (K+1) := sum_Ico_sub f (by unfold m; omega)
    _ ≤ _ := by
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have : 0 ≤ 1 / (m:ℝ) := by positivity
      linarith

def charge (R p : ℕ) : ℝ := if R < p then (R:ℝ) else 1

theorem charge_sum {R : ℕ} (hR : 0 < R) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 2 ≤ p) :
    (∑ p ∈ s, charge R p / (p:ℝ)^2) ≤ 2 := by
  have a := square_tail (K := 1) (by decide) (s.filter (fun p => ¬ R < p))
    (fun p h => hp p (mem_filter.mp h).1)
  have b := square_tail hR (s.filter (R < ·)) (fun p h => (mem_filter.mp h).2)
  have e := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) R)
  rw [mul_sum, mul_one_div, div_self (by positivity : (R:ℝ) ≠ 0)] at e
  rw [Nat.cast_one, div_one] at a
  rw [← sum_filter_add_sum_filter_not s (R < ·)]
  have eq₁ : ∀ p ∈ s.filter (R < ·), charge R p / (p:ℝ)^2 = R * (1 / (p:ℝ)^2) := by
    intro p h
    rw [charge, ite_eq_left (mem_filter.mp h).2, mul_one_div]
  have eq₂ : ∀ p ∈ s.filter (fun p => ¬ R < p), charge R p / (p:ℝ)^2 = 1 / (p:ℝ)^2 := by
    intro p h
    rw [charge, ite_eq_right (mem_filter.mp h).2]
  rw [sum_congr rfl eq₁, sum_congr rfl eq₂]
  linarith

theorem charge_prod {R : ℕ} (hR : 0 < R) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 2 ≤ p) :
    (R:ℝ) ^ (s.card-R) ≤ ∏ p ∈ s, charge R p := by
  have hsub : s.filter (fun p => ¬ R < p) ⊆ Icc 1 R := by
    intro p h
    obtain ⟨h,m⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨le_trans (by decide) (hp p h), le_of_not_gt m⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  have e := card_filter_add_card_filter_not (s := s) (R < ·)
  have k : s.card - R ≤ (s.filter (R < ·)).card := by omega
  rw [← prod_filter_mul_prod_filter_not s (R < ·)]
  have e₁ : ∀ p ∈ s.filter (R < ·), charge R p = (R:ℝ) :=
    fun _ h => ite_eq_left (mem_filter.mp h).2
  have e₂ : ∀ p ∈ s.filter (fun p => ¬ R < p), charge R p = 1 :=
    fun _ h => ite_eq_right (mem_filter.mp h).2
  rw [prod_congr rfl e₁, prod_congr rfl e₂, prod_const, prod_const_one, mul_one]
  exact pow_le_pow_right₀ (by exact_mod_cast hR) k

/-- The count in a single congruence class when the modulus is at most X. -/
theorem one_class (s : Finset ℕ) {X D : ℕ} (hx : ∀ n ∈ s, n ≤ X) (hD : D ≤ X)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD D]) :
    s.card * D ≤ 2 * X := by
  have hc' : s.card ≤ X/D+1 := by
    rw [← card_range (X/D+1)]
    apply card_le_card_of_injOn (fun x => x/D)
    · exact fun x h => mem_range.mpr (Nat.lt_succ_of_le <| Nat.div_le_div_right (hx x h))
    intro x h y g hxy
    change x/D = y/D at hxy
    have e : x % D = y % D := hc x h y g
    calc
      x = x % D + D * (x/D) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [e, hxy, Nat.mod_add_div]
  calc
    _ ≤ (X / D+1)*D := Nat.mul_le_mul_right D hc'
    _ ≤ _ := by rw [Nat.succ_mul]; have := Nat.div_mul_le_self X D; omega

/-- A record of the primes used in a branch of the sieve. -/
def modulus (s : Finset ℕ) := ∏ p ∈ s, p^2

theorem coprime_step {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ s) : (p^2).Coprime (modulus s) := by
  refine Nat.Coprime.symm (Nat.Coprime.prod_left fun q hq => ?_)
  have e : q ≠ p := by rintro rfl; contradiction
  exact (((Nat.coprime_primes (h q hq) hp).mpr e).pow_left 2).pow_right 2

/-- All members of a node see the same tests at the primes already used. -/
theorem same_query {s : Finset ℕ} {a : ℕ → ℕ} {m n k : ℕ}
    (e : m ≡ n [MOD modulus s]) (h : Avoid a n s k) : Avoid a m s k := by
  intro p hp hm
  have d : p^2 ∣ modulus s := dvd_prod_of_mem (fun q => q^2) hp
  exact h p hp ((e.of_dvd d).symm.trans hm)

theorem charge_pos {R : ℕ} (hR : 0 < R) (p : ℕ) : 0 < charge R p := by
  unfold charge
  split <;> positivity

/-- A short adaptive interrogation. At each node one escaping index works
for the entire node. A failure at that index fixes the new residue, so
there is no factor H in the branching cost. -/
theorem probe_tree {a : ℕ → ℕ} {r H R Y X : ℕ} (hR : 0 < R)
    (hY : (Y^2)^r ≤ X) (w : Window a r H) (d : ℕ)
    (A s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ Y)
    (hd : s.card + d = r)
    (hx : ∀ n ∈ A, n ≤ X)
    (hf : ∀ n ∈ A, ∀ k < H, ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ n ≡ a k [MOD p^2])
    (hl : ∀ n ∈ A, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) → t.card < r →
      ∃ k, Avoid a n t k)
    (hc : ∀ m ∈ A, ∀ n ∈ A, m ≡ n [MOD modulus s]) :
    (A.card:ℝ) * modulus s * (R:ℝ)^(r-R) ≤
      2 * (X:ℝ) * 2^d * ∏ p ∈ s, charge R p := by
  classical
  induction d generalizing A s with
  | zero =>
    rw [Nat.add_zero] at hd
    have hm : modulus s ≤ X := by
      calc
        _ ≤ (Y^2)^s.card := prod_le_pow_card s _ _ (fun p hp =>
          Nat.pow_le_pow_left (hs p hp).2 2)
        _ ≤ X := by rwa [hd]
    have hb := one_class A hx hm hc
    have hd' : (A.card:ℝ) * modulus s ≤ 2 * X := by exact_mod_cast hb
    have he := charge_prod hR s (fun p hp => (hs p hp).1.two_le)
    rw [hd] at he
    rw [pow_zero, mul_one]
    exact mul_le_mul hd' he (by positivity) (by positivity)
  | succ d ih =>
    have pos : 0 < ∏ p ∈ s, charge R p := prod_pos (fun p _ => charge_pos hR p)
    rcases A.eq_empty_or_nonempty with rfl | ⟨n,hn⟩
    · rw [card_empty, Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) pos.le
    have ps : ∀ p ∈ s, Nat.Prime p := fun p h => (hs p h).1
    have short : s.card < r := by omega
    obtain ⟨i,hi,miss⟩ := w n s ps short (hl n hn s ps short)
    let U := {p ∈ range (Y+1) | Nat.Prime p ∧ p ∉ s}
    let B (p : ℕ) := A.filter (fun x => x ≡ a i [MOD p^2])
    have cover : A ⊆ U.biUnion B := by
      intro m hm
      obtain ⟨p,hp,hy,hit⟩ := hf m hm i hi
      have hn' : p ∉ s := fun h => same_query (hc m hm n hn) miss p h hit
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega), hp,hn'⟩,
        mem_filter.mpr ⟨hm,hit⟩⟩
    have total : (A.card:ℝ) ≤ ∑ p ∈ U, ((B p).card:ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    let C := 2 * (X:ℝ) * 2^d * ∏ p ∈ s, charge R p
    have hC : 0 ≤ C := mul_nonneg (by positivity) pos.le
    have inner (p : ℕ) (hp : p ∈ U) :
        ((B p).card:ℝ) * modulus s * (R:ℝ)^(r-R) ≤ C * (charge R p / (p:ℝ)^2) := by
      obtain ⟨hpy,hpr,hnp⟩ := mem_filter.mp hp
      have hprev : ∀ m ∈ B p, m ∈ A := fun m hm => (mem_filter.mp hm).1
      have g : ∀ q ∈ insert p s, Nat.Prime q ∧ q ≤ Y := by
        intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact ⟨hpr, Nat.le_of_lt_succ (mem_range.mp hpy)⟩
        exact hs q hq
      have len : (insert p s).card + d = r := by rw [card_insert_of_notMem hnp]; omega
      have coh : ∀ x ∈ B p, ∀ y ∈ B p, x ≡ y [MOD modulus (insert p s)] := by
        intro x hx' y hy'
        rw [modulus, prod_insert hnp]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_step ps hpr hnp)).mp
          ⟨(mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm,
            hc _ (hprev x hx') _ (hprev y hy')⟩
      have e := ih (B p) (insert p s) g len (fun m h => hx _ (hprev m h))
        (fun m h => hf _ (hprev m h)) (fun m h => hl _ (hprev m h)) coh
      have modp : modulus (insert p s) = p^2 * modulus s := prod_insert hnp
      rw [modp, Nat.cast_mul, Nat.cast_pow, prod_insert hnp] at e
      have : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)]
      unfold C
      convert e using 1 <;> ring
    calc
      _ ≤ (∑ p ∈ U, ((B p).card:ℝ)) * modulus s * (R:ℝ)^(r-R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total (by positivity))
          (by positivity)
      _ ≤ C * (∑ p ∈ U, charge R p / (p:ℝ)^2) := by
        rw [sum_mul, sum_mul, mul_sum]
        exact sum_le_sum inner
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left (charge_sum hR U
        (fun p hp => (mem_filter.mp hp).2.1.two_le)) hC
      _ = _ := by unfold C; rw [pow_succ]; ring

/-- The large-square tail counts distinct positive multiples for a
fixed index. No CRT or independence of different indices is required. -/
theorem tail_one {X Y u : ℕ} (hY : 0 < Y) (A : Finset ℕ)
    (hx : ∀ n ∈ A, n ≤ X)
    (h : ∀ n ∈ A, u < n ∧ ∃ p : ℕ, Y < p ∧ p^2 ∣ n-u) :
    (A.card : ℝ) ≤ X / (Y:ℝ) := by
  let U := Ioc Y X
  let B (p : ℕ) := A.filter (fun n => p^2 ∣ n-u)
  have cover : A ⊆ U.biUnion B := by
    intro n hn
    obtain ⟨hu,p,hp,hd⟩ := h n hn
    have k := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) hd
    have hpx : p ≤ X := by
      have := hx _ hn
      nlinarith [Nat.sub_le n u]
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,hpx⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  have inner (p : ℕ) (hp : p ∈ U) :
      ((B p).card:ℝ) ≤ X * (1 / (p:ℝ)^2) := by
    have bound : (B p).card ≤ X/(p^2) := by
      have hc : (Icc 1 (X/(p^2))).card = X/(p^2) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [← hc]
      apply card_le_card_of_injOn (fun n => (n-u)/(p^2))
      · intro n hn
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
        have k := Nat.le_of_dvd (Nat.sub_pos_of_lt (h n h₁).1) h₂
        exact mem_Icc.mpr ⟨Nat.div_pos k (pow_pos (lt_trans hY (mem_Ioc.mp hp).1) _), Nat.div_le_div_right
          ((Nat.sub_le n u).trans (hx n h₁))⟩
      intro n hn m hm e
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨g₁,g₂⟩ := mem_filter.mp hm
      have q : n-u = m-u := by
        rw [← Nat.div_mul_cancel h₂, ← Nat.div_mul_cancel g₂]
        exact congrArg (· * p^2) e
      have := (h n h₁).1
      have := (h m g₁).1
      omega
    have hpy := (mem_Ioc.mp hp).1
    have hp' : 0 < p := by omega
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)]
    exact_mod_cast Nat.mul_le_of_le_div (p^2) _ _ bound
  calc
    _ ≤ ∑ p ∈ U, ((B p).card:ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ p ∈ U, X * (1 / (p:ℝ)^2) := sum_le_sum inner
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (square_tail hY U
        (fun _ h => (mem_Ioc.mp h).1)) (by positivity)

/-- Outside finite covering obstructions the exceptional set of
squarefree translates has an effective superlogarithmic saving.
This finite form is uniform in the sequence, period sizes and shift. -/
theorem squarefree_sieve {a : ℕ → ℕ} {r H R Y X : ℕ}
    (w : Window a r H) (hR : 0 < R) (hy : 0 < Y) (hY : (Y^2)^r ≤ X)
    (A : Finset ℕ) (hx : ∀ n ∈ A, n ≤ X)
    (failure : ∀ n ∈ A, ∀ k < H, a k < n ∧ ¬ Squarefree (n - a k))
    (locality : ∀ n ∈ A, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) → t.card < r →
      ∃ k, Avoid a n t k) :
    (A.card:ℝ) ≤ 2 * (X:ℝ) * 2^r / (R:ℝ)^(r-R) + H * (X / (Y:ℝ)) := by
  classical
  let B (k : ℕ) := A.filter (fun n => ∃ p : ℕ, Y < p ∧ p^2 ∣ n - a k)
  let E := (range H).biUnion B
  have sub : E ⊆ A := by
    intro n h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hk).1
  have small : ∀ n ∈ A \ E, ∀ k < H,
      ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧ n ≡ a k [MOD p^2] := by
    intro n hn k hk
    obtain ⟨h,g⟩ := mem_sdiff.mp hn
    obtain ⟨h₁,h₂⟩ := failure n h k hk
    rw [Nat.squarefree_iff_prime_squarefree] at h₂
    push Not at h₂
    obtain ⟨p,hp,hp'⟩ := h₂
    rw [← sq] at hp'
    have hpy : p ≤ Y := by
      by_contra! e
      exact g (mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_filter.mpr ⟨h,p,e,hp'⟩⟩)
    exact ⟨p,hp,hpy,((Nat.modEq_iff_dvd' h₁.le).mpr hp').symm⟩
  have first : ((A \ E).card:ℝ) ≤ 2 * (X:ℝ) * 2^r / (R:ℝ)^(r-R) := by
    have u := probe_tree hR hY w r (A \ E) ∅ (by simp) (by simp)
      (fun n h => hx n (mem_sdiff.mp h).1) small
      (fun n h => locality n (mem_sdiff.mp h).1)
      (by intros; simp [modulus,Nat.ModEq,Nat.mod_one])
    rw [le_div_iff₀ (by positivity : 0 < (R:ℝ)^(r-R))]
    simpa only [modulus, prod_empty, Nat.cast_one, mul_one] using u
  have last : (E.card:ℝ) ≤ H * (X / (Y:ℝ)) := by
    calc
      _ ≤ ∑ k ∈ range H, ((B k).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range H) (t := B))
      _ ≤ ∑ _k ∈ range H, X / (Y:ℝ) := by
        refine sum_le_sum fun k hk => tail_one (u := a k) hy (B k)
          (fun n h => hx _ (mem_filter.mp h).1) ?_
        intro n h
        obtain ⟨g,j⟩ := mem_filter.mp h
        exact ⟨(failure n g k (mem_range.mp hk)).1,j⟩
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [← card_sdiff_add_card_eq_card sub, Nat.cast_add]
  exact add_le_add first last

end ShiftSieve

namespace ShiftSieve

open Function

theorem orbit_clock {α : Type} [Finite α] {f : α → α} (hf : Injective f) (x : α) :
    ∃ m : ℕ, 0 < m ∧ ∀ i j : ℕ, f^[i] x = f^[j] x ↔ i ≡ j [MOD m] := by
  have h := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  have e := (isPeriodicPt_minimalPeriod f x).iterate_mod_apply
  refine ⟨minimalPeriod f x,h,fun i j => ?_⟩
  rw [← e i, ← e j]
  constructor
  · exact fun g => iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      (show i % minimalPeriod f x < _ from Nat.mod_lt i h)
      (show j % minimalPeriod f x < _ from Nat.mod_lt j h) g
  · exact fun g => congrArg (fun k => f^[k] x) g

def Same (q : ℕ) (x y : ℕ → ℤ) (i j : ℕ) : Prop :=
  x i ≡ x j [ZMOD (q:ℤ)] ∧ y i ≡ y j [ZMOD (q:ℤ)]

def Cycle (x y : ℕ → ℤ) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ m, 0 < m ∧ ∀ i j, Same q x y i j ↔ i ≡ j [MOD m]

/-- The state map of a unimodular second-order recurrence is a
permutation, including modulo a prime square. -/
theorem clock {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ)) (b d : ℕ) :
    Cycle (fun k => (a (b+d*k):ℤ)) (fun k => (a (b+d*k+1):ℤ)) := by
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  let f (p : ZMod q × ZMod q) := (p.2, (A:ZMod q)*p.2 + (B:ZMod q)*p.1)
  have hf : Injective f := by
    have unit : (B : ZMod q) * (B : ZMod q) = 1 := by
      rw [← sq, ← Int.cast_pow, hB, Int.cast_one]
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨rfl,h⟩ := he
    have hh := congrArg ((B:ZMod q) * ·) (add_left_cancel h)
    rw [← mul_assoc, ← mul_assoc, unit, one_mul, one_mul] at hh
    exact Prod.ext hh rfl
  let s (k : ℕ) : ZMod q × ZMod q := (a k,a (k+1))
  have step (k : ℕ) : f (s k) = s (k+1) := by
    have e := congrArg (fun x : ℤ => (x:ZMod q)) (hrec k)
    push_cast at e
    exact Prod.ext rfl e.symm
  have move (k : ℕ) : f^[k] (s b) = s (b+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, step, Nat.add_assoc]
  obtain ⟨m,hm,t⟩ := orbit_clock (hf.iterate d) (s b)
  refine ⟨m,hm,fun i j => ?_⟩
  rw [← t, ← iterate_mul, ← iterate_mul, move, move]
  simp only [Same, s, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, Int.natCast_modEq_iff]

def form (A B x y : ℤ) : ℤ := y^2 - A*x*y - B*x^2

theorem invariant_form {a : ℕ → ℕ} {A B : ℤ}
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ)) (k : ℕ) :
    form A B (a k) (a (k+1)) = (-B)^k * form A B (a 0) (a 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← ih,hrec k]
    unfold form
    ring

theorem even_step {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ)) {d : ℕ} (hd : Even d)
    (b i : ℕ) :
    form A B (a (b+d*i)) (a (b+d*i+1)) = (-B)^b * form A B (a 0) (a 1) := by
  obtain ⟨k,rfl⟩ := hd
  rw [invariant_form hrec, pow_add, ← two_mul, pow_mul, pow_mul,
    neg_sq,hB,one_pow,one_pow,mul_one]

section Conic

variable {A B x y u v p : ℤ}

theorem secant (he : form A B x y = form A B u v) :
    (v-y) * (v+y-A*x) = (u-x) * (A*v+B*(u+x)) := by
  unfold form at he
  linear_combination -he

theorem singular_gradient (hn : ¬ p ∣ 2 * form A B x y) (hs : p ∣ y+y-A*x) :
    ¬ p ∣ A*y+B*(x+x) := by
  intro h
  apply hn
  rw [show 2 * form A B x y = y*(y+y-A*x) - x*(A*y+B*(x+x)) by unfold form; ring]
  exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right h _)

/-- At a ramified vertical fibre of a smooth conic the first coordinate
is fixed to precision p squared on one state modulo p. -/
theorem ramified (hp : Prime p) (he : form A B x y = form A B u v)
    (hn : ¬ p ∣ 2 * form A B x y) (hs : p ∣ y+y-A*x) :
    p^2 ∣ u-x ↔ p ∣ u-x ∧ p ∣ v-y := by
  have e := secant he
  constructor
  · intro h
    have d : p ∣ u-x := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
    refine ⟨d,?_⟩
    have g : p ∣ (v-y)*(v+y-A*x) := by rw [e]; exact dvd_mul_of_dvd_left d _
    rcases hp.dvd_or_dvd g with h' | h'
    · exact h'
    · convert dvd_sub h' hs using 1
      ring
  · rintro ⟨hu,hv⟩
    have hq : p ∣ v+y-A*x := by
      convert dvd_add hv hs using 1
      ring
    have unit : ¬ p ∣ A*v+B*(u+x) := by
      intro h
      apply singular_gradient hn hs
      convert dvd_sub h (dvd_add (dvd_mul_of_dvd_right hv A) (dvd_mul_of_dvd_right hu B)) using 1
      ring
    apply hp.pow_dvd_of_dvd_mul_right 2 unit
    rw [← e, sq]
    exact mul_dvd_mul hv hq

theorem unramified (hp : Prime p) (he : form A B x y = form A B u v)
    (hs : ¬ p ∣ y+y-A*x) (h : p^2 ∣ u-x) :
    p^2 ∣ v-y ∨ p^2 ∣ v+y-A*x := by
  have g : p^2 ∣ (v-y)*(v+y-A*x) := by
    rw [secant he]
    exact dvd_mul_of_dvd_left h _
  by_cases b : p ∣ v-y
  · left
    refine hp.pow_dvd_of_dvd_mul_right 2 (fun w => hs ?_) g
    convert dvd_sub w b using 1
    ring
  exact Or.inr (hp.pow_dvd_of_dvd_mul_left 2 b g)

end Conic

theorem conic_test {x y : ℕ → ℤ} {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hc : Cycle x y)
    (he : ∀ i j, form A B (x i) (y i) = form A B (x j) (y j))
    (hn : ∀ i, ¬ (p:ℤ) ∣ 2 * form A B (x i) (y i))
    (n : ℤ) : Test 3 (fun i => ¬ n ≡ x i [ZMOD ((p^2:ℕ):ℤ)]) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  let hit (i : ℕ) := n ≡ x i [ZMOD ((p^2:ℕ):ℤ)]
  by_cases h : ∃ i, hit i
  · obtain ⟨i,hi⟩ := h
    have eq (j : ℕ) : hit j ↔ (p:ℤ)^2 ∣ x j - x i := by
      rw [← Nat.cast_pow, ← Int.modEq_iff_dvd]
      exact ⟨fun a => Int.ModEq.trans (Int.ModEq.symm hi) a, fun a => hi.trans a⟩
    by_cases g : (p:ℤ) ∣ y i+y i-A*x i
    · obtain ⟨m,hm,e⟩ := hc p hp.pos
      refine (Test.two hm i i).congr fun j => ?_
      change ¬ (_ ∨ _) ↔ ¬ hit j
      have flip : (j ≡ i [MOD m]) ↔ (i ≡ j [MOD m]) := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
      rw [or_self, flip, ← e, eq, ramified pr (he i j) (hn i) g]
      simp only [Same, Int.modEq_iff_dvd]
    obtain ⟨m,hm,e⟩ := hc (p^2) (pow_pos hp.pos _)
    have key (j : ℕ) (h : hit j) (q : ¬ j ≡ i [MOD m]) :
        (p:ℤ)^2 ∣ y j+y i-A*x i := by
      rcases unramified pr (he i j) g ((eq j).mp h) with h'|h'
      · apply (q ((e j i).mp ⟨Int.ModEq.trans (Int.ModEq.symm h) hi, ?_⟩)).elim
        apply Int.ModEq.symm
        rwa [Int.modEq_iff_dvd,Nat.cast_pow]
      exact h'
    have stable (i j : ℕ) (hi : hit i) (g : j ≡ i [MOD m]) : hit j :=
      Int.ModEq.trans hi ((e j i).mpr g).1.symm
    by_cases two : ∃ k, hit k ∧ ¬ k ≡ i [MOD m]
    · obtain ⟨k,hk,hki⟩ := two
      refine (Test.two hm i k).congr fun j => ?_
      change ¬ (_ ∨ _) ↔ ¬ hit j
      apply not_congr
      constructor
      · rintro (g|g)
        · exact stable i j hi g
        exact stable k j hk g
      intro hj
      by_cases hji : j ≡ i [MOD m]
      · exact Or.inl hji
      right
      refine (e j k).mp ⟨Int.ModEq.trans (Int.ModEq.symm hj) hk,?_⟩
      rw [Int.modEq_iff_dvd,Nat.cast_pow]
      convert dvd_sub (key k hk hki) (key j hj hji) using 1
      ring
    refine (Test.two hm i i).congr fun j => ?_
    change ¬ (_ ∨ _) ↔ ¬ hit j
    rw [or_self]
    exact not_congr ⟨stable i j hi, fun h => Classical.byContradiction fun g => two ⟨j,h,g⟩⟩
  refine Test.always.congr fun i => ?_
  exact iff_of_true trivial (fun e => h ⟨i,e⟩)

theorem bounded_period {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ))
    (q : ℕ) (hq : 0 < q) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ d ≤ 2*q^2 ∧
      ∀ b k, a (b+d*k) ≡ a b [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨m,hm,t⟩ := clock hB hrec 0 1 q hq
  simp only [Same, Nat.zero_add, Nat.one_mul, Int.natCast_modEq_iff] at t
  let g : Fin m → ZMod q × ZMod q := fun i => (a i, a (i.val+1))
  have inj : Injective g := by
    intro i j he
    simp only [g, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff] at he
    exact Fin.ext (((t i j).mp he).eq_of_lt_of_lt i.isLt j.isLt)
  have e := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin, Fintype.card_prod, ZMod.card] at e
  refine ⟨m+m,by omega,⟨m,rfl⟩,by rw [sq]; omega,?_⟩
  intro b k
  apply fun h => ((t (b+(m+m)*k) b).mpr h).1
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_add (dvd_refl _) (dvd_refl _)) _

theorem Test.never : Test 3 (fun _ => False) := by
  refine ⟨fun _ => 0,fun _ => 1,fun k => ?_⟩
  simp

theorem split_test {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ))
    {d : ℕ} (hd : Even d)
    (hconst : ∀ b k, a (b+d*k) ≡ a b [MOD (2 * form A B (a 0) (a 1)).natAbs^2])
    (p : ℕ) (hp : p.Prime) (n b : ℕ) :
    Test 3 (fun j => ¬ n ≡ a (b+d*j) [MOD p^2]) := by
  by_cases e : (p:ℤ) ∣ 2 * form A B (a 0) (a 1)
  · have dv : p ∣ (2 * form A B (a 0) (a 1)).natAbs :=
      Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr e)
    have t (k : ℕ) : a (b+d*k) ≡ a b [MOD p^2] :=
      (hconst b k).of_dvd (pow_dvd_pow_of_dvd dv _)
    by_cases g : n ≡ a b [MOD p^2]
    · exact Test.never.congr fun i => iff_of_false (by simp) (not_not.mpr (g.trans (t i).symm))
    exact Test.always.congr fun i => iff_of_true trivial (fun h => g (h.trans (t i)))
  have he (i : ℕ) := even_step hB hrec hd b i
  have hn (i : ℕ) : ¬ (p:ℤ) ∣ 2 * form A B (a (b+d*i)) (a (b+d*i+1)) := by
    rw [he i, mul_left_comm]
    intro h
    apply e
    have t := dvd_mul_of_dvd_right h ((-B)^b)
    rwa [← mul_assoc, ← mul_pow, ← sq, neg_sq, hB, one_pow, one_mul] at t
  have out := conic_test hp (clock hB hrec b d)
    (fun i j => (he i).trans (he j).symm) hn (n:ℤ)
  simpa only [Int.natCast_modEq_iff] using out

/-- No dependence on the periods at the selected primes. Only the
integer invariant of the two initial values enters the window. -/
theorem recurrence_window {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ))
    (hD : form A B (a 0) (a 1) ≠ 0) (r : ℕ) :
    Window a r (2 * (2 * form A B (a 0) (a 1)).natAbs^4 * 3^r) := by
  have pos : 0 < (2 * form A B (a 0) (a 1)).natAbs := by
    rw [Int.natAbs_pos]
    exact mul_ne_zero (by decide) hD
  obtain ⟨d,hd,g,h,e⟩ := bounded_period hB hrec _ (pow_pos pos 2)
  rw [← pow_mul] at h
  intro n s hs hsr z
  obtain ⟨k,hk,y⟩ := window_of_tests hd (by decide : 0 < 3)
    (split_test hB hrec g e) r n s hs hsr z
  exact ⟨k,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ h),y⟩

end ShiftSieve

namespace ShiftSieve

open Function

/-- A nonnegative rational root of a monic quadratic with constant
coefficient a unit can only be one. -/
theorem flat_pair {x y : ℕ} {A B : ℤ} (hB : B^2 = 1)
    (h : form A B x y = 0) : x = y := by
  let g := Nat.gcd x y
  let u := x/g
  let v := y/g
  have xu : u*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have yv : v*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  by_cases hg : g = 0
  · rw [hg,mul_zero] at xu yv
    exact xu.symm.trans yv
  have c : IsCoprime (u:ℤ) (v:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
  have e : form A B u v = 0 := by
    rw [← xu, ← yv, Nat.cast_mul, Nat.cast_mul] at h
    apply (mul_eq_zero.mp (show form A B u v * (g:ℤ)^2 = 0 by
      unfold form at *
      convert h using 1
      ring)).resolve_right
    exact pow_ne_zero _ (by exact_mod_cast hg)
  unfold form at e
  have ud : (u:ℤ) ∣ (v:ℤ)^2 := by
    use A * v + B * u
    linear_combination e
  have vd : (v:ℤ) ∣ (u:ℤ)^2 := by
    use B * ((v:ℤ) - A * u)
    linear_combination -B * e - (u:ℤ)^2 * hB
  have hu := Int.isUnit_iff_natAbs_eq.mp (c.pow_right.isUnit_of_dvd ud)
  have hv := Int.isUnit_iff_natAbs_eq.mp (c.symm.pow_right.isUnit_of_dvd vd)
  rw [Int.natAbs_natCast] at hu hv
  rw [← xu, ← yv, hu, hv]

theorem flat_window {a : ℕ → ℕ} {A B : ℤ} (hB : B^2 = 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ))
    (hz : form A B (a 0) (a 1) = 0) (r : ℕ) : Window a r 1 := by
  have c (k : ℕ) : a k = a 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := invariant_form hrec k
      rw [hz,mul_zero] at e
      exact (flat_pair hB e).symm.trans ih
  rintro n s _ _ ⟨k,h⟩
  refine ⟨0, by decide, fun p hp => ?_⟩
  rw [← c k]
  exact h p hp

/-- Geometric tails can have arbitrary ratio. The third term past
index zero is far enough for every prime dividing that ratio. -/
theorem geometric_test {a : ℕ → ℕ} {A : ℤ}
    (h : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ))
    (p : ℕ) (hp : p.Prime) (n : ℕ) :
    Test 3 (fun j => ¬ n ≡ a (j+3) [MOD p^2]) := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases e : (p:ℤ) ∣ A
  · have zero (j : ℕ) : a (j+3) ≡ 0 [MOD p^2] := by
      rw [Nat.modEq_zero_iff_dvd, ← Int.ofNat_dvd, Nat.cast_pow]
      rw [h (j+1),h j,← mul_assoc,← sq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd e _) _
    by_cases g : n ≡ 0 [MOD p^2]
    · exact Test.never.congr fun j => iff_of_false (by simp) (not_not.mpr
        (g.trans (zero j).symm))
    exact Test.always.congr fun j => iff_of_true trivial (fun f => g (f.trans (zero j)))
  let f (x : ZMod (p^2)) := A*x
  have hf : Injective f := by
    intro x y hxy
    obtain ⟨u,v,t⟩ := (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr e).pow_left
      (m := 2))
    have tz := congrArg (fun z : ℤ => (z:ZMod (p^2))) t
    push_cast at tz
    rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_add] at tz
    change (A:ZMod (p^2))*x = A*y at hxy
    calc
      x = (v:ZMod (p^2)) * (A*x) := by rw [← mul_assoc,tz,one_mul]
      _ = y := by rw [hxy,← mul_assoc,tz,one_mul]
  have move (k : ℕ) : f^[k] (a 3) = (a (k+3) : ZMod (p^2)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have g := congrArg (fun z : ℤ => (z:ZMod (p^2))) (h (k+2))
      push_cast at g
      rw [iterate_succ_apply',ih]
      exact g.symm
  by_cases g : ∃ j, n ≡ a (j+3) [MOD p^2]
  · obtain ⟨j,hj⟩ := g
    obtain ⟨m,hm,eq⟩ := orbit_clock hf (a 3)
    refine (Test.two hm j j).congr fun i => ?_
    rw [or_self, ← eq, move, move, ZMod.natCast_eq_natCast_iff]
    exact not_congr ⟨fun e => hj.trans e.symm,fun e => e.symm.trans hj⟩
  exact Test.always.congr fun i => iff_of_true trivial (fun e => g ⟨i,e⟩)

theorem Window.mono {a : ℕ → ℕ} {r H H' : ℕ} (h : Window a r H) (h' : H ≤ H') :
    Window a r H' := by
  intro n s hp hs e
  obtain ⟨k,hk,g⟩ := h n s hp hs e
  exact ⟨k,lt_of_lt_of_le hk h',g⟩

theorem geometric_window {a : ℕ → ℕ} {A : ℤ}
    (h : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ)) (r : ℕ) :
    Window a r (4*3^r) := by
  rintro n s hp hs ⟨k,hk⟩
  have hpow : 0 < 3^r := by positivity
  by_cases early : k < 3
  · exact ⟨k,by omega,hk⟩
  let P (p : s) (j : ℕ) := ¬ n ≡ a (j+3) [MOD p.val^2]
  obtain ⟨j,hj,e⟩ := first_window P (fun p => geometric_test h _ (hp _ p.property) n) <| by
    refine ⟨k-3,fun p => ?_⟩
    unfold P
    rw [Nat.sub_add_cancel (by omega)]
    exact hk _ p.property
  rw [Fintype.card_coe] at hj
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) hs.le
  exact ⟨j+3,by omega,fun p hps => e ⟨p,hps⟩⟩

theorem uniform_window {a : ℕ → ℕ} {A B : ℤ} (hB : |B| ≤ 1)
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℕ, Window a r (K*3^r) := by
  by_cases z : B = 0
  · subst B
    simp only [zero_mul,add_zero] at hrec
    exact ⟨4,by decide,geometric_window hrec⟩
  have u : B^2 = 1 := by
    have : B = 1 ∨ B = -1 := by have := abs_le.mp hB; omega
    rcases this with rfl|rfl <;> decide
  by_cases e : form A B (a 0) (a 1) = 0
  · exact ⟨1,by decide,fun r => (flat_window u hrec e r).mono (by
      rw [one_mul]; exact Nat.one_le_pow _ _ (by decide))⟩
  have pos : 0 < (2 * form A B (a 0) (a 1)).natAbs :=
    Int.natAbs_pos.mpr (mul_ne_zero (by decide) e)
  exact ⟨_, by positivity, recurrence_window u hrec e⟩

theorem exponential_growth {a : ℕ → ℕ} {A B : ℤ}
    (hrec : ∀ k, (a (k+2):ℤ) = A*(a (k+1):ℤ) + B*(a k:ℤ)) :
    ∃ M : ℕ, ∀ k, a k ≤ 2^(M*(k+1)) := by
  let M := a 0 + a 1 + A.natAbs + B.natAbs
  have big : M ≤ 2^M := Nat.lt_two_pow_self.le
  have start : a 0 ≤ 2^M ∧ a 1 ≤ 2^M := by unfold M at *; omega
  have rate : A.natAbs+B.natAbs ≤ 2^M := by unfold M at *; omega
  have step (k : ℕ) : a (k+2) ≤ A.natAbs*a (k+1) + B.natAbs*a k := by
    have t := Int.natAbs_add_le (A*(a (k+1):ℤ)) (B*(a k:ℤ))
    rw [← hrec k,Int.natAbs_mul,Int.natAbs_mul] at t
    exact t
  have bd (k : ℕ) : a k ≤ 2^(M*(k+1)) ∧ a (k+1) ≤ 2^(M*(k+1)) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [Nat.mul_succ M (k+1),pow_add]
      constructor
      · exact ih.2.trans (Nat.le_mul_of_pos_right _ (by positivity))
      calc
        _ ≤ _ := step k
        _ ≤ A.natAbs * 2^(M*(k+1)) + B.natAbs * 2^(M*(k+1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih.2) (Nat.mul_le_mul_left _ ih.1)
        _ ≤ _ := by rw [← add_mul,mul_comm]; exact Nat.mul_le_mul_left _ rate
  exact ⟨M,fun k => (bd k).1⟩

end ShiftSieve


namespace ShiftSieve

/-- Elementary comparisons used to spread the tests across index,
prime, and sample sizes without analytic asymptotics. -/
theorem sq_three (r : ℕ) : r^2 ≤ 3^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rcases r with _ | _ | r
    · decide
    · decide
    change (r+3)^2 ≤ 3^((r+2)+1)
    change (r+2)^2 ≤ 3^(r+2) at ih
    rw [pow_succ 3]
    exact le_trans (by nlinarith only [Nat.zero_le r, Nat.zero_le (r^2)] : (r+3)^2 ≤ (r+2)^2*3) (Nat.mul_le_mul_right _ ih)

theorem absorb (C r : ℕ) (h : 3*C ≤ r) : C * 3^r ≤ 4^r := by
  have e (k : ℕ) : (3+k)*3^k ≤ 3*4^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.zero_le (k * 3^k)]
  have p := Nat.mul_le_mul_right (3^r) h
  nlinarith [e r,Nat.zero_le (3^r)]

theorem scales (d K M r X : ℕ) (hx : 2^(4^r) ≤ X)
    (hr : 3 * (M*K + 4*(d+2)) ≤ r) :
    let Y := (4^(d+2))^r
    let H := K*3^r
    (Y^2)^r ≤ X ∧ 2^(M*H)*Y ≤ X := by
  let u := 2*(d+2)*r
  have eu : (4^(d+2))^r = 2^u := by
    unfold u
    rw [pow_mul,pow_mul]
    rfl
  have b := absorb _ _ hr
  have sq := sq_three r
  have low : r ≤ 3^r := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans sq
  dsimp only
  rw [eu,← pow_mul,← pow_mul,← pow_add]
  constructor
  · refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hx
    unfold u
    nlinarith [Nat.mul_le_mul_left (4*(d+2)) sq,
      Nat.zero_le (M*K*3^r)]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hx
  unfold u
  nlinarith [Nat.mul_le_mul_left (2*(d+2)) low, Nat.zero_le (d*3^r)]

theorem combined_scale {d r K L : ℕ} (hL : L ≤ 4^(r+1))
    (h : (2 * (4^(d+2))^(4^(d+2)) + K + 1) * 4^d ≤ r) :
    let R := 4^(d+2)
    (2 * 2^r * R^R + K*3^r + 1) * L^d ≤ R^r := by
  let R := 4^(d+2)
  let C := 2 * R^R + K + 1
  have e : 2 * 2^r * R^R + K*3^r + 1 ≤ C * 4^r := by
    unfold C
    have e₂ := Nat.pow_le_pow_left (by decide : 2 ≤ 4) r
    have e₃ := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
    have e₄ : 0 < 4^r := by positivity
    nlinarith [Nat.mul_le_mul_left (R^R) e₂,Nat.mul_le_mul_left K e₃]
  have hc : C * 4^d ≤ 4^r := h.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide) r))
  calc
    _ ≤ C * 4^r * (4^(r+1))^d := Nat.mul_le_mul e (Nat.pow_le_pow_left hL d)
    _ = C * 4^d * 4^r * (4^d)^r := by rw [pow_succ, mul_pow, ← pow_mul, mul_comm r d, pow_mul]; ring
    _ ≤ 4^r * 4^r * (4^d)^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [← mul_pow, ← mul_pow, pow_add]; ring

theorem clear_denominators {C X Z H L r R : ℕ} (hr : 0 < R) (hle : R ≤ r)
    (hc : (C:ℝ) ≤ Z + (2 * (X:ℝ) * 2^r / (R:ℝ)^(r-R) + H * (X / (R:ℝ)^r)))
    (hz : Z * R^r ≤ X) (hs : (2 * 2^r * R^R + H + 1) * L ≤ R^r) :
    C * L ≤ X := by
  have h : C * R^r ≤ (2 * 2^r * R^R + H + 1) * X := by
    have e : (Z:ℝ)*R^r ≤ X := by exact_mod_cast hz
    have u : (0:ℝ) < R := by exact_mod_cast hr
    have a : (2 * (X:ℝ) * 2^r / (R:ℝ)^(r-R)) * R^r =
        2 * (X:ℝ) * 2^r * (R:ℝ)^R := by
      rw [show (R:ℝ)^r = (R:ℝ)^(r-R) * (R:ℝ)^R from
        by rw [← pow_add, Nat.sub_add_cancel hle], ← mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
    have b : (H * ((X:ℝ) / (R:ℝ)^r)) * R^r = H * (X:ℝ) := by
      rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have t := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (R:ℝ)^r)
    rw [add_mul,add_mul,a,b] at t
    have g : (C:ℝ)*R^r ≤ (2 * 2^r * (R:ℝ)^R + H + 1) * X := by linarith only [t,e]
    exact_mod_cast g
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hr r)
  calc
    _ = C * R^r * L := by ring
    _ ≤ _ := Nat.mul_le_mul_right L h
    _ = X * ((2 * 2^r * R^R + H + 1) * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left X hs

theorem log_scales {X N : ℕ} (hN : 2^(4^N) ≤ X) :
    let L := Nat.log 2 X
    let r := Nat.log 4 L
    N ≤ r ∧ 2^(4^r) ≤ X ∧ L ≤ 4^(r+1) := by
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have h : 0 < Nat.log 2 X := lt_of_lt_of_le (by positivity) e
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hN
  refine ⟨Nat.le_log_of_pow_le (by decide : 1 < 4) e,?_,
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _).le⟩
  exact Nat.pow_le_of_le_log hX.ne' (Nat.pow_log_le_self 4 h.ne')

end ShiftSieve

namespace ShiftSieve

open Finset

theorem translate_count {a : ℕ → ℕ} {r H M R X : ℕ}
    (w : Window a r H) (hg : ∀ k, a k ≤ 2^(M*(k+1)))
    (hr : 0 < R) (hY : ((R^r)^2)^r ≤ X)
    (S : Finset ℕ) (hx : ∀ n ∈ S, n ≤ X)
    (hf : ∀ n ∈ S, ∀ i m : ℕ, 0 < m → Squarefree m → n ≠ a i + m)
    (hl : ∀ n ∈ S, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) → t.card < r →
      ∃ j, Avoid a n t j) :
    (S.card : ℝ) ≤ (2^(M*H)+1:ℕ) +
      (2 * (X:ℝ) * 2^r / (R:ℝ)^(r-R) + H * (X / (R:ℝ)^r)) := by
  let Z := 2^(M*H) + 1
  let T := S.filter (fun n => n < Z)
  have ts : T ⊆ S := filter_subset ..
  have small : T.card ≤ Z :=
    card_range Z ▸ (card_le_card (show T ⊆ range Z from
      fun _ h => mem_range.mpr (mem_filter.mp h).2))
  have h : ∀ n ∈ S \ T, ∀ i < H, a i < n ∧ ¬ Squarefree (n-a i) := by
    intro n hn i hi
    obtain ⟨h,g⟩ := mem_sdiff.mp hn
    have ze := Nat.le_of_not_lt <| show ¬ n < Z from fun e => g (mem_filter.mpr ⟨h,e⟩)
    have step := (hg i).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi)))
    have hn' : a i < n := lt_of_lt_of_le (Nat.lt_succ_of_le step) ze
    exact ⟨hn',fun e => hf n h i (n-a i) (by omega) e (by omega)⟩
  have g := squarefree_sieve w hr (pow_pos hr r) hY (S \ T)
    (fun n e => hx _ (mem_sdiff.mp e).1) h (fun n e => hl _ (mem_sdiff.mp e).1)
  rw [Nat.cast_pow] at g
  rw [← card_sdiff_add_card_eq_card ts, Nat.cast_add, add_comm]
  exact add_le_add (by exact_mod_cast small) g

/-- Geometrically bounded growth and exponential covering windows suffice
for savings by every fixed power of the logarithm. -/
theorem sparse_exceptions {a : ℕ → ℕ} {K M : ℕ} (hk : 0 < K)
    (w : ∀ r, Window a r (K*3^r)) (hg : ∀ k, a k ≤ 2^(M*(k+1)))
    (d : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ S : Finset ℕ,
      (∀ n ∈ S, n ≤ X) →
      (∀ n ∈ S, ∀ i m : ℕ, 0 < m → Squarefree m → n ≠ a i + m) →
      (∀ n ∈ S, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
        t.card < Nat.log 4 (Nat.log 2 X) → ∃ j, Avoid a n t j) →
      S.card * (Nat.log 2 X)^d ≤ X := by
  let R := 4^(d+2)
  let N := R + 3*((M+1)*K+4*(d+2)) + (2 * R^R + K + 1) * 4^d
  refine ⟨2^(4^N), ?_⟩
  intro X hX S hx hf hl
  let L := Nat.log 2 X
  let r := Nat.log 4 L
  let H := K*3^r
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨e,low,up⟩ := log_scales hX
  change N ≤ r at e
  unfold N at e
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨hy,hz⟩ := scales d K (M+1) r X low (by omega)
  have bound : (2^(M*H)+1) * R^r ≤ X := by
    have t : 2^(M*H) < 2^((M+1)*H) :=
      Nat.pow_lt_pow_right (by decide) (by rw [Nat.succ_mul]; omega)
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t)).trans hz
  have hcost := combined_scale (K := K) (d := d) up
    (show (2 * R^R + K + 1) * 4^d ≤ r by omega)
  exact clear_denominators hr (by omega : R ≤ r)
    (translate_count (w r) hg hr hy S hx hf hl) bound hcost

/-- A finite set of small cardinality obstructing all indices is the
only way a substantial set of exceptions can persist. -/
theorem binary_recurrence : (by
  classical
  exact
    ∀ (a : ℕ → ℕ) (A B : ℤ), |B| ≤ 1 →
      (∀ k, (a (k+2):ℤ) = A * (a (k+1):ℤ) + B * (a k:ℤ)) →
      ∀ d : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ S : Finset ℕ,
        (∀ n ∈ S, n ≤ X) →
        (∀ n ∈ S, ∀ i m : ℕ, 0 < m → Squarefree m → n ≠ a i + m) →
        (∀ n ∈ S, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
          t.card < Nat.log 4 (Nat.log 2 X) → ∃ j, ∀ p ∈ t, ¬ n ≡ a j [MOD p^2]) →
        S.card * (Nat.log 2 X)^d ≤ X) := by
  intro a A B hB h
  obtain ⟨K,hK,w⟩ := uniform_window hB h
  obtain ⟨M,e⟩ := exponential_growth h
  exact sparse_exceptions hK w e

end ShiftSieve

theorem Conjectures.Oeis.RecurrenceSieve : (by
  classical
  exact
    ∀ (a : ℕ → ℕ) (A B : ℤ), |B| ≤ 1 →
      (∀ k, (a (k+2):ℤ) = A * (a (k+1):ℤ) + B * (a k:ℤ)) →
      ∀ d : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ S : Finset ℕ,
        (∀ n ∈ S, n ≤ X) →
        (∀ n ∈ S, ∀ i m : ℕ, 0 < m → Squarefree m → n ≠ a i + m) →
        (∀ n ∈ S, ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
          t.card < Nat.log 4 (Nat.log 2 X) → ∃ j, ∀ p ∈ t, ¬ n ≡ a j [MOD p^2]) →
        S.card * (Nat.log 2 X)^d ≤ X) :=
  ShiftSieve.binary_recurrence
