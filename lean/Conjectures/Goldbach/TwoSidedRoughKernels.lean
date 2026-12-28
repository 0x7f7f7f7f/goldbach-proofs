import Mathlib

namespace TwoSidedRoughKernelsAux

inductive Tag : Type
  | t1 | t2a | t2b | t3a | t3b | t4
  deriving DecidableEq

def trip : Tag → ℤ × ℤ × ℤ
  | .t1  => (0, 0, 0)
  | .t2a => (1, 0, 0)
  | .t2b => (0, 2, 0)
  | .t3a => (3, 0, 0)
  | .t3b => (2, 1, 1)
  | .t4  => (4, 0, 6)

def lam : Tag → ℤ
  | .t1  => -1
  | .t2a => 1
  | .t2b => 1
  | .t3a => -1
  | .t3b => -1
  | .t4  => 1

def C' (t : Tag) : ℤ := (trip t).2.2
def D' (t : Tag) : ℤ := 2 - 2 * (trip t).1 - (trip t).2.1 + 3 * C' t
def L' (t : Tag) : ℤ := -1 + 2 * (trip t).1 + (trip t).2.1 - 5 * C' t
def T' (t : Tag) : ℤ := (trip t).1 - 2 * C' t
def V' (t : Tag) : ℤ := if (trip t).1 = 3 then 1 else 0
def F' (t : Tag) : ℤ := if (trip t).1 = 4 then 1 else 0

def K1 (i j : Tag) : ℤ :=
  D' i * L' j + V' i * (4 * L' j - 6 * D' j - 8 * T' j) + F' i * (24 * D' j - 12 * L' j - 48 * C' j)
def K2 (i j : Tag) : ℤ :=
  D' i * L' j + V' i * (4 * L' j - 6 * D' j + 10 * C' j) + F' i * (24 * D' j - 12 * L' j + 36 * T' j)
def K3 (i j : Tag) : ℤ :=
  3 * D' i * D' j + V' i * (24 * D' j - 21 * C' j) + F' i * (-72 * D' j - 54 * T' j)
def K4 (i j : Tag) : ℤ :=
  3 * D' i * D' j + V' i * (24 * D' j + 16 * T' j) + F' i * (-72 * D' j + 72 * C' j)

def J' (i j : Tag) : ℤ := if i = .t1 then lam j else 0
def A' (i j : Tag) : ℤ := if i = .t1 ∧ j = .t1 then 1 else 0

lemma hk1 (i j : Tag) : K1 i j + K1 j i ≤ 2 * (J' i j + J' j i) := by
  cases i <;> cases j <;> decide

lemma hk2 (i j : Tag) : 2 * (J' i j + J' j i) ≤ K2 i j + K2 j i := by
  cases i <;> cases j <;> decide

lemma hk3 (i j : Tag) : K3 i j + K3 j i ≤ 12 * (A' i j + A' j i) := by
  cases i <;> cases j <;> decide

lemma hk4 (i j : Tag) : 12 * (A' i j + A' j i) ≤ K4 i j + K4 j i := by
  cases i <;> cases j <;> decide

lemma minFac_pow_le_prod : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, m ≤ r) → m ^ l.length ≤ l.prod
  | [], _, _ => by simp
  | r :: rs, m, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h r (List.mem_cons_self ..))
      (minFac_pow_le_prod rs m (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma tag_exists {N q : ℕ} (hq1 : 1 < q) (hqN : q < N) (hqm : N < q.minFac ^ 5) :
    ∃ t : Tag,
      (match q.primeFactorsList.map (fun r : ℕ => Real.log (r : ℝ) / Real.log (q : ℝ)) with
        | [_] => (0, 0, 0)
        | [x, _] => if x < 2 / 5 then (1, 0, 0) else (0, 2, 0)
        | [_, _, z] => if z < 2 / 5 then (3, 0, 0) else (2, 1, 1)
        | _ => (4, 0, 6)) = trip t ∧
      (q.Prime ↔ t = .t1) ∧
      ArithmeticFunction.liouville q = lam t := by
  have hq0 : q ≠ 0 := by omega
  have hq_ne1 : q ≠ 1 := by omega
  have hmf2 : 2 ≤ q.minFac := (Nat.minFac_prime hq_ne1).two_le
  have hpow : q.minFac ^ q.primeFactorsList.length ≤ q := by
    calc q.minFac ^ q.primeFactorsList.length
        ≤ q.primeFactorsList.prod := minFac_pow_le_prod _ _ (fun r hr =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le
            (Nat.dvd_of_mem_primeFactorsList hr))
      _ = q := Nat.prod_primeFactorsList hq0
  have hlen_lt : q.primeFactorsList.length < 5 := by
    by_contra h
    push Not at h
    have : q.minFac ^ 5 ≤ q.minFac ^ q.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega) h
    omega
  have hlen_pos : 0 < q.primeFactorsList.length := by
    by_contra h
    have hnil : q.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hprod := Nat.prod_primeFactorsList hq0
    rw [hnil, List.prod_nil] at hprod
    omega
  have hliou : ArithmeticFunction.liouville q = (-1 : ℤ) ^ q.primeFactorsList.length := by
    rw [ArithmeticFunction.liouville_apply, ArithmeticFunction.cardFactors_apply]
    simp [hq0]
  have hprime_iff : q.Prime ↔ q.primeFactorsList.length = 1 := by
    constructor
    · intro hp
      have hall : ∀ r ∈ q.primeFactorsList, r = q := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactorsList hr
        have hrd := Nat.dvd_of_mem_primeFactorsList hr
        exact (hp.eq_one_or_self_of_dvd r hrd).resolve_left hrp.ne_one
      have hpow_eq : q ^ q.primeFactorsList.length = q := by
        have h1 : q.primeFactorsList.prod = q := Nat.prod_primeFactorsList hq0
        have h2 : q.primeFactorsList.prod = q ^ q.primeFactorsList.length := by
          have := List.prod_eq_pow_card q.primeFactorsList q hall
          exact this
        omega
      by_contra hne
      have hge2 : 2 ≤ q.primeFactorsList.length := by omega
      have hq2 : q ^ 2 ≤ q ^ q.primeFactorsList.length := Nat.pow_le_pow_right (by omega) hge2
      have hq1_lt : q < q ^ 2 := by nlinarith only [hq1]
      omega
    · intro h1
      obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp h1
      have hprod : q = r := by
        have := Nat.prod_primeFactorsList hq0
        rw [hr, List.prod_singleton] at this
        exact this.symm
      rw [hprod]
      exact Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
  match hl : q.primeFactorsList with
  | [] => simp [hl] at hlen_pos
  | [a] =>
    refine ⟨.t1, ?_, ?_, ?_⟩
    · simp [trip]
    · simp [hprime_iff, hl]
    · simp [hliou, hl, lam]
  | [a, b] =>
    by_cases hx : Real.log (a : ℝ) / Real.log (q : ℝ) < 2 / 5
    · refine ⟨.t2a, ?_, ?_, ?_⟩
      · simp [hx, trip]
      · simp [hprime_iff, hl]
      · simp [hliou, hl, lam]
    · refine ⟨.t2b, ?_, ?_, ?_⟩
      · simp [hx, trip]
      · simp [hprime_iff, hl]
      · simp [hliou, hl, lam]
  | [a, b, c] =>
    by_cases hz : Real.log (c : ℝ) / Real.log (q : ℝ) < 2 / 5
    · refine ⟨.t3a, ?_, ?_, ?_⟩
      · simp [hz, trip]
      · simp [hprime_iff, hl]
      · simp [hliou, hl, lam]
    · refine ⟨.t3b, ?_, ?_, ?_⟩
      · simp [hz, trip]
      · simp [hprime_iff, hl]
      · simp [hliou, hl, lam]
  | [a, b, c, d] =>
    refine ⟨.t4, ?_, ?_, ?_⟩
    · simp [trip]
    · simp [hprime_iff, hl]
    · simp [hliou, hl, lam]
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hl] at hlen_lt
    omega

end TwoSidedRoughKernelsAux

theorem Conjectures.Goldbach.TwoSidedRoughKernels : (by
  classical
  exact ∀ N : ℕ, 10 ≤ N →
    let S := (Finset.range N).filter fun p => 1 < p ∧ N^1 < p.minFac^5 ∧ N < 3*p ∧
      3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5
    let P := (Finset.range N).filter fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5
    let tab : List ℝ → ℤ × ℤ × ℤ := fun a => match a with
      | [_] => (0,0,0)
      | [x,_] => if x < 2/5 then (1,0,0) else (0,2,0)
      | [_,_,z] => if z < 2/5 then (3,0,0) else (2,1,1)
      | _ => (4,0,6)
    let M := fun q : ℕ => tab (q.primeFactorsList.map fun r : ℕ => Real.log (r:ℝ) / Real.log (q:ℝ))
    let C := fun q => (M q).2.2
    let D := fun q => 2 - 2*(M q).1 - (M q).2.1 + 3*C q
    let L := fun q => -1 + 2*(M q).1 + (M q).2.1 - 5*C q
    let T := fun q => (M q).1 - 2*C q
    let V := fun q => if (M q).1 = 3 then (1:ℤ) else 0
    let F := fun q => if (M q).1 = 4 then (1:ℤ) else 0
    let sum := fun H : ℕ → ℕ → ℤ => ∑ i ∈ S, (H i (N-i) : ℝ)
    let J := ∑ p ∈ P, (ArithmeticFunction.liouville (N-p) : ℝ)
    let A := ((P.filter fun p => (N-p).Prime).card:ℝ)
    (sum (fun i j => D i*L j+V i*(4*L j-6*D j-8*T j)+F i*(24*D j-12*L j-48*C j)) ≤ 2*J) ∧
    (2*J ≤ sum (fun i j => D i*L j+V i*(4*L j-6*D j+10*C j)+F i*(24*D j-12*L j+36*T j))) ∧
    (sum (fun i j => 3*D i*D j+V i*(24*D j-21*C j)+F i*(-72*D j-54*T j)) ≤ 12*A) ∧
    (12*A ≤ sum (fun i j => 3*D i*D j+V i*(24*D j+16*T j)+F i*(-72*D j+72*C j)))) := by
  classical
  intro N hN S P tab M C D L T V F sum J A
  open TwoSidedRoughKernelsAux in
  have hP_eq : P = S.filter (fun p => p.Prime) := by
    ext p
    simp only [P, S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hpN, hp, h1, h2, h3, h4⟩
      have hmf : p.minFac = p := hp.minFac_eq
      have hp4 : 4 ≤ p := by omega
      have hpow : N ^ 1 < p.minFac ^ 5 := by
        rw [hmf, pow_one]
        calc N < 3 * p := h1
          _ < p * p := by nlinarith only [hp4]
          _ ≤ p ^ 5 := by
            have : p ^ 2 ≤ p ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
            simpa [sq] using this
      exact ⟨⟨hpN, hp.one_lt, hpow, h1, h2, h3, h4⟩, hp⟩
    · rintro ⟨⟨hpN, _, _, h1, h2, h3, h4⟩, hp⟩
      exact ⟨hpN, hp, h1, h2, h3, h4⟩
  have hsym : ∀ H : ℕ → ℕ → ℤ,
      ∑ i ∈ S, (H (N - i) i : ℝ) = ∑ i ∈ S, (H i (N - i) : ℝ) := by
    intro H
    refine Finset.sum_bij (fun i _ => N - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range, pow_one] at hi ⊢
      rcases hi with ⟨hiN, h1, h2, h3, h4, h5, h6⟩
      refine ⟨by omega, h5, h6, by omega, by omega, by omega, ?_⟩
      have : N - (N - i) = i := by omega
      rw [this]
      exact h2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      refine ⟨N - j, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_range, pow_one] at hj ⊢
        rcases hj with ⟨hjN, h1, h2, h3, h4, h5, h6⟩
        refine ⟨by omega, h5, h6, by omega, by omega, by omega, ?_⟩
        have : N - (N - j) = j := by omega
        rw [this]
        exact h2
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hj
        omega
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      have : N - (N - i) = i := by omega
      simp [this]
  have hJ_eq : J = ∑ i ∈ S, (if i.Prime then (ArithmeticFunction.liouville (N - i) : ℝ) else 0) := by
    change ∑ p ∈ P, (ArithmeticFunction.liouville (N - p) : ℝ) = _
    rw [hP_eq, Finset.sum_filter]
  have hA_eq : A = ∑ i ∈ S, (if i.Prime ∧ (N - i).Prime then (1 : ℝ) else 0) := by
    change ((P.filter fun p => (N - p).Prime).card : ℝ) = _
    rw [hP_eq, Finset.filter_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  have htag_le : ∀ (H : ℕ → ℕ → ℤ) (G : ℕ → ℕ → ℤ) (K R : Tag → Tag → ℤ) (c : ℤ)
      (hK : ∀ t₁ t₂, K t₁ t₂ + K t₂ t₁ ≤ c * (R t₁ t₂ + R t₂ t₁))
      (hH : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ → H i j = K t₁ t₂)
      (hG : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ →
        (i.Prime ↔ t₁ = .t1) → (j.Prime ↔ t₂ = .t1) →
        ArithmeticFunction.liouville i = lam t₁ → ArithmeticFunction.liouville j = lam t₂ →
        G i j = R t₁ t₂),
      ∑ i ∈ S, (H i (N - i) : ℝ) ≤ (c : ℝ) * ∑ i ∈ S, (G i (N - i) : ℝ) := by
    intro H G K R c hK hH hG
    have hpt : ∀ i ∈ S, (H i (N - i) + H (N - i) i : ℝ) ≤ (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range, pow_one] at hi
      rcases hi with ⟨hiN, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨t₁, ht₁M, ht₁P, ht₁L⟩ := tag_exists h1 hiN h2
      obtain ⟨t₂, ht₂M, ht₂P, ht₂L⟩ := tag_exists h5 (by omega) h6
      have h1 : H i (N - i) = K t₁ t₂ := hH i (N - i) t₁ t₂ ht₁M ht₂M
      have h2 : H (N - i) i = K t₂ t₁ := hH (N - i) i t₂ t₁ ht₂M ht₁M
      have h3 : G i (N - i) = R t₁ t₂ := hG i (N - i) t₁ t₂ ht₁M ht₂M ht₁P ht₂P ht₁L ht₂L
      have h4 : G (N - i) i = R t₂ t₁ := hG (N - i) i t₂ t₁ ht₂M ht₁M ht₂P ht₁P ht₂L ht₁L
      exact_mod_cast (by rw [h1, h2, h3, h4]; exact hK t₁ t₂)
    have hsum_le : ∑ i ∈ S, (H i (N - i) + H (N - i) i : ℝ) ≤
        ∑ i ∈ S, (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) :=
      Finset.sum_le_sum hpt
    have hlhs : ∑ i ∈ S, (H i (N - i) + H (N - i) i : ℝ) = 2 * ∑ i ∈ S, (H i (N - i) : ℝ) := by
      rw [Finset.sum_add_distrib, hsym H]; ring
    have hrhs : ∑ i ∈ S, (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) =
        2 * ((c : ℝ) * ∑ i ∈ S, (G i (N - i) : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hsym G]; ring
    linarith
  have htag_ge : ∀ (H : ℕ → ℕ → ℤ) (G : ℕ → ℕ → ℤ) (K R : Tag → Tag → ℤ) (c : ℤ)
      (hK : ∀ t₁ t₂, c * (R t₁ t₂ + R t₂ t₁) ≤ K t₁ t₂ + K t₂ t₁)
      (hH : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ → H i j = K t₁ t₂)
      (hG : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ →
        (i.Prime ↔ t₁ = .t1) → (j.Prime ↔ t₂ = .t1) →
        ArithmeticFunction.liouville i = lam t₁ → ArithmeticFunction.liouville j = lam t₂ →
        G i j = R t₁ t₂),
      (c : ℝ) * ∑ i ∈ S, (G i (N - i) : ℝ) ≤ ∑ i ∈ S, (H i (N - i) : ℝ) := by
    intro H G K R c hK hH hG
    have hpt : ∀ i ∈ S, (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) ≤ (H i (N - i) + H (N - i) i : ℝ) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range, pow_one] at hi
      rcases hi with ⟨hiN, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨t₁, ht₁M, ht₁P, ht₁L⟩ := tag_exists h1 hiN h2
      obtain ⟨t₂, ht₂M, ht₂P, ht₂L⟩ := tag_exists h5 (by omega) h6
      have h1 : H i (N - i) = K t₁ t₂ := hH i (N - i) t₁ t₂ ht₁M ht₂M
      have h2 : H (N - i) i = K t₂ t₁ := hH (N - i) i t₂ t₁ ht₂M ht₁M
      have h3 : G i (N - i) = R t₁ t₂ := hG i (N - i) t₁ t₂ ht₁M ht₂M ht₁P ht₂P ht₁L ht₂L
      have h4 : G (N - i) i = R t₂ t₁ := hG (N - i) i t₂ t₁ ht₂M ht₁M ht₂P ht₁P ht₂L ht₁L
      exact_mod_cast (by rw [h1, h2, h3, h4]; exact hK t₁ t₂)
    have hsum_le : ∑ i ∈ S, (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) ≤
        ∑ i ∈ S, (H i (N - i) + H (N - i) i : ℝ) :=
      Finset.sum_le_sum hpt
    have hlhs : ∑ i ∈ S, (c : ℝ) * (G i (N - i) + G (N - i) i : ℝ) =
        2 * ((c : ℝ) * ∑ i ∈ S, (G i (N - i) : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hsym G]; ring
    have hrhs : ∑ i ∈ S, (H i (N - i) + H (N - i) i : ℝ) = 2 * ∑ i ∈ S, (H i (N - i) : ℝ) := by
      rw [Finset.sum_add_distrib, hsym H]; ring
    linarith
  have hGJ : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ →
      (i.Prime ↔ t₁ = .t1) → (j.Prime ↔ t₂ = .t1) →
      ArithmeticFunction.liouville i = lam t₁ → ArithmeticFunction.liouville j = lam t₂ →
      (if i.Prime then ArithmeticFunction.liouville j else 0) = J' t₁ t₂ := by
    intro i j t₁ t₂ _ _ hP₁ _ _ hL₂
    simp [J', hP₁, hL₂]
  have hGA : ∀ i j t₁ t₂, M i = trip t₁ → M j = trip t₂ →
      (i.Prime ↔ t₁ = .t1) → (j.Prime ↔ t₂ = .t1) →
      ArithmeticFunction.liouville i = lam t₁ → ArithmeticFunction.liouville j = lam t₂ →
      (if i.Prime ∧ j.Prime then (1 : ℤ) else 0) = A' t₁ t₂ := by
    intro i j t₁ t₂ _ _ hP₁ hP₂ _ _
    simp [A', hP₁, hP₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := htag_le
      (fun i j => D i*L j+V i*(4*L j-6*D j-8*T j)+F i*(24*D j-12*L j-48*C j))
      (fun i j => if i.Prime then ArithmeticFunction.liouville j else 0)
      K1 J' 2 hk1 (fun i j t₁ t₂ h₁ h₂ => by simp [C, D, L, T, V, F, K1, C', D', L', T', V', F', h₁, h₂]) hGJ
    have hR : ∑ i ∈ S, ((if i.Prime then ArithmeticFunction.liouville (N - i) else 0 : ℤ) : ℝ) = J := by
      rw [hJ_eq]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hR] at h
    exact h
  · have h := htag_ge
      (fun i j => D i*L j+V i*(4*L j-6*D j+10*C j)+F i*(24*D j-12*L j+36*T j))
      (fun i j => if i.Prime then ArithmeticFunction.liouville j else 0)
      K2 J' 2 hk2 (fun i j t₁ t₂ h₁ h₂ => by simp [C, D, L, T, V, F, K2, C', D', L', T', V', F', h₁, h₂]) hGJ
    have hR : ∑ i ∈ S, ((if i.Prime then ArithmeticFunction.liouville (N - i) else 0 : ℤ) : ℝ) = J := by
      rw [hJ_eq]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hR] at h
    exact h
  · have h := htag_le
      (fun i j => 3*D i*D j+V i*(24*D j-21*C j)+F i*(-72*D j-54*T j))
      (fun i j => if i.Prime ∧ j.Prime then (1 : ℤ) else 0)
      K3 A' 12 hk3 (fun i j t₁ t₂ h₁ h₂ => by simp [C, D, T, V, F, K3, C', D', T', V', F', h₁, h₂]) hGA
    have hR : ∑ i ∈ S, ((if i.Prime ∧ (N - i).Prime then (1 : ℤ) else 0 : ℤ) : ℝ) = A := by
      rw [hA_eq]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hR] at h
    exact h
  · have h := htag_ge
      (fun i j => 3*D i*D j+V i*(24*D j+16*T j)+F i*(-72*D j+72*C j))
      (fun i j => if i.Prime ∧ j.Prime then (1 : ℤ) else 0)
      K4 A' 12 hk4 (fun i j t₁ t₂ h₁ h₂ => by simp [C, D, T, V, F, K4, C', D', T', V', F', h₁, h₂]) hGA
    have hR : ∑ i ∈ S, ((if i.Prime ∧ (N - i).Prime then (1 : ℤ) else 0 : ℤ) : ℝ) = A := by
      rw [hA_eq]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hR] at h
    exact h
