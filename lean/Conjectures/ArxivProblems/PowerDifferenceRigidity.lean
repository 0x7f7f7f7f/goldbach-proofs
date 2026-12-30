import Mathlib

/-!
Power differences on finite subsets of an arbitrary field.

Motivation: Chen, Goryainov and Hu, arXiv:2410.04024v1, §1, and
Goryainov, Shalaginov and Yip, arXiv:2203.16081v3, §6.
The argument below works on arbitrary field subsets, using Mathlib's
Lagrange nodes and polynomial coefficient identities.
-/

namespace PowerDifferences
open Finset Polynomial Lagrange

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {x y : ι → K} {d : ℕ}

/-- The signed entries of a row of Pascal's triangle. -/
def entry (K : Type*) [Field K] (d j : ℕ) : K := (-1 : K) ^ j * d.choose j

/-- Action on data at arbitrary nodes, allowing weights unrelated to the nodes. -/
noncomputable def act (s : Finset ι) (x w : ι → K) (d : ℕ) : K[X] :=
  ∑ i ∈ s, C (w i) * (C (x i) - X) ^ d

lemma slot_interpolate (hx : Set.InjOn x ↑s) (hs : s.card = d + 1) (v : ι → K) :
    (interpolate s x v).coeff d = ∑ i ∈ s, nodalWeight s x i * v i := by
  rw [interpolate_apply, finsetSum_coeff]
  refine sum_congr rfl fun i hi ↦ ?_
  have hd : (Lagrange.basis s x i).natDegree = d := by
    rw [natDegree_basis hx hi, hs, Nat.add_sub_cancel]
  rw [coeff_C_mul, ← hd, ← leadingCoeff, leadingCoeff_basis hx hi,
    nodalWeight, prod_inv_distrib, mul_comm]

lemma small_degree {P : K[X]} {n : ℕ} (h : P.natDegree < n) : P.degree < (n : WithBot ℕ) := by
  rw [Nat.cast_withBot]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)

lemma top_sum (hx : Set.InjOn x ↑s) (hs : s.card = d + 1) (P : K[X])
    (hP : P.natDegree ≤ d) :
    ∑ i ∈ s, nodalWeight s x i * P.eval (x i) = P.coeff d := by
  rw [← slot_interpolate hx hs, ← eq_interpolate hx]
  exact small_degree (by omega)

omit [DecidableEq ι] in
lemma eval_act (s : Finset ι) (x w : ι → K) (d : ℕ) (z : K) :
    (act s x w d).eval z = ∑ i ∈ s, w i * (x i - z) ^ d := by
  simp only [act, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]

lemma coeff_atom (u : K) {j : ℕ} (hj : j ≤ d) :
    ((C u - X) ^ d).coeff j = entry K d j * u ^ (d - j) := by
  rw [show C u - X = -(X + C (-u)) from by simp [sub_eq_add_neg, add_comm],
    neg_pow, show (-1 : K[X]) = C (-1) from by simp, ← C_pow, coeff_C_mul, coeff_X_add_C_pow, entry, neg_pow]
  have he : (-1 : K)^d * (-1 : K)^(d-j) = (-1 : K)^j := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hj, pow_add]
    rw [mul_assoc, ← mul_pow]
    simp
  linear_combination u ^ (d-j) * (d.choose j : K) * he

omit [DecidableEq ι] in
lemma slot_act (s : Finset ι) (x w : ι → K) {j : ℕ} (hj : j ≤ d) :
    (act s x w d).coeff j = entry K d j * ∑ i ∈ s, w i * (x i) ^ (d - j) := by
  rw [act, finsetSum_coeff, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_atom _ hj, mul_left_comm]

omit [DecidableEq ι] in
lemma act_bound (s : Finset ι) (x w : ι → K) (d : ℕ) :
    (act s x w d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_pow]
    have h : (C (x i) - X).natDegree ≤ 1 :=
      natDegree_sub_le _ _ |>.trans (by simp)
    simpa using Nat.mul_le_mul_left d h)

lemma act_one (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s) (hs : s.card = d + 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d) :
    act s y (nodalWeight s x) d = 1 := by
  apply eq_of_degrees_lt_of_eval_index_eq s hy
  · exact small_degree ((act_bound _ _ _ _).trans_lt (by omega))
  · exact small_degree (by rw [natDegree_one]; omega)
  intro j hj
  rw [eval_act, eval_one]
  let P : K[X] := (X - C (x j)) ^ d
  have hP : P.natDegree = d := by simp [P]
  calc
    _ = ∑ i ∈ s, nodalWeight s x i * P.eval (x i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      simp only [P, eval_pow, eval_sub, eval_X, eval_C, hp i hi j hj]
    _ = P.coeff d := top_sum hx hs P hP.le
    _ = 1 := by
      rw [← hP, coeff_natDegree]
      exact ((monic_X_sub_C _).pow _).leadingCoeff

/-- The coefficients of the difference polynomial determine the weights uniquely. -/
lemma weight_unique (hy : Set.InjOn y ↑s) (hs : s.card = d + 1)
    (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    {w w' : ι → K} (he : act s y w d = act s y w' d) (i : ι) (hi : i ∈ s) :
    w i = w' i := by
  have hm (k : ℕ) (hk : k ≤ d) :
      ∑ j ∈ s, w j * (y j) ^ k = ∑ j ∈ s, w' j * (y j) ^ k := by
    have h := congrArg (fun P : K[X] ↦ P.coeff (d-k)) he
    rw [slot_act _ _ _ (Nat.sub_le d k), slot_act _ _ _ (Nat.sub_le d k),
      Nat.sub_sub_self hk] at h
    exact mul_left_cancel₀ (show entry K d (d-k) ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hb _ (Nat.sub_le _ _))) h
  let P := Lagrange.basis s y i
  have hd : P.natDegree < d + 1 := by simp [P, natDegree_basis hy hi, hs]
  have extract (v : ι → K) :
      ∑ k ∈ range (d+1), P.coeff k * ∑ j ∈ s, v j * (y j)^k = v i := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · simp only [mul_left_comm (P.coeff _) (v i), ← Finset.mul_sum,
        ← eval_eq_sum_range' hd, P, eval_basis_self hy hi, mul_one]
    intro j hj hji
    simp only [mul_left_comm (P.coeff _) (v j), ← Finset.mul_sum,
      ← eval_eq_sum_range' hd, P, eval_basis_of_ne hji.symm hj, mul_zero]
  exact (extract w).symm.trans ((sum_congr rfl fun j hj ↦
    congrArg (P.coeff j * ·) (hm j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).trans (extract w'))

theorem weights_preserved (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : s.card = d + 1) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d) :
    ∀ i ∈ s, nodalWeight s x i = nodalWeight s y i :=
  weight_unique hy hs hb ((act_one hx hy hs hp).trans
    (act_one hy hy hs (fun _ _ _ _ ↦ rfl)).symm)

/-- The action on polynomial data is triangular in the degree filtration. -/
lemma triangular (hx : Set.InjOn x ↑s) (hs : s.card = d + 1)
    (P : K[X]) (hP : P.natDegree ≤ d) :
    let A := act s x (fun i ↦ nodalWeight s x i * P.eval (x i)) d
    A.natDegree ≤ P.natDegree ∧
      A.coeff P.natDegree = entry K d P.natDegree * P.leadingCoeff := by
  let w := fun i ↦ nodalWeight s x i * P.eval (x i)
  have hj {j : ℕ} (h₁ : P.natDegree ≤ j) (h₂ : j ≤ d) :
      (act s x w d).coeff j = entry K d j * P.coeff j := by
    rw [slot_act _ _ _ h₂]
    congr 1
    calc
      _ = ∑ i ∈ s, nodalWeight s x i * (P * X^(d-j)).eval (x i) := by
        simp only [w, eval_mul, eval_pow, eval_X, mul_assoc]
      _ = (P * X^(d-j)).coeff d := top_sum hx hs _ (by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega)
      _ = P.coeff j := by
        simpa only [Nat.add_sub_of_le h₂] using coeff_mul_X_pow P (d-j) j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, hj le_rfl hP⟩
  intro j hj'
  by_cases h : j ≤ d
  · rw [hj hj'.le h, coeff_eq_zero_of_natDegree_lt hj', mul_zero]
  exact coeff_eq_zero_of_natDegree_lt ((act_bound _ _ _ _).trans_lt (not_le.mp h))

theorem degree_test (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s) (hs : s.card = d + 1)
    (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d)
    {F : K[X]} (hv : ∀ i ∈ s, F.eval (x i) = y i) (hk : 0 < F.natDegree)
    (m : ℕ) (hm : m * F.natDegree ≤ d) :
    entry K d (m * F.natDegree) = entry K d m := by
  let v (i : ι) := nodalWeight s x i * (F ^ m).eval (x i)
  let w (i : ι) := nodalWeight s y i * ((X : K[X]) ^ m).eval (y i)
  let P := act s x v d
  let Q := act s y w d
  have hl : m ≤ d := le_trans (Nat.le_mul_of_pos_right m hk) hm
  have hn : (F ^ m).natDegree = m * F.natDegree := natDegree_pow _ _
  obtain ⟨hP, hPc⟩ := triangular hx hs (F ^ m) (hn.le.trans hm)
  obtain ⟨hQ, hQc⟩ := triangular hy hs (X ^ m) (by simpa)
  rw [natDegree_X_pow] at hQ
  rw [natDegree_X_pow, leadingCoeff_X_pow, mul_one] at hQc
  have hqn : Q.natDegree = m := by
    refine hQ.eq_or_lt.resolve_right fun hlt ↦ ?_
    have hz := (coeff_eq_zero_of_natDegree_lt hlt).symm.trans hQc
    exact mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) (hb _ hl) hz.symm
  have he : P = Q.comp F := by
    apply eq_of_degrees_lt_of_eval_index_eq s hx
    · exact small_degree (hP.trans_lt (by omega))
    · exact small_degree (natDegree_comp_le.trans_lt (by rw [hqn]; omega))
    intro j hj
    rw [eval_comp, hv j hj, eval_act, eval_act]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [v, w, eval_pow, eval_X, hv i hi, hp i hi j hj, weights_preserved hx hy hs hb hp i hi]
  have hc : Q.leadingCoeff = entry K d m := by
    rw [leadingCoeff, hqn]
    exact hQc
  change P.coeff (F ^ m).natDegree = _ at hPc
  rw [he, hn, ← hqn, coeff_comp_degree_mul_degree hk.ne', hc, hqn, leadingCoeff_pow] at hPc
  exact mul_right_cancel₀ (pow_ne_zero m (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hk)))
    hPc.symm

lemma same_slope (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hd : 0 < d) (hs : d + 2 ≤ s.card) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d)
    {i j k : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hij : i ≠ j) (hik : i ≠ k) :
    (y i - y j) / (x i - x j) = (y i - y k) / (x i - x k) := by
  have hsub : {i} ⊆ (s.erase j).erase k :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hik, mem_erase.mpr ⟨hij, hi⟩⟩)
  obtain ⟨b, hib, hbs, hbcard⟩ := exists_subsuperset_card_eq hsub
    (show ({i} : Finset ι).card ≤ d from by simpa)
    (by have := pred_card_le_card_erase (s := s.erase j) (a := k)
        rw [card_erase_of_mem hj] at this
        omega)
  have hbi := singleton_subset_iff.mp hib
  have hbt : b ⊆ s := hbs.trans ((erase_subset _ _).trans (erase_subset _ _))
  have h (t : ι) (ht : t ∈ s) (hit : i ≠ t) (htb : t ∉ b) :
      (y i - y t) / (x i - x t) = nodalWeight b y i / nodalWeight b x i := by
    have hx' : x i - x t ≠ 0 := sub_ne_zero.mpr (hx.ne hi ht hit)
    have hy' : y i - y t ≠ 0 := sub_ne_zero.mpr (hy.ne hi ht hit)
    have ll : insert t b ⊆ s := insert_subset ht hbt
    have hw := weights_preserved (hx.mono (coe_subset.mpr ll)) (hy.mono (coe_subset.mpr ll))
      (by rw [card_insert_of_notMem htb, hbcard]) hb
      (fun r hr u hu ↦ hp r (ll hr) u (ll hu)) i (mem_insert_of_mem hbi)
    have hiw := nodalWeight_ne_zero (hx.mono (coe_subset.mpr hbt)) hbi
    have he (v : ι → K) :
        nodalWeight (insert t b) v i = nodalWeight b v i / (v i - v t) := by
      rw [nodalWeight, erase_insert_of_ne hit.symm, prod_insert (mt mem_of_mem_erase htb),
        div_eq_mul_inv, mul_comm, nodalWeight]
    rw [he, he, div_eq_div_iff hx' hy'] at hw
    rw [div_eq_div_iff hx' hiw, mul_comm]
    exact hw
  exact (h j hj hij (fun hjb ↦ (mem_erase.mp (mem_of_mem_erase (hbs hjb))).1 rfl)).trans
    (h k hk hik (fun hkb ↦ (mem_erase.mp (hbs hkb)).1 rfl)).symm

/-- One surplus point forces affinity. Node sets are indexed separately and
one does not assume that the second list permutes the first. -/
theorem affine_of_surplus (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hd : 0 < d) (hs : d + 2 ≤ s.card) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d) :
    ∃ a b : K, a ^ d = 1 ∧ ∀ i ∈ s, y i = a * x i + b := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < s.card by omega)
  let a := (y i - y j) / (x i - x j)
  refine ⟨a, y i - a * x i, ?_, ?_⟩
  · dsimp only [a]
    rw [div_pow, hp i hi j hj, div_self]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hx.ne hi hj hij))
  intro k hk
  by_cases hik : i = k
  · subst k
    ring
  have h : a = (y i - y k) / (x i - x k) := same_slope hx hy hd hs hb hp hi hj hk hij hik
  have h' := (eq_div_iff (sub_ne_zero.mpr (hx.ne hi hk hik))).mp h
  linear_combination h'

/-- Sharp rigidity, including all coefficient tests at the critical size. -/
theorem rigidity (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hd : 0 < d) (hs : d + 1 ≤ s.card) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d) :
    (∃ a b : K, a ^ d = 1 ∧ ∀ i ∈ s, y i = a * x i + b) ∨
    (s.card = d + 1 ∧ ∃ F : K[X], (∀ i ∈ s, F.eval (x i) = y i) ∧
      2 ≤ F.natDegree ∧ F.natDegree < d ∧
      ∀ m : ℕ, 0 < m → m * F.natDegree ≤ d →
        entry K d (m * F.natDegree) = entry K d m) := by
  rcases eq_or_lt_of_le hs with h|h
  · have hcard := h.symm
    let F := interpolate s x y
    have hv : ∀ i ∈ s, F.eval (x i) = y i := fun _ hi ↦ eval_interpolate_at_node y hx hi
    have hdeg : F.natDegree ≤ d := natDegree_le_iff_degree_le.mpr
      (by simpa only [hcard, Nat.add_sub_cancel] using degree_interpolate_le y hx)
    by_cases hk : F.natDegree ≤ 1
    · left
      have hl : ∀ i ∈ s, y i = F.coeff 1 * x i + F.coeff 0 := by
        intro i hi
        rw [← hv i hi, eval_eq_sum_range' (show F.natDegree < 2 by omega)]
        simp [Finset.sum_range_succ, add_comm]
      refine ⟨_, _, ?_, hl⟩
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < s.card by omega)
      have he := hp i hi j hj
      rw [hl i hi, hl j hj, add_sub_add_right_eq_sub, ← mul_sub, mul_pow] at he
      apply mul_right_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr (hx.ne hi hj hij)))
      rwa [one_mul]
    right
    refine ⟨hcard, F, hv, by omega, ?_, fun m _ ↦ degree_test hx hy hcard hb hp hv (by omega) m⟩
    have hX : (X : K[X]).natDegree < d := by rw [natDegree_X]; omega
    have hz : F.coeff d = 0 := by
      rw [show F = interpolate s x y from rfl, slot_interpolate hx hcard]
      calc
        _ = ∑ i ∈ s, nodalWeight s y i * (X : K[X]).eval (y i) := by
          refine sum_congr rfl fun i hi ↦ ?_
          rw [eval_X, weights_preserved hx hy hcard hb hp i hi]
        _ = 0 := (top_sum hy hcard X hX.le).trans (coeff_eq_zero_of_natDegree_lt hX)
    exact lt_of_le_of_ne hdeg (fun he ↦ (leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega))) (by rwa [leadingCoeff, he]))
  exact Or.inl (affine_of_surplus hx hy hd h hb hp)

end PowerDifferences

theorem Conjectures.ArxivProblems.PowerDifferenceRigidity :
  (by
  exact ∀ {K : Type*} [Field K] (d : ℕ), 0 < d →
    (∀ j ≤ d, (d.choose j : K) ≠ 0) →
    ∀ (S : Finset K) (f : K → K), d + 1 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, (f u - f v) ^ d = (u - v) ^ d) →
    let c := fun j : ℕ ↦ (-1 : K) ^ j * (d.choose j : K)
    (∃ a b : K, a ^ d = 1 ∧ ∀ x ∈ S, f x = a * x + b) ∨
    (S.card = d + 1 ∧ ∃ F : Polynomial K, (∀ x ∈ S, F.eval x = f x) ∧
      2 ≤ F.natDegree ∧ F.natDegree < d ∧
      ∀ m : ℕ, 0 < m → m * F.natDegree ≤ d → c (m * F.natDegree) = c m)) := by
  classical
  intro K _ d hd hb S f hs hp
  have hf : Set.InjOn f ↑S := by
    intro u hu v hv huv
    by_contra hne
    exact pow_ne_zero d (sub_ne_zero.mpr hne) (by
      rw [← hp u hu v hv, huv, sub_self, zero_pow hd.ne'])
  exact PowerDifferences.rigidity Function.injective_id.injOn hf hd hs hb hp
