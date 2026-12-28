import Mathlib

open Matrix Finset Filter Topology
open scoped Matrix

noncomputable section
namespace TothNextPin

section Network

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Border by a singleton to make a rank-one perturbation linear in one row.
    This works even if the original matrix is singular. -/
private theorem det_line (A : Matrix I I ℝ) (u v : I → ℝ) (t : ℝ) :
    det (A + t • vecMulVec u v) =
      t * det (A + vecMulVec u v) + (1-t) * det A := by
  let F := fun s : ℝ =>
    fromBlocks A (-replicateCol Unit u) (replicateRow Unit (s • v)) (1 : Matrix Unit Unit ℝ)
  let i : I ⊕ Unit := Sum.inr ()
  have hd (s : ℝ) : (F s).det = det (A + s • vecMulVec u v) := by
    unfold F
    rw [det_fromBlocks_one₂₂, Matrix.neg_mul, sub_neg_eq_add, ← vecMulVec_eq, vecMulVec_smul]
  have hr (s : ℝ) : (F 0).updateRow i (F s i) = F s := by
    ext a b
    cases a with
    | inl a => rw [updateRow_ne (by simp [i])]; rfl
    | inr a => cases a; change (F 0).updateRow i _ i b = _; rw [updateRow_self]
  have he : F t i = t • F 1 i + (1-t) • F 0 i := by
    funext j
    cases j <;> simp [F, i, replicateRow]
  have h := congrArg Matrix.det (hr t).symm
  rw [he, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, hr, hr,
      hd, hd, hd, one_smul, zero_smul, add_zero] at h
  exact h

private def pm (g : Equiv.Perm V) : Matrix V V ℝ :=
  fun i j => if g j = i then 1 else 0

omit [Fintype I] [DecidableEq I] in
private theorem mul_pm (D : Matrix I V ℝ) (g : Equiv.Perm V) (i : I) (j : V) :
    (D * pm g) i j = D i (g j) := by
  simp [Matrix.mul_apply, pm]

private theorem pm_mul (g h : Equiv.Perm V) : pm (g*h) = pm g * pm h := by
  ext i j
  rw [mul_pm]
  rfl

omit [Fintype V] in
private theorem pm_swap (g : Equiv.Perm V) (a b : V) (hab : a ≠ b) :
    pm (g * Equiv.swap a b) = pm g +
      vecMulVec (fun i => pm g i b - pm g i a)
        (fun j => (if a = j then (1:ℝ) else 0) - if b = j then 1 else 0) := by
  ext i j
  change (if g (Equiv.swap a b j) = i then (1:ℝ) else 0) = _
  by_cases h : j = a
  · subst j
    simp [pm, vecMulVec_apply, hab.symm]
  by_cases h' : j = b
  · subst j
    simp [pm, vecMulVec_apply, hab]
  simp [pm, vecMulVec_apply, Equiv.swap_apply_of_ne_of_ne h h', Ne.symm h, Ne.symm h']

omit [DecidableEq V] in
private theorem det_mix (A : Matrix I I ℝ) (L : Matrix I V ℝ) (R : Matrix V I ℝ)
    (B : Matrix V V ℝ) (u v : V → ℝ) (t : ℝ) :
    t * det (A + L * (B + vecMulVec u v) * R) + (1-t) * det (A + L * B * R) =
      det (A + L * (t • (B + vecMulVec u v) + (1-t) • B) * R) := by
  have e : t • (B + vecMulVec u v) + (1-t) • B = B + t • vecMulVec u v := by
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [e, Matrix.mul_add, Matrix.add_mul, ← add_assoc, Matrix.mul_add, Matrix.add_mul,
      ← add_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      det_line]

end Network


section Expectation

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {m : ℕ}

private def wt (t : Fin m → ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ j, if ω j then t j else 1 - t j

private def net (g : Fin m → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin m → V) (ω : Fin m → Bool) :=
  ((List.finRange m).map
    (fun j => g j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * l

private def avg (g : Fin m → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin m → V) (t : Fin m → ℝ) : Matrix V V ℝ :=
  ∑ ω, wt t ω • pm (net g l a b ω)

private def mix (g : Equiv.Perm V) (a b : V) (t : ℝ) :=
  t • pm (g * Equiv.swap a b) + (1-t) • pm g

private theorem split_bool {E : Type} [AddCommMonoid E] (f : (Fin (m+1) → Bool) → E) :
    ∑ ω, f ω = ∑ ω : Fin m → Bool, (f (Fin.cons true ω) + f (Fin.cons false ω)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

private theorem wt_cons (t : Fin (m+1) → ℝ) (x : Bool) (ω : Fin m → Bool) :
    wt t (Fin.cons x ω) = (if x then t 0 else 1 - t 0) * wt (t ∘ Fin.succ) ω := by
  unfold wt
  rw [Fin.prod_univ_succ]
  simp

omit [Fintype V] in
private theorem net_cons (g : Fin (m+1) → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin (m+1) → V) (x : Bool) (ω : Fin m → Bool) :
    net g l a b (Fin.cons x ω) =
      (g 0 * (if x then Equiv.swap (a 0) (b 0) else 1)) *
      net (g ∘ Fin.succ) l (a ∘ Fin.succ) (b ∘ Fin.succ) ω := by
  simp [net, List.finRange_succ, Function.comp_def, mul_assoc]

private theorem avg_cons (g : Fin (m+1) → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin (m+1) → V) (t : Fin (m+1) → ℝ) :
    avg g l a b t = mix (g 0) (a 0) (b 0) (t 0) *
      avg (g ∘ Fin.succ) l (a ∘ Fin.succ) (b ∘ Fin.succ) (t ∘ Fin.succ) := by
  unfold avg
  rw [split_bool, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [wt_cons, net_cons, ite_true, Bool.false_eq_true, ite_false, mul_one, pm_mul,
    mix, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, mul_comm (t 0),
    mul_comm (1 - t 0)]

private theorem mass_one (t : Fin m → ℝ) : ∑ ω, wt t ω = 1 := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    rw [split_bool]
    calc
      _ = ∑ ω, wt (t ∘ Fin.succ) ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [wt_cons, ite_true, Bool.false_eq_true, ite_false]
        ring
      _ = 1 := ih _

/-- Eliminate the first coin before taking the expectation over the remaining network. -/
private theorem average_det (g : Fin m → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin m → V) (t : Fin m → ℝ) (hab : ∀ j, a j ≠ b j)
    (X : Matrix I I ℝ) (L : Matrix I V ℝ) (R : Matrix V I ℝ) :
    (∑ ω, wt t ω * det (X + L * pm (net g l a b ω) * R)) =
      det (X + L * avg g l a b t * R) := by
  induction m generalizing L with
  | zero => simp [avg, wt, net]
  | succ m ih =>
    rw [split_bool, avg_cons, ← Matrix.mul_assoc L, ← ih (g ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) (t ∘ Fin.succ) (fun j => hab j.succ)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    let P := pm (net (g ∘ Fin.succ) l (a ∘ Fin.succ) (b ∘ Fin.succ) ω)
    simp only [wt_cons, net_cons, ite_true, Bool.false_eq_true, ite_false, mul_one]
    rw [pm_mul (_ * _) _, pm_mul (g 0) (net _ _ _ _ ω)]
    change t 0 * wt (t ∘ Fin.succ) ω * det (X + L * (pm (g 0 * Equiv.swap (a 0) (b 0)) * P) * R) +
      (1-t 0) * wt (t ∘ Fin.succ) ω * det (X + L * (pm (g 0) * P) * R) =
      wt (t ∘ Fin.succ) ω * det (X + L * mix (g 0) (a 0) (b 0) (t 0) * P * R)
    rw [mul_comm (t 0), mul_comm (1-t 0), mul_assoc, mul_assoc (wt (t ∘ Fin.succ) ω) (1-t 0),
        ← mul_add]
    apply congrArg (wt (t ∘ Fin.succ) ω * ·)
    unfold mix
    rw [pm_swap _ _ _ (hab 0)]
    simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using
      det_mix X L (P * R) (pm (g 0)) (fun i => pm (g 0) i (b 0) - pm (g 0) i (a 0))
        (fun j => (if a 0 = j then (1:ℝ) else 0) - if b 0 = j then 1 else 0) (t 0)

end Expectation


section Consequences

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

private theorem expected_minors (g : Fin m → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin m → V) (t : Fin m → ℝ) (hab : ∀ j, a j ≠ b j)
    (r : ℕ) (f h : Fin r → V) :
    (∑ ω, wt t ω * det (fun i j => pm (net g l a b ω) (f i) (h j))) =
      det (fun i j => avg g l a b t (f i) (h j)) := by
  let L := (1 : Matrix V V ℝ).submatrix f id
  let R := (1 : Matrix V V ℝ).submatrix id h
  have e (P : Matrix V V ℝ) :
      (0 : Matrix (Fin r) (Fin r) ℝ) + L * P * R = P.submatrix f h := by
    ext i j
    simp [L, R, Matrix.mul_apply, Matrix.one_apply]
  have H := average_det g l a b t hab 0 L R
  simp only [e] at H
  exact H

private theorem expected_det (g : Fin m → Equiv.Perm V) (l : Equiv.Perm V)
    (a b : Fin m → V) (t : Fin m → ℝ) (hab : ∀ j, a j ≠ b j)
    (D : Matrix V V ℝ) :
    (∑ ω, wt t ω * det (1 - D * pm (net g l a b ω))) =
      det (1 - D * avg g l a b t) := by
  simpa only [Matrix.mul_one, Matrix.neg_mul, sub_eq_add_neg] using
    average_det g l a b t hab 1 (-D) 1

end Consequences
section Paths

variable {p q : ℕ}

private abbrev Port (p q : ℕ) := Fin p ⊕ Fin q

private def Good (σ : Equiv.Perm (Port p q)) : Prop :=
  ∀ v : Port p q, ∃ k ∈ Finset.range (p+q+1), ∃ i : Fin p, σ^[k] v = Sum.inl i

private def Hits (σ : Equiv.Perm (Port p q)) (v : Port p q) (k : ℕ) : Prop :=
  ∃ i : Fin p, σ^[k] v = Sum.inl i

private def Reaches (σ : Equiv.Perm (Port p q)) (v : Port p q) : Prop :=
  ∃ k, Hits σ v k

private def hit (σ : Equiv.Perm (Port p q)) (j : Fin p) : ℕ :=
  ((List.range (p+q+1)).filter (fun k => decide
    (0 < k ∧ ∃ i : Fin p, σ^[k] (Sum.inl j) = Sum.inl i))).headD (p+q)

private def nextPin (σ : Equiv.Perm (Port p q)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if σ^[hit σ j] (Sum.inl j) = Sum.inl i then 1 else 0

variable {σ : Equiv.Perm (Port p q)}

private theorem reaches_pin (σ : Equiv.Perm (Port p q)) (i : Fin p) :
    Reaches σ (Sum.inl i) := ⟨0, i, rfl⟩

private theorem reaches_step (σ : Equiv.Perm (Port p q)) (v : Port p q) :
    Reaches σ (σ v) ↔ Reaches σ v := by
  constructor
  · rintro ⟨k, i, hi⟩
    exact ⟨k+1, i, by rw [Function.iterate_succ_apply, hi]⟩
  · rintro ⟨(_ | k), i, hi⟩
    · have hp := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
      refine ⟨Function.minimalPeriod σ v - 1, i, ?_⟩
      have e : (Function.minimalPeriod σ v - 1).succ = Function.minimalPeriod σ v := by omega
      rw [← Function.iterate_succ_apply, e, Function.iterate_minimalPeriod]
      exact hi
    · exact ⟨k, i, by rw [← Function.iterate_succ_apply, hi]⟩

private theorem reaches_short {v : Port p q} (hv : Reaches σ v) :
    ∃ k, k < p+q ∧ Hits σ v k := by
  obtain ⟨k, i, hi⟩ := hv
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
  refine ⟨k % Function.minimalPeriod σ v, ?_, i, ?_⟩
  · have hc : Function.minimalPeriod σ v ≤ p + q := by
      simpa [Port] using (Function.minimalPeriod_le_card (f := σ) (x := v))
    exact lt_of_lt_of_le (Nat.mod_lt _ hp) hc
  · rw [Function.iterate_mod_minimalPeriod_eq, hi]

private theorem good_iff (σ : Equiv.Perm (Port p q)) :
    Good σ ↔ ∀ v, Reaches σ v := by
  constructor
  · intro h v
    obtain ⟨k, _, hk⟩ := h v
    exact ⟨k, hk⟩
  · intro h v
    obtain ⟨k, hk, he⟩ := reaches_short (h v)
    exact ⟨k, Finset.mem_range.mpr (by omega), he⟩

open scoped Classical in
private def depth (h : Good σ) (v : Port p q) : ℕ :=
  Nat.find ((good_iff σ).mp h v)

private theorem depth_spec (h : Good σ) (v : Port p q) : Hits σ v (depth h v) := by
  classical
  exact Nat.find_spec ((good_iff σ).mp h v)

private theorem depth_le (h : Good σ) {v : Port p q} {k : ℕ} (hk : Hits σ v k) :
    depth h v ≤ k := by
  classical
  exact Nat.find_min' ((good_iff σ).mp h v) hk

private theorem depth_pin (h : Good σ) (i : Fin p) : depth h (Sum.inl i) = 0 :=
  Nat.eq_zero_of_le_zero (depth_le h ⟨i, rfl⟩)

private theorem depth_step (h : Good σ) (j : Fin q) :
    depth h (Sum.inr j) = depth h (σ (Sum.inr j)) + 1 := by
  apply Nat.le_antisymm
  · apply depth_le
    unfold Hits
    rw [Function.iterate_succ_apply]
    exact depth_spec h _
  · have he := depth_spec h (Sum.inr j)
    cases hv : depth h (Sum.inr j) with
    | zero =>
      rw [hv] at he
      obtain ⟨i, hi⟩ := he
      cases hi
    | succ k =>
      rw [hv] at he
      unfold Hits at he
      rw [Function.iterate_succ_apply] at he
      exact Nat.succ_le_succ (depth_le h he)

private theorem first_filtered {f : ℕ → Bool} {k n : ℕ} (d : ℕ)
    (hk : k < n) (hf : f k = true) (hle : ∀ j, f j = true → k ≤ j) :
    ((List.range n).filter f).headD d = k := by
  have hm : k ∈ (List.range n).filter f :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk, hf⟩
  have hs := List.pairwise_lt_range (n := n) |>.filter f
  cases he : (List.range n).filter f with
  | nil => rw [he] at hm; cases hm
  | cons a l =>
    have ha : a ∈ (List.range n).filter f := by rw [he]; simp
    have hka := hle a (List.mem_filter.mp ha).2
    rw [he] at hm hs
    rw [List.headD_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact False.elim (not_lt.mpr hka ((List.pairwise_cons.mp hs).1 _ hm))

private theorem hit_eq (h : Good σ) (j : Fin p) :
    hit σ j = depth h (σ (Sum.inl j)) + 1 := by
  obtain ⟨k, hk, he⟩ := reaches_short ((good_iff σ).mp h (σ (Sum.inl j)))
  have hd := depth_le h he
  unfold hit
  apply first_filtered
  · omega
  · apply decide_eq_true
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [Function.iterate_succ_apply]
    exact depth_spec h _
  · intro n hn
    obtain ⟨hnp, hn'⟩ := of_decide_eq_true hn
    cases n with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply] at hn'
      exact Nat.succ_le_succ (depth_le h hn')

end Paths


section Blocks

variable {p q : ℕ}

private def gate (q : ℕ) (W : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Port p q) (Port p q) ℝ := fromBlocks W 0 0 1

private def schur (M : Matrix (Port p q) (Port p q) ℝ) :=
  M.toBlocks₁₁ + M.toBlocks₁₂ * (1 - M.toBlocks₂₂)⁻¹ * M.toBlocks₂₁

private theorem gate_form (M : Matrix (Port p q) (Port p q) ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    1 - gate q W * M = fromBlocks (1 - W * M.toBlocks₁₁) (-(W * M.toBlocks₁₂))
      (-M.toBlocks₂₁) (1 - M.toBlocks₂₂) := by
  have e : gate q W * M = fromBlocks (W * M.toBlocks₁₁) (W * M.toBlocks₁₂)
      M.toBlocks₂₁ M.toBlocks₂₂ := by
    conv_lhs => rhs; rw [← fromBlocks_toBlocks M]
    simp [gate, fromBlocks_multiply]
  rw [e]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

private theorem gate_zero (M : Matrix (Port p q) (Port p q) ℝ) :
    det (1 - gate q 0 * M) = det (1 - M.toBlocks₂₂) := by
  rw [gate_form]
  simp

private theorem gate_schur (M : Matrix (Port p q) (Port p q) ℝ)
    (h : IsUnit (1 - M.toBlocks₂₂).det) (W : Matrix (Fin p) (Fin p) ℝ) :
    det (1 - gate q W * M) = det (1 - M.toBlocks₂₂) * det (1 - W * schur M) := by
  let _ := Matrix.invertibleOfIsUnitDet _ h
  rw [gate_form, det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  simp only [schur, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add,
    Matrix.mul_assoc, sub_sub]

variable {σ : Equiv.Perm (Port p q)}

/-- A cycle disjoint from the pins supplies a nonzero left null vector. -/
private theorem bad_det (h : ¬ Good σ) (W : Matrix (Fin p) (Fin p) ℝ) :
    det (1 - gate q W * pm σ) = 0 := by
  classical
  rw [good_iff] at h
  obtain ⟨v, hv⟩ := not_forall.mp h
  let x : Port p q → ℝ := fun u => if Reaches σ u then 0 else 1
  have hx : x ≠ 0 := by
    intro e
    have := congrFun e v
    simp [x, hv] at this
  have e : x ∘ Sum.inl = (0 : Fin p → ℝ) := by
    funext i
    simp [x, reaches_pin]
  have g : x ᵥ* gate q W = x := by
    rw [gate, vecMul_fromBlocks, e, zero_vecMul, vecMul_zero, zero_vecMul, vecMul_one]
    simp only [add_zero, zero_add]
    funext j
    cases j with
    | inl i => exact (congrFun e i).symm
    | inr i => rfl
  have z : x ᵥ* pm σ = x := by
    funext j
    simp [vecMul, dotProduct, pm, x, reaches_step]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  exact ⟨x, hx, by rw [vecMul_sub, vecMul_one, ← vecMul_vecMul, g, z, sub_self]⟩

/-- Sort unpinned states into layers by the distance to their first pin. -/
private theorem good_det (h : Good σ) : det (1 - (pm σ).toBlocks₂₂) = 1 := by
  let d := fun j : Fin q => depth h (Sum.inr j)
  have hz (i j : Fin q) (le : d j ≤ d i) : (pm σ).toBlocks₂₂ i j = 0 := by
    change (if σ (Sum.inr j) = Sum.inr i then (1:ℝ) else 0) = 0
    refine ite_eq_right ?_
    intro e
    have ht := depth_step h j
    rw [e] at ht
    unfold d at le
    omega
  have ht : BlockTriangular (1 - (pm σ).toBlocks₂₂) d := by
    intro i j hij
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, hz i j hij.le, sub_self]
  rw [ht.det]
  apply Finset.prod_eq_one
  intro k _
  have e : (1 - (pm σ).toBlocks₂₂).toSquareBlock d k = 1 := by
    ext i j
    rw [toSquareBlock_def, Matrix.of_apply, Matrix.sub_apply, hz _ _ (by rw [i.property, j.property]),
        sub_zero, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.val_inj]
  rw [e, Matrix.det_one]

end Blocks


section Return

variable {p q : ℕ} {σ : Equiv.Perm (Port p q)}

private def arrive (h : Good σ) (i : Fin p) (v : Port p q) : ℝ :=
  if σ^[depth h v] v = Sum.inl i then 1 else 0

private theorem arrive_tail (h : Good σ) (i : Fin p) (j : Fin q) :
    arrive h i (Sum.inr j) = arrive h i (σ (Sum.inr j)) := by
  unfold arrive
  rw [depth_step h j, Function.iterate_succ_apply]

private theorem arrive_column (h : Good σ) (i : Fin p) (v : Port p q) :
    arrive h i (σ v) = pm σ (Sum.inl i) v +
      ∑ l : Fin q, arrive h i (Sum.inr l) * pm σ (Sum.inr l) v := by
  cases hv : σ v with
  | inl j => simp [pm, hv, arrive, depth_pin]
  | inr j => simp [pm, hv]

/-- First arrival from an unpinned state solves X = B + XQ. -/
private theorem nextPin_schur (h : Good σ) : nextPin σ = schur (pm σ) := by
  let X : Matrix (Fin p) (Fin q) ℝ := fun i j => arrive h i (Sum.inr j)
  have he : X = (pm σ).toBlocks₁₂ + X * (pm σ).toBlocks₂₂ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    exact (arrive_tail h i j).trans (arrive_column h i (Sum.inr j))
  have hs : nextPin σ = (pm σ).toBlocks₁₁ + X * (pm σ).toBlocks₂₁ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    unfold nextPin
    rw [hit_eq h j, Function.iterate_succ_apply]
    exact arrive_column h i (Sum.inl j)
  have eq : X * (1 - (pm σ).toBlocks₂₂) = (pm σ).toBlocks₁₂ := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact sub_eq_of_eq_add he
  have hu : IsUnit (1 - (pm σ).toBlocks₂₂).det := by rw [good_det h]; exact isUnit_one
  have ex := congrArg (fun Y => Y * (1 - (pm σ).toBlocks₂₂)⁻¹) eq
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu] at ex
  rw [hs, ex]
  rfl

open scoped Classical in
private theorem gate_perm (σ : Equiv.Perm (Port p q)) (W : Matrix (Fin p) (Fin p) ℝ) :
    det (1 - gate q W * pm σ) = if Good σ then det (1 - W * nextPin σ) else 0 := by
  by_cases h : Good σ
  · have hu : IsUnit (1 - (pm σ).toBlocks₂₂).det := by rw [good_det h]; exact isUnit_one
    rw [ite_eq_left h, gate_schur _ hu, good_det h, one_mul, nextPin_schur h]
  · rw [ite_eq_right h, bad_det h]

end Return
section Series

variable {p q : ℕ}

/-- Entry bounds for powers of a nonnegative column-substochastic matrix. -/
private theorem power_bounds (Q : Matrix (Fin q) (Fin q) ℝ)
    (hn : ∀ i j, 0 ≤ Q i j) (hc : ∀ j, ∑ i, Q i j ≤ 1)
    (k : ℕ) (i j : Fin q) : 0 ≤ (Q^k) i j ∧ (Q^k) i j ≤ 1 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l).1 (hn l j)
    · refine le_trans (Finset.sum_le_sum ?_) (hc j)
      intro l _
      exact mul_le_of_le_one_left (hn l j) (ih l).2

private theorem partial_powers (Q : Matrix (Fin q) (Fin q) ℝ)
    (hu : IsUnit (1 - Q).det) (n : ℕ) :
    (∑ k ∈ Finset.range n, Q^k) = (1 - Q^n) * (1-Q)⁻¹ := by
  rw [← geom_sum_mul_neg Q n, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

/-- Bound the finite geometric sums directly using the inverse. -/
private theorem summable_powers (Q : Matrix (Fin q) (Fin q) ℝ)
    (hn : ∀ i j, 0 ≤ Q i j) (hc : ∀ j, ∑ i, Q i j ≤ 1)
    (hu : IsUnit (1 - Q).det) : Summable (fun k : ℕ => Q^k) := by
  change Summable (fun k : ℕ => fun i j => (Q^k) i j)
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  apply summable_of_sum_range_le (c := ∑ l, |(1-Q)⁻¹ l j|) (fun k => (power_bounds Q hn hc k i j).1)
  intro n
  rw [← Matrix.sum_apply i j _ (fun k => Q^k), partial_powers Q hu, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro l _
  have he : |(1 - Q^n) i l| ≤ 1 := by
    obtain ⟨ha, hb⟩ := power_bounds Q hn hc n i l
    rw [Matrix.sub_apply, Matrix.one_apply, abs_le]
    split <;> constructor <;> linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) he

private theorem return_series (Q : Matrix (Fin q) (Fin q) ℝ)
    (hn : ∀ i j, 0 ≤ Q i j) (hc : ∀ j, ∑ i, Q i j ≤ 1)
    (hu : IsUnit (1 - Q).det) (B : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin q) (Fin p) ℝ) :
    Tendsto (fun k : ℕ => Q^k) atTop (𝓝 0) ∧
    HasSum (fun k : ℕ => B * Q^k * C) (B * (1-Q)⁻¹ * C) := by
  have hs := summable_powers Q hn hc hu
  have ht := hs.tendsto_atTop_zero
  refine ⟨ht, ?_⟩
  have hv : HasSum (fun k : ℕ => Q^k) (1-Q)⁻¹ := by
    apply hs.hasSum_iff_tendsto_nat.mpr
    simp only [partial_powers Q hu]
    have hh : Tendsto (fun n : ℕ => (1 - Q^n) * (1-Q)⁻¹) atTop
        (𝓝 ((1 - (0 : Matrix (Fin q) (Fin q) ℝ)) * (1-Q)⁻¹)) :=
      (tendsto_const_nhds.sub ht).mul tendsto_const_nhds
    simpa only [sub_zero, Matrix.one_mul] using hh
  let f : Matrix (Fin q) (Fin q) ℝ →+ Matrix (Fin p) (Fin p) ℝ :=
    { toFun := fun Y => B * Y * C
      map_zero' := by simp
      map_add' := by intro Y Z; rw [Matrix.mul_add, Matrix.add_mul] }
  have hf : Continuous f := by
    change Continuous (fun Y : Matrix (Fin q) (Fin q) ℝ => B * Y * C)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact hv.map f hf

end Series


section Conditioning

variable {p q : ℕ} {Ω : Type} [Fintype Ω]

/-- Testing at minus a matrix unit reads a single entry of the return kernel. -/
private theorem read_entry (H : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    det (1 - (-Matrix.single j i (1:ℝ)) * H) = 1 + H i j := by
  rw [Matrix.neg_mul, sub_neg_eq_add, single_eq_single_vecMulVec_single, vecMulVec_mul,
    Matrix.vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single,
    single_vecMul, one_smul, mul_one]
  rfl

private theorem conditional_mean (w : Ω → ℝ) (G : Ω → Prop) [DecidablePred G]
    (S : Ω → Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (z : ℝ) (he : z = ∑ ω, if G ω then w ω else 0) (hz : 0 < z)
    (hd : ∀ W : Matrix (Fin p) (Fin p) ℝ,
      (∑ ω, w ω * (if G ω then det (1 - W * S ω) else 0)) = z * det (1 - W * H)) :
    (∑ ω, (if G ω then w ω / z else 0) • S ω) = H := by
  ext i j
  have heq := hd (-Matrix.single j i 1)
  simp only [read_entry] at heq
  have hsum : z + (∑ ω, (if G ω then w ω else 0) * S ω i j) = z * (1 + H i j) := by
    rw [← heq]
    conv_lhs => lhs; rw [he]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : G ω <;> simp [h, mul_add]
  have hm : (∑ ω, (if G ω then w ω else 0) * S ω i j) = z * H i j := by linarith
  rw [Matrix.sum_apply]
  calc
    _ = (∑ ω, (if G ω then w ω else 0) * S ω i j) / z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : G ω <;> simp [Matrix.smul_apply, h, div_mul_eq_mul_div]
    _ = H i j := by rw [hm, mul_div_cancel_left₀ _ hz.ne']

end Conditioning


section Distribution

variable {p q : ℕ} {Ω : Type} [Fintype Ω]

private theorem wt_nonneg {m : ℕ} (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (ω : Fin m → Bool) : 0 ≤ wt t ω := by
  apply Finset.prod_nonneg
  intro j _
  split
  · exact (ht j).1
  · exact sub_nonneg.mpr (ht j).2

private theorem column_bound (P : Ω → Equiv.Perm (Port p q)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (M : Matrix (Port p q) (Port p q) ℝ)
    (hm : M = ∑ ω, w ω • pm (P ω)) :
    (∀ i j, 0 ≤ M.toBlocks₂₂ i j) ∧ (∀ j, ∑ i, M.toBlocks₂₂ i j ≤ 1) := by
  have hn (i j : Port p q) : 0 ≤ M i j := by
    rw [hm, Matrix.sum_apply]
    apply Finset.sum_nonneg
    intro ω _
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw ω) (by unfold pm; split <;> simp)
  have hc (j : Port p q) : ∑ i, M i j = 1 := by
    simp only [hm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [pm]
  refine ⟨fun i j => hn _ _, fun j => ?_⟩
  have h := hc (Sum.inr j)
  rw [Fintype.sum_sum_type] at h
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hn (Sum.inl i) (Sum.inr j)))) h.le

private theorem weighted_gate (P : Ω → Equiv.Perm (Port p q)) (w : Ω → ℝ)
    (G : Ω → Prop) [DecidablePred G] (hg : ∀ ω, G ω ↔ Good (P ω))
    (M : Matrix (Port p q) (Port p q) ℝ)
    (hd : ∀ D : Matrix (Port p q) (Port p q) ℝ,
      (∑ ω, w ω * det (1 - D * pm (P ω))) = det (1 - D * M))
    (W : Matrix (Fin p) (Fin p) ℝ) :
    (∑ ω, w ω * (if G ω then det (1 - W * nextPin (P ω)) else 0)) =
      det (1 - gate q W * M) := by
  rw [← hd]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [gate_perm]
  by_cases h : G ω
  · rw [ite_eq_left h, ite_eq_left ((hg ω).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (hg ω).mpr h)]

private theorem all_hit_law (P : Ω → Equiv.Perm (Port p q)) (w : Ω → ℝ)
    (G : Ω → Prop) [DecidablePred G] (hg : ∀ ω, G ω ↔ Good (P ω))
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (M : Matrix (Port p q) (Port p q) ℝ)
    (hm : M = ∑ ω, w ω • pm (P ω))
    (hd : ∀ D : Matrix (Port p q) (Port p q) ℝ,
      (∑ ω, w ω * det (1 - D * pm (P ω))) = det (1 - D * M)) :
    let Z := ∑ ω, if G ω then w ω else 0
    let Q := M.toBlocks₂₂
    0 < Z →
      Z = det (1 - Q) ∧ 0 < det (1 - Q) ∧
      Tendsto (fun k : ℕ => Q^k) atTop (𝓝 0) ∧
      HasSum (fun k : ℕ => M.toBlocks₁₂ * Q^k * M.toBlocks₂₁) (schur M - M.toBlocks₁₁) ∧
      (∑ ω, (if G ω then w ω / Z else 0) • nextPin (P ω)) = schur M ∧
      ∀ W : Matrix (Fin p) (Fin p) ℝ,
        (∑ ω, w ω * (if G ω then det (1 - W * nextPin (P ω)) else 0)) =
          det (1 - Q) * det (1 - W * schur M) := by
  intro Z Q hz
  have e : Z = det (1 - Q) := by
    rw [← gate_zero M, ← weighted_gate P w G hg M hd]
    unfold Z
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : G ω <;> simp [h]
  have hp : 0 < det (1 - Q) := e ▸ hz
  have hu : IsUnit (1 - Q).det := isUnit_iff_ne_zero.mpr hp.ne'
  obtain ⟨hn, hc⟩ := column_bound P w hw hs M hm
  obtain ⟨ht, hsum⟩ := return_series Q hn hc hu M.toBlocks₁₂ M.toBlocks₂₁
  have key (W : Matrix (Fin p) (Fin p) ℝ) :
      (∑ ω, w ω * (if G ω then det (1 - W * nextPin (P ω)) else 0)) =
        det (1 - Q) * det (1 - W * schur M) :=
    (weighted_gate P w G hg M hd W).trans (gate_schur M hu W)
  refine ⟨e, hp, ht, ?_, ?_, key⟩
  · rw [schur, add_sub_cancel_left]
    exact hsum
  · apply conditional_mean w G (fun ω => nextPin (P ω)) (schur M) Z rfl hz
    intro W
    rw [e]
    exact key W

end Distribution

end TothNextPin
end

theorem Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel : (by
  classical
  exact ∀ (p q m : ℕ),
    let V := Fin p ⊕ Fin q
    ∀ (fixed : Fin m → Equiv.Perm V) (last : Equiv.Perm V)
      (a b : Fin m → V) (prob : Fin m → ℝ),
    (∀ j, a j ≠ b j) → (∀ j, 0 ≤ prob j ∧ prob j ≤ 1) →
    let Ω := Fin m → Bool
    let net := fun ω : Ω => ((List.finRange m).map
      (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * last
    let mass := fun ω : Ω => ∏ j, if ω j then prob j else 1-prob j
    let permMat : Ω → Matrix V V ℝ := fun ω : Ω => (fun i j : V => if net ω j = i then (1:ℝ) else 0)
    let M : Matrix V V ℝ := ∑ ω : Ω, mass ω • permMat ω
    let good := fun ω : Ω => ∀ v : V, ∃ k ∈ Finset.range (p+q+1),
      ∃ i : Fin p, ((fun z => net ω z)^[k]) v = Sum.inl i
    let hit := fun (ω : Ω) (j : Fin p) =>
      ((List.range (p+q+1)).filter (fun k => decide
        (0 < k ∧ ∃ i : Fin p,
          ((fun z => net ω z)^[k]) (Sum.inl j) = Sum.inl i))).headD (p+q)
    let S : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω : Ω => (fun i j : Fin p =>
      if ((fun z => net ω z)^[hit ω j]) (Sum.inl j) = Sum.inl i then (1:ℝ) else 0)
    let Z := ∑ ω : Ω, if good ω then mass ω else 0
    let A : Matrix (Fin p) (Fin p) ℝ := fun i j => M (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin p) (Fin q) ℝ := fun i j => M (Sum.inl i) (Sum.inr j)
    let C : Matrix (Fin q) (Fin p) ℝ := fun i j => M (Sum.inr i) (Sum.inl j)
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => M (Sum.inr i) (Sum.inr j)
    (∀ (r : ℕ) (I J : Fin r → V),
      (∑ ω : Ω, mass ω * Matrix.det (fun i j => permMat ω (I i) (J j))) =
        Matrix.det (fun i j => M (I i) (J j))) ∧
    (∀ D : Matrix V V ℝ,
      (∑ ω : Ω, mass ω * Matrix.det (1-D*permMat ω)) = Matrix.det (1-D*M)) ∧
    (0 < Z →
      Z = Matrix.det (1-Q) ∧ 0 < Matrix.det (1-Q) ∧
      Filter.Tendsto (fun k : ℕ => Q^k) Filter.atTop (nhds 0) ∧
      let H := A+B*(1-Q)⁻¹*C
      HasSum (fun k : ℕ => B*Q^k*C) (H-A) ∧
      (∑ ω : Ω, (if good ω then mass ω/Z else 0) • S ω) = H ∧
      ∀ W : Matrix (Fin p) (Fin p) ℝ,
        (∑ ω : Ω, mass ω * (if good ω then Matrix.det (1-W*S ω) else 0)) =
          Matrix.det (1-Q) * Matrix.det (1-W*H))) := by
  classical
  intro p q m V fixed last a b prob hab ht Ω net mass permMat M good hit S Z A B C Q
  have hd := TothNextPin.expected_det fixed last a b prob hab
  refine ⟨TothNextPin.expected_minors fixed last a b prob hab, hd, ?_⟩
  exact TothNextPin.all_hit_law net mass good (fun _ => Iff.rfl)
    (TothNextPin.wt_nonneg prob ht) (TothNextPin.mass_one prob) M rfl hd
