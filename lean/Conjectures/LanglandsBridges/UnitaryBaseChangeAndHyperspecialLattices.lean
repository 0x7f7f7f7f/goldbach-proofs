import Mathlib

section
namespace UnitLat

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

def std (k : Type) [Field k] (n : ℕ) : M k n := Matrix.of fun i j =>
  if i.val+j.val+1 = n then (-1 : k)^i.val else 0

def dag {k : Type} [Field k] {n : ℕ} (bar : k ≃+* k) (A : M k n) : M k n :=
  (A.map bar).transpose

def integral {k : Type} [NontriviallyNormedField k] {n : ℕ} (A : M k n) : Prop :=
  (∀ i j, ‖A i j‖ ≤ 1) ∧ ‖A.det‖ = 1

def scale {k : Type} [Field k] (π : k) (n : ℕ) : M k n :=
  Matrix.diagonal (fun i => if i.val < n/2 then π else 1)

def gram {k : Type} [Field k] {n : ℕ} (bar : k ≃+* k) (A : M k n) : M k n :=
  dag bar A * std k n * A

end UnitLat
end

section
namespace UnitLat

theorem std_sq (k : Type) [Field k] (n : ℕ) :
    std k n * std k n = ((-1:k)^(n-1)) • (1 : M k n) := by
  ext i j
  let l : Fin n := ⟨n-1-i.val, by omega⟩
  have hil : i.val+l.val+1 = n := by dsimp [l]; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _),
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  · by_cases hij : i = j
    · subst j
      have hli : l.val+i.val+1 = n := by omega
      simp only [std, Matrix.of_apply, hil, hli, ite_true, mul_one, ← pow_add]
      rw [show i.val+l.val = n-1 by omega]
    · have hlj : l.val+j.val+1 ≠ n := by omega
      simp [std, hlj, hij]
  · intro p _ hpl
    have hip : i.val+p.val+1 ≠ n := by omega
    simp [std, hip]

theorem std_tr (k : Type) [Field k] (n : ℕ) :
    (std k n).transpose = ((-1:k)^(n-1)) • std k n := by
  ext i j
  simp only [Matrix.transpose_apply, std, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i.val+j.val+1 = n
  · have hji : j.val+i.val+1 = n := by omega
    rw [ite_eq_left hij, ite_eq_left hji, show n-1 = j.val+i.val by omega,
      pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  · have hji : j.val+i.val+1 ≠ n := by omega
    rw [ite_eq_right hij, ite_eq_right hji, mul_zero]

theorem std_unit (k : Type) [Field k] (n : ℕ) : IsUnit (std k n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hd := congrArg Matrix.det (std_sq k n)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hd.symm

theorem std_integral (k : Type) [NontriviallyNormedField k] (n : ℕ) :
    integral (std k n) := by
  constructor
  · intro i j
    simp only [std, Matrix.of_apply]
    split <;> simp
  · have hd := congrArg (fun A : M k n => ‖A.det‖) (std_sq k n)
    simp only [Matrix.det_mul, norm_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      norm_pow, norm_neg, norm_one, one_pow] at hd
    nlinarith [norm_nonneg (std k n).det]

theorem scale_gram {k : Type} [Field k] {n : ℕ} (bar : k ≃+* k) (π : k)
    (hb : bar π = π) (he : Even n) : gram bar (scale π n) = π • std k n := by
  have hfix : dag bar (scale π n) = scale π n := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [dag, Matrix.transpose_apply, Matrix.map_apply, scale, Matrix.diagonal_apply_eq]
      split <;> simp [hb]
    · simp [dag, scale, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [gram, hfix]
  ext i j
  rw [scale, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [std, Matrix.of_apply]
  obtain ⟨m, hm⟩ := he
  split_ifs <;> first | omega | ring

theorem scale_unit {k : Type} [Field k] (n : ℕ) (π : k) (hπ : π ≠ 0) :
    IsUnit (scale π n) := by
  rw [scale, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split <;> simp [hπ]

end UnitLat
end

section
namespace UnitLat

open Polynomial

private theorem sqrt_step_coeff (a p q w : ℂ) (ha : a ≠ 0) (hw : p^2 - a = q*w) :
    ∃ t : ℂ, w + 2*p*t + q*t^2 = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  obtain ⟨y, hy, hne⟩ : ∃ y : ℂ, y^2 = a ∧ p + y ≠ 0 := by
    by_cases h : p + z = 0
    · refine ⟨-z, by rw [neg_sq, hz], ?_⟩
      intro h'
      have hz0 : z = 0 := by linear_combination h / 2 - h' / 2
      exact ha (by rw [← hz, hz0]; norm_num)
    · exact ⟨z, hz, h⟩
  let t := -w / (p + y)
  have ht : t * (p + y) = -w := div_mul_cancel₀ _ hne
  have hqt : q*t = y-p := by
    apply mul_right_cancel₀ hne
    linear_combination q * ht + hw - hy
  exact ⟨t, by linear_combination ht + t * hqt⟩

private theorem sqrt_step (a : ℂ) (ha : a ≠ 0) (p q : ℂ[X]) (hd : q ∣ p^2 - X) :
    ∃ r : ℂ[X], (X - C a) * q ∣ r^2 - X := by
  obtain ⟨w, hw⟩ := hd
  have he := congrArg (Polynomial.eval a) hw
  simp only [eval_sub, eval_pow, eval_X, eval_mul] at he
  obtain ⟨t, ht⟩ := sqrt_step_coeff a _ _ _ ha he
  have hdiv : (X - C a) ∣ (w + 2*p*C t + q*C t^2) := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simpa only [eval_add, eval_mul, eval_ofNat, eval_C, eval_pow] using ht
  refine ⟨p + q*C t, ?_⟩
  rw [mul_comm (X - C a)]
  have heq : (p + q*C t)^2 - X = q * (w + 2*p*C t + q*C t^2) := by
    linear_combination hw
  rw [heq]
  exact mul_dvd_mul_left _ hdiv

private theorem sqrt_roots (s : Multiset ℂ) (h : 0 ∉ s) :
    ∃ p : ℂ[X], (s.map (X - C ·)).prod ∣ p^2 - X := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons a s ih =>
    obtain ⟨p, hp⟩ := ih (fun hs => h (Multiset.mem_cons_of_mem hs))
    have ha : a ≠ 0 := by rintro rfl; exact h (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact sqrt_step a ha p _ hp

theorem poly_sqrt {n : ℕ} (A : M ℂ n) (h : IsUnit A) :
    ∃ p : Polynomial ℂ, (Polynomial.aeval A p)^2 = A := by
  have h0 : 0 ∉ A.charpoly.roots := by
    intro hmem
    exact (A.isUnit_iff_isUnit_det.mp h).ne_zero
      (A.det_eq_prod_roots_charpoly.trans (Multiset.prod_eq_zero_iff.mpr hmem))
  obtain ⟨p, hp⟩ := sqrt_roots A.charpoly.roots h0
  rw [← (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic] at hp
  obtain ⟨q, hq⟩ := hp
  have he := congrArg (Polynomial.aeval A) hq
  refine ⟨p, ?_⟩
  simpa only [map_sub, map_pow, aeval_X, map_mul, A.aeval_self_charpoly,
    zero_mul, sub_eq_zero] using he

end UnitLat
end

section
namespace UnitLat

open scoped Matrix

private theorem adj_eval {n : ℕ} (B C : M ℂ n) (h : C * B = B * Cᵀ)
    (p : Polynomial ℂ) :
    Polynomial.aeval C p * B = B * (Polynomial.aeval C p)ᵀ := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
      Matrix.transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.transpose_add, add_mul, mul_add, hp, hq]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    have hc : Polynomial.aeval C (Polynomial.C a * Polynomial.X ^ m) * C =
        C * Polynomial.aeval C (Polynomial.C a * Polynomial.X ^ m) := by
      conv_lhs => rhs; rw [← Polynomial.aeval_X (R := ℂ) C]
      conv_rhs => lhs; rw [← Polynomial.aeval_X (R := ℂ) C]
      rw [← map_mul, ← map_mul, mul_comm]
    rw [Matrix.transpose_mul, hc, mul_assoc, ih, ← mul_assoc, h, mul_assoc]

private theorem forms_congruent {n : ℕ}
    (hsq : ∀ A : M ℂ n, IsUnit A → ∃ p : Polynomial ℂ, (Polynomial.aeval A p)^2 = A)
    (A B R : M ℂ n) (ha : IsUnit A) (hb : IsUnit B)
    (h₁ : R * Aᵀ = A) (h₂ : R * Bᵀ = B) :
    ∃ P : M ℂ n, IsUnit P ∧ A = P * B * Pᵀ := by
  -- The ratio is self-adjoint for B, hence so is its polynomial square root.
  let C := A * B⁻¹
  have hc : IsUnit C := ha.mul (Matrix.isUnit_nonsing_inv_iff.mpr hb)
  have he : C * B = A := Matrix.nonsing_inv_mul_cancel_right B A
    ((Matrix.isUnit_iff_isUnit_det _).mp hb)
  have hadj : C * B = B * Cᵀ := by
    calc
      C * B = A := he
      _ = R * (C * B)ᵀ := by rw [he, h₁]
      _ = B * Cᵀ := by rw [Matrix.transpose_mul, ← mul_assoc, h₂]
  obtain ⟨p,hp⟩ := hsq C hc
  let P := Polynomial.aeval C p
  have hP : P * B = B * Pᵀ := adj_eval B C hadj p
  refine ⟨P,(isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hp.symm ▸ hc : IsUnit (P ^ 2)),?_⟩
  calc
    A = C * B := he.symm
    _ = P ^ 2 * B := congrArg (· * B) hp.symm
    _ = P * B * Pᵀ := by rw [pow_two, mul_assoc, hP, ← mul_assoc, hP]

private theorem unit_tr {n : ℕ} {A : M ℂ n} (h : IsUnit A) : IsUnit Aᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h

private theorem inverse_pair {n : ℕ} {A : M ℂ n} (h : IsUnit A) :
    (A⁻¹)ᵀ * Aᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.transpose_one]

theorem twist (N : ℕ) (_hn : 0 < N)
    (hsq : ∀ A : M ℂ N, IsUnit A → ∃ p : Polynomial ℂ, (Polynomial.aeval A p)^2 = A) :
      let I := Fin N
      let M := Matrix I I ℂ
      let J : M := Matrix.of (fun i j : I =>
        if i.val+j.val+1 = N then (-1 : ℂ)^i.val else 0)
      let dual := fun x : M => (x⁻¹).transpose
      let θ := fun x : M => J⁻¹ * dual x * J
      let bc := fun x : M => x * θ x
      let same := fun x y : M => ∃ g : M, IsUnit g ∧ x*g = g*y
      let tw := fun x y : M => ∃ g : M, IsUnit g ∧ x * θ g = g*y
      let semi := fun x : M => ∃ (g : M) (w : I → ℂ),
        IsUnit g ∧ x*g = g*Matrix.diagonal w
      (∀ x y : M, (IsUnit x → IsUnit y →
        ((same x y ∧ same (dual x) (dual y)) ↔ same x y) ∧
        (semi (bc x) → semi (bc y) → (same (bc x) (bc y) ↔ tw x y)))) := by
  intro I Mat J dual θ bc same tw semi x y hx hy
  refine ⟨⟨And.left, ?_⟩, ?_⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨⟨g,hg,he⟩, dual g, unit_tr (Matrix.isUnit_nonsing_inv_iff.mpr hg), ?_⟩
    unfold dual
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_inv_rev,
      ← Matrix.mul_inv_rev, he]
  intro _ _
  let e : ℂ := (-1)^(N-1)
  -- In these coordinates the twisted action is congruence on Q.
  let Q (z : Mat) := z * J⁻¹
  let R (z : Mat) := e • bc z
  have hj : IsUnit J := std_unit ℂ N
  have hj' : IsUnit J⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hj
  have ht : Jᵀ = e • J := std_tr ℂ N
  have hjj : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hj)
  have hq (z : Mat) (hz : IsUnit z) : R z * (Q z)ᵀ = Q z := by
    have hr : R z = z * (J⁻¹ * dual z * Jᵀ) := by
      rw [ht, mul_smul_comm, mul_smul_comm]
    have hpair : Jᵀ * (J⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hj), Matrix.transpose_one]
    rw [hr]
    unfold Q dual
    rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc z, mul_assoc _ Jᵀ, hpair, mul_one,
      ← mul_assoc, mul_assoc, inverse_pair hz, mul_one]
  have htw (g : Mat) (hg : IsUnit g) :
      x * θ g = g * y ↔ Q x = g * Q y * gᵀ := by
    rw [← hj'.mul_left_inj, ← (unit_tr hg).mul_left_inj]
    unfold θ dual Q
    rw [mul_assoc x _ J⁻¹, mul_assoc _ J J⁻¹, hjj, mul_one, ← mul_assoc x,
      mul_assoc (x * J⁻¹), inverse_pair hg, mul_one, mul_assoc g y J⁻¹]
  have hr (g : Mat) : bc x * g = g * bc y ↔ R x * g = g * R y := by
    unfold R
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨congrArg (e • ·), fun h => smul_right_injective Mat (show e ≠ 0 by simp [e]) h⟩
  constructor
  · rintro ⟨g,hg,he⟩
    have hh := (hr g).mp he
    let B := g * Q y * gᵀ
    have hB : IsUnit B := (hg.mul (hy.mul hj')).mul (unit_tr hg)
    have hb : R x * Bᵀ = B := by
      unfold B
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, ← mul_assoc,
        hh, mul_assoc, ← mul_assoc (R y), hq y hy]
      simp only [Q, mul_assoc]
    obtain ⟨P,hP,hp⟩ := forms_congruent hsq (Q x) B (R x) (hx.mul hj') hB (hq x hx) hb
    refine ⟨P * g,hP.mul hg,(htw _ (hP.mul hg)).mpr ?_⟩
    rw [hp, Matrix.transpose_mul]
    simp only [B, mul_assoc]
  · rintro ⟨g,hg,he⟩
    have hh := (htw g hg).mp he
    refine ⟨g,hg,(hr g).mpr ?_⟩
    apply ((unit_tr (hy.mul hj')).mul (unit_tr hg)).mul_right_cancel
    change R x * g * ((Q y)ᵀ * gᵀ) = g * R y * ((Q y)ᵀ * gᵀ)
    have hjx := hq x hx
    rw [hh, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul] at hjx
    rw [mul_assoc, hjx, mul_assoc g (R y), ← mul_assoc (R y), hq y hy, mul_assoc]

end UnitLat
end

section
namespace UnitLat

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

theorem dag_mul (bar : k ≃+* k) (A B : M k n) :
    dag bar (A * B) = dag bar B * dag bar A := by
  rw [dag,Matrix.map_mul,Matrix.transpose_mul]
  rfl

theorem dag_dag (bar : k ≃+* k) (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    (A : M k n) : dag bar (dag bar A) = A := by
  ext i j
  exact (hb _).1

theorem dag_smul (bar : k ≃+* k) (c : k) (A : M k n) :
    dag bar (c • A) = bar c • dag bar A := by
  ext i j
  exact map_mul bar c (A j i)

theorem dag_std (bar : k ≃+* k) (n : ℕ) : dag bar (std k n) = (std k n).transpose := by
  ext i j
  simp [dag,std,apply_ite bar]

theorem dag_one (bar : k ≃+* k) (n : ℕ) : dag bar (1 : M k n) = 1 := by
  ext i j
  simp [dag,Matrix.one_apply,eq_comm]

theorem dag_int (bar : k ≃+* k) (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    {A : M k n} (ha : integral A) : integral (dag bar A) := by
  constructor
  · exact fun i j => (hb (A j i)).2.le.trans (ha.1 j i)
  · unfold dag
    rw [Matrix.det_transpose]
    change ‖(bar.mapMatrix A).det‖ = 1
    rw [← bar.map_det,(hb _).2,ha.2]

theorem change_herm (bar : k ≃+* k) (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    {A : M k n} (ha : dag bar A = A) (T : M k n) :
    dag bar (dag bar T * A * T) = dag bar T * A * T := by
  rw [dag_mul,dag_mul,dag_dag bar hb,ha,mul_assoc]

theorem change_comp (bar : k ≃+* k) (A T U : M k n) :
    dag bar (T*U) * A * (T*U) = dag bar U * (dag bar T * A * T) * U := by
  rw [dag_mul]
  simp only [mul_assoc]

theorem int_smul {c : k} (hc : ‖c‖ = 1) {A : M k n} (ha : integral A) :
    integral (c • A) := by
  refine ⟨fun i j => ?_,?_⟩
  · simpa only [Matrix.smul_apply,smul_eq_mul,norm_mul,hc,one_mul] using
      (show ‖c‖ * ‖A i j‖ ≤ 1 by rw [hc,one_mul]; exact ha.1 i j)
  · rw [Matrix.det_smul,norm_mul,norm_pow,hc,one_pow,ha.2,one_mul]

end UnitLat
end

section
namespace UnitLat

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

private theorem sum_le_one (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → k) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hn _ _).trans (max_le (hf i) ih)

private theorem sum_lt_one (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → k) (hf : ∀ i, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (hn _ _) (max_lt (hf i) ih)

theorem int_one (k : Type) [NontriviallyNormedField k] (n : ℕ) :
    integral (1 : M k n) := by
  refine ⟨?_,by simp⟩
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem int_unit {A : M k n} (h : integral A) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact norm_ne_zero_iff.mp (h.2.symm ▸ one_ne_zero)

theorem int_mul (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {A B : M k n} (ha : integral A) (hb : integral B) : integral (A*B) := by
  refine ⟨?_,by rw [Matrix.det_mul,norm_mul,ha.2,hb.2,one_mul]⟩
  intro i j
  rw [Matrix.mul_apply]
  apply sum_le_one hn
  intro t
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb.1 t j)).trans (ha.1 i t)

theorem det_le (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {A : M k n} (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    apply sum_le_one hn
    intro j
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ih (fun i l => h _ _))).trans (h 0 j)

theorem int_inv (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {A : M k n} (ha : integral A) : integral A⁻¹ := by
  refine ⟨?_,by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,ha.2,inv_one]⟩
  intro i j
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,norm_mul,Ring.inverse_eq_inv,
    norm_inv,ha.2,inv_one,one_mul,Matrix.adjugate_apply]
  apply det_le hn
  intro s t
  rw [Matrix.updateRow_apply]
  split
  · by_cases ht : t = i
    · simp [ht]
    · simp [Pi.single_eq_of_ne ht]
  · exact ha.1 s t

theorem integral_unit_entry (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {A : M k n} (ha : integral A) (h : 0 < n) : ∃ i j, ‖A i j‖ = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra! hne
    have hlt : ‖A.det‖ < 1 := by
      rw [Matrix.det_succ_row_zero]
      apply sum_lt_one hn
      intro j
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (det_le hn (fun i l => ha.1 _ _))) ((ha.1 0 j).lt_of_ne (hne 0 j))
    exact hlt.ne ha.2

end UnitLat
end

section
namespace UnitLat

theorem pivot {k : Type} [NontriviallyNormedField k] {n : ℕ} (bar : k ≃+* k)
    (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    (hu : ∃ u : k, ‖u‖ ≤ 1 ∧ ‖u + bar u‖ = 1)
    (A : M k (n+1)) (ha : integral A) (hs : dag bar A = A)
    (he : ∃ i j, ‖A i j‖ = 1) :
    ∃ (T : M k (n+1)) (i : Fin (n+1)), integral T ∧ ‖(dag bar T * A * T) i i‖ = 1 := by
  by_cases hd : ∃ i, ‖A i i‖ = 1
  · obtain ⟨i, hi⟩ := hd
    refine ⟨1, i, ⟨?_, by simp⟩, ?_⟩
    · intro x y
      rw [Matrix.one_apply]
      split <;> simp
    · rw [dag, Matrix.map_one _ (map_zero bar) (map_one bar), Matrix.transpose_one,
        one_mul, mul_one, hi]
  have hsmall (i) : ‖A i i‖ < 1 := (ha.1 i i).lt_of_ne (fun h => hd ⟨i, h⟩)
  obtain ⟨i,j,hij⟩ := he
  have hne : j ≠ i := by
    rintro rfl
    exact (hsmall _).ne hij
  have hA : A i j ≠ 0 := norm_ne_zero_iff.mp (hij.trans_ne one_ne_zero)
  obtain ⟨u, hu, hu'⟩ := hu
  let c := u / A i j
  have hc : ‖c‖ ≤ 1 := by simpa [c, norm_div, hij] using hu
  have hbc : ‖bar c‖ ≤ 1 := (hb c).2.trans_le hc
  have hT : integral (Matrix.transvection j i c) := by
    constructor
    · intro x y
      rw [Matrix.transvection, Matrix.add_apply]
      apply (hn _ _).trans
      apply max_le
      · rw [Matrix.one_apply]
        split <;> simp
      · rw [Matrix.single_apply]
        split
        · exact hc
        · simp
    · rw [Matrix.det_transvection_of_ne _ _ hne, norm_one]
  refine ⟨Matrix.transvection j i c, i, hT, ?_⟩
  have hdag : dag bar (Matrix.transvection j i c) = Matrix.transvection i j (bar c) := by
    ext x y
    simp only [dag, Matrix.transpose_apply, Matrix.map_apply, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
    simp only [eq_comm (a := y) (b := x), and_comm (a := j = y) (b := i = x)]
    split_ifs <;> simp
  have hbA : bar (A i j) = A j i := congrArg (fun B : M k (n+1) => B j i) hs
  have hcu : c * A i j = u := div_mul_cancel₀ _ hA
  let z := A i i + c * (bar c * A j j)
  have hz : ‖z‖ < 1 := by
    refine (hn _ _).trans_lt (max_lt (hsmall i) ?_)
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hc).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hbc).trans_lt (hsmall j))
  have hcalc : (dag bar (Matrix.transvection j i c) * A * Matrix.transvection j i c) i i =
      (u + bar u) + z := by
    rw [hdag, Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_same, ← hcu, map_mul, hbA]
    unfold z
    ring
  rw [hcalc]
  apply le_antisymm
  · exact (hn _ _).trans (max_le hu'.le hz.le)
  · by_contra! h
    have hlt := (hn (u + bar u + z) (-z)).trans_lt (max_lt h (by rwa [norm_neg]))
    rw [add_neg_cancel_right, hu'] at hlt
    exact (lt_irrefl _ hlt)

end UnitLat
end

section
namespace UnitLat

theorem swap_zero {k : Type} [NontriviallyNormedField k] {n : ℕ} (bar : k ≃+* k)
    (A : M k (n+1)) (i : Fin (n+1)) :
    ∃ T : M k (n+1), integral T ∧ (dag bar T * A * T) 0 0 = A i i := by
  let e := Equiv.swap (0 : Fin (n+1)) i
  let T : M k (n+1) := Matrix.of fun a b => if a = e b then 1 else 0
  have hd : dag bar T = T.transpose := by
    ext a b
    simp [dag, T, apply_ite bar]
  have hperm (B : M k (n+1)) (a b : Fin (n+1)) :
      (T.transpose * B * T) a b = B (e a) (e b) := by
    simp [Matrix.mul_apply, T, mul_ite, ite_mul]
  have horth : T.transpose * T = 1 := by
    ext a b
    simpa only [Matrix.mul_one, Matrix.one_apply, e.injective.eq_iff] using
      hperm (1 : M k (n+1)) a b
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    simp only [T, Matrix.of_apply]
    split <;> simp
  · have h := congrArg (fun B : M k (n+1) => ‖B.det‖) horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, norm_mul, norm_one] at h
    nlinarith [norm_nonneg T.det]
  · rw [hd, hperm]
    simp [e]

end UnitLat
end

section
namespace UnitLat

open Matrix

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

def headM (c : k) (v : Fin n → k) (B : M k n) : M k (n+1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases c v j)
    (fun i' => Fin.cases (0 : k) (fun j' => B i' j') j) i

theorem det_first (A : M k (n+1)) (hz : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [hz]

theorem int_head {c : k} {v : Fin n → k} {B : M k n}
    (hc : ‖c‖ = 1) (hv : ∀ i, ‖v i‖ ≤ 1) (hB : integral B) :
    integral (headM c v B) := by
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [headM, hc, hv, hB.1]
  · have hd : (headM c v B).submatrix Fin.succ Fin.succ = B := by
      ext i j
      simp [headM]
    rw [det_first _ (by intro i; simp [headM]),hd,norm_mul,hB.2]
    simp [headM,hc]

theorem step_down {A : M k (n+1)} (ha : integral A) (h0 : A 0 0 = 1)
    (hz : ∀ i : Fin n, A i.succ 0 = 0) :
    integral (A.submatrix Fin.succ Fin.succ) := by
  refine ⟨fun i j => ha.1 _ _,?_⟩
  have h := ha.2
  rwa [det_first A hz, h0, one_mul] at h

theorem head_ortho (bar : k ≃+* k) {A : M k (n+1)}
    (h0 : A 0 0 = 1) (hr : ∀ j : Fin n, A 0 j.succ = 0)
    (hc : ∀ i : Fin n, A i.succ 0 = 0)
    {Y : M k n} (hy : dag bar Y * (A.submatrix Fin.succ Fin.succ) * Y = 1) :
    dag bar (headM 1 0 Y) * A * (headM 1 0 Y) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [Matrix.mul_apply,Fin.sum_univ_succ,dag,headM,h0]
  · simp [Matrix.mul_apply,Fin.sum_univ_succ,dag,headM,hr,Matrix.one_apply]
    exact Ne.symm (Fin.succ_ne_zero _)
  · simp [Matrix.mul_apply,Fin.sum_univ_succ,dag,headM,hc]
  · rename_i i j
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,dag,headM,Matrix.one_apply] using
      (congrArg (fun m : M k n => m i j) hy)

end UnitLat
end

section
namespace UnitLat

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (bar : k ≃+* k)
    (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    (hu : ∃ u : k, ‖u‖ ≤ 1 ∧ ‖u + bar u‖ = 1)
    (hl : ∀ x : k, bar x = x → ‖x‖ = 1 → ∃ y, bar y * y = x)

include hb hn in
theorem change_int {A T : M k n} (ha : integral A) (ht : integral T) :
    integral (dag bar T * A * T) :=
  int_mul hn (int_mul hn (dag_int bar hb ht) ha) ht

include hb hl in
theorem split_pivot (A : M k (n+1)) (ha : integral A) (hs : dag bar A = A)
    (hp : ‖A 0 0‖ = 1) :
    ∃ T : M k (n+1), integral T ∧ (dag bar T * A * T) 0 0 = 1 ∧
      ∀ j : Fin n, (dag bar T * A * T) 0 j.succ = 0 := by
  have h0 : A 0 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hfix : bar (A 0 0) = A 0 0 := congrArg (fun Y : M k (n+1) => Y 0 0) hs
  obtain ⟨u,hu⟩ := hl (A 0 0)⁻¹ (by rw [map_inv₀,hfix]) (by rw [norm_inv,hp,inv_one])
  have hnu : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_mul,(hb _).2,norm_inv,hp,inv_one] at h
    nlinarith [norm_nonneg u]
  let v (i : Fin n) := -A 0 i.succ / A 0 0
  let T := headM u v (1 : M k n)
  have hv (i : Fin n) : ‖v i‖ ≤ 1 := by
    unfold v
    rw [norm_div,norm_neg,hp,div_one]
    exact ha.1 _ _
  have row (j : Fin (n+1)) : (dag bar T * A) 0 j = bar u * A 0 j := by
    simp [dag,T,headM,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨T,int_head hnu hv (int_one k n),?_,?_⟩
  · rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [row]
    simp only [T,headM,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,
      mul_zero,Finset.sum_const_zero,add_zero]
    rw [mul_right_comm,hu,inv_mul_cancel₀ h0]
  · intro j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [row]
    simp [T,headM,Matrix.one_apply]
    unfold v
    field_simp
    ring

include hn hb hu hl in
theorem orthogonal (A : M k n) (ha : integral A) (hs : dag bar A = A) :
    ∃ T : M k n, integral T ∧ dag bar T * A * T = 1 := by
  induction n with
  | zero =>
    exact ⟨1,int_one k 0,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨T,i,hT,hi⟩ := pivot bar hn hb hu A ha hs
      (integral_unit_entry hn ha (Nat.succ_pos n))
    obtain ⟨U,hU,h0⟩ := swap_zero bar (dag bar T * A * T) i
    have hTU := int_mul hn hT hU
    have hp : ‖(dag bar (T*U) * A * (T*U)) 0 0‖ = 1 := by
      rw [change_comp,h0,hi]
    obtain ⟨V,hV,h00,hrow⟩ := split_pivot bar hb hl _
      (change_int bar hn hb ha hTU) (change_herm bar hb hs (T*U)) hp
    let B := dag bar V * (dag bar (T*U) * A * (T*U)) * V
    have hB : integral B := change_int bar hn hb (change_int bar hn hb ha hTU) hV
    have hBs : dag bar B = B := change_herm bar hb (change_herm bar hb hs (T*U)) V
    have hcol (i : Fin n) : B i.succ 0 = 0 := by
      have e : bar (B 0 i.succ) = B i.succ 0 :=
        congrArg (fun Z : M k (n+1) => Z i.succ 0) hBs
      rw [← e,show B 0 i.succ = 0 from hrow i,map_zero]
    have hsub : dag bar (B.submatrix Fin.succ Fin.succ) = B.submatrix Fin.succ Fin.succ :=
      congrArg (fun Z : M k (n+1) => Z.submatrix Fin.succ Fin.succ) hBs
    obtain ⟨Y,hY,he⟩ := ih _ (step_down hB h00 hcol) hsub
    refine ⟨T*U*V*headM 1 0 Y, int_mul hn (int_mul hn hTU hV)
      (int_head (norm_one : ‖(1 : k)‖ = 1) (by simp) hY),?_⟩
    rw [change_comp,change_comp bar A (T*U) V]
    exact head_ortho bar h00 hrow hcol he

end UnitLat
end

section
namespace UnitLat

theorem congruent {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (bar : k ≃+* k) (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖)
    (hanti : ∃ b : k, ‖b‖ = 1 ∧ bar b = -b)
    (hu : ∃ u : k, ‖u‖ ≤ 1 ∧ ‖u + bar u‖ = 1)
    (hl : ∀ x : k, bar x = x → ‖x‖ = 1 → ∃ y, bar y * y = x)
    (x : M k n) (c : k) (hc : bar c = c)
    (ha : integral (c • gram bar x)) :
    ∃ y : M k n, integral y ∧ c • gram bar x = gram bar y := by
  obtain ⟨b,hb1,hbb⟩ := hanti
  let z := b^(n-1)
  have hz : ‖z‖ = 1 := by rw [show z = b^(n-1) from rfl,norm_pow,hb1,one_pow]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hstd : dag bar (z • std k n) = z • std k n := by
    rw [dag_smul,dag_std,std_tr,smul_smul]
    have hz' : bar z * (-1 : k)^(n-1) = z := by
      unfold z
      rw [map_pow,hbb,← mul_pow,neg_mul_neg,mul_one]
    rw [hz']
  have hh : dag bar (z • c • gram bar x) = z • c • gram bar x := by
    have he : z • c • gram bar x = c • (dag bar x * (z • std k n) * x) := by
      rw [mul_smul_comm,smul_mul_assoc,smul_comm z c]
      rfl
    rw [he,dag_smul,hc,change_herm bar hb hstd]
  obtain ⟨U,hU,heU⟩ := orthogonal bar hn hb hu hl _ (int_smul hz ha) hh
  obtain ⟨V,hV,heV⟩ := orthogonal bar hn hb hu hl _ (int_smul hz (std_integral k n)) hstd
  have e : dag bar U * (c • gram bar x) * U = dag bar V * std k n * V := by
    apply smul_right_injective _ hz0
    rw [mul_smul_comm,smul_mul_assoc] at heU heV
    exact heU.trans heV.symm
  refine ⟨V * U⁻¹,int_mul hn hV (int_inv hn hU),?_⟩
  have huinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U
    (Matrix.isUnit_iff_isUnit_det U |>.mp (int_unit hU))
  change _ = dag bar (V*U⁻¹) * std k n * (V*U⁻¹)
  rw [change_comp,← e,← change_comp,huinv,dag_one,one_mul,mul_one]

end UnitLat
end

section
namespace UnitLat

theorem parity {k : Type} [NontriviallyNormedField k] {n : ℕ} (bar : k ≃+* k)
    (π : k) (hp : π ≠ 0) (hn : ‖π‖ < 1)
    (hd : ∀ x : k, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖π‖^j)
    (hb : ∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖) (hs : integral (std k n))
    (x : M k n) (t : ℤ) (hx : IsUnit x) (ht : integral ((π ^ (-t)) • gram bar x)) :
    ∃ (r : ℤ) (e : ℕ), e ≤ 1 ∧ (e = 1 → Even n) ∧ t = 2*r+e := by
  obtain ⟨j, hj⟩ := hd x.det (x.isUnit_iff_isUnit_det.mp hx).ne_zero
  have hdag : (dag bar x).det = bar x.det := by
    rw [dag, Matrix.det_transpose, bar.map_det]
    rfl
  have hnorm := ht.2
  rw [Matrix.det_smul, Fintype.card_fin, gram, Matrix.det_mul, Matrix.det_mul,
    hdag, norm_mul, norm_pow, norm_zpow, norm_mul, norm_mul, hs.2, mul_one,
    (hb x.det).2, hj] at hnorm
  have hexp : -t * (n : ℤ) + (j+j) = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr hp) hn).injective
    change ‖π‖ ^ (-t * (n : ℤ) + (j+j)) = ‖π‖ ^ (0 : ℤ)
    rw [zpow_add₀ (norm_ne_zero_iff.mpr hp), zpow_mul, zpow_natCast,
      zpow_add₀ (norm_ne_zero_iff.mpr hp), zpow_zero]
    exact hnorm
  have heven : Even (t * (n : ℤ)) := by
    rw [neg_mul] at hexp
    exact ⟨j, by omega⟩
  refine ⟨t / 2, (t % 2).toNat, by omega, ?_, by omega⟩
  intro h
  have htodd : ¬Even t := Int.not_even_iff.mpr (by omega)
  exact (Int.even_natCast n).mp ((Int.even_mul.mp heven).resolve_left htodd)

end UnitLat
end

section
namespace UnitLat

theorem factor {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (bar : k ≃+* k) (π : k) (hp : π ≠ 0) (hπ : bar π = π)
    (x b y : M k n) (t r : ℤ) (e : ℕ) (ht : t = 2*r+e)
    (hx : IsUnit x) (hu : IsUnit b) (hy : integral y)
    (hg : gram bar b = (π ^ e) • std k n)
    (hs : ((π ^ (-t)) • gram bar x) = gram bar y) :
    ∃ g : M k n, (IsUnit g ∧ gram bar g = std k n) ∧ x = (π ^ r) • (g * b * y) := by
  let z := (π ^ r) • (b * y)
  have hz : IsUnit z := by
    rw [Matrix.isUnit_iff_isUnit_det, show z = (π ^ r) • (b * y) from rfl, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (zpow_ne_zero r hp))).mul
      ((b*y).isUnit_iff_isUnit_det.mp (hu.mul (int_unit hy)))
  have hby : gram bar (b * y) = (π ^ e) • gram bar y := by
    unfold gram at hg ⊢
    rw [change_comp, hg, mul_smul_comm, smul_mul_assoc]
  have hscale : gram bar z = gram bar x := by
    change dag bar ((π ^ r) • (b * y)) * std k n * ((π ^ r) • (b * y)) = _
    rw [dag_smul, map_zpow₀, hπ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    change (π ^ r) • (π ^ r) • gram bar (b * y) = _
    rw [hby, ← hs, smul_smul, smul_smul, smul_smul, ← zpow_natCast π e,
      ← zpow_add₀ hp, ← zpow_add₀ hp, ← zpow_add₀ hp]
    rw [show r + r + (e : ℤ) + -t = 0 by omega, zpow_zero, one_smul]
  let w := (↑hz.unit⁻¹ : M k n)
  have hzw : z * w = 1 := hz.mul_val_inv
  have hwz : w * z = 1 := hz.val_inv_mul
  refine ⟨x * w, ⟨hx.mul (Units.isUnit _), ?_⟩, ?_⟩
  · change dag bar (x*w) * std k n * (x*w) = _
    rw [change_comp]
    change dag bar w * gram bar x * w = _
    rw [← hscale, gram, ← change_comp, hzw, dag_one, one_mul, mul_one]
  · calc
      x = x * w * z := by rw [mul_assoc, hwz, mul_one]
      _ = _ := by rw [show z = (π ^ r) • (b * y) from rfl, mul_smul_comm, mul_assoc (x*w) b y]

end UnitLat
end

section
namespace UnitLat

theorem fix_eq {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (hn : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) {c : k} (hc : c ≠ 0)
    {g b y : M k n} (hg : IsUnit g) (hb : IsUnit b) (hy : integral y) (h : M k n) :
    integral ((c • (g*b*y))⁻¹ * h * (c • (g*b*y))) ↔
    integral (b⁻¹ * (g⁻¹*h*g)*b) := by
  have hy' := (Matrix.isUnit_iff_isUnit_det _).mp (int_unit hy)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp ((hg.mul hb).mul (int_unit hy))
  let : Invertible c := invertibleOfNonzero hc
  have he : (c • (g*b*y))⁻¹ * h * (c • (g*b*y)) =
      y⁻¹ * (b⁻¹ * (g⁻¹*h*g)*b) * y := by
    rw [Matrix.inv_smul (A := g*b*y) c hd, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, invOf_mul_self, one_smul, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [mul_assoc]
  rw [he]
  have hiy := int_inv hn hy
  constructor
  · intro hx
    have hm := int_mul hn hy (int_mul hn hx hiy)
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ hy',
      Matrix.mul_nonsing_inv_cancel_left _ _ hy'] at hm
  · exact fun hx => int_mul hn (int_mul hn hiy hx) hy

end UnitLat
end

section
namespace UnitLat

private theorem transport {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (u : G) (p q : G → Prop)
    (hc : ∀ h, p h ↔ q (u⁻¹ * h * u)) :
    (∃ w : V, w ≠ 0 ∧ ∀ h, p h → ρ h w = w) ↔
    (∃ w : V, w ≠ 0 ∧ ∀ h, q h → ρ h w = w) := by
  have nz (s : G) (w : V) (hw : w ≠ 0) : ρ s w ≠ 0 := by
    intro h
    apply hw
    have he := congrArg (ρ s⁻¹) h
    simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, map_zero] using he
  constructor
  · rintro ⟨w, hw, hf⟩
    refine ⟨ρ u⁻¹ w, nz _ _ hw, fun h hh => ?_⟩
    have hp : p (u * h * u⁻¹) := (hc _).mpr (by simpa [mul_assoc] using hh)
    calc
      ρ h (ρ u⁻¹ w) = ρ u⁻¹ (ρ (u * h * u⁻¹) w) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        simp [mul_assoc]
      _ = ρ u⁻¹ w := by rw [hf _ hp]
  · rintro ⟨w, hw, hf⟩
    refine ⟨ρ u w, nz _ _ hw, fun h hh => ?_⟩
    calc
      ρ h (ρ u w) = ρ u (ρ (u⁻¹ * h * u) w) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        simp [mul_assoc]
      _ = ρ u w := by rw [hf _ ((hc h).mp hh)]

private theorem map_group_inv {N : ℕ} {k G : Type} [Field k] [Group G]
    (g : G →* M k N) (u : G) : (g u)⁻¹ = g u⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])

theorem split_transport (N : ℕ) :
    ∀ (k G V : Type) [NontriviallyNormedField k] [Group G]
      [AddCommGroup V] [Module ℂ V] (g : G →* Matrix (Fin N) (Fin N) k)
      (ρ : G →* Module.End ℂ V),
      let ok := fun x : Matrix (Fin N) (Fin N) k => ∃ w : V, w ≠ 0 ∧
        ∀ h : G, (let y := x⁻¹*g h*x; ((∀ i j, ‖y i j‖ ≤ 1) ∧ ‖y.det‖ = 1) → ρ h w = w)
      (∀ x, (x ∈ Set.range g ↔ IsUnit x)) →
      (∃ x, IsUnit x ∧ ok x) → ∀ x, (IsUnit x → ok x) := by
  intro k G V _ _ _ _ g ρ ok hr h
  have ht (x : M k N) (hx : IsUnit x) : ok x ↔ ok 1 := by
    obtain ⟨u, rfl⟩ := (hr x).mpr hx
    apply transport ρ u (fun h => integral ((g u)⁻¹ * g h * g u))
      (fun h => integral ((1 : M k N)⁻¹ * g h * 1))
    intro h
    rw [map_group_inv, map_mul, map_mul, inv_one, one_mul, mul_one]
  obtain ⟨y, hy, fy⟩ := h
  exact fun x hx => (ht x hx).mpr ((ht y hy).mp fy)

theorem unitary_transport (N : ℕ) (k : Type) [NontriviallyNormedField k]
    (bar : k ≃+* k) (π : k) (_hπ : π ≠ 0) :
    let I := Fin N
    let A := Matrix I I k
    let P : A := Matrix.of (fun i j : I =>
      if i.val+j.val+1 = N then (-1 : k)^i.val else 0)
    let gram := fun x : A => (x.map bar).transpose * P * x
    let integral := fun x : A => (∀ i j, ‖x i j‖ ≤ 1) ∧ ‖x.det‖ = 1
    let unitary := fun x : A => IsUnit x ∧ gram x = P
    let d : A := Matrix.diagonal (fun i : I => if i.val < N/2 then π else 1)
    let base := fun e : ℕ => if e = 0 then (1 : A) else d
    let hyp := fun x : A => IsUnit x ∧ ∃ t : ℤ, integral ((π ^ (-t)) • gram x)
    let fixes := fun x g : A => integral (x⁻¹*g*x)
    (∀ (x : A) (t : ℤ), (IsUnit x → integral ((π ^ (-t)) • gram x) →
      ∃ (r : ℤ) (e : ℕ) (g y : A),
        e ≤ 1 ∧ (e = 1 → Even N) ∧ t = 2*r + e ∧
        unitary g ∧ integral y ∧ x = (π^r) • (g * base e * y) ∧
        ∀ h : A, (unitary h → (fixes x h ↔ fixes (base e) (g⁻¹*h*g))))) →
    ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (g : G →* A) (ρ : G →* Module.End ℂ V),
      let ok := fun x : A => ∃ w : V, w ≠ 0 ∧
        ∀ h : G, (fixes x (g h) → ρ h w = w)
      ((∀ x, (x ∈ Set.range g ↔ unitary x)) →
        (∃ x, hyp x ∧ ok x) →
        (Odd N → ∀ x, (hyp x → ok x)) ∧
        (Even N → ok 1 ∨ ok d)) := by
  intro I A P gram integral unitary d base hyp fixes hdec G V _ _ _ g ρ ok hr hex
  have ht (x : A) (hx : hyp x) :
      ∃ e : ℕ, e ≤ 1 ∧ (e = 1 → Even N) ∧ (ok x ↔ ok (base e)) := by
    obtain ⟨hu, t, htx⟩ := hx
    obtain ⟨_, e, m, _, he, hpar, _, hm, _, _, hf⟩ := hdec x t hu htx
    obtain ⟨u, rfl⟩ := (hr m).mpr hm
    refine ⟨e, he, hpar, transport ρ u (fun h => fixes x (g h))
      (fun h => fixes (base e) (g h)) ?_⟩
    intro h
    rw [map_mul, map_mul, ← map_group_inv]
    exact hf (g h) ((hr _).mp ⟨h, rfl⟩)
  obtain ⟨x, hx, fx⟩ := hex
  obtain ⟨e, he, hpar, hf⟩ := ht x hx
  have fbase := hf.mp fx
  constructor
  · intro hn y hy
    obtain ⟨j, hj, hjpar, hfy⟩ := ht y hy
    have hodd := Nat.not_even_iff_odd.mpr hn
    have he' : e ≠ 1 := fun h => hodd (hpar h)
    have hj' : j ≠ 1 := fun h => hodd (hjpar h)
    have he0 : e = 0 := by omega
    have hj0 : j = 0 := by omega
    exact hfy.mpr (by rw [hj0, ← he0]; exact fbase)
  · intro _
    rcases Nat.eq_zero_or_pos e with hz | hp
    · left
      simpa [base, hz] using fbase
    · right
      have he1 : e = 1 := by omega
      simpa [base, he1] using fbase

end UnitLat
end

theorem Conjectures.LanglandsBridges.UnitaryBaseChangeAndHyperspecialLattices : (by
  classical
  exact
    ∀ N : ℕ, 0 < N →
      let I := Fin N
      let M := Matrix I I ℂ
      let J : M := Matrix.of (fun i j : I =>
        if i.val+j.val+1 = N then (-1 : ℂ)^i.val else 0)
      let dual := fun x : M => (x⁻¹).transpose
      let θ := fun x : M => J⁻¹ * dual x * J
      let bc := fun x : M => x * θ x
      let same := fun x y : M => ∃ g : M, IsUnit g ∧ x*g = g*y
      let tw := fun x y : M => ∃ g : M, IsUnit g ∧ x * θ g = g*y
      let semi := fun x : M => ∃ (g : M) (w : I → ℂ),
        IsUnit g ∧ x*g = g*Matrix.diagonal w
      (∀ x y : M, (IsUnit x → IsUnit y →
        ((same x y ∧ same (dual x) (dual y)) ↔ same x y) ∧
        (semi (bc x) → semi (bc y) → (same (bc x) (bc y) ↔ tw x y)))) ∧
      (∀ (k G V : Type) [NontriviallyNormedField k] [Group G]
        [AddCommGroup V] [Module ℂ V] (g : G →* Matrix I I k)
        (ρ : G →* Module.End ℂ V),
        let ok := fun x : Matrix I I k => ∃ w : V, w ≠ 0 ∧
          ∀ h : G, (let y := x⁻¹*g h*x; ((∀ i j, ‖y i j‖ ≤ 1) ∧ ‖y.det‖ = 1) → ρ h w = w)
        (∀ x, (x ∈ Set.range g ↔ IsUnit x)) →
        (∃ x, IsUnit x ∧ ok x) → ∀ x, (IsUnit x → ok x)) ∧
      ∀ (k : Type) [NontriviallyNormedField k] (bar : k ≃+* k) (π : k),
        (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
        π ≠ 0 → ‖π‖ < 1 → bar π = π →
        (∀ x : k, (x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖π‖^j)) →
        (∀ x, bar (bar x) = x ∧ ‖bar x‖ = ‖x‖) →
        (∃ b : k, ‖b‖ = 1 ∧ bar b = -b) →
        (∃ u : k, ‖u‖ ≤ 1 ∧ ‖u + bar u‖ = 1) →
        (∀ x : k, (bar x = x → ‖x‖ = 1 → ∃ y, bar y * y = x)) →
        let A := Matrix I I k
        let P : A := Matrix.of (fun i j : I =>
          if i.val+j.val+1 = N then (-1 : k)^i.val else 0)
        let gram := fun x : A => (x.map bar).transpose * P * x
        let integral := fun x : A => (∀ i j, ‖x i j‖ ≤ 1) ∧ ‖x.det‖ = 1
        let unitary := fun x : A => IsUnit x ∧ gram x = P
        let d : A := Matrix.diagonal (fun i : I => if i.val < N/2 then π else 1)
        let base := fun e : ℕ => if e = 0 then (1 : A) else d
        let hyp := fun x : A => IsUnit x ∧ ∃ t : ℤ, integral ((π ^ (-t)) • gram x)
        let fixes := fun x g : A => integral (x⁻¹*g*x)
        (∀ (x : A) (t : ℤ), (IsUnit x → integral ((π ^ (-t)) • gram x) →
          ∃ (r : ℤ) (e : ℕ) (g y : A),
            e ≤ 1 ∧ (e = 1 → Even N) ∧ t = 2*r + e ∧
            unitary g ∧ integral y ∧ x = (π^r) • (g * base e * y) ∧
            ∀ h : A, (unitary h → (fixes x h ↔ fixes (base e) (g⁻¹*h*g))))) ∧
        ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
          (g : G →* A) (ρ : G →* Module.End ℂ V),
          let ok := fun x : A => ∃ w : V, w ≠ 0 ∧
            ∀ h : G, (fixes x (g h) → ρ h w = w)
          ((∀ x, (x ∈ Set.range g ↔ unitary x)) →
            (∃ x, hyp x ∧ ok x) →
            (Odd N → ∀ x, (hyp x → ok x)) ∧
            (Even N → ok 1 ∨ ok d))) := by
  classical
  intro N hn I M J dual θ bc same tw semi
  refine ⟨UnitLat.twist N hn UnitLat.poly_sqrt,UnitLat.split_transport N,?_⟩
  intro k _ bar π hna hp hlt hπ hd hb hb' hu hl A P gram integral unitary d base hyp fixes
  suffices hdec : ∀ (x : A) (t : ℤ), (IsUnit x → integral ((π ^ (-t)) • gram x) →
      ∃ (r : ℤ) (e : ℕ) (g y : A),
        e ≤ 1 ∧ (e = 1 → Even N) ∧ t = 2*r + e ∧
        unitary g ∧ integral y ∧ x = (π^r) • (g * base e * y) ∧
        ∀ h : A, (unitary h → (fixes x h ↔ fixes (base e) (g⁻¹*h*g)))) from
    ⟨hdec,UnitLat.unitary_transport N k bar π hp hdec⟩
  intro x t hx ht
  obtain ⟨r,e,he,hpar,hrel⟩ := UnitLat.parity bar π hp hlt hd hb (UnitLat.std_integral k N)
    x t hx ht
  obtain ⟨y,hy,hs⟩ := UnitLat.congruent bar hna hb hb' hu hl x (π ^ (-t))
    (by rw [map_zpow₀,hπ]) ht
  have hbse : IsUnit (base e) ∧ UnitLat.gram bar (base e) = (π ^ e) • UnitLat.std k N := by
    rcases (show e = 0 ∨ e = 1 by omega) with h | h
    · rw [h]
      change IsUnit (1 : UnitLat.M k N) ∧ UnitLat.gram bar (1 : UnitLat.M k N) = _
      rw [UnitLat.gram,UnitLat.dag_one,one_mul,mul_one,pow_zero,one_smul]
      exact ⟨isUnit_one,rfl⟩
    · rw [h,pow_one]
      exact ⟨UnitLat.scale_unit N π hp,UnitLat.scale_gram bar π hπ (hpar h)⟩
  obtain ⟨g,hg,hxy⟩ := UnitLat.factor bar π hp hπ x (base e) y t r e hrel hx hbse.1
    hy hbse.2 hs
  refine ⟨r,e,g,y,he,hpar,hrel,hg,hy,hxy,?_⟩
  intro h _
  rw [hxy]
  exact UnitLat.fix_eq hna (zpow_ne_zero r hp) hg.1 hbse.1 hy h
