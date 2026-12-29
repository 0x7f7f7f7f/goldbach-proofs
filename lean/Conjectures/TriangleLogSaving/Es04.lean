import Mathlib

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

def AbstractCycle : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Nonempty E] (l r : E → V)
    (_ : ∀ e f, l e ≠ r f) (_ : ∀ e f, l e = l f → r e = r f → e = f)
    (D B : ℕ) (_ : 1 ≤ D)
    (_ : ∀ i, (univ.filter fun e => l e = i).card ≤ D)
    (_ : ∀ i, (univ.filter fun e => r e = i).card ≤ D)
    (bad : E → E → Prop) (_ : ∀ e f, bad e f ↔ bad f e)
    (_ : ∀ e, (univ.filter (bad e)).card ≤ B),
    let m := (Fintype.card E : ℝ)
    let N := (Fintype.card V : ℝ)
    let t := m / (2*m/N)^16
    56 * (B:ℝ) * (D * t^(3/14:ℝ) + (D:ℝ)^2 * t^(2/7:ℝ)) < 1 →
    ∃ e : Fin 8 → E, (∀ i, ∃ f, l f = l (e (i+1)) ∧ r f = r (e i)) ∧
      ∀ i j, i ≠ j → ¬ bad (e i) (e j)

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

section
variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem esSumCons (n : ℕ) (f : (Fin (n+1) → E) → ℝ) :
    ∑ v, f v = ∑ x : E, ∑ v : Fin n → E, f (Fin.cons x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => E) f, Fintype.sum_prod_type]
  rfl

private def esPath (H : Matrix E E ℝ) (b : E) : ∀ n : ℕ, E → (Fin n → E) → ℝ
  | 0, x, _ => H x b
  | n+1, x, v => H x (v 0) * esPath H b n (v 0) (Fin.tail v)

private theorem esCount (H : Matrix E E ℝ) (b : E) (n : ℕ) (x : E) :
    ∑ v, esPath H b n x v = (H^(n+1)) x b := by
  induction n generalizing x with
  | zero => simp [esPath]
  | succ n ih =>
    rw [esSumCons, pow_succ' H (n+1), Matrix.mul_apply]
    simp only [esPath, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih]

private theorem esCut (H : Matrix E E ℝ) (b : E) (n : ℕ) (x : E)
    (P : E → Prop) (k : Fin n) :
    (∑ v : Fin n → E, if P (v k) then esPath H b n x v else 0) =
      ∑ f : E, if P f then (H^(k.val+1)) x f * (H^(n-k.val)) f b else 0 := by
  induction n generalizing x with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [esSumCons]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, esPath, Fin.tail_cons, Fin.val_zero, Nat.sub_zero, zero_add,
        pow_one, sum_ite_irrel, sum_const_zero, ← Finset.mul_sum, esCount]
    | succ k =>
      simp only [Fin.cons_succ, esPath, Fin.cons_zero, Fin.tail_cons, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub]
      have e (a b : ℝ) (p : Prop) [Decidable p] :
          (if p then a*b else 0) = a*(if p then b else 0) := by split <;> simp
      simp_rw [e, ← Finset.mul_sum, ih, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro f _
      by_cases h : P f
      · simp only [h, ↓reduceIte, pow_succ' H (k.val+1), Matrix.mul_apply, sum_mul, mul_assoc]
      · simp [h]

private def esWeight (H : Matrix E E ℝ) (v : Fin 8 → E) :=
  ∏ i, H (v i) (v (i+1))

omit [Fintype E] [DecidableEq E] in
private theorem esConsWeight (H : Matrix E E ℝ) (x : E) (v : Fin 7 → E) :
    esWeight H (Fin.cons x v) = esPath H x 7 x v := by
  simp only [esWeight, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, esPath, Fin.tail]
  rfl

private theorem esTrace (H : Matrix E E ℝ) :
    ∑ v, esWeight H v = (H^8).trace := by
  rw [esSumCons, Matrix.trace]
  refine sum_congr rfl fun x _ => ?_
  simp only [esConsWeight, esCount, diag_apply]

private theorem esCutCycle (H : Matrix E E ℝ) (bad : E → E → Prop) (k : Fin 7) :
    (∑ v : Fin 8 → E, if bad (v 0) (v k.succ) then esWeight H v else 0) =
      ∑ x : E, ∑ f : E, if bad x f then
        (H^(k.val+1)) x f * (H^(8-(k.val+1))) f x else 0 := by
  rw [esSumCons]
  refine sum_congr rfl fun x _ => ?_
  simp only [esConsWeight, Fin.cons_zero, Fin.cons_succ, esCut, Nat.succ_sub_succ_eq_sub]

omit [DecidableEq E] in
private theorem esRotate (H : Matrix E E ℝ) (bad : E → E → Prop) (i k : Fin 8) :
    (∑ v : Fin 8 → E, if bad (v i) (v (i+k)) then esWeight H v else 0) =
      ∑ v : Fin 8 → E, if bad (v 0) (v k) then esWeight H v else 0 := by
  refine Fintype.sum_equiv ((Equiv.addLeft i).symm.arrowCongr (Equiv.refl E)) _ _ ?_
  intro v
  change (if bad (v i) (v (i+k)) then esWeight H v else 0) =
    if bad (v (i+0)) (v (i+k)) then esWeight H (fun a => v (i+a)) else 0
  rw [add_zero]
  congr 1
  symm
  refine Fintype.prod_equiv (Equiv.addLeft i) _ _ ?_
  intro x
  change H (v (i+x)) (v (i+(x+1))) = H (v (i+x)) (v (i+x+1))
  rw [add_assoc]

private theorem esOffset (i j : Fin 8) (h : i ≠ j) :
    ∃ k : Fin 7, k.val+1 ≤ 4 ∧ (i+k.succ = j ∨ j+k.succ = i) := by
  revert i j
  decide

private def esPairs := univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2

private theorem esCard : esPairs.card = 28 := by decide

private theorem esPairBound (H : Matrix E E ℝ) (bad : E → E → Prop)
    (hs : ∀ i j, bad i j ↔ bad j i) (T : ℝ)
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∑ e : E, ∑ f : E, if bad e f then (H^k) e f * (H^(8-k)) f e else 0) ≤ T)
    (i j : Fin 8) (hij : i ≠ j) :
    (∑ v : Fin 8 → E, if bad (v i) (v j) then esWeight H v else 0) ≤ T := by
  obtain ⟨k,hk,h⟩ := esOffset i j hij
  have h₀ := hb (k.val+1) (by omega) hk
  rw [← esCutCycle H bad k] at h₀
  rcases h with h | h
  · rw [←h, esRotate]
    exact h₀
  · rw [←h]
    refine le_trans (le_of_eq ?_) ((esRotate H bad j k.succ).le.trans h₀)
    exact sum_congr rfl fun v _ => if_congr (hs _ _) rfl rfl

end

theorem cycleAvoid {E : Type} [Fintype E] [DecidableEq E] (H : Matrix E E ℝ)
    (hn : ∀ i j, 0 ≤ H i j) (bad : E → E → Prop)
    (hs : ∀ i j, bad i j ↔ bad j i) (T : ℝ)
    (ht : 28*T < (H^8).trace)
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∑ e : E, ∑ f : E, if bad e f then (H^k) e f * (H^(8-k)) f e else 0) ≤ T) :
    ∃ e : Fin 8 → E, (∀ i, H (e i) (e (i+1)) ≠ 0) ∧
      ∀ i j, i ≠ j → ¬ bad (e i) (e j) := by
  by_contra hnone
  let W := fun (p : Fin 8 × Fin 8) (v : Fin 8 → E) =>
    if bad (v p.1) (v p.2) then esWeight H v else 0
  have hnW (v : Fin 8 → E) (p : Fin 8 × Fin 8) (_ : p ∈ esPairs) :
      0 ≤ W p v := by
    unfold W
    split
    · exact prod_nonneg fun _ _ => hn _ _
    · exact le_rfl
  have cover (v : Fin 8 → E) : esWeight H v ≤ ∑ p ∈ esPairs, W p v := by
    by_cases h : esWeight H v = 0
    · rw [h]
      exact sum_nonneg (hnW v)
    have hv (i : Fin 8) : H (v i) (v (i+1)) ≠ 0 :=
      fun hi => h (prod_eq_zero (mem_univ i) hi)
    have hbad : ∃ i j : Fin 8, i ≠ j ∧ bad (v i) (v j) := by
      by_contra! hgood
      exact hnone ⟨v,hv,hgood⟩
    obtain ⟨i,j,hij,hvij⟩ := hbad
    have help (a b : Fin 8) (hab : a < b) (hvab : bad (v a) (v b)) :
        esWeight H v ≤ ∑ p ∈ esPairs, W p v := by
      have mem : (a,b) ∈ esPairs := mem_filter.mpr ⟨mem_univ _,hab⟩
      simpa only [W,hvab,↓reduceIte] using single_le_sum (hnW v) mem
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact help i j hlt hvij
    · exact help j i hgt ((hs _ _).mp hvij)
  apply ht.not_ge
  calc
    (H^8).trace = ∑ v, esWeight H v := (esTrace H).symm
    _ ≤ ∑ v, ∑ p ∈ esPairs, W p v := sum_le_sum fun v _ => cover v
    _ = ∑ p ∈ esPairs, ∑ v, W p v := sum_comm
    _ ≤ ∑ _p ∈ esPairs, T := by
      refine sum_le_sum fun p hp => ?_
      exact esPairBound H bad hs T hb p.1 p.2 (mem_filter.mp hp).2.ne
    _ = 28*T := by rw [sum_const, esCard, nsmul_eq_mul]; norm_num

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

private lemma esBSym {V : Type} (A : Matrix V V ℝ) (hs : Aᵀ = A) (i j : V) :
    A i j = A j i := by
  exact (congrArg (fun M : Matrix V V ℝ => M j i) hs)

private lemma esBSqSum {V : Type} [Fintype V] (f : V → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card V:ℝ) * ∑ i, (f i)^2 := by
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) f

private lemma esBAvg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) :
    ((∑ i, ∑ j, A i j) / (Fintype.card V : ℝ))^2 ≤
      (∑ i, ∑ j, (A^2) i j) / (Fintype.card V : ℝ) := by
  have ht : (∑ i, ∑ j, (A^2) i j) = ∑ k, (∑ i, A k i)^2 := by
    simp only [sq, Matrix.mul_apply]
    conv_lhs => enter [2, i]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, esBSym A hs i k]
  rw [ht, div_pow, div_le_iff₀ (by positivity), sq (Fintype.card V:ℝ), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), mul_comm _ (Fintype.card V:ℝ)]
  exact esBSqSum (fun i => ∑ j, A i j)

private lemma esBLast {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) :
    ((∑ i, ∑ j, A i j) / (Fintype.card V : ℝ))^2 ≤ (A^2).trace := by
  have ht : (A^2).trace = ∑ i, ∑ j, (A i j)^2 := by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [esBSym A hs j i]
  rw [ht, div_pow, div_le_iff₀ (by positivity), mul_comm]
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sq]
    using esBSqSum (fun x : V × V => A x.1 x.2)

theorem tracePower {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) :
    ((∑ i, ∑ j, A i j) / (Fintype.card V : ℝ))^16 ≤ (A^16).trace := by
  have h₂ := esBAvg A hs
  have h₄ := (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans
    (esBAvg (A^2) (by rw [transpose_pow, hs]))
  have h₈ := (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans
    (esBAvg ((A^2)^2) (by simp only [transpose_pow, hs]))
  have h₁₆ := (pow_le_pow_left₀ (sq_nonneg _) h₈ 2).trans
    (esBLast (((A^2)^2)^2) (by simp only [transpose_pow, hs]))
  simpa only [← pow_mul, Nat.reduceMul] using h₁₆

private lemma esBInterpolate (P : ℕ → ℝ) (hn : ∀ i, 0 ≤ P i)
    (hc : ∀ i, P (i+1)^2 ≤ P i * P (i+2)) (j : ℕ) (hj : j ≤ 7) :
    (P j)^7 ≤ (P 0)^(7-j) * (P 7)^j := by
  by_cases hz : P j = 0
  · rw [hz, zero_pow (by decide : 7 ≠ 0)]
    exact mul_nonneg (pow_nonneg (hn 0) _) (pow_nonneg (hn 7) _)
  by_cases hj0 : j = 0
  · simp [hj0]
  have hs (i : ℕ) (hi : 0 < P (i+1)) : 0 < P i ∧ 0 < P (i+2) := by
    have h := (sq_pos_of_pos hi).trans_le (hc i)
    exact ⟨pos_of_mul_pos_left h (hn _), pos_of_mul_pos_right h (hn _)⟩
  have ho : 0 < P 1 := by
    have hdown (n : ℕ) : 0 < P (n+1) → 0 < P 1 := by
      induction n with
      | zero => exact id
      | succ n ih => exact fun hh => ih (hs (n+1) hh).1
    apply hdown (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact (hn j).lt_of_ne (Ne.symm hz)
  have hp (i : ℕ) : 0 < P i := by
    cases i with
    | zero => exact (hs 0 ho).1
    | succ i =>
      induction i with
      | zero => exact ho
      | succ i ih => exact (hs i ih).2
  have hl (i : ℕ) : 2 * Real.log (P (i+1)) ≤ Real.log (P i) + Real.log (P (i+2)) := by
    have ht := Real.log_le_log (sq_pos_of_pos (hp _)) (hc i)
    rw [Real.log_pow, Real.log_mul (hp i).ne' (hp (i+2)).ne'] at ht
    norm_num at ht
    exact ht
  apply (Real.log_le_log_iff (pow_pos (hp _) _) (mul_pos (pow_pos (hp _) _)
    (pow_pos (hp _) _))).mp
  rw [Real.log_mul (pow_pos (hp _) _).ne' (pow_pos (hp _) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := hl 3
  have h₄ := hl 4
  have h₅ := hl 5
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  interval_cases j <;> norm_num <;> linarith

private lemma esBCS {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (i j : V) (p q : ℕ) :
    ((A^(p+q)) i j)^2 ≤ (A^(p+p)) i i * (A^(q+q)) j j := by
  have he (u v : ℕ) (x y : V) :
      (A^(u+v)) x y = ∑ t, (A^u) x t * (A^v) y t := by
    rw [pow_add, Matrix.mul_apply]
    refine sum_congr rfl fun t _ => ?_
    rw [esBSym (A^v) (by rw [transpose_pow, hs]) t y]
  rw [he p q, he p p, he q q]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ
    (fun t => (A^p) i t) (fun t => (A^q) j t)

private lemma esBDiagonal {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (hn : ∀ i j, 0 ≤ A i j) (x : V)
    (j : ℕ) (hj : j ≤ 7) :
    ((A^(2*j+2)) x x)^7 ≤ ((A^2) x x)^(7-j) * ((A^16) x x)^j := by
  let P (n : ℕ) := (A^(2*n+2)) x x
  have hc (i : ℕ) : P (i+1)^2 ≤ P i * P (i+2) := by
    have ht := esBCS A hs x x (i+1) (i+3)
    rw [show i+1+(i+3) = 2*(i+1)+2 by omega, show i+1+(i+1) = 2*i+2 by omega,
      show i+3+(i+3) = 2*(i+2)+2 by omega] at ht
    exact ht
  exact esBInterpolate P (fun _ => Matrix.pow_apply_nonneg hn _ x x) hc j hj

private lemma esBPair {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A)
    (x y : V) (i j : ℕ) :
    ((A^(i+j+2)) x y)^14 ≤ ((A^(2*i+2)) x x)^7 * ((A^(2*j+2)) y y)^7 := by
  have ht := pow_le_pow_left₀ (sq_nonneg _) (esBCS A hs x y (i+1) (j+1)) 7
  rw [← pow_mul, mul_pow, show i+1+(j+1) = i+j+2 by omega,
    show i+1+(i+1) = 2*i+2 by omega, show j+1+(j+1) = 2*j+2 by omega] at ht
  exact ht

theorem stepOne {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (hn : ∀ i j, 0 ≤ A i j) (a b c d : V)
    (h : A a b ≤ 1) :
    (A a b * (A^13) c d)^14 ≤
      ((A^2) c c)^2 * (A^2) d d * ((A^16) c c)^5 * ((A^16) d d)^6 := by
  have hup := esBDiagonal A hs hn c 5 (by decide)
  have hvp := esBDiagonal A hs hn d 6 (by decide)
  calc
    _ ≤ ((A^13) c d)^14 :=
      pow_le_pow_left₀ (mul_nonneg (hn _ _) (Matrix.pow_apply_nonneg hn _ _ _))
        (mul_le_of_le_one_left (Matrix.pow_apply_nonneg hn _ _ _) h) _
    _ ≤ _ := by
      refine (esBPair A hs c d 5 6).trans ?_
      refine (mul_le_mul hup hvp (pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _)
        ((pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _).trans hup)).trans_eq ?_
      norm_num
      ring

private lemma esBBound {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (hn : ∀ i j, 0 ≤ A i j)
    (D : ℝ) (hd : ∀ i, (A^2) i i ≤ D) (x : V) (j : ℕ) (hj : j ≤ 6) :
    ((A^(2*j+2)) x x)^7 ≤ D^(6-j) * (A^2) x x * ((A^16) x x)^j := by
  refine (esBDiagonal A hs hn x j (by omega)).trans ?_
  rw [show 7-j = 6-j+1 by omega, pow_succ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Matrix.pow_apply_nonneg hn _ _ _) (hd x) _)
    (Matrix.pow_apply_nonneg hn _ _ _)) (pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _)

private lemma esBTwo {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (hn : ∀ i j, 0 ≤ A i j)
    (D : ℝ) (hd : ∀ i, (A^2) i i ≤ D) (x y : V) (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) :
    ((A^(i+j+2)) x y)^14 ≤
      D^(6-i) * (A^2) x x * ((A^16) x x)^i * (D^(6-j) * (A^2) y y * ((A^16) y y)^j) := by
  have hu := esBBound A hs hn D hd x i hi
  have hv := esBBound A hs hn D hd y j hj
  exact (esBPair A hs x y i j).trans (mul_le_mul hu hv
    (pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _)
    ((pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _).trans hu))

theorem stepMany {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hs : Aᵀ = A) (hn : ∀ i j, 0 ≤ A i j)
    (D : ℝ) (hd : ∀ i, (A^2) i i ≤ D) (a b c d : V) (k : ℕ)
    (hk : 2 ≤ k) (hl : k ≤ 4) :
    ((A^(2*k-1)) a b * (A^(15-2*k)) c d)^14 ≤
      D^14 * ((A^2) a a * (A^2) b b * (A^2) c c * (A^2) d d) *
      (((A^16) a a)^(k-2) * ((A^16) b b)^(k-1) * ((A^16) c c)^(6-k) * ((A^16) d d)^(7-k)) := by
  have hu := esBTwo A hs hn D hd a b (k-2) (k-1) (by omega) (by omega)
  have hv := esBTwo A hs hn D hd c d (6-k) (7-k) (by omega) (by omega)
  rw [show k-2+(k-1)+2 = 2*k-1 by omega] at hu
  rw [show 6-k+(7-k)+2 = 15-2*k by omega] at hv
  rw [mul_pow]
  refine (mul_le_mul hu hv (pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _)
    ((pow_nonneg (Matrix.pow_apply_nonneg hn _ _ _) _).trans hu)).trans_eq ?_
  have hsum : 6-(k-2) + (6-(k-1)) + (6-(6-k)) + (6-(7-k)) = 14 := by omega
  rw [← hsum, pow_add, pow_add, pow_add]
  ac_rfl

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

private theorem ccAMGM {α ι : Type} [Fintype ι] (s : Finset α)
    (L M : ℝ) (hm : 0 ≤ M) (w : ι → ℕ) (hw : ∑ i, w i = 14)
    (z : ι → α → ℝ)
    (hz : ∀ i, (∀ a, 0 ≤ z i a) ∧ ∑ a ∈ s, z i a ≤ L)
    (v : α → ℝ) (hv : ∀ a, (v a)^14 ≤ M^14 * ∏ i, z i a ^ w i) :
    ∑ a ∈ s, v a ≤ M * L := by
  have hw' : ∑ i, (w i : ℝ) = ((14 : ℕ) : ℝ) := by rw [← Nat.cast_sum, hw]
  calc
    _ ≤ ∑ a ∈ s, M * ((∑ i, (w i : ℝ) * z i a) / ((14:ℕ):ℝ)) := by
      refine sum_le_sum fun a _ => ?_
      have h := Real.geom_mean_le_arith_mean univ (fun i => (w i : ℝ)) (fun i => z i a)
        (fun _ _ => Nat.cast_nonneg _) (by rw [hw']; norm_num) (fun i _ => (hz i).1 a)
      simp only [hw', Real.rpow_natCast] at h
      have hp : 0 ≤ ∏ i, z i a ^ w i := prod_nonneg fun i _ => pow_nonneg ((hz i).1 a) _
      apply le_trans _ (mul_le_mul_of_nonneg_left h hm)
      apply le_of_pow_le_pow_left₀ (n := 14) (by decide)
        (mul_nonneg hm (Real.rpow_nonneg hp _))
      rw [mul_pow, Real.rpow_inv_natCast_pow hp (by decide : 14 ≠ (0:ℕ))]
      exact hv a
    _ ≤ M * L := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ hm
      calc
        _ ≤ (∑ i, (w i : ℝ) * L) / ((14:ℕ):ℝ) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          refine sum_le_sum fun i _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hz i).2 (Nat.cast_nonneg _)
        _ = L := by rw [← sum_mul, hw']; push_cast; ring

private theorem ccLeft {E : Type} [Fintype E]
    (bad : E → E → Prop) (B : ℕ) (hb : ∀ i, (univ.filter (bad i)).card ≤ B)
    (D : ℝ) (X : E → ℝ) (hx : ∀ e, 0 ≤ X e) (hX : ∑ e, X e ≤ D) :
    (∑ a ∈ univ.filter (fun a : E × E => bad a.1 a.2), X a.1) ≤ B*D := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg B))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter (bad i) (fun _ => X i), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i)) (hx i)

private theorem ccBoth {E : Type} [Fintype E]
    (bad : E → E → Prop) (hs : ∀ i j, bad i j ↔ bad j i)
    (B : ℕ) (hb : ∀ i, (univ.filter (bad i)).card ≤ B)
    (D d : ℝ) (hd : 0 < d) (X : E → ℝ) (hx : ∀ e, 0 ≤ X e) (hX : ∑ e, X e ≤ D*d) :
    let good := fun z : E × E → ℝ => (∀ a, 0 ≤ z a) ∧
      (∑ a ∈ univ.filter (fun a : E × E => bad a.1 a.2), z a) ≤ B*D
    good (fun a => X a.1 / d) ∧ good (fun a => X a.2 / d) := by
  have hx' : ∀ e, 0 ≤ X e / d := fun i => div_nonneg (hx i) hd.le
  have hX' : ∑ e, X e / d ≤ D := by
    rw [← Finset.sum_div, div_le_iff₀ hd]
    exact hX
  have h := ccLeft bad B hb D (fun e => X e / d) hx' hX'
  refine ⟨⟨fun a => hx' _, h⟩, ⟨fun a => hx' _, ?_⟩⟩
  rw [Finset.sum_filter, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [hs f e]

private theorem ccLarge (m C D : ℝ) (hm : 0 < m) (hc : 0 < C)
    (a b c d e f g h : ℝ) (r s t u : ℕ) (ht : r + s + t + u = 10) :
    D^14 * (a*b*c*d) * (e^r * f^s * g^t * h^u) =
    (D * ((m/C)^(2/7:ℝ)*C))^14 *
      ((a/m) * (b/m) * (c/m) * (d/m) * ((e/C)^r * (f/C)^s * (g/C)^t * (h/C)^u)) := by
  have hd : ((m/C)^(2/7:ℝ)) ^ (14:ℕ) = (m/C)^4 := by
    rw [← Real.rpow_mul_natCast (by positivity),
      (show (2/7:ℝ) * ↑(14:ℕ) = ↑(4:ℕ) by norm_num), Real.rpow_natCast]
  have hp : (e/C)^r * (f/C)^s * (g/C)^t * (h/C)^u =
      (e^r * f^s * g^t * h^u) / C^10 := by
    simp only [div_pow, div_mul_div_comm, ← pow_add, ht]
  rw [mul_pow, mul_pow, hd, hp]
  field_simp

set_option maxHeartbeats 750000 in
theorem conflictCost {E : Type} [Fintype E] [DecidableEq E]
    (bad : E → E → Prop) (hs : ∀ i j, bad i j ↔ bad j i)
    (B : ℕ) (hb : ∀ i, (univ.filter (bad i)).card ≤ B)
    (m C D : ℝ) (hm : 0 < m) (hc : 0 < C) (hd : 0 < D)
    (X Y P Q : E → ℝ)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hX : ∑ i, X i ≤ D*m) (hY : ∑ i, Y i ≤ D*m)
    (hP : ∑ i, P i ≤ D*C) (hQ : ∑ i, Q i ≤ D*C)
    (v : E → E → ℝ) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 4)
    (h1 : k = 1 → ∀ e f, (v e f)^14 ≤ Y f^2 * X e * Q f^5 * P e^6)
    (h2 : 2 ≤ k → ∀ e f, (v e f)^14 ≤
      D^14 * (Y e * X f * Y f * X e) *
       (Q e^(k-2) * P f^(k-1) * Q f^(6-k) * P e^(7-k))) :
    (∑ e, ∑ f, if bad e f then v e f else 0) ≤
      B * (D * (m/C)^(3/14:ℝ) + D^2 * (m/C)^(2/7:ℝ)) * C := by
  let s := univ.filter (fun a : E × E => bad a.1 a.2)
  let z : Fin 8 → E × E → ℝ := ![
    fun a => Y a.1 / m, fun a => X a.2 / m,
    fun a => Y a.2 / m, fun a => X a.1 / m,
    fun a => Q a.1 / C, fun a => P a.2 / C,
    fun a => Q a.2 / C, fun a => P a.1 / C]
  have hz : ∀ i, (∀ a, 0 ≤ z i a) ∧ ∑ a ∈ s, z i a ≤ B*D := by
    have X' := ccBoth bad hs B hb D m hm X hx hX
    have Y' := ccBoth bad hs B hb D m hm Y hy hY
    have P' := ccBoth bad hs B hb D C hc P hp hP
    have Q' := ccBoth bad hs B hb D C hc Q hq hQ
    intro i
    fin_cases i
    · exact Y'.1
    · exact X'.2
    · exact Y'.2
    · exact X'.1
    · exact Q'.1
    · exact P'.2
    · exact Q'.2
    · exact P'.1
  have hv : (∑ e, ∑ f, if bad e f then v e f else 0) = ∑ a ∈ s, v a.1 a.2 := by
    unfold s
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hv]
  by_cases hk1 : k = 1
  · refine le_trans (ccAMGM s (B*D) ((m/C)^(3/14:ℝ)*C) (by positivity)
      ![0,0,2,1,0,0,5,6] (by simp [Fin.sum_univ_succ]) z hz (fun a => v a.1 a.2) ?_) ?_
    · rintro ⟨e,f⟩
      refine (h1 hk1 e f).trans_eq ?_
      have hd' : ((m/C)^(3/14:ℝ)) ^ (14:ℕ) = (m/C)^3 := by
        rw [← Real.rpow_mul_natCast (by positivity),
          (show (3/14:ℝ) * ↑(14:ℕ) = ↑(3:ℕ) by norm_num), Real.rpow_natCast]
      rw [mul_pow, hd']
      simp [z, Fin.prod_univ_succ]
      field_simp
    · rw [mul_add, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · have hk2 : 2 ≤ k := by omega
    refine le_trans (ccAMGM s (B*D) (D * ((m/C)^(2/7:ℝ)*C)) (by positivity)
      ![1,1,1,1,k-2,k-1,6-k,7-k] (by simp [Fin.sum_univ_succ]; omega)
      z hz (fun a => v a.1 a.2) ?_) ?_
    · rintro ⟨e,f⟩
      refine (h2 hk2 e f).trans_eq ?_
      rw [ccLarge m C D hm hc _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
      simp [z, Fin.prod_univ_succ, mul_assoc]
    · rw [mul_add, add_mul]
      exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def sel (l : E → V) : Matrix V E ℝ :=
  Matrix.of fun i e => if l e = i then 1 else 0

def bi (l r : E → V) := sel l * (sel r)ᵀ + sel r * (sel l)ᵀ

def jump (l r : E → V) := (sel r)ᵀ * bi l r * sel l

omit [Fintype V] [DecidableEq E] in
theorem biSym (l r : E → V) : (bi l r)ᵀ = bi l r := by
  rw [bi, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, add_comm]

omit [Fintype E] [DecidableEq E] in
theorem sampleEntry (A : Matrix V V ℝ) (l r : E → V) (e f : E) :
    ((sel r)ᵀ * A * sel l) e f = A (r e) (l f) := by
  simp [Matrix.mul_apply, sel]

omit [Fintype E] [DecidableEq E] in
theorem selZero {l r : E → V} (h : ∀ e f, l e ≠ r f) :
    (sel r)ᵀ * sel l = 0 := by
  ext e f
  simp [Matrix.mul_apply, sel, Ne.symm (h f e)]

omit [DecidableEq E] in
theorem jumpSquare {l r : E → V} (h : ∀ e f, l e ≠ r f) :
    (sel r)ᵀ * (bi l r)^2 = jump l r * (sel r)ᵀ := by
  have hv : (sel r)ᵀ * bi l r * sel r = 0 := by
    have hv' := selZero (l := r) (r := l) (fun e f => (h f e).symm)
    rw [bi, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, selZero h,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.mul_assoc, Matrix.mul_assoc,
      hv', Matrix.mul_zero, Matrix.mul_zero]
  rw [pow_two, ← Matrix.mul_assoc]
  calc
    _ = ((sel r)ᵀ * bi l r) * (sel l * (sel r)ᵀ + sel r * (sel l)ᵀ) := rfl
    _ = _ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ (sel r), hv,
        Matrix.zero_mul, add_zero, jump]

theorem jumpPower {l r : E → V} (h : ∀ e f, l e ≠ r f) (k : ℕ) :
    (sel r)ᵀ * (bi l r)^(2*k) = (jump l r)^k * (sel r)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, jumpSquare h,
      ← Matrix.mul_assoc, pow_succ]

theorem jumpOdd {l r : E → V} (h : ∀ e f, l e ≠ r f) (k : ℕ) :
    (sel r)ᵀ * (bi l r)^(2*k+1) * sel l = (jump l r)^(k+1) := by
  rw [pow_succ, ← Matrix.mul_assoc, jumpPower h, Matrix.mul_assoc, Matrix.mul_assoc,
    pow_succ, jump, Matrix.mul_assoc (sel r)ᵀ]

theorem jumpEntry {l r : E → V} (h : ∀ e f, l e ≠ r f) (k : ℕ) (hk : 1 ≤ k) (e f : E) :
    ((jump l r)^k) e f = ((bi l r)^(2*k-1)) (r e) (l f) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [show 2*(k+1)-1=2*k+1 by omega, ← jumpOdd h, sampleEntry]

theorem biTrace {l r : E → V} (h : ∀ e f, l e ≠ r f) :
    ((bi l r)^16).trace = 2 * ((jump l r)^8).trace := by
  have h1 : (((bi l r)^15) * (sel l * (sel r)ᵀ)).trace = ((jump l r)^8).trace := by
    rw [trace_mul_cycle', ← Matrix.mul_assoc]
    exact congrArg Matrix.trace (jumpOdd h 7)
  have h2 : (((bi l r)^15) * (sel r * (sel l)ᵀ)).trace = ((jump l r)^8).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_pow,
      biSym, trace_mul_comm]
    exact h1
  change ((bi l r)^(15+1)).trace = _
  rw [pow_succ]
  change (((bi l r)^15) * (sel l * (sel r)ᵀ + sel r * (sel l)ᵀ)).trace = _
  rw [Matrix.mul_add, trace_add, h1, h2, two_mul]

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
theorem selEntry {l r : E → V} (hi : ∀ e f, l e = l f → r e = r f → e = f)
    (i j : V) :
    (sel l * (sel r)ᵀ) i j = if ∃ e, l e = i ∧ r e = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  split
  · rename_i h
    obtain ⟨e,rfl,rfl⟩ := h
    rw [sum_eq_single e]
    · simp [sel]
    · intro b _ hb
      by_cases hh : l b = l e
      · have h' : r b ≠ r e := fun h => hb (hi _ _ hh h)
        simp [sel,h']
      · simp [sel,hh]
    · simp
  · rename_i h
    apply sum_eq_zero
    intro e _
    by_cases hh : l e = i
    · have h' : r e ≠ j := fun he => h ⟨e,hh,he⟩
      simp [sel,h']
    · simp [sel,hh]

omit [Fintype V] in
theorem biEntry {l r : E → V} (h : ∀ e f, l e ≠ r f)
    (hi : ∀ e f, l e = l f → r e = r f → e = f) (i j : V) :
    bi l r i j = if ∃ e, (l e = i ∧ r e = j) ∨ (r e = i ∧ l e = j) then 1 else 0 := by
  have hi' : ∀ e f, r e = r f → l e = l f → e = f := fun e f a b => hi e f b a
  rw [bi, Matrix.add_apply, selEntry hi, selEntry hi']
  split_ifs <;> norm_num1
  all_goals exfalso; grind

theorem selRow (l r : E → V) (i : V) :
    ∑ j, (sel l * (sel r)ᵀ) i j = ((univ.filter fun e => l e = i).card : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  simp [sel, sum_boole]

theorem biMass (l r : E → V) : (∑ i, ∑ j, bi l r i j) = 2 * (Fintype.card E : ℝ) := by
  have h (a : E → V) : (∑ i, ((univ.filter fun e => a e = i).card : ℝ)) = Fintype.card E := by
    simpa using (sum_fiberwise univ a (fun _ => (1:ℝ)))
  simp only [bi, Matrix.add_apply, sum_add_distrib, selRow, h, two_mul]

theorem biDegree {l r : E → V} (h : ∀ e f, l e ≠ r f)
    (hi : ∀ e f, l e = l f → r e = r f → e = f)
    (D : ℕ) (hl : ∀ i, (univ.filter fun e => l e = i).card ≤ D)
    (hr : ∀ i, (univ.filter fun e => r e = i).card ≤ D)
    (i : V) : (bi l r ^ 2) i i ≤ D := by
  rw [pow_two, Matrix.mul_apply]
  have hh : ∀ j, bi l r j i = bi l r i j := by
    intro j
    exact congrArg (fun M : Matrix V V ℝ => M i j) (biSym l r)
  have he : ∀ j, bi l r i j * bi l r j i = bi l r i j := by
    intro j
    rw [hh j, biEntry h hi]
    split <;> norm_num
  simp only [he]
  simp only [bi, Matrix.add_apply, sum_add_distrib, selRow]
  by_cases hx : ∃ e, l e = i
  · obtain ⟨e,rfl⟩ := hx
    have hrz : (univ.filter fun f => r f = l e) = ∅ := by
      ext f
      simp [(h e f).symm]
    rw [hrz, card_empty, Nat.cast_zero, add_zero]
    exact_mod_cast hl (l e)
  · have hlz : (univ.filter fun e => l e = i) = ∅ := by
      ext e
      simp [show l e ≠ i from fun he => hx ⟨e,he⟩]
    rw [hlz, card_empty, Nat.cast_zero, zero_add]
    exact_mod_cast hr i

theorem massLift (l : E → V) (D : ℕ)
    (hl : ∀ i, (univ.filter fun e => l e = i).card ≤ D)
    (A : Matrix V V ℝ) (hn : ∀ i j, 0 ≤ A i j) :
    ∑ e, (A^16) (l e) (l e) ≤ D * (A^16).trace := by
  rw [← sum_fiberwise univ l, Matrix.trace, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh : ∑ e ∈ univ.filter (fun e => l e = i), (A^16) (l e) (l e) =
      ∑ _e ∈ univ.filter (fun e => l e = i), (A^16) i i := by
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [hh, sum_const, nsmul_eq_mul, diag_apply]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl i) (pow_apply_nonneg hn _ _ _)

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

private theorem smallCost (m N C D B : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hc : (2*m/N)^16 ≤ C)
    (h : 56 * B * (D * (m / (2*m/N)^16)^(3/14:ℝ) +
         D^2 * (m / (2*m/N)^16)^(2/7:ℝ)) < 1) :
    56 * (B * (D * (m/C)^(3/14:ℝ) + D^2 * (m/C)^(2/7:ℝ)) * C) < C := by
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  have ht : m/C ≤ m / (2*m/N)^16 := div_le_div_of_nonneg_left hm.le (by positivity) hc
  have hp (w : ℝ) (hw : 0 ≤ w) :
      (m/C)^w ≤ (m / (2*m/N)^16)^w := Real.rpow_le_rpow (by positivity) ht hw
  have hh := (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hp (3/14) (by norm_num)) hD)
    (mul_le_mul_of_nonneg_left (hp (2/7) (by norm_num)) (sq_nonneg D)))
    (show 0 ≤ 56 * B by positivity)).trans_lt h
  convert mul_lt_mul_of_pos_right hh hc' using 1 <;> ring

set_option maxHeartbeats 900000 in
theorem abstractProof : AbstractCycle := by
  intro V E _ _ _ _ _ _ l r hlr hi D B hD hl hr bad hs hb m N t hh
  let A := bi l r
  let H := jump l r
  let C := (A^16).trace
  let T := (B:ℝ) * (D * (m/C)^(3/14:ℝ) + (D:ℝ)^2 * (m/C)^(2/7:ℝ)) * C
  have hN : 0 < N := by unfold N; positivity
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hn : ∀ i j, 0 ≤ A i j := by
    intro i j
    rw [show A = bi l r from rfl, biEntry hlr hi]
    split <;> norm_num
  have hle : ∀ i j, A i j ≤ 1 := by
    intro i j
    rw [show A = bi l r from rfl, biEntry hlr hi]
    split <;> norm_num
  have hH (e f : E) : H e f = A (r e) (l f) := sampleEntry A l r e f
  have hc : (2*m/N)^16 ≤ C := by
    have hv := tracePower (bi l r) (biSym l r)
    rw [biMass] at hv
    exact hv
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  have ht : 28*T < (H^8).trace := by
    have hm' : 56*T < C := smallCost m N C D B hm hN hd.le (Nat.cast_nonneg _) hc hh
    have he : C = 2 * (H^8).trace := biTrace hlr
    linarith
  have deg : ∀ i, (A^2) i i ≤ D := biDegree hlr hi D hl hr
  have low (a : E → V) : ∑ e, (A^2) (a e) (a e) ≤ D * m := by
    refine (sum_le_card_nsmul _ _ _ fun e _ => deg (a e)).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, mul_comm]
  have bound : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∑ e : E, ∑ f : E, if bad e f then (H^k) e f * (H^(8-k)) f e else 0) ≤ T := by
    intro k hk h4
    refine conflictCost bad hs B hb m C D hm hc' hd
      (fun e => (A^2) (l e) (l e)) (fun e => (A^2) (r e) (r e))
      (fun e => (A^16) (l e) (l e)) (fun e => (A^16) (r e) (r e))
      (fun e => pow_apply_nonneg hn _ _ _) (fun e => pow_apply_nonneg hn _ _ _)
      (fun e => pow_apply_nonneg hn _ _ _) (fun e => pow_apply_nonneg hn _ _ _)
      (low l) (low r) (massLift l D hl A hn) (massLift r D hr A hn)
      (fun e f => (H^k) e f * (H^(8-k)) f e) k hk h4 ?_ ?_
    · rintro rfl e f
      dsimp only [H]
      rw [pow_one, jumpEntry hlr (8-1) (by decide), jump, sampleEntry]
      exact stepOne A (biSym l r) hn (r e) (l f) (r f) (l e) (hle _ _)
    · intro h2 e f
      dsimp only [H]
      rw [jumpEntry hlr k hk, jumpEntry hlr (8-k) (by omega), show 2*(8-k)-1=15-2*k by omega]
      exact stepMany A (biSym l r) hn D deg (r e) (l f) (r f) (l e) k h2 h4
  obtain ⟨e, he, hf⟩ := cycleAvoid H (fun i j => (hH i j).symm ▸ hn _ _) bad hs T ht bound
  refine ⟨e, ?_, hf⟩
  intro i
  have hx := he i
  rw [hH, show A = bi l r from rfl, biEntry hlr hi] at hx
  split at hx
  · rename_i hw
    obtain ⟨f,hhf⟩ := hw
    rcases hhf with h|h
    · exact (hlr _ _ h.1).elim
    · exact ⟨f,h.2,h.1⟩
  · exact (hx rfl).elim

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

theorem splitLabels {E : Type} [Fintype E] (f : E → ℕ) (D : ℕ) (hD : 1 ≤ D) :
    ∃ g : E → ℕ × ℕ,
      (∀ i j, g i = g j → f i = f j) ∧
      (∀ x : ℕ × ℕ, (univ.filter fun i => g i = x).card ≤ D) ∧
      ((univ.image g).card : ℝ) ≤ (univ.image f).card + (Fintype.card E : ℝ) / D := by
  classical
  let S (a : ℕ) := univ.filter fun i => f i = a
  let e (a : ℕ) := Fintype.equivFin (↥(S a))
  let rank (a : ℕ) (i : E) :=
    if h : i ∈ S a then (e a ⟨i,h⟩).val else 0
  have hr (a : ℕ) (i : E) (hi : i ∈ S a) : rank a i < (S a).card := by
    simpa only [rank,dite_eq_left hi,Fintype.card_coe] using (e a ⟨i,hi⟩).isLt
  have hinj (a : ℕ) : Set.InjOn (rank a) (↑(S a)) := by
    intro i hi j hj h
    have hi' : i ∈ S a := hi
    have hj' : j ∈ S a := hj
    simp only [rank,dite_eq_left hi',dite_eq_left hj'] at h
    exact congrArg Subtype.val ((e a).injective (Fin.ext h))
  let r (i : E) := rank (f i) i
  let g (i : E) := (f i,r i / D)
  refine ⟨g,fun _ _ h => congrArg Prod.fst h,?_,?_⟩
  · intro x
    let T := univ.filter fun i => g i = x
    change T.card ≤ D
    have ht (i : E) (hi : i ∈ T) : f i = x.1 ∧ r i / D = x.2 := by
      have h := (mem_filter.mp hi).2
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    rw [← card_range D]
    refine card_le_card_of_injOn (fun i => r i % D) (fun _ _ => mem_range.mpr
      (Nat.mod_lt _ hD)) ?_
    intro i hi j hj he
    obtain ⟨hi₁,hi₂⟩ := ht i hi
    obtain ⟨hj₁,hj₂⟩ := ht j hj
    have h : r i = r j := by
      change r i % D = r j % D at he
      calc
        r i = r i % D + D * (r i / D) := (Nat.mod_add_div _ _).symm
        _ = r j % D + D * (r j / D) := by rw [he,hi₂,hj₂]
        _ = r j := Nat.mod_add_div _ _
    apply hinj x.1 (mem_filter.mpr ⟨mem_univ _,hi₁⟩) (mem_filter.mpr ⟨mem_univ _,hj₁⟩)
    simpa only [r,hi₁,hj₁] using h
  · have bound (a : ℕ) :
        ((univ.image g).filter fun p => p.1 = a).card * D ≤ D + (S a).card := by
      let W := (univ.image g).filter fun p => p.1 = a
      have hc : W.card ≤ (range ((S a).card / D + 1)).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p hp
          obtain ⟨hg,ha⟩ := mem_filter.mp hp
          obtain ⟨i,_,rfl⟩ := mem_image.mp hg
          change f i = a at ha
          have h := hr a i (mem_filter.mpr ⟨mem_univ _,ha⟩)
          change r i / D ∈ range _
          apply mem_range.mpr
          apply Nat.lt_succ_of_le
          apply Nat.div_le_div_right
          simpa only [r,ha] using h.le
        · intro p hp q hq he
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      rw [card_range] at hc
      refine (Nat.mul_le_mul_right D hc).trans ?_
      rw [add_mul,one_mul,add_comm]
      exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    have hproj : Set.MapsTo Prod.fst ((univ.image g) : Set (ℕ × ℕ)) ((univ.image f) : Set ℕ) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem f hi
    have hcard : (univ.image g).card * D ≤ (univ.image f).card * D + Fintype.card E := by
      rw [card_eq_sum_card_fiberwise hproj, Finset.sum_mul]
      refine (sum_le_sum fun a _ => bound a).trans ?_
      have hsum : ∑ a ∈ univ.image f, (S a).card = Fintype.card E :=
        (card_eq_sum_card_image f univ).symm.trans card_univ
      rw [sum_add_distrib,hsum,sum_const,smul_eq_mul]
    have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hD)
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
    exact_mod_cast hcard

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

private lemma efBt {n M N : ℝ} (hn : 0 < n) (hm : 0 ≤ M)
    (hmn : M ≤ n) (hp : n^255 ≤ (2*M)^256) (hN : 0 < N)
    (hNn : N ≤ 4*n^(3/4:ℝ)) :
    M / (2*M/N)^16 ≤ 4^16 * n^(-47/16:ℝ) := by
  have hl : n^(255/256:ℝ) ≤ 2*M := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 256 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hn.le,
      show (255/256:ℝ)*(↑(256:ℕ):ℝ) = ↑(255:ℕ) by norm_num,
      Real.rpow_natCast]
    exact hp
  have hb : n^(63/256:ℝ)/4 ≤ 2*M/N := by
    calc
      _ = n^(255/256:ℝ) / (4*n^(3/4:ℝ)) := by
        rw [show (63/256:ℝ) = 255/256-3/4 by norm_num, Real.rpow_sub hn, div_div, mul_comm _ (4:ℝ)]
      _ ≤ _ := div_le_div₀ (by positivity) hl hN hNn
  calc
    _ ≤ n / (n^(63/256:ℝ)/4)^16 :=
      div_le_div₀ hn.le hmn (by positivity) (pow_le_pow_left₀ (by positivity) hb _)
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hn.le, div_div_eq_mul_div,
        show (-47/16:ℝ) = 1 - 63/256*(↑(16:ℕ):ℝ) by norm_num, Real.rpow_sub hn, Real.rpow_one]
      ring

private lemma efBterm {n t B u c y r : ℝ} (hn : 1 ≤ n) (ht : 0 ≤ t)
    (htn : t ≤ 4^16*n^(-47/16:ℝ)) (hb : 0 ≤ B) (hbn : B ≤ 24*n^(1/3:ℝ))
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hun : u ≤ c*n^y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 1/3 + y + (-47/16)*r ≤ -(1/168:ℝ)) :
    B * u * t^r ≤ 24*c*4^16 / n^(1/168:ℝ) := by
  have hn' : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have htr : t^r ≤ 4^16 * n^((-47/16)*r) := by
    refine (Real.rpow_le_rpow ht htn hr).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn'.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hr') (by positivity)
  calc
    _ ≤ (24*n^(1/3:ℝ)) * (c*n^y) * (4^16 * n^((-47/16)*r)) := by
      exact mul_le_mul_of_nonneg (mul_le_mul hbn hun hu (by positivity)) htr (mul_nonneg hb hu) (by positivity)
    _ = 24*c*4^16 * n^(1/3 + y + (-47/16)*r) := by
      rw [Real.rpow_add hn', Real.rpow_add hn']
      ring
    _ ≤ 24*c*4^16 * n^(-(1/168:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn he) (by positivity)
    _ = _ := by rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv]

theorem cycleThreshold :
  ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    let D := ⌈(n:ℝ)^(1/4:ℝ)⌉₊
    let B := 24 * ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    1 ≤ D ∧ ∀ M : ℕ, M ≤ n → n^255 ≤ (2*M)^256 →
      ∀ N : ℝ, 0 < N → N ≤ 2*((n:ℝ)^(3/4:ℝ) + (M:ℝ)/D) →
      let t := (M:ℝ) / (2*M/N)^16
      56 * (B:ℝ) * (D * t^(3/14:ℝ) + (D:ℝ)^2 * t^(2/7:ℝ)) < 1 := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/168)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₁, hlarge⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_gt_atTop (56*24*6*4^16))
  refine ⟨max 4 n₁, le_max_left _ _, ?_⟩
  intro n hn D B
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hpow : 1 ≤ (n:ℝ)^(1/4:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hD1 : (n:ℝ)^(1/4:ℝ) ≤ D := Nat.le_ceil _
  have hD2 : (D:ℝ) ≤ 2*(n:ℝ)^(1/4:ℝ) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ))).le.trans ?_
    linarith
  have hD3 : (D:ℝ)^2 ≤ 4*(n:ℝ)^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hD2 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hnp.le]
    norm_num
  have hB : (B:ℝ) ≤ 24*(n:ℝ)^(1/3:ℝ) := by
    dsimp only [B]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  refine ⟨Nat.one_le_ceil_iff.mpr (by positivity), ?_⟩
  intro M hM hM' N hN hN' t
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast hM
  have hmt : (n:ℝ)^255 ≤ (2*(M:ℝ))^256 := by exact_mod_cast hM'
  have hmd : (M:ℝ)/D ≤ (n:ℝ)^(3/4:ℝ) := by
    refine (div_le_div₀ hnp.le hmn (by positivity) hD1).trans_eq ?_
    rw [show (3/4:ℝ) = 1-1/4 by norm_num, Real.rpow_sub hnp, Real.rpow_one]
  have hNb : N ≤ 4*(n:ℝ)^(3/4:ℝ) := by linarith
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have htn : t ≤ 4^16*(n:ℝ)^(-47/16:ℝ) :=
    efBt hnp (by positivity) hmn hmt hN hNb
  have h₁ := efBterm hn1 ht htn (by positivity) hB (by positivity) (by norm_num) hD2
    (by norm_num : (0:ℝ) ≤ 3/14) (by norm_num) (by norm_num)
  have h₂ := efBterm hn1 ht htn (by positivity) hB (by positivity) (by norm_num) hD3
    (by norm_num : (0:ℝ) ≤ 2/7) (by norm_num) (by norm_num)
  have h₃ : 56*24*6*4^16 < (n:ℝ)^(1/168:ℝ) := hlarge n (by omega)
  calc
    _ = 56 * ((B:ℝ)*D*t^(3/14:ℝ) + (B:ℝ)*(D:ℝ)^2*t^(2/7:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = (56*24*6*4^16) / (n:ℝ)^(1/168:ℝ) := by ring
    _ < 1 := (div_lt_one (by positivity)).mpr h₃

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

abbrev QEdge := (ℕ × ℕ) × (ℕ × ℕ)

def properEdge (n : ℕ) (e : QEdge) : Prop :=
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  1 ≤ a ∧ a < b ∧ a*p+b*q=n ∧ p ≠ q ∧ Nat.Prime p ∧ Nat.Prime q ∧
    n < p^2 ∧ n < q^2 ∧ n < a^4 ∧ b^3 ≤ n

private theorem efSmall {b n p : ℕ} (hb : 0 < b) (h : b^3 ≤ n) (hp : n < p^2) :
    b < p := by
  by_contra! hh
  exact (not_le_of_gt hp) ((Nat.pow_le_pow_left hh 2).trans
    ((Nat.pow_le_pow_right hb (by decide : 2 ≤ 3)).trans h))

private theorem efFactor {a b p q : ℕ} (hb : 0 < b) (hbp : b < p)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h : a*p = b*q) : a = b ∧ p = q := by
  have hd : p ∣ b*q := h ▸ dvd_mul_left p a
  have hx := (Nat.prime_dvd_prime_iff_eq hp hq).mp <|
    (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt hb hbp)
  exact ⟨Nat.mul_right_cancel hq.pos (by rwa [hx] at h), hx⟩

theorem productInj {n : ℕ} {e f : QEdge} (he : properEdge n e) (hf : properEdge n f)
    (hh : e.1.1 * e.2.1 = f.1.1 * f.2.1) : e = f := by
  rcases e with ⟨⟨a,b⟩,p,q⟩
  rcases f with ⟨⟨c,d⟩,r,s⟩
  simp only [properEdge] at he hf hh
  obtain ⟨_,_,he,_,hp,hq,hnp,hnq,_,_⟩ := he
  obtain ⟨hc,hcd,hf,_,hr,hs,_,_,_,hd⟩ := hf
  have hd' : 0 < d := by omega
  have hother : b*q = d*s := by omega
  obtain ⟨rfl, rfl⟩ := efFactor hc (hcd.trans (efSmall hd' hd hnp)) hp hr hh
  obtain ⟨rfl, rfl⟩ := efFactor hd' (efSmall hd' hd hnq) hq hs hother
  rfl

theorem primesInj {n : ℕ} {e f : QEdge} (he : properEdge n e) (hf : properEdge n f)
    (hp : e.2.1 = f.2.1) (hq : e.2.2 = f.2.2) : e = f := by
  rcases e with ⟨⟨a,b⟩,p,q⟩
  rcases f with ⟨⟨c,d⟩,r,s⟩
  simp only at hp hq
  subst r s
  apply productInj he hf
  simp only [properEdge] at he hf
  obtain ⟨ha,hab,he,hne,hp,hq,_,hnq,_,hb⟩ := he
  obtain ⟨hc,hcd,hf,_,_,_,_,_,_,hd⟩ := hf
  have hmod : a * p ≡ c * p [MOD q] := by
    unfold Nat.ModEq
    rw [← Nat.add_mul_mod_self_right (a*p) b q, he,
      ← Nat.add_mul_mod_self_right (c*p) d q, hf]
  have haa : a = c :=
    (Nat.ModEq.cancel_right_of_coprime ((Nat.coprime_primes hq hp).mpr hne.symm) hmod).eq_of_lt_of_lt
      (hab.trans (efSmall (by omega) hb hnq)) (hcd.trans (efSmall (by omega) hd hnq))
  subst c
  rfl

private theorem efFloor {x n i j : ℕ} (hj : j ≠ 0) (h : x^j ≤ n^i) :
    x ≤ ⌊(n:ℝ)^((i:ℝ)/j)⌋₊ := by
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ hj (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by exact_mod_cast hj),
    Real.rpow_natCast]
  exact_mod_cast h

private theorem efFourth {a p n : ℕ} (hn : 0 < n) (ha : n < a^4) (h : a*p ≤ n) :
    p^4 ≤ n^3 := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ p^4 * a^4 := Nat.mul_le_mul_left _ ha.le
    _ = (a*p)^4 := by rw [← mul_pow, mul_comm p a]
    _ ≤ n^4 := Nat.pow_le_pow_left h _
    _ = n^3 * n := pow_succ _ _

theorem edgeBounds {n : ℕ} {e : QEdge} (he : properEdge n e) :
    e.1.2 ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ∧ e.2.1 ≤ ⌊(n:ℝ)^(3/4:ℝ)⌋₊ ∧
    e.2.2 ≤ ⌊(n:ℝ)^(3/4:ℝ)⌋₊ := by
  rcases e with ⟨⟨a,b⟩,p,q⟩
  simp only [properEdge] at he
  obtain ⟨ha,hab,he,_,hp,hq,_,_,hna,hb⟩ := he
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by omega : 0 < b) 3) hb
  have hnb := hna.trans_le (Nat.pow_le_pow_left hab.le _)
  have h1 := efFloor (n := n) (i := 1) (by decide : 3 ≠ 0) (by simpa using hb : b^3 ≤ n^1)
  have h2 := efFloor (by decide : 4 ≠ 0) (efFourth hn hna (by omega : a*p ≤ n))
  have h3 := efFloor (by decide : 4 ≠ 0) (efFourth hn hnb (by omega : b*q ≤ n))
  simpa using And.intro h1 (And.intro h2 h3)

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

variable {E : Type} [Fintype E]

def obstruction (a b : E → Fin 12 → ℕ) (x y : E) : Prop :=
  ∃ i j, a x i = a y j ∨ b x i = b y j

theorem fewMatches (label coord : E → Fin 12 → ℕ)
    (d : ℕ) (hc : ∀ x i, coord x i ∈ Icc 1 d)
    (hu : ∀ x y i j, label x i = label y j → coord x i = coord y j → x = y)
    (p : ℕ) :
    (univ.filter (fun x => ∃ i, label x i = p)).card ≤ d := by
  let S := univ.filter fun x => ∃ i, label x i = p
  have hs (x : E) (hx : x ∈ S) : ∃ i, label x i = p := (mem_filter.mp hx).2
  let f (x : E) := if h : x ∈ S then (hs x h).choose else 0
  have hf (x : E) (hx : x ∈ S) : label x (f x) = p := by
    simp only [f, dite_eq_left hx]
    exact (hs x hx).choose_spec
  have hh : S.card ≤ (Icc 1 d).card := by
    apply card_le_card_of_injOn (fun x => coord x (f x))
    · exact fun x _ => hc x (f x)
    · intro x hx y hy hxy
      exact hu x y (f x) (f y) ((hf x hx).trans (hf y hy).symm) hxy
  simpa [Nat.card_Icc] using hh

theorem obstructionDegree (l r : E → Fin 12 → ℕ) (d : ℕ)
    (hl : ∀ p, (univ.filter (fun x => ∃ i, l x i = p)).card ≤ d)
    (hr : ∀ p, (univ.filter (fun x => ∃ i, r x i = p)).card ≤ d)
    (x : E) :
    (univ.filter (obstruction l r x)).card ≤ 24*d := by
  let F := fun i : Fin 12 => (univ.filter (fun y => ∃ j, l y j = l x i)) ∪
    (univ.filter (fun y => ∃ j, r y j = r x i))
  have h (i : Fin 12) : (F i).card ≤ d+d := (card_union_le _ _).trans
    (Nat.add_le_add (hl _) (hr _))
  have hsub : (univ.filter (obstruction l r x)) ⊆ univ.biUnion F := by
    intro y hy
    obtain ⟨i,j,hh⟩ := (mem_filter.mp hy).2
    refine mem_biUnion.mpr ⟨i,mem_univ _, mem_union.mpr ?_⟩
    rcases hh with hh|hh
    · exact .inl (mem_filter.mpr ⟨mem_univ _, j, hh.symm⟩)
    · exact .inr (mem_filter.mpr ⟨mem_univ _, j, hh.symm⟩)
  refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem smallImage (f : E → ℕ) (d : ℝ) (h : ∀ e, 1 ≤ f e ∧ f e ≤ ⌊d⌋₊)
    (hd : 0 ≤ d) : ((univ.image f).card : ℝ) ≤ d := by
  have hs : (univ.image f) ⊆ Icc 1 ⌊d⌋₊ := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (h e)
  have hc : (univ.image f).card ≤ ⌊d⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hd)

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

theorem refinedSelection (core : AbstractCycle)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (l r : E → Fin 12 → ℕ)
    (hi : ∀ i j, l i 2 = l j 2 → r i 2 = r j 2 → i = j)
    (D B : ℕ) (hD : 1 ≤ D)
    (hb : ∀ i, (univ.filter (obstruction l r i)).card ≤ B)
    (q : ℝ)
    (hl : ((univ.image (fun x => l x 2)).card : ℝ) ≤ q)
    (hr : ((univ.image (fun x => r x 2)).card : ℝ) ≤ q)
    (ht : ∀ N : ℝ, 0 < N → N ≤ 2*(q + (Fintype.card E : ℝ)/D) →
      let t := (Fintype.card E:ℝ) / (2*(Fintype.card E:ℝ)/N)^16
      56 * (B:ℝ) * (D * t^(3/14:ℝ) + (D:ℝ)^2 * t^(2/7:ℝ)) < 1) :
    ∃ a b : Fin 8 → E, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ i j, i ≠ j → ¬ obstruction l r (a i) (a j)) ∧
      ∀ i, l (b i) 2 = l (a (i+1)) 2 ∧ r (b i) 2 = r (a i) 2 := by
  obtain ⟨g,hg,hdg,hg'⟩ := splitLabels (fun x => l x 2) D hD
  obtain ⟨u,hu,hdu,hu'⟩ := splitLabels (fun x => r x 2) D hD
  let L := univ.image g
  let R := univ.image u
  let V := Sum (↥L) (↥R)
  let s : E → V := fun i => .inl ⟨g i, mem_image_of_mem _ (mem_univ _)⟩
  let t : E → V := fun i => .inr ⟨u i, mem_image_of_mem _ (mem_univ _)⟩
  have : Nonempty V := ⟨s (Classical.arbitrary E)⟩
  have h₁ (i j : E) (h : s i = s j) : l i 2 = l j 2 :=
    hg i j (congrArg Subtype.val (Sum.inl.inj h))
  have h₂ (i j : E) (h : t i = t j) : r i 2 = r j 2 :=
    hu i j (congrArg Subtype.val (Sum.inr.inj h))
  have hs (v : V) : (univ.filter fun e => s e = v).card ≤ D := by
    rcases v with v|v
    · refine (card_le_card ?_).trans (hdg v.val)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val
        (Sum.inl.inj (mem_filter.mp hx).2)⟩
    · simp [s]
  have ht' (v : V) : (univ.filter fun e => t e = v).card ≤ D := by
    rcases v with v|v
    · simp [t]
    · refine (card_le_card ?_).trans (hdu v.val)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val
        (Sum.inr.inj (mem_filter.mp hx).2)⟩
  have hb' (i j : E) : obstruction l r i j ↔ obstruction l r j i := by
    unfold obstruction
    exact ⟨fun ⟨a,b,h⟩ => ⟨b,a,h.imp Eq.symm Eq.symm⟩, fun ⟨a,b,h⟩ => ⟨b,a,h.imp Eq.symm Eq.symm⟩⟩
  have htV : (Fintype.card V:ℝ) ≤ 2*(q + (Fintype.card E : ℝ)/D) := by
    dsimp only [V,L,R]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.cast_add]
    linarith
  obtain ⟨a,ha,ha'⟩ := core s t (fun _ _ h => by contradiction)
    (fun i j h h' => hi i j (h₁ i j h) (h₂ i j h')) D B hD hs ht'
    (obstruction l r) hb' hb (ht _ (by positivity) htV)
  choose b hh using ha
  have hL (i) := h₁ _ _ (hh i).1
  have hR (i) := h₂ _ _ (hh i).2
  have hi' {i j} : r (a i) 2 = r (a j) 2 → i = j := by
    intro h
    by_contra hc
    exact ha' i j hc ⟨2,2,.inr h⟩
  refine ⟨a,b,?_,?_,?_,ha',fun i => ⟨hL i,hR i⟩⟩
  · exact fun _ _ h => hi' (congrArg (fun e => r e 2) h)
  · intro i j h
    exact hi' ((hR i).symm.trans ((congrArg (fun e => r e 2) h).trans (hR j)))
  · intro i j he
    have hh' : i = j := hi' ((congrArg (fun e => r e 2) he).trans (hR j))
    subst j
    have nne : i ≠ i+1 := by fin_cases i <;> decide
    exact ha' i (i+1) nne ⟨2,2,.inl ((congrArg (fun e => l e 2) he).trans (hL i))⟩

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

def PackSelection : Prop :=
  ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ {E : Type} [Fintype E] [DecidableEq E] (X : E → Fin 12 → QEdge),
    (∀ e i, properEdge n (X e i)) →
    (∀ e f i j, X e i = X f j → e = f) →
    n^255 ≤ (2*Fintype.card E)^256 →
    ∃ a b : Fin 8 → E, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ i j, i ≠ j → ∀ u v,
        (X (a i) u).2.1 ≠ (X (a j) v).2.1 ∧ (X (a i) u).2.2 ≠ (X (a j) v).2.2) ∧
      ∀ i, (X (b i) 2).2.1 = (X (a (i+1)) 2).2.1 ∧ (X (b i) 2).2.2 = (X (a i) 2).2.2

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

set_option maxHeartbeats 800000 in
theorem manyPacks (core : AbstractCycle) : PackSelection := by
  obtain ⟨n₀, h₀, ht⟩ := cycleThreshold
  refine ⟨n₀,h₀,?_⟩
  intro n hn E _ _ X hX huniq hcard
  have hp : 0 < n := by omega
  have hE : Nonempty E := by
    apply Fintype.card_pos_iff.mp
    by_contra! h
    have hz : Fintype.card E = 0 := by omega
    have h0 : 0 < n^255 := pow_pos hp _
    rw [hz, mul_zero, zero_pow (by decide : 256 ≠ 0)] at hcard
    exact (not_lt.mpr hcard) h0
  let l := fun e i => (X e i).2.1
  let r := fun e i => (X e i).2.2
  let a := fun e i => (X e i).1.1
  let b := fun e i => (X e i).1.2
  let d := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let D := ⌈(n:ℝ)^(1/4:ℝ)⌉₊
  let q := (n:ℝ)^(3/4:ℝ)
  have hi (e f : E) (hl : l e 2 = l f 2) (hr : r e 2 = r f 2) : e = f :=
    huniq _ _ _ _ (primesInj (hX e 2) (hX f 2) hl hr)
  have h1 (e i) : 1 ≤ a e i ∧ a e i < b e i ∧ a e i*l e i+b e i*r e i=n ∧
      1 ≤ l e i ∧ 1 ≤ r e i := by
    obtain ⟨ha,ha',he,_,hp',hq',_⟩ := hX e i
    exact ⟨ha,ha',he,hp'.pos,hq'.pos⟩
  have hq : 0 ≤ q := by unfold q; positivity
  have hl := smallImage (fun e => l e 2) q
    (fun e => ⟨(h1 e 2).2.2.2.1,(edgeBounds (hX e 2)).2.1⟩) hq
  have hr := smallImage (fun e => r e 2) q
    (fun e => ⟨(h1 e 2).2.2.2.2,(edgeBounds (hX e 2)).2.2⟩) hq
  have ha (e i) : a e i ∈ Icc 1 d :=
    mem_Icc.mpr ⟨(h1 e i).1, (h1 e i).2.1.le.trans (edgeBounds (hX e i)).1⟩
  have hb (e i) : b e i ∈ Icc 1 d :=
    mem_Icc.mpr ⟨(h1 e i).1.trans (h1 e i).2.1.le,(edgeBounds (hX e i)).1⟩
  have left (e f i j) (he : l e i = l f j) (he' : a e i = a f j) : e = f :=
    huniq _ _ _ _ (productInj (hX e i) (hX f j) (congrArg₂ (· * ·) he' he))
  have right (e f i j) (he : r e i = r f j) (he' : b e i = b f j) : e = f := by
    have h₁ := (h1 e i).2.2.1
    have h₂ := (h1 f j).2.2.1
    rw [he, he'] at h₁
    exact huniq _ _ _ _ (productInj (hX e i) (hX f j) (show a e i*l e i=a f j*l f j by omega))
  have hobs := obstructionDegree l r d (fewMatches l a d ha left) (fewMatches r b d hb right)
  have hm : Fintype.card E ≤ n := by
    let f := fun e => a e 2 * l e 2
    have hf : Set.MapsTo f (univ : Finset E) (Icc 1 n : Finset ℕ) := by
      intro e _
      obtain ⟨ha',_,he,hl',_⟩ := h1 e 2
      exact mem_Icc.mpr ⟨Nat.mul_pos ha' hl', (Nat.le_add_right _ _).trans_eq he⟩
    have hh := card_le_card_of_injOn f hf (fun e _ t _ h =>
      huniq _ _ _ _ (productInj (hX e 2) (hX t 2) h))
    simpa using hh
  obtain ⟨hD, ht'⟩ := ht n hn
  obtain ⟨u,v,hu,hv,huv,hsep,hlink⟩ := refinedSelection core l r hi D (24*d)
    hD hobs q hl hr (ht' _ hm hcard)
  refine ⟨u,v,hu,hv,huv,?_,hlink⟩
  intro i j hj x y
  exact ⟨fun e => hsep i j hj ⟨x,y,.inl e⟩, fun e => hsep i j hj ⟨x,y,.inr e⟩⟩

end
end ArithmeticCycleLift

namespace ArithmeticCycleLift
open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

theorem biggerCycle (core : PackSelection) : (open scoped Classical in
∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let separate := fun r s : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 Disjoint ((edges12 r).image sr) ((edges12 s).image sr) ∧
 Disjoint ((edges12 r).image sc) ((edges12 s).image sc)
∀ R, pack12 R → n^255 ≤ (2*R.card)^256 →
 ∃ a b : Fin 8 → (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))), Function.Injective a ∧ Function.Injective b ∧
 (∀ i, a i ∈ R ∧ b i ∈ R) ∧ (∀ i j, a i ≠ b j) ∧
 (∀ i j, i ≠ j → separate (a i) (a j)) ∧
 ∀ i, sr (b i 2) = sr (a (i+1) 2) ∧ sc (b i 2) = sc (a i 2)) := by
  obtain ⟨N,hN,sel⟩ := core
  refine ⟨N,hN,?_⟩
  intro n hn _ L _m _J _E _c sig sr sc _pos neg _allowed _walk12 _ring12 edges12
    _pack12 _separate R hp hsize
  let X : R → Fin 12 → QEdge := fun e => e.val
  have hL : 0 ≤ L := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact add_nonneg zero_le_one (Real.log_nonneg hn')
  have he : 1 ≤ Real.exp (L^(3/50:ℝ)) := Real.one_le_exp (Real.rpow_nonneg hL _)
  have proper (e : R) (i : Fin 12) : properEdge n (X e i) := by
    have hm := (((hp.1 e.val e.property).1 i).1).1
    obtain ⟨hj,h⟩ := mem_filter.mp hm
    have ha := (mem_Icc.mp (mem_product.mp (mem_product.mp hj).1).1).1
    obtain ⟨heq,hne,hp₁,hp₂,h₁,h₂,_,_,h₃,h₄,hab⟩ := h
    have lt : ((e.val i).1.1:ℝ) < (e.val i).1.2 :=
      (le_mul_of_one_le_right (by positivity) he).trans_lt hab
    exact ⟨ha,by exact_mod_cast lt,heq,hne,hp₁,hp₂,h₁,h₂,h₃,h₄⟩
  have uniq (e f : R) (i j : Fin 12) (h : X e i = X f j) : e = f := by
    by_contra hne
    have hd := hp.2 e.val e.property f.val f.property (fun h => hne (Subtype.ext h))
    have hi : X e i ∈ edges12 e.val := mem_image_of_mem _ (mem_univ i)
    have hj : X f j ∈ edges12 f.val := mem_image_of_mem _ (mem_univ j)
    exact disjoint_left.mp hd hi (h.symm ▸ hj)
  have hsig (e : R) : sig (X e 2).1.1 = {1} ∧ sig (X e 2).1.2 = {1} := by
    have hl := ((hp.1 e.val e.property).1 2).2.1
    have hr := ((hp.1 e.val e.property).1 2).2.2.1
    rw [ite_eq_right (by decide)] at hl hr
    exact ⟨hl.2,hr.2⟩
  have hc : n^255 ≤ (2 * Fintype.card (↥R))^256 := by
    simpa only [Fintype.card_coe] using hsize
  obtain ⟨a,b,ha,hb,hab,hsep,hcycle⟩ := sel n hn X proper uniq hc
  refine ⟨fun i => (a i).val, fun i => (b i).val,Subtype.val_injective.comp ha,
    Subtype.val_injective.comp hb,fun i => ⟨(a i).property,(b i).property⟩,
    fun i j h => hab i j (Subtype.ext h),?_,?_⟩
  · intro i j hij
    have disj (s : QEdge → ℕ × Finset ℕ)
        (hs : ∀ u v, (s (X (a i) u)).1 ≠ (s (X (a j) v)).1) :
        Disjoint ((edges12 (a i).val).image s) ((edges12 (a j).val).image s) := by
      unfold edges12
      rw [image_image,image_image]
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      obtain ⟨v,_,hv⟩ := mem_image.mp hy'
      exact hs u v (congrArg Prod.fst hv.symm)
    exact ⟨disj sr (fun u v => (hsep i j hij u v).1),disj sc (fun u v => (hsep i j hij u v).2)⟩
  · intro i
    exact ⟨Prod.ext (hcycle i).1 ((hsig (b i)).1.trans (hsig (a (i+1))).1.symm),
      Prod.ext (hcycle i).2 ((hsig (b i)).2.trans (hsig (a i)).2.symm)⟩

end
end ArithmeticCycleLift

theorem Conjectures.TriangleLogSaving.Es04 : (open scoped Classical in
∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let separate := fun r s : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 Disjoint ((edges12 r).image sr) ((edges12 s).image sr) ∧
 Disjoint ((edges12 r).image sc) ((edges12 s).image sc)
∀ R, pack12 R → n^255 ≤ R.card^256 →
 ∃ a b : Fin 8 → (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))), Function.Injective a ∧ Function.Injective b ∧
 (∀ i, a i ∈ R ∧ b i ∈ R) ∧ (∀ i j, a i ≠ b j) ∧
 (∀ i j, i ≠ j → separate (a i) (a j)) ∧
 ∀ i, sr (b i 2) = sr (a (i+1) 2) ∧ sc (b i 2) = sc (a i 2)) := by
  obtain ⟨N,hN,h⟩ := ArithmeticCycleLift.biggerCycle
    (ArithmeticCycleLift.manyPacks ArithmeticCycleLift.abstractProof)
  refine ⟨N,hN,?_⟩
  intro n hn he L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 pack12 separate R hR hm
  exact h n hn he R hR (hm.trans (Nat.pow_le_pow_left (by omega : R.card ≤ 2*R.card) 256))
