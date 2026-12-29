import Conjectures.Collatz.InverseUniformGrowth.G048
import Conjectures.Collatz.InverseUniformGrowth.G091
section
 



noncomputable section

namespace Ternary.Transcript

open Finset Real

variable {I A S : Type*}

 
def accumulated (step : S → A → S) (f : S → A → ℝ) : (n : ℕ) → S → (Fin n → A) → ℝ
  | 0, _, _ => 0
  | n+1, s, w => f s (w 0) + accumulated step f n (step s (w 0)) (Fin.tail w)

variable (step : S → A → S) (g : S → A → ℝ)

theorem path_law [Fintype A] (hg : ∀ s, Law (g s)) (n : ℕ) (s : S) :
    Law (weight step g n s) := by
  refine ⟨nonneg step (fun s => (hg s).nonneg) _ _,?_⟩
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,Fin.cons_zero,Fin.tail_cons,
      ← mul_sum,ih,mul_one]
    exact (hg s).total

theorem accumulated_le [Fintype A] (hg : ∀ s, Law (g s)) (f : S → A → ℝ)
    {e : ℝ} (h : ∀ s, ∑ a, g s a * f s a ≤ e) (n : ℕ) (s : S) :
    ∑ w, weight step g n s w * accumulated step f n s w ≤ n * e := by
  induction n generalizing s with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,accumulated,Fin.cons_zero,Fin.tail_cons]
    calc
      _ = ∑ a, g s a * (f s a + ∑ w, weight step g n (step s a) w *
          accumulated step f n (step s a) w) := by
        apply sum_congr rfl
        intro a _
        simp only [mul_assoc,← mul_sum]
        rw [show (∑ w, weight step g n (step s a) w *
          (f s a + accumulated step f n (step s a) w)) = _ from
          (by simp only [mul_add,sum_add_distrib,← sum_mul,
            (path_law step g hg n (step s a)).total,one_mul] : _ =
            f s a + ∑ w, weight step g n (step s a) w * accumulated step f n (step s a) w)]
      _ ≤ ∑ a, g s a * (f s a + n * e) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (add_le_add_right (ih _) _) ((hg s).nonneg a)
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul,(hg s).total,one_mul,Nat.cast_succ]
        linarith [h s]

variable [Fintype I] [Nonempty I]

 
def deviation (p : I → ℝ) : ℝ :=
  (∑ x, |p x - (Fintype.card I : ℝ)⁻¹|) / 2

private theorem gap_pos {p : I → ℝ} (hp : Law p) (h : 0 < deviation p) :
    ent p < log (Fintype.card I) := by
  have hc : 0 < (Fintype.card I : ℝ) := by positivity
  let u := fun _ : I => (Fintype.card I : ℝ)⁻¹
  have hu : Law u := ⟨fun _ => (inv_pos.mpr hc).le, by simp [u,hc.ne']⟩
  have hd : Dominated p u := fun _ _ => inv_pos.mpr hc
  obtain ⟨h0,hiff⟩ := kl_bounds hp hu hd
  have h1 : 0 < kl p u := by
    refine lt_of_le_of_ne h0 ?_
    intro he
    rw [hiff.mp he.symm] at h
    simp [deviation,u] at h
  simp only [kl,u,log_inv,mul_sub,sum_sub_distrib,← sum_mul,hp.total,one_mul] at h1
  unfold ent
  linarith

variable (I) in
theorem deviation_control {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : I → ℝ, Law p →
      deviation p ≤ e + D * (log (Fintype.card I) - ent p) := by
  let bad : Set (I → ℝ) := {p | Law p} ∩ {p | e ≤ deviation p}
  have hdev : Continuous (deviation (I := I)) := by
    unfold deviation
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs).div_const _
  have hc : IsCompact bad := (law_compact _).inter_right (isClosed_le continuous_const hdev)
  by_cases hb : bad.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hb continuous_ent.continuousOn
    have hpos := sub_pos.mpr (gap_pos hp.1 (he.trans_le hp.2))
    refine ⟨_, inv_pos.mpr hpos, ?_⟩
    intro q hq
    have h0 := sub_nonneg.mpr (ent_le_card hq)
    by_cases h : e ≤ deviation q
    · have h1 : deviation q ≤ 1 := by
        have h' : ∑ i, |q i - (Fintype.card I : ℝ)⁻¹| ≤
            ∑ i, (q i + (Fintype.card I : ℝ)⁻¹) := by
          refine sum_le_sum fun i _ => ?_
          have hqi := hq.nonneg i
          have hi : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
        simp only [sum_add_distrib, hq.total, sum_const, card_univ,nsmul_eq_mul,mul_inv_cancel₀ hi] at h'
        unfold deviation
        linarith
      have hm : ent q ≤ ent p := hmax (show q ∈ bad from ⟨hq,h⟩)
      have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hm (log (Fintype.card I)))
        (inv_pos.mpr hpos).le
      rw [inv_mul_cancel₀ hpos.ne'] at hh
      linarith
    · exact le_add_of_le_of_nonneg (le_of_not_ge h) (mul_nonneg (inv_pos.mpr hpos).le h0)
  · refine ⟨1,one_pos,fun q hq => ?_⟩
    have h : ¬ e ≤ deviation q := fun h => hb ⟨q,hq,h⟩
    exact le_add_of_le_of_nonneg (le_of_not_ge h)
      (mul_nonneg zero_le_one (sub_nonneg.mpr (ent_le_card hq)))

section Coupling

variable (next : S → I × I → S) (G cost : S → I × I → ℝ)

 
def charge (s : S) (a : I × I) : ℝ :=
  2 * log (Fintype.card I) + log (px G s a) + log (py G s a)

omit [Nonempty I] in
theorem mean_charge (hG : ∀ s, Law (G s)) (s : S) :
    ∑ a, G s a * charge G s a =
      2 * log (Fintype.card I) - ent (left (G s)) - ent (right (G s)) := by
  have hx : ∑ a, G s a * log (px G s a) = -ent (left (G s)) := by
    rw [Fintype.sum_prod_type]
    simp only [px, ent, left, neg_neg, ← sum_mul]
  have hy : ∑ a, G s a * log (py G s a) = -ent (right (G s)) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [py, ent, right, neg_neg, ← sum_mul]
  simp only [charge,mul_add,sum_add_distrib]
  rw [hx,hy,← sum_mul,(hG s).total,one_mul]
  ring

omit [Nonempty I] in
theorem accumulated_charge (hG : ∀ s, Law (G s)) (n : ℕ) (s : S) (w : Fin n → I × I)
    (h : 0 < weight next G n s w) :
    accumulated next (charge G) n s w =
      n * (2 * log (Fintype.card I)) +
      log (weight next (px G) n s w) + log (weight next (py G) n s w) := by
  induction n generalizing s with
  | zero => simp [accumulated,weight]
  | succ n ih =>
    have hg := fun s => (hG s).nonneg
    rw [weight] at h
    have h1 := (pos_of_mul_pos_left h (nonneg next hg ..))
    have h2 := (pos_of_mul_pos_right h (hg ..))
    have hx := h1.trans_le (le_first G hg s (w 0))
    have hy := h1.trans_le (le_second G hg s (w 0))
    have hx' := h2.trans_le (monotone next hg (le_first G hg) n _ _)
    have hy' := h2.trans_le (monotone next hg (le_second G hg) n _ _)
    rw [accumulated,ih _ _ h2,weight,weight,log_mul hx.ne' hx'.ne',
      log_mul hy.ne' hy'.ne',charge,Nat.cast_succ]
    ring

omit [Fintype I] [Nonempty I] in
private theorem accumulated_sub (D : ℝ) (f : S → I × I → ℝ)
    (n : ℕ) (s : S) (w : Fin n → I × I) :
    accumulated next (fun s a => cost s a - D * f s a) n s w =
      accumulated next cost n s w - D * accumulated next f n s w := by
  induction n generalizing s with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [accumulated,accumulated,accumulated,ih]
    ring




 
theorem correction_bound (hG : ∀ s, Law (G s))
    (hcost : ∀ s, ∑ a, G s a * cost s a ≤ deviation (left (G s)) + deviation (right (G s)))
    {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (s : S) (B : ℝ),
      (∀ w, 0 < weight next G n s w →
        log (weight next (px G) n s w) ≤ B ∧ log (weight next (py G) n s w) ≤ B) →
      ∑ w, weight next G n s w * accumulated next cost n s w ≤
        n * e + 2 * D * (n * log (Fintype.card I) + B) := by
  obtain ⟨D,hD,hdev⟩ := deviation_control I (half_pos he)
  refine ⟨D,hD,?_⟩
  intro n s B hB
  let f := fun s a => cost s a - D * charge G s a
  have hf (s : S) : ∑ a, G s a * f s a ≤ e := by
    simp only [f, mul_sub,sum_sub_distrib,mul_left_comm (G s _) D,← mul_sum]
    rw [mean_charge G hG]
    linarith only [hcost s,hdev _ (hG s).left,hdev _ (hG s).right]
  have ha := accumulated_le next G hG f hf n s
  let K := 2 * D * (n * log (Fintype.card I) + B)
  calc
    _ ≤ ∑ w, (weight next G n s w * accumulated next f n s w +
        weight next G n s w * K) := by
      apply sum_le_sum
      intro w _
      rcases ((path_law next G hG n s).nonneg w).eq_or_lt with h | h
      · simp [← h]
      obtain ⟨hx,hy⟩ := hB w h
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ h.le
      unfold f K
      rw [accumulated_sub, accumulated_charge next G hG _ _ _ h]
      linarith only [mul_le_mul_of_nonneg_left hx hD.le,mul_le_mul_of_nonneg_left hy hD.le]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,(path_law next G hG n s).total,one_mul]
      exact add_le_add_left ha _

end Coupling

end Ternary.Transcript
end
end

section
 



noncomputable section

namespace Ternary.Discount

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

 
def miss (i j : I) : ℕ := if i = j then 0 else 1

omit [DecidableEq I] in
private theorem above_tangent {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (a : ℕ) :
    (Fintype.card I : ℝ) + a * (∑ i, u i - (Fintype.card I : ℝ)) ≤ ∑ i, u i ^ a := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    one_add_mul_sub_le_pow (show -1 ≤ u i by linarith [hu i]) a)
  simpa only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] using h

private theorem normalized {u v : I → ℝ} {R : ℝ} (hR : 1 ≤ R) {a : ℕ}
    (ha : (a : ℝ) = 2 * R^2) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hU : ∑ i, u i = (Fintype.card I : ℝ)) (hV : ∑ i, v i = (Fintype.card I : ℝ)) :
    (Fintype.card I : ℝ) ≤ 2 * ∑ i, ∑ j, (R⁻¹) ^ miss i j * (u i * v j)^a := by
  let M : ℝ := Fintype.card I
  let b : ℝ := 1 / (2*R)
  let f := fun i j => (R⁻¹) ^ miss i j * (u i * v j)^a
  have hr : 0 < R := by linarith
  have hm : 0 ≤ M := by unfold M; positivity
  have hf (i j) : 0 ≤ f i j := by
    have := hu i
    have := hv j
    unfold f
    positivity
  have h₁ : M ≤ ∑ i, u i ^ a := by
    have h := above_tangent hu a
    rwa [hU,sub_self,mul_zero,add_zero] at h
  have h₂ : M ≤ ∑ j, v j ^ a := by
    have h := above_tangent hv a
    rwa [hV,sub_self,mul_zero,add_zero] at h
  have hbig {x : ℝ} (hx : 1 + b < x) : R ≤ x ^ a := by
    have hb : 0 < b := by unfold b; positivity
    have he : (a : ℝ) * b = R := by rw [ha]; unfold b; field_simp
    have hh := one_add_mul_sub_le_pow (show -1 ≤ x by linarith) a
    linarith [mul_le_mul_of_nonneg_left (show b ≤ x-1 by linarith) (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]
  have hall : R⁻¹ * ((∑ i, u i ^ a) * ∑ j, v j ^ a) ≤ ∑ i, ∑ j, f i j := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (hu _) (hv _)) _)
    unfold miss
    split
    · rw [pow_zero]
      exact inv_le_one_of_one_le₀ hR
    · exact (pow_one _).symm.le
  have large (h : R*M ≤ (∑ i, u i ^ a) * ∑ j, v j ^ a) : M ≤ 2 * ∑ i, ∑ j, f i j := by
    have hh := (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)).trans hall
    rw [inv_mul_cancel_left₀ hr.ne'] at hh
    linarith
  change M ≤ 2 * ∑ i, ∑ j, f i j
  by_cases h : ∀ i, u i ≤ 1+b
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hh := (hbig (not_le.mp hi)).trans (single_le_sum
      (f := fun i => u i ^ a) (fun i _ => pow_nonneg (hu i) _) (mem_univ i))
    exact large (mul_le_mul hh h₂ hm (hr.le.trans hh))
  by_cases k : ∀ i, v i ≤ 1+b
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp k
    have hh := (hbig (not_le.mp hi)).trans (single_le_sum
      (f := fun i => v i ^ a) (fun i _ => pow_nonneg (hv i) _) (mem_univ i))
    exact large (by rw [mul_comm R]; exact mul_le_mul h₁ hh hr.le (hm.trans h₁))
  have hclose : M - b^2 * M ≤ ∑ i, u i * v i := by
    have hl : ∑ i, ((1+b) * u i + (1+b) * v i - (1+b)^2) ≤ ∑ i, u i * v i := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (k i))]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hU, hV,
      sum_const, card_univ, nsmul_eq_mul] at hl
    unfold M
    linarith only [hl]
  have hdiag : ∑ i, (u i * v i)^a ≤ ∑ i, ∑ j, f i j := by
    apply sum_le_sum
    intro i _
    have hh := single_le_sum (f := f i) (fun j _ => hf i j) (mem_univ i)
    exact le_trans (by simp [f,miss]) hh
  have he : (a : ℝ) * b^2 = 1/2 := by rw [ha]; unfold b; field_simp
  have ht := (above_tangent (fun i => mul_nonneg (hu i) (hv i)) a).trans hdiag
  change M + (a : ℝ) * ((∑ i, u i * v i) - M) ≤ _ at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg a : 0 ≤ (a : ℝ)),
    congrArg (fun z => z * M) he]


 
theorem one_step {p q : I → ℝ} {R P Q : ℝ} (hR : 1 ≤ R) {a : ℕ}
    (ha : (a : ℝ) = 2 * R^2) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp' : ∑ i, p i = P) (hq' : ∑ i, q i = Q) (hP : 0 < P) (hQ : 0 < Q) :
    (Fintype.card I : ℝ) * (P * Q)^a ≤
      2 * ((Fintype.card I : ℝ)^2)^a *
        ∑ i, ∑ j, (R⁻¹) ^ miss i j * (p i * q j)^a := by
  let M : ℝ := Fintype.card I
  let u := fun i => M * p i / P
  let v := fun i => M * q i / Q
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hu (i) : 0 ≤ u i := div_nonneg (mul_nonneg hm (hp i)) hP.le
  have hv (i) : 0 ≤ v i := div_nonneg (mul_nonneg hm (hq i)) hQ.le
  have hU : ∑ i, u i = M := by
    unfold u
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hp']
    rw [mul_assoc,mul_inv_cancel₀ hP.ne',mul_one]
  have hV : ∑ i, v i = M := by
    unfold v
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hq']
    rw [mul_assoc,mul_inv_cancel₀ hQ.ne',mul_one]
  have h := normalized hR ha hu hv hU hV
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg (mul_pos hP hQ).le _)).trans_eq
  rw [mul_assoc, mul_assoc 2 ((_ ^ 2 : ℝ)^a)]
  congr 1
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, ← mul_pow]
  have hstep : u i * v j * (P * Q) = M^2 * (p i * q j) := by
    unfold u v
    field_simp
  rw [hstep,mul_pow,mul_left_comm]

end Ternary.Discount
end
end

section
 



noncomputable section

namespace Ternary.Discount

open Finset

variable {X Y I : Type*} [DecidableEq I]

def part (P : Finset X) (f : X → I) (i : I) := P.filter fun x => f x = i

 
inductive Tree (I : Type*) [DecidableEq I] (leaf : ℕ → Finset X → Finset Y → Prop) :
    ℕ → ℕ → Finset X → Finset Y → Prop where
  | empty {n k P Q} (h : P = ∅ ∨ Q = ∅) : Tree I leaf n k P Q
  | done {k P Q} (h : leaf k P Q) : Tree I leaf 0 k P Q
  | split {n k P Q} (f : X → I) (g : Y → I)
      (children : ∀ i j, Tree I leaf n (k + miss i j) (part P f i) (part Q g j)) :
      Tree I leaf (n+1) k P Q

def area (P : Finset X) (Q : Finset Y) : ℝ := P.card * (Q.card : ℝ)

def mass (F : X → Y → ℝ) (P : Finset X) (Q : Finset Y) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ Q, F x y

variable [Fintype I]

theorem part_card (P : Finset X) (f : X → I) :
    (∑ i, ((part P f i).card : ℝ)) = P.card := by
  simpa [part] using sum_fiberwise P f (fun _ => (1 : ℝ))

theorem parts (F : X → Y → ℝ) (P : Finset X) (Q : Finset Y) (f : X → I) (g : Y → I) :
    ∑ i, ∑ j, mass F (part P f i) (part Q g j) = mass F P Q := by
  unfold mass part
  refine Eq.trans (sum_congr rfl (g := fun i => ∑ x ∈ P with f x = i, ∑ y ∈ Q, F x y)
    (fun i _ => ?_)) (sum_fiberwise P f _)
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_fiberwise Q g _

theorem iterate {leaf : ℕ → Finset X → Finset Y → Prop} {F : X → Y → ℝ}
    {R D : ℝ} (hR : 1 ≤ R) {a : ℕ} (ha : (a : ℝ) = 2 * R^2)
    (hend : ∀ k P Q, leaf k P Q → area P Q ^ a ≤ R^k * D * mass F P Q)
    {n k : ℕ} {P : Finset X} {Q : Finset Y} (ht : Tree I leaf n k P Q) :
    (Fintype.card I : ℝ)^n * area P Q ^ a ≤
      (2 * ((Fintype.card I : ℝ)^2)^a)^n * (R^k * D * mass F P Q) := by
  let M : ℝ := Fintype.card I
  let B := 2 * (M^2)^a
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hb : 0 ≤ B := by unfold B; positivity
  have hr : 0 < R := by linarith
  have ha0 : a ≠ 0 := by intro h; rw [h,Nat.cast_zero] at ha; nlinarith
  induction ht with
  | empty h => rcases h with h | h <;> simp [h,area,mass,ha0]
  | done h => simpa using hend _ _ _ h
  | @split n k P Q f g _ ih =>
    by_cases hP : P = ∅
    · simp [hP,area,mass,ha0]
    by_cases hQ : Q = ∅
    · simp [hQ,area,mass,ha0]
    have hs := one_step hR ha (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (part_card P f) (part_card Q g)
      (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hP)))
      (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hQ)))
    let A := fun i j => area (part P f i) (part Q g j)
    let W := fun i j => mass F (part P f i) (part Q g j)
    change M * area P Q ^ a ≤ B * ∑ i, ∑ j, R⁻¹ ^ miss i j * A i j ^ a at hs
    change M^(n+1) * area P Q ^ a ≤ B^(n+1) * (R^k * D * mass F P Q)
    calc
      _ ≤ M^n * (B * ∑ i, ∑ j, R⁻¹ ^ miss i j * A i j ^ a) := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (pow_nonneg hM _)
      _ = B * ∑ i, ∑ j, R⁻¹ ^ miss i j * (M^n * A i j ^ a) := by
        rw [mul_left_comm]
        simp only [mul_sum, mul_left_comm (M^n) (R⁻¹ ^ _)]
      _ ≤ B * ∑ i, ∑ j, B^n * (R^k * D * W i j) := by
        apply mul_le_mul_of_nonneg_left _ hb
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        apply (mul_le_mul_of_nonneg_left (ih i j)
          (pow_nonneg (inv_nonneg.mpr hr.le) (miss i j))).trans_eq
        change R⁻¹ ^ miss i j * (B^n * (R^(k+miss i j) * D * W i j)) = _
        rw [pow_add,inv_pow]
        field_simp
      _ = _ := by
        rw [← parts F P Q f g,pow_succ' B]
        simp only [mul_assoc,mul_sum,W]

end Ternary.Discount
end
end

section
 



noncomputable section

namespace Ternary.Discount

open Finset

variable {X Y I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem cancel_powers {M S W : ℝ} (hM : 0 < M) (hS : 0 < S) (r b : ℕ)
    (h : M^r * S^(b+1) ≤ (2*(M^2)^(b+1))^r *
      (1 * (2^r*S^b/((M^2)^r)^b) * W)) :
    S ≤ (4*M)^r * W := by
  have hm := pow_pos hM r
  have hs := pow_pos hS b
  apply le_of_mul_le_mul_left _ (mul_pos hm hs)
  rw [mul_assoc,← pow_succ]
  apply h.trans_eq
  rw [mul_pow, one_mul, ← pow_mul, mul_comm (b+1) r, pow_mul, pow_succ]
  have hc : 0 < ((M^2)^r)^b := by positivity
  rw [mul_assoc (2^r : ℝ), ← mul_assoc (((M^2)^r)^b * (M^2)^r),
    mul_comm (((M^2)^r)^b), mul_assoc ((M^2)^r), mul_div_cancel₀ _ hc.ne']
  rw [mul_pow 4 M, show (4 : ℝ) = 2*2 by norm_num,mul_pow,
    ← pow_mul M, mul_comm 2 r,pow_mul]
  ring


 
theorem affordable {leaf : ℕ → Finset X → Finset Y → Prop}
    {r E b : ℕ} (hr : 0 < r) {P : Finset X} {Q : Finset Y} (hS : 0 < area P Q)
    (tree : Tree I leaf r 0 P Q) (good : Finset (X × Y)) [DecidableEq X] [DecidableEq Y]
    (hb : ((b+1 : ℕ) : ℝ) = 2 * (((8 * Fintype.card I : ℕ) : ℝ)^E)^2)
    (cap : ∀ k U V, leaf k U V →
      area U V^b ≤ 2^r * area P Q^b / (((Fintype.card I : ℝ)^2)^r)^b)
    (safe : ∀ k U V, leaf k U V → E*k ≤ r → ∀ x ∈ U, ∀ y ∈ V, (x,y) ∈ good) :
    area P Q ≤ 2 * (4 * (Fintype.card I : ℝ))^r * good.card := by
  let M : ℝ := Fintype.card I
  let R := (8 * M)^E
  let D := 2^r * area P Q^b / ((M^2)^r)^b
  let F := fun (x : X) (y : Y) => (if (x,y) ∈ good then (1:ℝ) else 0) + ((8*M)^r)⁻¹
  have hm : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hm' : 0 < M := by linarith
  have h8 : 1 ≤ 8*M := by linarith
  have hR : 1 ≤ R := one_le_pow₀ h8
  have hb' : ((b+1 : ℕ) : ℝ) = 2 * R^2 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb
  have hend (k U V) (hl : leaf k U V) : area U V ^ (b+1) ≤ R^k * D * mass F U V := by
    have hh (x) (hx : x ∈ U) (y) (hy : y ∈ V) : 1 ≤ R^k * F x y := by
      by_cases h : E*k ≤ r
      · have hp : 1 ≤ F x y := by
          unfold F
          simp only [safe k U V hl h x hx y hy, ↓reduceIte]
          exact le_add_of_nonneg_right (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hp
      · have ht : (8*M)^r ≤ R^k := by
          unfold R
          rw [← pow_mul]
          exact pow_le_pow_right₀ h8 (by omega)
        have hf : ((8*M)^r)⁻¹ ≤ F x y := le_add_of_nonneg_left (by split <;> simp)
        exact (mul_inv_cancel₀ (show (8*M)^r ≠ 0 by positivity)).symm.le.trans
          (mul_le_mul ht hf (by positivity) ((by positivity : 0 ≤ (8*M)^r).trans ht))
    have harea : area U V ≤ R^k * mass F U V := by
      unfold mass
      simp only [mul_sum]
      have he := sum_le_sum (s := U) (fun x hx => sum_le_sum (s := V) (hh x hx))
      simpa [area] using he
    rw [pow_succ,mul_comm (R^k),mul_assoc]
    exact mul_le_mul (cap k U V hl) harea (by unfold area; positivity)
      (by unfold D; positivity)
  have hi := iterate hR hb' hend tree
  rw [pow_zero] at hi
  have hc : area P Q ≤ (4*M)^r * mass F P Q := cancel_powers hm' hS r b hi
  have hf : mass F P Q ≤ good.card + area P Q * ((8*M)^r)⁻¹ := by
    rw [mass,← sum_product P Q (fun z => F z.1 z.2)]
    simp only [F, Prod.mk.eta, sum_add_distrib, sum_boole,sum_const,card_product,nsmul_eq_mul,
      Nat.cast_mul,area]
    apply add_le_add_left
    exact Nat.cast_le.mpr (card_le_card (by intro z hz; exact (mem_filter.mp hz).2))
  have he : (4*M)^r * 2 ≤ (8*M)^r := by
    rw [show 8*M = 4*M*2 by ring,mul_pow (4*M) 2]
    exact mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)) (by positivity)
  have hh : (4*M)^r * (area P Q * ((8*M)^r)⁻¹) ≤ area P Q / 2 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left he hS.le]
  change area P Q ≤ 2 * (4*M)^r * good.card
  have hf' := hc.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [mul_add] at hf'
  linarith only [hf',hh]

end Ternary.Discount
end
end
