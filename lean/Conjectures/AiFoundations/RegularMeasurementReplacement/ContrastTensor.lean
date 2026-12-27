import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastOrder

/-!
分组的最优成功率相乘。允许解码器读取所有组，组内的权重只要求非负。
-/
noncomputable section
namespace ContrastTensor

open Finset ContrastOrder
open scoped Classical

variable {A B G : Type} [PartialOrder B] {s t : A → B}

/-- 对每个坐标，两样本或者相同或者能产生同一个观测。只要某个坐标有歧义就不能同时成功。 -/
def compatible (s t : A → B) (ok : (G → A) → Prop) : Prop :=
  ∀ x y, ok x → ok y → (∀ i, x i = y i ∨ clash s t (x i) (y i)) →
    ∀ i, ¬clash s t (x i) (y i)

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq G]

def score (w : G → A → ℝ) (ok : (G → A) → Prop) :=
  ∑ x, if ok x then ∏ i, w i (x i) else 0

theorem score_pos {w : G → A → ℝ} (hw : ∀ i a, 0 ≤ w i a) (ok : (G → A) → Prop) :
    0 ≤ score w ok :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun i _ => hw i _) le_rfl

theorem score_mono {w : G → A → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    {P Q : (G → A) → Prop} (h : ∀ x, P x → Q x) : score w P ≤ score w Q := by
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · rw [ite_eq_left hx, ite_eq_left (h x hx)]
  rw [ite_eq_right hx]
  exact ite_nonneg (prod_nonneg fun i _ => hw i _) le_rfl

variable {n : ℕ}

def put (a : A) (x : Fin n → A) : Fin (n+1) → A := Fin.cons a x

theorem split (w : Fin (n+1) → A → ℝ) (ok : (Fin (n+1) → A) → Prop) :
    score w ok = ∑ a, w 0 a * score (fun i : Fin n => w i.succ) (fun x => ok (put a x)) := by
  unfold score
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => A), Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro a _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  change (if ok (put a x) then ∏ i, w i (put a x i) else 0) = _
  rw [Fin.prod_univ_succ]
  simp only [put, Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero]

omit [Fintype A] [Fintype B] in
private theorem join_condition {ok : (Fin (n+1) → A) → Prop} (ho : compatible s t ok)
    {a b : A} {x y : Fin n → A} (ha : ok (put a x)) (hb : ok (put b y))
    (head : a = b ∨ clash s t a b)
    (tail : ∀ i, x i = y i ∨ clash s t (x i) (y i)) :
    ¬clash s t a b ∧ ∀ i, ¬clash s t (x i) (y i) := by
  have e := ho _ _ ha hb (by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [put, Fin.cons_zero] using head
    | succ i => simpa only [put, Fin.cons_succ] using tail i)
  constructor
  · simpa only [put, Fin.cons_zero] using e 0
  intro i
  simpa only [put, Fin.cons_succ] using e i.succ

omit [Fintype B] in
private theorem on_chain {ok : (Fin (n+1) → A) → Prop}
    (ho : compatible s t ok) {K : Finset A} (hk : linkedSet s t K) (v : Fin n → A → ℝ) :
    ∃ p : (Fin n → A) → Prop, compatible s t p ∧
    ∑ a ∈ K, score v (fun x => ok (put a x)) = score v p := by
  let p := fun x => ∃ a ∈ K, ok (put a x)
  have head (a : A) (ha : a ∈ K) (b : A) (hb : b ∈ K) : a = b ∨ clash s t a b :=
    or_iff_not_imp_left.mpr (hk a ha b hb)
  refine ⟨p, ?_, ?_⟩
  · rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ hxy
    exact (join_condition ho hx hy (head a ha b hb) hxy).2
  unfold score
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  by_cases e : p x
  · rw [ite_eq_left e]
    obtain ⟨a, ha, he⟩ := e
    rw [sum_eq_single_of_mem a ha, ite_eq_left he]
    intro b hb ne
    have hc := hk b hb a ha ne
    exact ite_eq_right fun h =>
      (join_condition ho h he (.inr hc) (fun _ => .inl rfl)).1 hc
  rw [ite_eq_right e]
  exact sum_eq_zero (fun a ha => ite_eq_right fun h => e ⟨a, ha, h⟩)

private theorem boxes_fin (hst : ∀ a, s a ≤ t a) (w : Fin n → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (ok : (Fin n → A) → Prop) (ho : compatible s t ok) :
    score w ok ≤ ∏ i, optimum s t (w i) := by
  induction n with
  | zero =>
    have h : score w (fun _ => True) = 1 := by simp [score]
    rw [show ∏ i, optimum s t (w i) = 1 by simp, ← h]
    exact score_mono hw (fun _ _ => trivial)
  | succ n ih =>
    rw [split, Fin.prod_univ_succ, mul_comm]
    let v : Fin n → A → ℝ := fun i => w i.succ
    have hv (i a) : 0 ≤ v i a := hw _ _
    refine chain_bound hst (hw 0) (prod_nonneg fun i _ => optimum_nonneg _ _ (hv i)) ?_ ?_
    · intro a he
      apply sum_eq_zero
      intro x _
      refine ite_eq_right ?_
      intro h
      exact (join_condition ho h h (.inl rfl) (fun _ => .inl rfl)).1 (.inl he)
    intro C hc
    obtain ⟨p, hp, h⟩ := on_chain ho hc v
    exact h.le.trans (ih v hv p hp)

/-- 联合解码器的上界。任意有限组号，且每一组都可以有自己的分布。 -/
theorem boxes (hst : ∀ a, s a ≤ t a) (w : G → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (ok : (G → A) → Prop) (ho : compatible s t ok) :
    score w ok ≤ ∏ i, optimum s t (w i) := by
  let e := Fintype.equivFin G
  let E := e.symm.arrowCongr (Equiv.refl A)
  let v := fun i => w (e.symm i)
  have hv (i a) : 0 ≤ v i a := hw _ _
  have eq : score w ok = score v (fun z => ok (E z)) := by
    unfold score
    rw [← E.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    have mul : ∏ i, w i (E z i) = ∏ i, v i (z i) :=
      Fintype.prod_equiv e _ _ (fun i => by simp [E, v])
    rw [mul]
  rw [eq, ← e.symm.prod_comp (fun i => optimum s t (w i))]
  refine boxes_fin hst v hv _ ?_
  intro x y hx hy hxy i
  have h := ho _ _ hx hy (fun j => hxy (e j)) (e.symm i)
  simpa only [E, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply] using h

omit [PartialOrder B] [Fintype B] in
/-- 对各组分别作单调判定，成功事件的权重恰好相乘。 -/
theorem product_score (s t : A → B) (w : G → A → ℝ) (f : G → B → Prop) :
    score w (fun x => ∀ i, crosses s t (f i) (x i)) = ∏ i, cutMass s t (w i) (f i) := by
  unfold score cutMass
  simp only [sum_filter]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, crosses s t (f i) (x i)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

end ContrastTensor
