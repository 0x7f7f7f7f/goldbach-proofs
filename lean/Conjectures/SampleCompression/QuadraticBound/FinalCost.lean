import Conjectures.SampleCompression.QuadraticBound.FrozenBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.FinalCost

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges SampleCompression.GibbsBudget
  SampleCompression.Drift SampleCompression.InitialCost SampleCompression.FrozenBudget
  SampleCompression.SegmentBudget

variable {H J : Type*} {n k : ℕ}

def outside (a : Fin n → ℝ) (U : Mask n) := ∑ i, if U i then 0 else a i

def inflate (U d : Mask n) (i : Fin n) : ℝ :=
  if U i then 1 else if d i then 3/2 else 1

lemma inflate_pos (U d : Mask n) (i : Fin n) : 0 < inflate U d i := by
  unfold inflate
  split
  · exact zero_lt_one
  · split <;> norm_num

lemma product_average (a : Fin n → ℝ) (U : Mask n) :
    ∑ d, weight (productCoins a) d * ∏ i, inflate U d i =
      ∏ i, (1 + (if U i then 0 else a i) / 2) := by
  let v : Fin n → Bool → ℝ :=
    fun i b => factor (a i) b * (if U i then 1 else if b then 3/2 else 1)
  have hv (i : Fin n) : ∑ b, v i b = 1 + (if U i then 0 else a i) / 2 := by
    cases hu : U i <;> simp [v,hu,factor]
    ring
  rw [← prod_congr rfl (fun i _ => hv i),Fintype.prod_sum]
  simp only [weight,← prod_mul_distrib]
  rfl

lemma log_average {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) (U : Mask n) :
    2 * log (∏ i, (1 + (if U i then 0 else a i) / 2)) ≤ outside a U := by
  have hp (i : Fin n) : 0 < 1 + (if U i then 0 else a i) / 2 := by
    have hh := (ha i).1
    split <;> positivity
  rw [log_prod (fun i _ => (hp i).ne'),mul_sum]
  refine sum_le_sum fun i _ => ?_
  linarith only [log_le_sub_one_of_pos (hp i)]

variable [Fintype H]

lemma inflate_bound (r : Law H) (Y : H → Mask n) (p : H → ℝ) (U d : Mask n) :
    roots r p (read Y d) ≤ roots r p (read Y U) * ∏ i, inflate U d i := by
  let mix (s : Finset (Fin n)) : Mask n := fun i => if i ∈ s then d i else U i
  have he (s : Finset (Fin n)) :
      roots r p (read Y (mix s)) ≤ roots r p (read Y U) * ∏ i ∈ s, inflate U d i := by
    induction s using Finset.induction_on with
    | empty =>
      have he' : mix ∅ = U := by ext; simp [mix]
      simp [he']
    | @insert i s hi ih =>
      have hm : RootEdges.erase (mix (insert i s)) i = RootEdges.erase (mix s) i := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [RootEdges.erase]
        · simp [RootEdges.erase,mix,hj]
      have lower := (root_pair r p Y (mix s) i).1
      have upper := (root_pair r p Y (mix (insert i s)) i).2.1
      rw [hm] at upper
      have hc : roots r p (read Y (mix (insert i s))) ≤
          roots r p (read Y (mix s)) * inflate U d i := by
        cases hx : d i with
        | false =>
          have hf : mix (insert i s) i = false := by simp [mix,hx]
          rw [erase_eq i hf] at hm
          rw [hm]
          simpa [inflate,hx] using lower
        | true =>
          cases hu : U i with
          | false =>
            simp only [inflate,hu,hx,Bool.false_eq_true,if_false,if_true]
            linarith only [upper,lower]
          | true =>
            have ht : mix (insert i s) = mix s := by
              funext j
              by_cases hj : j = i
              · subst j
                simp [mix,hx,hu,hi]
              · simp [mix,hj]
            simp [inflate,hu,ht]
      refine hc.trans ?_
      rw [prod_insert hi,mul_comm (inflate _ _ _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (inflate_pos _ _ _).le
  have hu : mix univ = d := by funext i; simp [mix]
  simpa only [hu] using he univ

def selfPrice (q : Law H) (f : H → Mask n) (h : H) := -log (push q.prob f (f h))

lemma self_cost (q : Law H) (f : H → Mask n) :
    cost q (selfPrice q f) = entropy (push q.prob f) := by
  rw [entropy,push_sum]
  rfl

lemma self_roots {q : Law H} (hq : ∀ h, 0 < q.prob h) (r : Law H) (f : H → Mask n) :
    roots r (selfPrice q f) f ≤ 1 := by
  have he (x : Mask n) :
      push (tilt r (selfPrice q f)) f x = push r.prob f x * push q.prob f x := by
    unfold push mass
    rw [sum_mul]
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : f h = x
    · have hp : 0 < push q.prob f x := hh ▸ push_pos q.nonneg f (hq h)
      simp only [cut,tilt,selfPrice,neg_neg,hh,exp_log hp]
      rfl
    · simp [cut,hh]
  calc
    _ ≤ ∑ x, (push r.prob f x + push q.prob f x) * (1/2) := by
      refine sum_le_sum fun x _ => ?_
      rw [he]
      have hn := push_nonneg r.nonneg f x
      have hm := push_nonneg q.nonneg f x
      nlinarith [sq_sqrt (mul_nonneg hn hm),sqrt_nonneg (push r.prob f x * push q.prob f x),
        sq_nonneg (push r.prob f x - push q.prob f x)]
    _ = 1 := by
      rw [← sum_mul,sum_add_distrib]
      have h (p : Law H) : (∑ x, push p.prob f x) = 1 := (mass_push p.prob f).trans p.total
      rw [h,h]
      norm_num

theorem terminal {r q : Law H} (hr : ∀ h, 0 < r.prob h) (hq : ∀ h, 0 < q.prob h)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (Y : H → Mask n) (U : Mask n) :
    cellPotential q.prob r.prob (product a ha) (read Y) ≤
      entropy (push q.prob (read Y U)) + outside a U := by
  let p := selfPrice q (read Y U)
  have he : partition r (product a ha) (read Y) p ≤
      ∏ i, (1 + (if U i then 0 else a i) / 2) := by
    rw [← product_average]
    refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (product_pos ha d).le
    exact (inflate_bound r Y p U d).trans
      (mul_le_of_le_one_left (prod_pos (fun i _ => inflate_pos U d i)).le (self_roots hq r _))
  refine (weak_duality q hr (product_pos ha) (read Y) p).trans ?_
  rw [dual,show cost q p = _ from self_cost q (read Y U)]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (log_le_log (partition_pos _ _ _ _) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans (log_average ha U)) _

def rates (μ : Law (Mask n)) (i : Fin n) := ∑ d, if d i then μ.prob d else 0

lemma rates_product {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) :
    rates (product a ha) = a := by
  funext i
  have ht := dev_total a (fun _ => 1) i
  simp only [diff,sub_self,mul_zero,sum_const_zero] at ht
  have he : rates (product a ha) i - a i =
      ∑ x, dev a (fun _ => 1) i x := by
    have h : a i = ∑ x, weight (productCoins a) x * a i := by
      rw [← sum_mul,weight_total (product_adapted a),one_mul]
    conv_lhs => rhs; rw [h]
    rw [rates,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    change ((if x i then weight (productCoins a) x else 0) - _) = _
    cases hi : x i <;> simp [dev,hi]
    ring
  exact sub_eq_zero.mp (he.trans ht)

def ProductLaw (μ : Law (Mask n)) : Prop :=
  ∃ (a : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i < 1), μ = product a ha

lemma product_of_eq (μ : Law (Mask n)) (a : Fin n → ℝ)
    (he : μ.prob = weight (productCoins a)) (ha : ∀ i, 0 < a i ∧ a i < 1) :
    ProductLaw μ := by
  refine ⟨a,ha,?_⟩
  cases μ
  cases he
  rfl

lemma row_next {s : State H (Mask n)} (hp : ∀ h, 0 < s.q.prob h) (m : Move s) :
    ∀ h, 0 < m.next.q.prob h := by
  intro h
  have he : s.q.prob h * (1/2) ≤ m.next.q.prob h := by
    rw [← s.row_sum,← m.next.row_sum,m.next_P,sum_mul]
    refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (s.P_nonneg d h)
    linarith only [(abs_le.mp (m.xsmall d h)).1]
  exact (mul_pos (hp h) (by norm_num : (0:ℝ) < 1/2)).trans_le he

variable {g : Base n} {C : ℝ} {s : State H (Mask n)} [Fintype J] [DecidableEq J]

lemma product_next (F : Frame g J C s) (i : Fin n) :
    ProductLaw (F.move i).next.μ ∧ ProductLaw (F.move i).flip.next.μ := by
  have hr (j : Fin n) := (g.local_valid F.close j (fun _ => false)).rate_valid
  have hf := (F.step i).new_mask
  have ht := (g.local_valid F.close i (fun _ => false)).r_bounds
  have hb := g.cap i
  have ha := (g.rates i).1
  obtain ⟨hl,hu⟩ := abs_le.mp (F.small i)
  constructor
  · refine product_of_eq _ (Function.update F.r i (F.r i + F.w i)) hf.1 ?_
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      constructor <;> linarith
    · rw [Function.update_of_ne hj]
      exact hr j
  · refine product_of_eq _ (Function.update F.r i (F.r i - F.w i)) hf.2 ?_
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      constructor <;> linarith
    · rw [Function.update_of_ne hj]
      exact hr j

def recovered (Y : H → Mask n) (U : State H (Mask n) → Mask n) (s : State H (Mask n)) :=
  entropy (push s.q.prob (read Y (U s))) + outside (rates s.μ) (U s)

theorem finish_upper {r : Law H} (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n)
    (U : State H (Mask n) → Mask n) {m : ℕ} (T : Segment g J H C m s)
    (hp : ∀ h, 0 < s.q.prob h) (hm : ProductLaw s.μ) :
    Tree.finish (Tree.value r (read Y)) T.tree ≤ Tree.finish (recovered Y U) T.tree := by
  induction T with
  | @stop m s =>
    obtain ⟨a,ha,he⟩ := hm
    rw [Segment.tree,Tree.finish,Tree.finish,Tree.value,recovered,he,rates_product]
    exact terminal hr hp ha Y (U s)
  | node F a c ha hc =>
    rw [Segment.tree,Tree.finish,Tree.finish]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
    exact div_le_div_of_nonneg_right (add_le_add
      (ha i (row_next hp _) (product_next F i).1)
      (hc i (row_next hp _) (product_next F i).2)) (by norm_num)

theorem table_to_table (J : Type*) [Fintype J] [DecidableEq J]
    {r : Law H} (hr : ∀ h, 0 < r.prob h) {Y : H → Mask n}
    (hc : VC Y k) {v : ℝ} (hv : 0 < v) (hv' : v < 1) (hs : v ≤ 51/100) :
    let ha : ∀ i, 0 < scalar n v i ∧ scalar n v i < 1 := fun _ => ⟨hv,hv'⟩
    ∃ (p : H → ℝ) (K : Kernel H (Mask n)), ∀ (C b B : ℝ) (_ : 0 ≤ C) (_ : 0 ≤ b)
      (_ : 0 < B) (m : ℕ) (T : Segment (gibbsBase ha (fun _ => hs) hr Y p) J H C m (start r ha K)),
      safe b B T → ∀ U : State H (Mask n) → Mask n,
      entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) -
        costBound n m k b B C (frozenTime T) ≤ Tree.finish (recovered Y U) T.tree := by
  intro ha
  obtain ⟨p,K,ht⟩ := first_stopped J hr hc hv hv' hs
  refine ⟨p,K,?_⟩
  intro C b B hC hb hB m T hT U
  exact (ht C b B hC hb hB m T hT).trans (finish_upper hr Y U T hr ⟨_,ha,rfl⟩)

end SampleCompression.FinalCost
