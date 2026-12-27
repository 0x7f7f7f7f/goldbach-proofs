import Conjectures.SampleCompression.QuadraticBound.FinalCost
import Conjectures.SampleCompression.QuadraticBound.TraceEntropy

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GlobalPotential

open Finset Real Potential Prices Teaching.TraceEntropy
open Prefix RootEdges InitialCost FinalCost GibbsBudget
open scoped Classical

variable {H D I X Y Z : Type*} [Fintype H] [Fintype D] [Fintype I]
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def valAt (q r : Law H) (μ : Law D) (y : D → H → Y) :=
  cellPotential q.prob r.prob μ y

theorem reset {q r : Law H} (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    {μ : Law D} (hm : ∀ d, 0 < μ.prob d) (y : D → H → Y)
    (α : Law I) (Q : I → Law H)
    (mix : ∀ h, (∑ i, α.prob i * (Q i).prob h) = q.prob h) :
    (∑ i, α.prob i * valAt (Q i) r μ y) ≤ valAt q r μ y := by
  obtain ⟨p,_,_,_,_,eq⟩ := strong_duality hq hr hm y
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (weak_duality (Q i) hr hm y p) (α.nonneg i)).trans ?_
  rw [valAt,eq]
  simp only [dual,mul_add,sum_add_distrib,← sum_mul,α.total,one_mul,cost_average q α Q mix p]
  exact le_rfl

lemma unnormalized_mono {p : H → ℝ} (hp : ∀ h, 0 ≤ p h)
    (x : H → X) (y : H → Y) (refines : determines y x) :
    entropy (push p x) ≤ entropy (push p y) := by
  rw [entropy,entropy,push_sum,push_sum]
  apply sum_le_sum
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · simp only [← hi,zero_mul,le_refl]
  have le : push p y (y i) ≤ push p x (x i) := by
    apply sum_le_sum
    intro j _
    by_cases h : y j = y i
    · simp [cut,h,refines _ _ h]
    · simpa [cut,h] using cut_nonneg hp x (x i) j
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (push_pos hp y hi) le)) hi.le

theorem refine_reading (q r : Law H) (μ : Law D) (x : D → H → X) (y : D → H → Y)
    (refines : ∀ d, determines (y d) (x d)) :
    valAt q r μ x ≤ valAt q r μ y := by
  obtain ⟨K,he,_⟩ := cell_attains q.nonneg r.prob μ x
  obtain ⟨J,hj,hm⟩ := cell_attains q.nonneg r.prob μ y
  rw [valAt,valAt,← he,← hj]
  refine le_trans ?_ (hm K)
  have ex := flat_eq q.nonneg r.prob μ K x
  have ey := flat_eq q.nonneg r.prob μ K y
  rw [show mass q.prob = 1 from q.total,one_mul] at ex ey
  rw [ex,ey]
  exact sum_le_sum fun d _ => add_le_add (add_le_add
    (unnormalized_mono (joint_nonneg q.nonneg K d) _ _ (refines d)) le_rfl) le_rfl

theorem reset_refine {q r : Law H} (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    {μ : Law D} (hm : ∀ d, 0 < μ.prob d) (x : D → H → X) (y : D → H → Y)
    (refines : ∀ d, determines (y d) (x d)) (α : Law I) (Q : I → Law H)
    (mix : ∀ h, (∑ i, α.prob i * (Q i).prob h) = q.prob h) :
    (∑ i, α.prob i * valAt (Q i) r μ x) ≤ valAt q r μ y :=
  (reset hq hr hm x α Q mix).trans (refine_reading q r μ x y refines)

abbrev Fiber (z : H → Z) (b : Z) := {h : H // z h = b}

section Fiber
variable (z : H → Z) (b : Z)

omit [Fintype Z] in
theorem restrict_sum (p : H → ℝ) (f : H → ℝ) :
    (∑ h : Fiber z b, p h.val * f h.val) = ∑ h, cut p z b h * f h := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun h => z h = b) (fun h => cut p z b h * f h)]
  have aux : (∑ i : {h : H // ¬ z h = b}, cut p z b i.val * f i.val) = 0 :=
    sum_eq_zero fun i _ => by rw [cut, ite_eq_right i.property, zero_mul]
  rw [aux,add_zero]
  exact sum_congr rfl fun i _ => by rw [cut,ite_eq_left i.property]

omit [Fintype Z] in
theorem restrict_total (p : H → ℝ) :
    (∑ h : Fiber z b, p h.val) = push p z b := by
  simpa only [mul_one] using! restrict_sum z b p (fun _ => 1)

def inside (q : Law H) (hq : 0 < push q.prob z b) : Law (Fiber z b) where
  prob h := q.prob h.val / push q.prob z b
  nonneg h := div_nonneg (q.nonneg h.val) hq.le
  total := by simp only [div_eq_mul_inv,← sum_mul,restrict_total,mul_inv_cancel₀ hq.ne']

omit [Fintype Z] in
theorem inside_pos {q : Law H} {hq : 0 < push q.prob z b}
    (hp : ∀ h, 0 < q.prob h) (h : Fiber z b) :
    0 < (inside z b q hq).prob h := div_pos (hp _) hq

variable (q r : Law H) (hq : 0 < push q.prob z b) (hr : 0 < push r.prob z b)

omit [Fintype Z] in
theorem inside_sum (f : H → ℝ) :
    push q.prob z b * (∑ h : Fiber z b, (inside z b q hq).prob h * f h.val) =
      ∑ h, cut q.prob z b h * f h := by
  rw [← restrict_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_assoc, show push q.prob z b * (inside z b q hq).prob h = q.prob h.val from
    mul_div_cancel₀ _ hq.ne']

omit [Fintype Z] [Fintype Y] in
theorem inside_push (f : H → Y) (y : Y) :
    push (inside z b q hq).prob (fun h => f h.val) y =
      push (cut q.prob z b) f y / push q.prob z b := by
  rw [eq_div_iff hq.ne',mul_comm]
  simpa only [push,mass,cut,mul_ite,mul_one,mul_zero] using
    inside_sum z b q hq (fun h => if f h = y then 1 else 0)

abbrev localK (K : Kernel H D) : Kernel (Fiber z b) D := fun i => K i.val

omit [Fintype Z] in
theorem inside_masks (K : Kernel H D) (d : D) :
    masks (inside z b q hq).prob (localK z b K) d =
      masks (cut q.prob z b) K d / push q.prob z b := by
  rw [eq_div_iff hq.ne',mul_comm]
  exact inside_sum z b q hq (fun h => (K h).prob d)

omit [Fintype Z] [Fintype Y] in
theorem inside_read (K : Kernel H D) (d : D) (f : H → Y) (y : Y) :
    push (joint (inside z b q hq).prob (localK z b K) d) (fun h => f h.val) y =
      push (joint (cut q.prob z b) K d) f y / push q.prob z b := by
  rw [eq_div_iff hq.ne',mul_comm]
  simpa only [push,mass,cut,joint,localK,mul_ite,mul_zero,mul_one,mul_assoc] using
    inside_sum z b q hq (fun h => (K h).prob d * if f h = y then 1 else 0)

omit [Fintype Z] [Fintype Y] in
theorem inside_score (μ : Law D) (K : Kernel H D) (y : D → H → Y)
    (d : D) (h : Fiber z b) :
    scoreAt (inside z b q hq).prob (inside z b r hr).prob μ
      (localK z b K) (fun e i => y e i.val) d h =
    scoreAt (cut q.prob z b) (cut r.prob z b) μ K y d h.val := by
  have he : joint (inside z b q hq).prob (localK z b K) d h =
      joint (cut q.prob z b) K d h.val / push q.prob z b := by
    simp only [joint,inside,localK,cut,h.property,if_true,div_mul_eq_mul_div]
  rw [scoreAt,scoreAt,inside_read,he,inside_masks,
    div_div_div_cancel_right₀ hq.ne', div_div_div_cancel_right₀ hq.ne',
    show mass (inside z b r hr).prob = 1 from (inside z b r hr).total,
    show mass (inside z b q hq).prob = 1 from (inside z b q hq).total, div_one,div_one]
  rw [show cut r.prob z b h.val = r.prob h.val from ite_eq_left h.property]
  rfl

omit [Fintype Z] in
theorem inside_cell (μ : Law D) (K : Kernel H D) (y : D → H → Y) :
    cell (inside z b q hq).prob (inside z b r hr).prob μ (localK z b K)
      (fun e i => y e i.val) =
    cell (cut q.prob z b) (cut r.prob z b) μ K y := by
  have eq := cell_expand (inside z b q hq).nonneg (inside z b r hr).prob μ
    (localK z b K) (fun e i => y e i.val)
  rw [show mass (inside z b q hq).prob = 1 from (inside z b q hq).total,one_mul] at eq
  apply mul_left_cancel₀ hq.ne'
  rw [eq, show push q.prob z b = mass (cut q.prob z b) from rfl,
    cell_expand (cut_nonneg q.nonneg z b), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [inside_score z b q r hq hr]
  simpa only [joint,localK,mul_assoc] using! inside_sum z b q hq
    (fun h => (K h).prob d * scoreAt (cut q.prob z b) (cut r.prob z b) μ K y d h)

omit [Fintype Z] in
theorem inside_value (μ : Law D) (y : D → H → Y) :
    cellPotential (cut q.prob z b) (cut r.prob z b) μ y =
    valAt (inside z b q hq) (inside z b r hr) μ (fun e i => y e i.val) := by
  obtain ⟨K,eq,bound⟩ := cell_attains (cut_nonneg q.nonneg z b) (cut r.prob z b) μ y
  obtain ⟨J,eq',bound'⟩ := cell_attains (inside z b q hq).nonneg
    (inside z b r hr).prob μ (fun e i => y e i.val)
  rw [valAt, ← eq, ← eq']
  apply le_antisymm
  · rw [← inside_cell z b q r hq hr μ K y]
    exact bound' _
  · let L : Kernel H D := fun i => if hi : z i = b then J ⟨i,hi⟩ else μ
    have lift : localK z b L = J := by
      funext i
      simp only [localK,L,dite_eq_left i.property]
    rw [← lift,inside_cell]
    exact bound _

end Fiber

omit [Fintype Z] in
theorem branch_present {q r : Law H} (hr : ∀ h, 0 < r.prob h) (z : H → Z) (b : Z)
    (hb : 0 < push q.prob z b) : 0 < push r.prob z b :=
  (push_nonneg r.nonneg z b).lt_of_ne
    (fun h => hb.ne' (zero_fiber hr z h.symm))

def piece (q r : Law H) (μ : Law D) (z : H → Z) (y : D → H → Y) (b : Z) :=
  push q.prob z b * cellPotential (cut q.prob z b) (cut r.prob z b) μ y

theorem split {q r : Law H} (hr : ∀ h, 0 < r.prob h)
    (μ : Law D) (z : H → Z) (y : D → H → Y) :
    valAt q r μ (fun d h => (z h,y d h)) =
      entropy (push q.prob z) - kl (push q.prob z) (push r.prob z) +
      ∑ b, piece q r μ z y b := by
  have e := cellPotential_split q.nonneg r.nonneg (fun h _ => hr h) μ z y
  have norm (p : Law H) : normLaw (push p.prob z) = push p.prob z := by
    funext i
    rw [normLaw, mass_push, show mass p.prob = 1 from p.total,div_one]
  rw [show mass q.prob = 1 from q.total,one_mul,one_mul,gain,norm q,norm r] at e
  exact e

def localEntropy (q : Law H) (z : H → Z) (x : H → X) (b : Z) :=
  entropy (push (cut q.prob z b) x) + push q.prob z b * log (push q.prob z b)

theorem local_sum (q : Law H) (z : H → Z) (x : H → X) :
    (∑ b, localEntropy q z x b) = Teaching.TraceEntropy.cond q z x := by
  rw [Teaching.TraceEntropy.cond,obs_entropy,obs_entropy,entropy,Fintype.sum_prod_type]
  simp only [localEntropy,entropy,push_pair,sum_add_distrib,mul_neg,sum_neg_distrib,sub_neg_eq_add]

omit [Fintype Z] in
theorem local_eq (q : Law H) (z : H → Z) (x : H → X) (b : Z)
    (hq : 0 < push q.prob z b) :
    localEntropy q z x b = push q.prob z b *
      entropy (push (inside z b q hq).prob (fun i => x i.val)) := by
  let s := push (cut q.prob z b) x
  have he : ∑ j, s j = push q.prob z b := mass_push _ _
  unfold localEntropy
  nth_rw 1 [← he]
  rw [entropy,entropy,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [inside_push]
  change s i * _ + s i * _ = _ * (s i / _ * (-log (s i / _)))
  by_cases hi : s i = 0
  · simp [s] at hi
    simp [s,hi]
  rw [log_div hi hq.ne',← mul_assoc, mul_div_cancel₀ _ hq.ne']
  ring

omit [Fintype Z] in
theorem local_null (q : Law H) (z : H → Z) (x : H → X) (b : Z)
    (hq : push q.prob z b = 0) : localEntropy q z x b = 0 := by
  have he : cut q.prob z b = 0 := by
    funext h
    exact le_antisymm ((single_le_sum (f := cut q.prob z b)
      (fun j _ => cut_nonneg q.nonneg z b j) (mem_univ h)).trans hq.le)
      (cut_nonneg q.nonneg z b h)
  rw [localEntropy,hq,he]
  simp [entropy,push,mass,cut]

omit [Fintype H] in
lemma restrict_vc {n k : ℕ} {Y : H → Mask n} (hc : RootEdges.VC Y k)
    {T : Type*} (f : T → H) : RootEdges.VC (Y ∘ f) k := by
  intro u hu
  apply hc
  intro v
  obtain ⟨x,⟨h,eq⟩,a⟩ := hu v
  exact ⟨x,⟨f h,eq⟩,a⟩

variable {n k : ℕ}

theorem start {r : Law H} (hr : ∀ h, 0 < r.prob h) (z : H → Z)
    {Y : H → Mask n} (hc : RootEdges.VC Y k) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    Teaching.TraceEntropy.cond r z Y - 2 * (k:ℝ) * log (1/v) ≤
      valAt r r (product (scalar n v) (fun _ => ⟨hv,hv'⟩))
        (fun d h => (z h,read Y d h)) - obs r z := by
  let μ := product (scalar n v) (fun _ => ⟨hv,hv'⟩)
  let c := 2 * (k:ℝ) * log (1/v)
  have h (b : Z) : localEntropy r z Y b - push r.prob z b * c ≤
      piece r r μ z (read Y) b := by
    rcases (push_nonneg r.nonneg z b).eq_or_lt with h | h
    · rw [local_null r z Y b h.symm,piece,← h]
      simp
    rw [piece,inside_value z b r r h h,local_eq r z Y b h,← mul_sub]
    exact mul_le_mul_of_nonneg_left (initial_cost (inside_pos z b hr)
      (restrict_vc hc Subtype.val) hv hv') h.le
  have total : ∑ b, push r.prob z b = 1 := (mass_push r.prob z).trans r.total
  have hs := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_sub_distrib,local_sum,← sum_mul,total,one_mul] at hs
  rw [split hr,obs_entropy]
  simp only [kl,sub_self,mul_zero,sum_const_zero,sub_zero,add_sub_cancel_left]
  exact hs

theorem end_bound {q r : Law H} (hr : ∀ h, 0 < r.prob h) (hq : ∀ h, 0 < q.prob h)
    (z : H → Z) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (Y : H → Mask n) (U : Mask n) :
    valAt q r (product a ha) (fun d h => (z h,read Y d h)) ≤
      obs q (fun h => (z h, read Y U h)) + outside a U := by
  let μ := product a ha
  have h (b : Z) : piece q r μ z (read Y) b ≤ localEntropy q z (read Y U) b +
      push q.prob z b * outside a U := by
    rcases (push_nonneg q.nonneg z b).eq_or_lt with h | h
    · rw [local_null q z (read Y U) b h.symm,piece,← h]
      simp
    have hb := branch_present hr z b h
    rw [piece,inside_value z b q r h hb,local_eq q z (read Y U) b h,← mul_add]
    exact mul_le_mul_of_nonneg_left (FinalCost.terminal (inside_pos z b hr)
      (inside_pos z b hq) ha (Y ∘ Subtype.val) U) h.le
  have total : ∑ b, push q.prob z b = 1 := (mass_push q.prob z).trans q.total
  have hs := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_add_distrib,local_sum,← sum_mul,total,one_mul,Teaching.TraceEntropy.cond] at hs
  have nn := kl_lower (push_nonneg q.nonneg z) (push_nonneg r.nonneg z)
    (branch_present hr z)
  rw [mass_push,mass_push, show mass q.prob = 1 from q.total,
    show mass r.prob = 1 from r.total] at nn
  rw [split hr,← obs_entropy]
  change obs q z - _ + (∑ b, piece q r μ z (read Y) b) ≤ _
  linarith only [nn,hs]

def value (q r : Law H) (μ : Law (Mask n)) (z : H → Z) (x : H → X) (Y : H → Mask n) :=
  valAt q r μ (fun d h => ((z h, x h),read Y d h)) - obs q z

theorem recover {q r : Law H} (hr : ∀ h, 0 < r.prob h) (hq : ∀ h, 0 < q.prob h)
    (z : H → Z) (x : H → X) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (Y : H → Mask n) (U : Mask n) {δ : ℝ}
    (small : ∀ i, U i = false → a i ≤ δ) (hδ : 0 ≤ δ) :
    value q r (product a ha) z x Y ≤
      Teaching.TraceEntropy.cond q z (fun h => (x h,read Y U h)) + n * δ := by
  have ho : outside a U ≤ n * δ := by
    calc
      _ ≤ ∑ _ : Fin n, δ := by
        refine sum_le_sum fun i _ => ?_
        cases h : U i
        · exact small i h
        · exact hδ
      _ = _ := by simp
  have he : obs q (fun h => ((z h,x h),read Y U h)) =
      obs q (fun h => (z h,x h,read Y U h)) := by
    apply obs_eq q <;> intro i j e <;> simp only [Prod.mk.injEq] at e ⊢ <;> tauto
  have hu := end_bound hr hq (fun h => (z h,x h)) ha Y U
  rw [he] at hu
  unfold value Teaching.TraceEntropy.cond
  linarith only [hu,ho]

theorem value_eq {q r : Law H} (hr : ∀ h, 0 < r.prob h)
    (μ : Law (Mask n)) (z : H → Z) (x : H → X) (Y : H → Mask n)
    (same : push q.prob z = push r.prob z) :
    value q r μ z x Y = potential q r μ z x (read Y) := by
  let f := fun d h => ((z h,x h), read Y d h)
  let g := fun d h => (z h,x h,read Y d h)
  have reassoc : valAt q r μ f = valAt q r μ g := by
    apply le_antisymm
    · apply refine_reading
      intro d i j e
      simp only [f,g,Prod.mk.injEq] at e ⊢
      tauto
    · apply refine_reading
      intro d i j e
      simp only [f,g,Prod.mk.injEq] at e ⊢
      tauto
  change valAt q r μ f - obs q z = _
  rw [reassoc]
  unfold g
  rw [split hr μ z (fun d h => (x h, read Y d h)),obs_entropy,
    potential,(grouped_sup q.nonneg r.prob μ z (fun d h => (x h,read Y d h))).csSup_eq]
  rw [← same]
  simp only [kl,sub_self,mul_zero,sum_const_zero,sub_zero,add_sub_cancel_left]
  rfl

theorem entrance {r : Law H} (hr : ∀ h, 0 < r.prob h) (z : H → Z)
    (x : H → X) {Y : H → Mask n} (hc : RootEdges.VC Y k)
    {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    Teaching.TraceEntropy.cond r z Y - 2 * (k:ℝ) * log (1/v) ≤
      value r r (product (scalar n v) (fun _ => ⟨hv,hv'⟩)) z x Y := by
  apply (start hr z hc hv hv').trans
  unfold value
  apply sub_le_sub _ le_rfl
  apply refine_reading
  intro d i j e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1.1,e.2⟩

theorem merge {q r : Law H} (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    {μ : Law (Mask n)} (hm : ∀ d, 0 < μ.prob d)
    (z : H → Z) (x : H → X) (x' : H → Y) (Y₀ : H → Mask n) (more : determines x' x)
    (α : Law I) (Q : I → Law H)
    (mix : ∀ h, (∑ i, α.prob i * (Q i).prob h) = q.prob h)
    (same : ∀ i, 0 < α.prob i → push (Q i).prob z = push q.prob z) :
    (∑ i, α.prob i * value (Q i) r μ z x Y₀) ≤ value q r μ z x' Y₀ := by
  have eq : (∑ i, α.prob i * obs (Q i) z) = obs q z := by
    calc
      _ = ∑ i, α.prob i * obs q z := by
        refine sum_congr rfl fun i _ => ?_
        rcases (α.nonneg i).eq_or_lt with h | h
        · simp [← h]
        rw [obs_entropy,obs_entropy,same i h]
      _ = _ := by rw [← sum_mul,α.total,one_mul]
  simp only [value,mul_sub,sum_sub_distrib,eq]
  apply sub_le_sub _ le_rfl
  refine reset_refine hq hr hm _ _ ?_ α Q mix
  intro d i j e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨⟨e.1.1, more _ _ e.1.2⟩,e.2⟩

end SampleCompression.GlobalPotential
end
