import Conjectures.SampleCompression.QuadraticBound.Query
import Conjectures.SampleCompression.QuadraticBound.Cross

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Transcript

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Query SampleCompression.Teaching.TraceEntropy
  SampleCompression.Cross

variable {A Z J X : Type*} [Fintype A] [DecidableEq Z] [DecidableEq J]
  {p q : Law A} {z : A → Z} {f : A → J} {E : List X} {read : X → A → Bool}
  {a b θ N : ℝ}

def table (read : X → A → Bool) (E : List X) (i : A) := E.map (fun x => read x i)

lemma cell (p : Law A) (h : determines f z) (i : A) :
    push p.prob (fun j => (z j,f j)) (z i,f i) = push p.prob f (f i) := by
  exact sum_congr rfl fun j _ => by
    by_cases hj : f j = f i
    · simp [cut,hj,h _ _ hj]
    · simp [cut,hj]

lemma parent_cond (p : Law A) (h : determines f z) :
    Teaching.TraceEntropy.cond p z f = obs p f - obs p z := by
  rw [Teaching.TraceEntropy.cond,obs_eq p (x := fun j => (z j,f j)) (y := f)
    (fun _ _ hx => congrArg Prod.snd hx) (fun _ _ hx => Prod.ext (h _ _ hx) hx)]

lemma parent_info (p : Law A) (hp : positive p) (h : determines f z) (i : A) :
    info p z f i = log (push p.prob z (z i)) - log (push p.prob f (f i)) := by
  rw [info,ite_eq_right (hp i).ne',cell p h]

omit [Fintype A] [DecidableEq Z] [DecidableEq J] in
lemma split_parent (h : determines f z) (act : J → Bool) (Y : A → Bool) :
    determines (Query.split f act Y) z := fun i j he => h i j (congrArg Prod.fst he)

lemma frozen_info (hp : positive p) (h : determines f z) (act : J → Bool)
    (Y : A → Bool) (i : A) (hi : act (f i) = false) :
    info p z (Query.split f act Y) i = info p z f i := by
  rw [parent_info p hp (split_parent h act Y),parent_info p hp h]
  congr 2
  exact sum_congr rfl fun j _ => by
    by_cases hj : f j = f i <;> simp [cut,Query.split,probe,hj,hi]

def eligible (p : Law A) (z : A → Z) (f : A → J) (b : ℝ)
    (act : J → Bool) : Prop :=
  ∀ i, act (f i) = true → info p z f i < b

variable [Fintype J]

def heavy (p : Law A) (z : A → Z) (f : A → J) (b : ℝ) (c : Z) :=
  univ.filter fun j => exp (-b) ≤ conditional p z f c j

lemma count (p : Law A) (z : A → Z) (f : A → J) (b : ℝ) (c : Z) :
    ((heavy p z f b c).card : ℝ) ≤ exp b := by
  have ht : ((heavy p z f b c).card : ℝ) * exp (-b) ≤ 1 := by
    calc
      _ = ∑ _j ∈ heavy p z f b c, exp (-b) := by simp
      _ ≤ ∑ j ∈ heavy p z f b c, conditional p z f c j :=
        sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j, conditional p z f c j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => conditional_nonneg _ _ _ _ _)
      _ ≤ _ := conditional_sum _ _ _ _
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at ht
  exact ht

theorem count_step (hp : positive p) (h : determines f z)
    (small : SmallLeaves p z f b N) {act : J → Bool}
    (good : eligible p z f b act) (Y : A → Bool) :
    SmallLeaves p z (Query.split f act Y) b (N+2) := by
  obtain ⟨V,hV,hc⟩ := small
  let W (c : Z) := ((V c).image fun j => (j,false)) ∪ (heavy p z f b c ×ˢ univ)
  refine ⟨W,?_,?_⟩
  · intro i hi
    cases ht : act (f i)
    · rw [frozen_info hp h act Y i ht] at hi
      exact mem_union.mpr (.inl (mem_image.mpr ⟨_,hV i hi,by simp [Query.split,probe,ht]⟩))
    · have hu := good i ht
      rw [← conditional_info p z f (hp i)] at hu
      have hv := exp_le_exp.mpr (by linarith only [hu] :
        -b ≤ log (conditional p z f (z i) (f i)))
      rw [exp_log (conditional_pos p z f (hp i))] at hv
      exact mem_union.mpr (.inr (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,mem_univ _⟩))
  · intro c
    have hw : (W c).card ≤ (V c).card + (heavy p z f b c).card * 2 := by
      apply (card_union_le _ _).trans
      rw [card_product,card_univ,Fintype.card_bool]
      exact Nat.add_le_add card_image_le le_rfl
    have hw' : ((W c).card:ℝ) ≤ ((V c).card:ℝ) + ((heavy p z f b c).card:ℝ) * 2 := by
      exact_mod_cast hw
    linarith only [hw',hc c,count p z f b c]

structure Certificate (p : Law A) (z : A → Z) (read : X → A → Bool) (f : A → J)
    (E : List X) (a b θ : ℝ) : Prop where
  parents : determines f z
  decodes : determines (fun i => (z i,table read E i)) (fun i => (z i,f i))
  paid : (E.length:ℝ)*θ ≤ Teaching.TraceEntropy.cond p z f
  cap : Teaching.TraceEntropy.cond p z f ≤ a + log 2
  small : SmallLeaves p z f b (2 * E.length)

lemma start [Fintype Z] (hp : positive p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Certificate p z read z [] a b θ := by
  have he : determines z z := fun _ _ h => h
  have hc : Teaching.TraceEntropy.cond p z z = 0 := by
    rw [parent_cond _ he,sub_self]
  refine ⟨he,fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).1,
    by simp [hc],by rw [hc]; exact add_nonneg ha (log_nonneg (by norm_num)),?_⟩
  refine ⟨fun _ => ∅,?_,by simp⟩
  intro i hi
  rw [parent_info p hp he,sub_self] at hi
  exact False.elim ((not_lt_of_ge hb) hi)

namespace Certificate

variable (c : Certificate p z read f E a b θ)
include c

omit [Fintype J] in
theorem length (ht : 0 < θ) : E.length ≤ ⌊(a + log 2) / θ⌋₊ :=
  Nat.le_floor ((le_div_iff₀ ht).mpr (c.paid.trans c.cap))

omit [Fintype J] in
lemma gained (act : J → Bool) (x : X) :
    Teaching.TraceEntropy.cond p z (Query.split f act (read x)) =
      Teaching.TraceEntropy.cond p z f + gain p f act (read x) := by
  rw [parent_cond p (split_parent c.parents _ _),parent_cond p c.parents,entropy_step]
  ring

theorem query (hp : positive p) {act : J → Bool} (good : eligible p z f b act)
    (low : Teaching.TraceEntropy.cond p z f < a) {x : X} (high : θ ≤ gain p f act (read x)) :
    Certificate p z read (Query.split f act (read x)) (x :: E) a b θ := by
  refine ⟨split_parent c.parents _ _, ?_, ?_, ?_, ?_⟩
  · intro i j he
    obtain ⟨hz,he⟩ := Prod.mk.inj he
    obtain ⟨hx,hE⟩ := List.cons.inj (show read x i :: table read E i =
        read x j :: table read E j from he)
    have hf := (Prod.mk.inj (c.decodes i j (Prod.ext hz hE))).2
    exact Prod.ext hz (by simp [Query.split,probe,hf,hx])
  · rw [c.gained,List.length_cons]
    push_cast
    linarith only [c.paid,high]
  · rw [c.gained]
    exact add_le_add low.le (gain_le _ _ _ _)
  · rw [List.length_cons]
    push_cast
    rw [mul_add,mul_one]
    exact count_step hp c.parents c.small good _

omit [Fintype J] c in

theorem saturated (hb : 0 < b) (low : Teaching.TraceEntropy.cond p z f < a) :
    (∑ i ∈ univ.filter (fun i => b ≤ info p z f i),p.prob i) < a / b := by
  rw [lt_div_iff₀ hb,sum_mul,sum_filter]
  apply lt_of_le_of_lt _ low
  rw [← info_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => exact mul_le_mul_of_nonneg_left hi (p.nonneg i)
  · exact mul_nonneg (p.nonneg i) (info_nonneg _ _ _ _)

variable [Fintype Z]

omit [Fintype Z] in
theorem preserves (same : push p.prob f = push q.prob f) :
    push p.prob z = push q.prob z := by
  funext y
  let g (j : J) := if ∃ i, f i = j ∧ z i = y then (1:ℝ) else 0
  have h (r : Law A) : push r.prob z y = ∑ j,push r.prob f j * g j := by
    rw [push_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : (∃ u, f u = f i ∧ z u = y) ↔ z i = y :=
      ⟨fun ⟨u,hu,hz⟩ => (c.parents u i hu).symm.trans hz,fun hz => ⟨i,rfl,hz⟩⟩
    simp [cut,g,he]
  rw [h p,h q,same]

theorem motion (same : push p.prob f = push q.prob f) :
    Teaching.TraceEntropy.cond p z f = Teaching.TraceEntropy.cond q z f := by
  rw [parent_cond p c.parents,parent_cond q c.parents,obs_entropy,obs_entropy,
    obs_entropy,obs_entropy,same,c.preserves same]

omit [Fintype Z] in
theorem unchanged (hp : positive p) (hq : positive q)
    (same : push p.prob f = push q.prob f) (i : A) :
    info p z f i = info q z f i := by
  rw [parent_info p hp c.parents,parent_info q hq c.parents,same,c.preserves same]

theorem transport (hp : positive p) (hq : positive q) (same : push p.prob f = push q.prob f) :
    Certificate q z read f E a b θ := by
  refine ⟨c.parents,c.decodes,by rw [← c.motion same]; exact c.paid,
    by rw [← c.motion same]; exact c.cap,?_⟩
  obtain ⟨V,hV,hc⟩ := c.small
  exact ⟨V,fun i hi => hV i (by rwa [c.unchanged hp hq same]),hc⟩

end Certificate

def label (f : A → J) (j : J) : Finset A := univ.filter fun i => f i = j

def canonical (f : A → J) (i : A) : Finset A := label f (f i)

omit [Fintype J] in
lemma same_label (f : A → J) (i j : A) : canonical f i = canonical f j ↔ f i = f j := by
  constructor
  · intro h
    have hm : i ∈ canonical f i := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [h] at hm
    exact (mem_filter.mp hm).2
  · intro h
    exact congrArg (label f) h

variable [DecidableEq A]

omit [Fintype J] in
theorem canonical_info (p : Law A) (z : A → Z) (f : A → J) (i : A) :
    info p z (canonical f) i = info p z f i := by
  have he : push p.prob (fun j => (z j,canonical f j)) (z i,canonical f i) =
      push p.prob (fun j => (z j,f j)) (z i,f i) := by
    exact sum_congr rfl fun j _ => by simp [cut,same_label]
  rw [info,info,he]

omit [Fintype J] in
theorem canonical_cond (p : Law A) (z : A → Z) (f : A → J) :
    Teaching.TraceEntropy.cond p z (canonical f) = Teaching.TraceEntropy.cond p z f := by
  rw [← info_sum,← info_sum]
  simp only [canonical_info]

omit [Fintype J] in
theorem Certificate.canon (c : Certificate p z read f E a b θ) :
    Certificate p z read (canonical f) E a b θ := by
  refine ⟨fun i j h => c.parents i j ((same_label f i j).mp h),?_,
    by rw [canonical_cond]; exact c.paid,by rw [canonical_cond]; exact c.cap,?_⟩
  · intro i j h
    obtain ⟨hz,hf⟩ := Prod.mk.inj (c.decodes i j h)
    exact Prod.ext hz ((same_label f i j).mpr hf)
  · obtain ⟨V,hV,hc⟩ := c.small
    refine ⟨fun y => (V y).image (label f),?_,?_⟩
    · intro i hi
      rw [canonical_info] at hi
      exact mem_image_of_mem _ (hV i hi)
    · intro y
      exact le_trans (Nat.cast_le.mpr card_image_le) (hc y)

end SampleCompression.Transcript
end
