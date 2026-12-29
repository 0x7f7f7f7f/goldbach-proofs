import Conjectures.Collatz.InverseUniformGrowth.G003
import Conjectures.Collatz.InverseUniformGrowth.G022
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

abbrev Class (m : ℕ) := Counts → Ring3 m → ℝ → Prop

variable {m d : ℕ} {a b M N : ℝ} {P Q : Class m}

def cost (d : ℕ) (a : ℝ) (c : Counts) (v : Ring3 m) (z : ℝ) :=
  pay d c * (factor d c v)^a * exp (-z)

theorem cost_nonneg (d : ℕ) (a : ℝ) (c : Counts) (v : Ring3 m) (z : ℝ) :
    0 ≤ cost d a c v z := mul_nonneg (mul_nonneg (pay_nonneg ..)
      (rpow_nonneg (factor_bounds ..).1 _)) (exp_pos _).le

@[simp] theorem cost_nil (d : ℕ) (a : ℝ) (v : Ring3 m) (z : ℝ) :
    cost d a [] v z = exp (-z) := by simp [cost,factor]

@[simp] theorem cost_zero (d : ℕ) (c : Counts) (v : Ring3 m) (z : ℝ) :
    cost d 0 c v z = pay d c * exp (-z) := by simp [cost]

theorem cost_add (d : ℕ) (a : ℝ) (c e : Counts) (v : Ring3 m) (z y : ℝ) :
    cost d a (c++e) v (z+y) = cost d a c v z * cost d a e (post d c v) y := by
  simp only [cost,pay_add,factor_add,mul_rpow (factor_bounds ..).1 (factor_bounds ..).1,
    neg_add,exp_add]
  ring

theorem cost_shift (d : ℕ) (a : ℝ) (c : Counts) (v : Ring3 m) (z y : ℝ) :
    cost d a c v (z+y) = cost d a c v z * exp (-y) := by
  simp only [cost,neg_add,exp_add,mul_assoc]

theorem cost_mono (d : ℕ) (c : Counts) (v : Ring3 m) {z y : ℝ}
    (hn : 0 ≤ a) (ha : a ≤ b) (hz : z ≤ y) : cost d b c v y ≤ cost d a c v z := by
  have hf := factor_bounds d c v
  have he : factor d c v ^ b ≤ factor d c v ^ a := by
    rcases lt_or_eq_of_le ha with hh|hh
    case inr => rw [hh]
    conv_lhs => rw [← sub_add_cancel b a,rpow_add' hf.1 (by linarith)]
    exact mul_le_of_le_one_left (rpow_nonneg hf.1 a) (rpow_le_one hf.1 hf.2 (sub_nonneg.mpr ha))
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (pay_nonneg ..))
    (exp_le_exp.mpr (neg_le_neg hz)) (exp_pos _).le
    (mul_nonneg (pay_nonneg ..) (rpow_nonneg hf.1 _))

structure Bound (d : ℕ) (a : ℝ) (P : Class m) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  test : ∀ {ι : Type} (S : Finset ι) (c : ι → Counts) (v : ι → Ring3 m)
    (z : ι → ℝ) (w : Ring3 m), Set.InjOn (fun i => (c i,v i)) ↑S →
      (∀ i ∈ S, post d (c i) (v i) = w) → (∀ i ∈ S, P (c i) (v i) (z i)) →
      ∑ i ∈ S, cost d a (c i) (v i) (z i) ≤ M

theorem Bound.weaken (h : Bound d a P M) (hM : M ≤ N) :
    Bound d a P N :=
  ⟨h.nonneg.trans hM,fun S c v z w hi hw hp => (h.test S c v z w hi hw hp).trans hM⟩

theorem Bound.transport (h : Bound d a P M) (ha : 0 ≤ a) (hb : a ≤ b) {t : ℝ}
    (he : ∀ c v z, Q c v z → ∃ y, P c v y ∧ y+t ≤ z) :
    Bound d b Q (M*exp (-t)) := by
  refine ⟨mul_nonneg h.nonneg (exp_pos _).le,?_⟩
  intro ι S c v z w hi hw hq
  choose! y hy using fun i hh => he _ _ _ (hq i hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.test S c v y w hi hw (fun i hh => (hy i hh).1)) (exp_pos (-t)).le)
  rw [sum_mul]
  exact sum_le_sum fun i hh => (cost_mono d _ _ ha hb (hy i hh).2).trans_eq (cost_shift ..)

theorem Bound.include (h : Bound d a P M) (ha : 0 ≤ a)
    (he : ∀ c v z, Q c v z → ∃ y, P c v y ∧ y ≤ z) :
    Bound d a Q M := by
  simpa using h.transport ha le_rfl (t:=0) (Q:=Q) (by simpa using he)

theorem Bound.sub (h : Bound d a P M)
    (he : ∀ c v z, Q c v z → P c v z) :
    Bound d a Q M :=
  ⟨h.nonneg,fun S c v z w hi hw hq => h.test S c v z w hi hw
    (fun i hh => he _ _ _ (hq i hh))⟩

def emptyClass (m : ℕ) : Class m := fun c _ z => c = [] ∧ z = 0

theorem Bound.unit (d m : ℕ) (a : ℝ) : Bound d a (emptyClass m) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro ι S c v z w hi hw hp
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi'⟩ := hs
    rw [sum_eq_single_of_mem i hi' (by
      intro j hj hn
      exfalso
      apply hn
      apply hi hj hi'
      have h₁ := hw i hi'
      have h₂ := hw j hj
      simp only [(hp i hi').1,(hp j hj).1,post_nil] at h₁ h₂ ⊢
      rw [h₁,h₂])]
    simp only [(hp i hi').1,(hp i hi').2,cost_nil,neg_zero,exp_zero,le_refl]
  · simp [not_nonempty_iff_eq_empty.mp hs]

def cat (d : ℕ) (P Q : Class m) : Class m := fun c v z =>
  ∃ e f y t, c = e++f ∧ z = y+t ∧ P e v y ∧ Q f (post d e v) t

def shift (t : ℝ) (P : Class m) : Class m := fun c v z =>
  ∃ y, P c v y ∧ z = y+t

theorem Bound.shifted (h : Bound d a P M) (ha : 0 ≤ a) (t : ℝ) :
    Bound d a (shift t P) (M*exp (-t)) :=
  h.transport ha le_rfl (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

theorem sum_split {ι κ : Type} [DecidableEq κ] (S : Finset ι) (g : ι → κ)
    (f h : ι → ℝ) {M N : ℝ} (hm : 0 ≤ M) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hh : ∀ i ∈ S, 0 ≤ h i)
    (hmass : ∀ k ∈ S.image g, ∑ i ∈ S with g i = k, f i ≤ M)
    (hn : ∀ u : κ → ι, (∀ k ∈ S.image g, u k ∈ S ∧ g (u k) = k) →
      ∑ k ∈ S.image g, h (u k) ≤ N) [Nonempty ι] :
    ∑ i ∈ S, f i * h i ≤ M*N := by
  have pick (k : κ) (hk : k ∈ S.image g) :
      ∃ i ∈ S, g i = k ∧ ∀ j ∈ S, g j = k → h j ≤ h i := by
    have he : (S.filter (fun i => g i = k)).Nonempty := by
      obtain ⟨i,hi,hj⟩ := mem_image.mp hk
      exact ⟨i,mem_filter.mpr ⟨hi,hj⟩⟩
    obtain ⟨i,hi,hj⟩ := exists_max_image _ h he
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,
      fun j h₁ h₂ => hj j (mem_filter.mpr ⟨h₁,h₂⟩)⟩
  choose! u hu using pick
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hn u (fun k hk => ⟨(hu k hk).1,(hu k hk).2.1⟩)) hm)
  rw [mul_sum]
  refine sum_le_sum (fun k hk => le_trans ?_
    (mul_le_mul_of_nonneg_right (hmass k hk) (hh _ (hu k hk).1)))
  rw [sum_mul]
  exact sum_le_sum fun j hj =>
    let he := mem_filter.mp hj
    mul_le_mul_of_nonneg_left ((hu k hk).2.2 j he.1 he.2) (hf j he.1)

variable {m d : ℕ} {a M N : ℝ} {P Q : Class m}

theorem Bound.append (hp : Bound d a P M) (hq : Bound d a Q N) :
    Bound d a (cat d P Q) (M*N) := by
  refine ⟨mul_nonneg hp.nonneg hq.nonneg,?_⟩
  intro ι S c v z w hi hw h
  by_cases hs : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; exact mul_nonneg hp.nonneg hq.nonneg
  have : Nonempty ι := ⟨hs.choose⟩
  choose! e f y t ht using h
  let g := fun i => (f i,post d (e i) (v i))
  let A := fun i => cost d a (e i) (v i) (y i)
  let B := fun i => cost d a (f i) (post d (e i) (v i)) (t i)
  have hl (k : Counts × Ring3 m) (_ : k ∈ S.image g) :
      ∑ i ∈ S with g i = k, A i ≤ M := by
    refine hp.test _ e v y k.2 ?_ ?_ ?_
    · intro i h₁ j h₂ he
      obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_filter.mp h₂
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have he₃ : f i = f j := congrArg Prod.fst (h₄.trans h₆.symm)
      apply hi h₃ h₅
      simp only [(ht i h₃).1,(ht j h₅).1,he₁,he₂,he₃]
    · exact fun i hh => congrArg Prod.snd (mem_filter.mp hh).2
    · exact fun i hh => (ht i (mem_filter.mp hh).1).2.2.1
  have hr (u : Counts × Ring3 m → ι)
      (hu : ∀ k ∈ S.image g, u k ∈ S ∧ g (u k) = k) :
      ∑ k ∈ S.image g, B (u k) ≤ N := by
    refine hq.test _ (fun k => f (u k)) (fun k => post d (e (u k)) (v (u k)))
      (fun k => t (u k)) w ?_ ?_ ?_
    · intro i h₁ j h₂ he
      exact (hu i h₁).2.symm.trans (he.trans (hu j h₂).2)
    · intro k hk
      rw [← post_add,← (ht _ (hu k hk).1).1]
      exact hw _ (hu k hk).1
    · exact fun k hk => (ht _ (hu k hk).1).2.2.2
  refine le_trans ?_ (sum_split S g A B hp.nonneg (fun _ _ => cost_nonneg ..)
    (fun _ _ => cost_nonneg ..) hl hr)
  exact le_of_eq (sum_congr rfl (fun i hh => by
    rw [(ht i hh).1,(ht i hh).2.1,cost_add]))

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Bridge Finset Real
open scoped Classical

variable {m d : ℕ} {a M N : ℝ} {P Q R : Class m}

theorem Bound.byPieces {κ : Type} {F : κ → Class m} {h : κ → ℝ}
    (hM : 0 ≤ M) (hb : ∀ x, Bound d a (F x) (h x))
    (hs : ∀ S : Finset κ, ∑ x ∈ S, h x ≤ M)
    (hsplit : ∀ c v z, P c v z → ∃ x, F x c v z) :
    Bound d a P M := by
  refine ⟨hM,?_⟩
  intro ι S c v z w hi hw hp
  by_cases he : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp he,sum_empty]; exact hM
  obtain ⟨i,hh⟩ := he
  have : Nonempty κ := ⟨(hsplit _ _ _ (hp i hh)).choose⟩
  choose! u hu using fun j hj => hsplit _ _ _ (hp j hj)
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem u hj)]
  refine le_trans (sum_le_sum (fun x _ => (hb x).test _ c v z w
    (hi.mono (filter_subset _ _)) (fun j hj => hw j (mem_filter.mp hj).1) ?_)) (hs _)
  intro j hj
  obtain ⟨hj₁,rfl⟩ := mem_filter.mp hj
  exact hu j hj₁

theorem Bound.union (hp : Bound d a P M) (hq : Bound d a Q N)
    (he : ∀ c v z, R c v z → P c v z ∨ Q c v z) :
    Bound d a R (M+N) := by
  refine ⟨add_nonneg hp.nonneg hq.nonneg,?_⟩
  intro ι S c v z w hi hw hr
  rw [← sum_filter_add_sum_filter_not S (fun i => P (c i) (v i) (z i))]
  refine add_le_add
    (hp.test _ c v z w (hi.mono (filter_subset _ _))
      (fun i hh => hw i (mem_filter.mp hh).1) (fun i hh => (mem_filter.mp hh).2))
    (hq.test _ c v z w (hi.mono (filter_subset _ _))
      (fun i hh => hw i (mem_filter.mp hh).1) ?_)
  intro i hh
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
  exact (he _ _ _ (hr i h₁)).resolve_left h₂

theorem partial_sum {h : ℕ → ℝ} (hn : ∀ n, 0 ≤ h n)
    (hs : ∀ n, ∑ i ∈ range n, h i ≤ M) (S : Finset ℕ) :
    ∑ i ∈ S, h i ≤ M := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i))
    (hs (S.sup id + 1))
  exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))

def label (n : ℕ) := 4*log (1+(n:ℝ))

theorem label_sum (S : Finset ℕ) : ∑ n ∈ S, exp (-label n) ≤ 2 := by
  simpa [label,token,Ternary.Cover.logGap] using partial_sum (fun n => (token_pos n).le) token_sum S

theorem Bound.labels {F : ℕ → Class m} (ha : 0 ≤ a)
    (hb : ∀ n, Bound d a (F n) M) (hsplit : ∀ c v z, P c v z →
      ∃ n y, F n c v y ∧ y+label n ≤ z) :
    Bound d a P (M*2) := by
  have hm := (hb 0).nonneg
  let E : Class m := fun c v z => ∃ n, shift (label n) (F n) c v z
  have he : Bound d a E (M*2) := by
    refine Bound.byPieces (mul_nonneg hm (by norm_num))
      (fun n => (hb n).shifted ha (label n)) ?_ (fun _ _ _ h => h)
    intro S
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (label_sum S) hm
  apply he.include ha
  intro c v z h
  obtain ⟨n,y,hp,hz⟩ := hsplit c v z h
  exact ⟨_,⟨n,y,hp,rfl⟩,hz⟩

def times (d : ℕ) (P : Class m) : ℕ → Class m
  | 0 => emptyClass m
  | n+1 => cat d P (times d P n)

def star (d : ℕ) (P : Class m) : Class m := fun c v z => ∃ n, times d P n c v z

theorem Bound.timesBound (h : Bound d a P M) (n : ℕ) :
    Bound d a (times d P n) (M^n) := by
  induction n with
  | zero => rw [times,pow_zero]; exact Bound.unit ..
  | succ n ih => rw [times,pow_succ']; exact h.append ih

theorem Bound.starBound (h : Bound d a P (1/2)) :
    Bound d a (star d P) 2 := by
  apply Bound.byPieces (by norm_num) h.timesBound _ (fun _ _ _ e => e)
  apply partial_sum (fun i => by positivity)
  intro n
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ) ≤ (1/2)^n by positivity]

theorem star_nil (d : ℕ) (P : Class m) (v : Ring3 m) : star d P [] v 0 := ⟨0,rfl,rfl⟩

theorem star_step {e f : Counts} {v : Ring3 m} {x y : ℝ} (he : P e v x)
    (hf : star d P f (post d e v) y) : star d P (e++f) v (x+y) := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n+1,e,f,x,y,rfl,rfl,he,hn⟩

end MathFind.Raw
end
end
