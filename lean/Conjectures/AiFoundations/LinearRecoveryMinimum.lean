import Mathlib

noncomputable section
namespace ContrastSigns
open Finset
open scoped Classical
abbrev Label := Option Bool

def law (p b : ℝ) : Label → ℝ
  | none => 1-p-b
  | some true => p
  | some false => b
theorem law_one (p b : ℝ) : ∑ a, law p b a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [law]
  ring

end ContrastSigns
end
noncomputable section
namespace ContrastRegular
open Finset
open scoped Classical
open ContrastSigns
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def allow : Label → ℝ → Prop
  | none => fun t => t = 0
  | some true => fun t => 0 ≤ t
  | some false => fun t => t ≤ 0

def follows (s : Fin n → Label) (x : Vec n) := ∀ i, allow (s i) (x i)

end ContrastRegular
end
/-!
独立符号表的两种计数。限定若干位置的标签给出失败率上界，
函数不可能同时恢复的互异完整标签表给出反向界。
-/
noncomputable section
namespace ContrastLayer

open Finset ContrastSigns ContrastRegular
open scoped Classical

variable {n : ℕ} {p : ℝ}

abbrev Word (n : ℕ) := Fin n → Label

def prob (p : ℝ) (s : Word n) := ∏ i, law p p (s i)

def measure (p : ℝ) (ok : Word n → Prop) :=
  ∑ s, if ok s then prob p s else 0

theorem mass_nn (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (s : Word n) : 0 ≤ prob p s := by
  refine prod_nonneg fun i _ => ?_
  rcases s i with _ | (_ | _) <;> first | exact hp | exact hg

theorem as_sum (p : ℝ) (ok : Word n → Prop) :
    measure p ok = ∑ s, if ok s then prob p s else 0 := rfl

theorem complement (p : ℝ) (ok : Word n → Prop) :
    measure p ok + measure p (fun s => ¬ok s) = 1 := by
  rw [as_sum,as_sum,← sum_add_distrib]
  have all : (∑ s : Word n, prob p s) = 1 := by
    simpa only [law_one,prob,prod_const_one] using
      (Fintype.prod_sum (κ := fun _ : Fin n => Label) (fun _ => law p p)).symm
  rw [← all]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ok s <;> simp [h]

theorem mono (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) {a b : Word n → Prop}
    (h : ∀ s, a s → b s) : measure p a ≤ measure p b := by
  rw [as_sum,as_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases e : a s
  · simp [e,h s e]
  rw [ite_eq_right e]
  exact ite_nonneg (mass_nn hp hg s) le_rfl

theorem one_word (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) {a : Word n → Prop}
    {s : Word n} (ha : a s) : prob p s ≤ measure p a := by
  rw [as_sum]
  have v : (if a s then prob p s else 0) ≤ ∑ t, if a t then prob p t else 0 :=
    single_le_sum (f := fun t => if a t then prob p t else 0)
      (fun t _ => ite_nonneg (mass_nn hp hg t) le_rfl) (mem_univ s)
  rwa [ite_eq_left ha] at v

theorem union_two (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (a b : Word n → Prop) :
    measure p (fun s => a s ∨ b s) ≤ measure p a + measure p b := by
  rw [as_sum,as_sum,as_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h := mass_nn hp hg s
  by_cases x : a s <;> by_cases y : b s <;> simp [x,y,h]

theorem union_bound {I : Type} (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p)
    (S : Finset I) (a : I → Word n → Prop) {w : ℝ}
    (h : ∀ i ∈ S, measure p (a i) ≤ w) :
    measure p (fun s => ∃ i ∈ S, a i s) ≤ S.card * w := by
  have upper := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at upper
  apply le_trans _ upper
  simp_rw [as_sum]
  rw [sum_comm (s := S)]
  refine sum_le_sum fun s _ => ?_
  have nn (i : I) (_ : i ∈ S) : 0 ≤ if a i s then prob p s else 0 :=
    ite_nonneg (mass_nn hp hg s) le_rfl
  split
  · rename_i e
    obtain ⟨i,hi,hs⟩ := e
    simpa only [ite_eq_left hs] using single_le_sum nn hi
  exact sum_nonneg nn

theorem cylinder (p : ℝ) (S : Finset (Fin n)) (a : Label → Prop) (w : ℝ)
    (h : (∑ b, if a b then law p p b else 0) = w) :
    measure p (fun s => ∀ i ∈ S, a (s i)) = w^S.card := by
  let g : Fin n → Label → ℝ := fun i b => if i ∈ S → a b then law p p b else 0
  have hh (i) : ∑ b, g i b = if i ∈ S then w else 1 := by
    by_cases e : i ∈ S
    · simpa [g,e] using h
    simpa [g,e] using law_one p p
  have all := Fintype.prod_sum (κ := fun _ : Fin n => Label) g
  simp_rw [hh] at all
  rw [prod_ite] at all
  simp only [prod_const,one_pow,mul_one,filter_mem_eq_inter,univ_inter] at all
  rw [as_sum,all]
  refine sum_congr rfl fun s _ => ?_
  split
  · rename_i e
    exact prod_congr rfl fun i _ => (ite_eq_left (e i)).symm
  rename_i e
  obtain ⟨i,hi⟩ := not_forall.mp e
  exact (prod_eq_zero (mem_univ i) (show g i (s i) = 0 from ite_eq_right hi)).symm

end ContrastLayer
end
noncomputable section
namespace ContrastTwo
open Finset
open scoped Classical
open ContrastLayer
variable {n : ℕ}
def marked (s : Word n) := univ.filter (fun i => s i ≠ none)

end ContrastTwo
end
noncomputable section
namespace ContrastAdverse
open Finset
open scoped Classical
variable {E : Type}
theorem split_budget (u : Finset E) (r : ℕ) (hu : u.card ≤ 2*r) :
    ∃ x y : Finset E, x.card ≤ r ∧ y.card ≤ r ∧ x ∪ y = u := by
  obtain ⟨x,hx,he⟩ := exists_subset_card_eq (min_le_left u.card r)
  refine ⟨x,u \ x,he.le.trans (min_le_right _ _),?_,union_sdiff_of_subset hx⟩
  rw [card_sdiff_of_subset hx,he]
  omega

end ContrastAdverse
end
/-!
任意实值背景上的失效率阶数。允许两端各自另改写 r 个读数。
固定的单一解码器能同时处理 u 个非零符号，当且仅当不同背景相差超过 2(u+r) 个位置。
这一条件也恰好等价于最优失效率为 O(p^(u+1))，下界允许解码器随 p 改变。
-/
noncomputable section
namespace ContrastRecoveryOrder

open Finset ContrastLayer ContrastRegular ContrastSigns
open ContrastTwo (marked)
open scoped Classical

variable {n r u : ℕ} {X : Type} {A : X → Vec n} {x y z : Vec n}

def diff (x y : Vec n) := univ.filter (fun i => x i ≠ y i)

def possible (r : ℕ) (x y : Vec n) (s : Word n) :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i ∉ T, allow (s i) (y i-x i)

def hits (A : X → Vec n) (r : ℕ) (g : Vec n → X) (s : Word n) :=
  ∀ t y, possible r (A t) y s → g y = t

def apart (A : X → Vec n) (r u : ℕ) :=
  ∀ a b, a ≠ b → 2*(u+r) < (diff (A a) (A b)).card

def achieves (A : X → Vec n) (r u : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p → p ≤ 1/4 → ∃ g,
    measure p (fun s => ¬hits A r g s) ≤ C*p^(u+1)

theorem near_iff :
    (∃ s, (marked s).card ≤ u ∧ possible r x y s) ↔ (diff x y).card ≤ u+r := by
  constructor
  · rintro ⟨s,hs,T,hT,h⟩
    have sub : diff x y ⊆ marked s ∪ T := by
      intro i hi
      by_contra e
      have b := not_or.mp (mt mem_union.mpr e)
      have c : s i = none := by
        by_contra ne
        exact b.1 (mem_filter.mpr ⟨mem_univ i,ne⟩)
      have v := h i b.2
      rw [c] at v
      exact (mem_filter.mp hi).2 (sub_eq_zero.mp (show y i-x i = 0 from v)).symm
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hs hT))
  intro small
  obtain ⟨S,hS,size⟩ := exists_subset_card_eq (min_le_left (diff x y).card u)
  let s : Word n := fun i => if i ∈ S then some (decide (x i ≤ y i)) else none
  refine ⟨s,?_,diff x y \ S,?_,?_⟩
  · have e : marked s ⊆ S := by
      intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (by simp [s,hn])
    exact (card_le_card e).trans (size.le.trans (min_le_right _ _))
  · rw [card_sdiff_of_subset hS,size]
    omega
  intro i hi
  by_cases e : i ∈ S
  · by_cases h : x i ≤ y i
    · simpa only [s,ite_eq_left e,decide_eq_true h,allow] using sub_nonneg.mpr h
    simpa only [s,ite_eq_left e,decide_eq_false h,allow] using sub_nonpos.mpr (le_of_not_ge h)
  have eq : x i = y i := by
    by_contra ne
    exact hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,e⟩)
  simp [s,e,allow,eq]

theorem midpoint (close : (diff x y).card ≤ 2*(u+r)) :
    ∃ z s t, (marked s).card ≤ u ∧ (marked t).card ≤ u ∧
      possible r x z s ∧ possible r y z t := by
  obtain ⟨S,T,hS,hT,eq⟩ := ContrastAdverse.split_budget _ _ close
  let w : Vec n := fun i => if i ∈ S then y i else x i
  have sub : diff x w ⊆ S := by
    intro i hi
    by_contra e
    exact (mem_filter.mp hi).2 (by simp [w,e])
  have sub' : diff y w ⊆ T := by
    intro i hi
    by_cases e : i ∈ S
    · exact ((mem_filter.mp hi).2 (by simp [w,e])).elim
    have v : i ∈ diff x y := by
      refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
      exact (mem_filter.mp hi).2 (by simp [w,e,he])
    rw [← eq] at v
    let : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
    exact (mem_union.mp v).resolve_left e
  obtain ⟨s,hs,a⟩ := near_iff.mpr ((card_le_card sub).trans hS)
  obtain ⟨t,ht,b⟩ := near_iff.mpr ((card_le_card sub').trans hT)
  exact ⟨w,s,t,hs,ht,a,b⟩

theorem triangle (hx : (diff x z).card ≤ u+r) (hy : (diff y z).card ≤ u+r) :
    (diff x y).card ≤ 2*(u+r) := by
  have sub : diff x y ⊆ diff x z ∪ diff y z := by
    intro i hi
    by_cases h : x i = z i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i,fun e =>
        (mem_filter.mp hi).2 (h.trans e.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ i,h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hx hy))

/-- 用相容真值定义一个解码器，不用知道抽样概率。 -/
theorem realize [Nonempty X] (h : apart A r u) :
    ∃ g, ∀ s, (marked s).card ≤ u → hits A r g s := by
  let g := fun y => if he : ∃ a, (diff (A a) y).card ≤ u+r then he.choose
    else Classical.arbitrary X
  refine ⟨g,?_⟩
  intro s hs a w ok
  have small : (diff (A a) w).card ≤ u+r := near_iff.mp ⟨s,hs,ok⟩
  have he : ∃ b, (diff (A b) w).card ≤ u+r := ⟨a,small⟩
  unfold g
  rw [dite_eq_left he]
  by_contra ne
  exact (not_lt.mpr (triangle he.choose_spec small)) (h _ _ ne)

theorem mass_by_size (s : Word n) (p : ℝ) :
    prob p s = p^(marked s).card * (1-p-p)^(n-(marked s).card) := by
  have v (i) : law p p (s i) = if s i ≠ none then p else 1-p-p := by
    rcases s i with _ | (_ | _) <;> simp [law]
  unfold prob
  simp_rw [v]
  rw [prod_ite,prod_const,prod_const]
  have c := card_filter_add_card_filter_not (s := univ) (fun i => s i ≠ none)
  simp only [card_univ,Fintype.card_fin] at c
  unfold marked
  congr 2
  omega

theorem small_loss {p : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p)
    {g : Vec n → X} (ok : ∀ s, (marked s).card ≤ u → hits A r g s) :
    measure p (fun s => ¬hits A r g s) ≤ (n.choose (u+1) : ℝ)*(2*p)^(u+1) := by
  let B := (univ : Finset (Fin n)).powersetCard (u+1)
  let V := fun (T : Finset (Fin n)) (s : Word n) => ∀ i ∈ T, s i ≠ none
  have incl (s) (h : ¬hits A r g s) : ∃ T ∈ B, V T s := by
    have hi := lt_of_not_ge (mt (ok s) h)
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hi)
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ct⟩,fun i e => (mem_filter.mp (ht e)).2⟩
  have cb : B.card = n.choose (u+1) := by simp [B,card_powersetCard]
  rw [← cb]
  refine (ContrastLayer.mono hp hg incl).trans (union_bound hp hg B V fun T ht => ?_)
  have e := cylinder p T (fun v => v ≠ none) (2*p) (by simp [law,two_mul])
  rw [(mem_powersetCard.mp ht).2] at e
  exact e.le

/-- 一对稀疏的同读数解释足以否定高一阶的任何失效率上界。 -/
theorem large_loss {p : ℝ} (hp : 0 < p) (ht : p ≤ 1/4) (bad : ¬apart A r u)
    (g : Vec n → X) :
    (1/2 : ℝ)^n * p^u ≤ measure p (fun s => ¬hits A r g s) := by
  unfold apart at bad
  push Not at bad
  obtain ⟨a,b,ne,h⟩ := bad
  obtain ⟨w,s,t,hs,ht',a',b'⟩ := midpoint h
  have one (v) (hv : (marked v).card ≤ u) (e : ¬hits A r g v) :
      (1/2 : ℝ)^n * p^u ≤ measure p (fun z => ¬hits A r g z) := by
    refine le_trans ?_ (one_word hp.le (by linarith) e)
    rw [mass_by_size,mul_comm]
    refine mul_le_mul (pow_le_pow_of_le_one hp.le (by linarith) hv) ?_ (by positivity)
      (by positivity)
    exact le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      (Nat.sub_le n (marked v).card)) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  by_cases hit : hits A r g s
  · exact one t ht' (fun h' => ne ((hit a w a').symm.trans (h' b w b')))
  exact one s hs hit

/-- 达到 u+1 阶的充要条件，对任意实值背景都成立。 -/
theorem order_iff [Nonempty X] : achieves A r u ↔ apart A r u := by
  constructor
  · rintro ⟨C,hC,h⟩
    by_contra bad
    let p := min (1/4 : ℝ) ((1/2 : ℝ)^n/(C+1))
    have hp : 0 < p := by unfold p; positivity
    have ht : p ≤ 1/4 := min_le_left _ _
    have hc := (le_div_iff₀ (show 0 < C+1 by linarith)).mp
      (show p ≤ (1/2 : ℝ)^n/(C+1) from min_le_right _ _)
    obtain ⟨g,hg⟩ := h p hp ht
    have b := (large_loss hp ht bad g).trans hg
    rw [pow_succ,mul_comm (p^u) p,← mul_assoc] at b
    have z := le_of_mul_le_mul_right b (pow_pos hp u)
    linarith
  intro h
  obtain ⟨g,hg⟩ := realize h
  refine ⟨(n.choose (u+1) : ℝ)*2^(u+1),by positivity,fun p hp ht => ⟨g,?_⟩⟩
  rw [mul_assoc,← mul_pow]
  exact small_loss hp.le (by linarith) hg

end ContrastRecoveryOrder
end
/-!
要求恢复所有实参数时，求达到指定失效率阶数的最少行数。
下界适用于所有线性读数。任意互异的实点上的多项式采样达到它。
-/
noncomputable section
namespace ContrastSampling

open Finset ContrastRegular ContrastRecoveryOrder Polynomial
open scoped Classical

variable {n d r u : ℕ}

/-- 少于 d 行无法区分全部 d 维参数。只保留任意一个小子集就可得到失效见证。 -/
theorem necessary (hd : 0 < d) (A : Vec d →ₗ[ℝ] Vec n) (h : achieves A r u) :
    d+2*(u+r) ≤ n := by
  by_contra hn
  have small : n-2*(u+r) ≤ (univ : Finset (Fin n)).card := by simp
  obtain ⟨S,hs,size⟩ := exists_subset_card_eq small
  let B : Vec d →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun i : S => (LinearMap.proj (R := ℝ) i.val).comp A
  have inj : Function.Injective B := by
    intro a b eq
    by_contra ne
    have sub : diff (A a) (A b) ⊆ univ \ S := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩
      exact (mem_filter.mp hi).2 (congrFun eq ⟨i,e⟩)
    have le := card_le_card sub
    rw [card_sdiff_of_subset hs,card_univ,Fintype.card_fin,size] at le
    have far := (order_iff.mp h) a b ne
    omega
  have e := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Vec,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at e
  omega

def polynomial (d : ℕ) (nodes : Vec n) : Vec d →ₗ[ℝ] Vec n :=
  LinearMap.pi fun i => (Polynomial.leval (nodes i)).comp
    ((degreeLT ℝ d).subtype.comp (degreeLTEquiv ℝ d).symm.toLinearMap)

theorem degree_small (hd : 0 < d) (p : degreeLT ℝ d) : p.val.natDegree < d := by
  by_cases h : p.val = 0
  · simpa [h] using hd
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property)

/-- 同一组互异节点可同时用于所有满足预算的改写次数和目标阶数。 -/
theorem attainable (hd : 0 < d) (size : d+2*(u+r) ≤ n) {nodes : Vec n}
    (hi : Function.Injective nodes) : achieves (polynomial d nodes) r u := by
  apply order_iff.mpr
  intro a b ne
  by_contra bad
  let S := diff (polynomial d nodes a) (polynomial d nodes b)
  let T := univ \ S
  have count : d ≤ Fintype.card T := by
    change ¬ 2*(u+r) < S.card at bad
    rw [Fintype.card_coe,show T = univ \ S from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    omega
  let e := (degreeLTEquiv ℝ d).symm
  have values (i : T) : (e a).val.eval (nodes i.val) = (e b).val.eval (nodes i.val) := by
    have h := (mem_sdiff.mp i.property).2
    by_contra h'
    exact h (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have eq : (e a).val = (e b).val := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : T => nodes i.val) (fun _ _ q => Subtype.ext (hi q)) values
    ((max_lt (degree_small hd (e a)) (degree_small hd (e b))).trans_le count)
  exact ne (e.injective (Subtype.ext eq))

/-- 允许任意线性测量时，保证失效率为 O(p^(u+1)) 的精确预算。 -/
theorem minimum (hd : 0 < d) :
    (∃ A : Vec d →ₗ[ℝ] Vec n, achieves A r u) ↔ d+2*(u+r) ≤ n := by
  constructor
  · rintro ⟨A,h⟩
    exact necessary hd A h
  intro size
  let nodes : Vec n := fun i => (i.val : ℝ)
  have hi : Function.Injective nodes := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from h)
  exact ⟨polynomial d nodes,attainable hd size hi⟩

end ContrastSampling
end

theorem Conjectures.AiFoundations.LinearRecoveryMinimum : (by
  classical
  exact
    ∀ (d n r u : ℕ), 0 < d →
    let law : ℝ → Option Bool → ℝ := fun p s =>
      match s with
      | none => 1-p-p
      | some true => p
      | some false => p
    let allow : Option Bool → ℝ → Prop := fun s =>
      match s with
      | none => fun t => t = 0
      | some true => fun t => 0 ≤ t
      | some false => fun t => t ≤ 0
    let chance : ∀ k : ℕ, ℝ → ((Fin k → Option Bool) → Prop) → ℝ :=
      fun _ p ok => ∑ s, if ok s then ∏ i, law p (s i) else 0
    let hits := fun (A : (Fin d → ℝ) → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin d → ℝ)) (s : Fin n → Option Bool) =>
      ∀ t (y : Fin n → ℝ), (∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i ∉ T, allow (s i) (y i - A t i)) → g y = t
    let achieves := fun (A : (Fin d → ℝ) → Fin n → ℝ) =>
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p → p ≤ 1/4 → ∃ g,
        chance n p (fun s => ¬hits A g s) ≤ C*p^(u+1)
    (∃ A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ), achieves A) ↔ d+2*(u+r) ≤ n) := by
  intro d n r u hd
  exact ContrastSampling.minimum (n := n) (r := r) (u := u) hd
