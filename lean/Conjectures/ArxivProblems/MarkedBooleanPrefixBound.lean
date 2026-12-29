import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

variable {I J : Type} [Fintype I] [Fintype J]

def av (f : I → ℝ) := (∑ i, f i) / Fintype.card I

lemma av_eq (f : I → ℝ) [Nonempty I] :
    (Fintype.card I : ℝ) * av f = ∑ i, f i := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold av
  field_simp

@[simp] lemma av_zero : av (fun _ : I => (0 : ℝ)) = 0 := by simp [av]

@[simp] lemma av_const (c : ℝ) [Nonempty I] : av (fun _ : I => c) = c := by
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

lemma av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f := by
  simpa only [av_zero] using av_mono h

lemma av_le [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av f ≤ a :=
  (av_mono h).trans_eq (av_const _)

lemma le_av [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ av f :=
  (av_const _).symm.trans_le (av_mono h)

lemma av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av,sum_add_distrib,add_div]

lemma av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av,sum_sub_distrib,sub_div]

lemma av_mul (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp [av,← mul_sum,mul_div_assoc]

lemma av_rmul (f : I → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) by ext; ring,av_mul,mul_comm]

lemma av_div (f : I → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv,av_rmul]

lemma av_sum {A : Type} (s : Finset A) (f : I → A → ℝ) :
    av (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, av (fun i => f i a) := by
  simp only [av,← sum_div]
  rw [sum_comm]

lemma av_swap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

lemma av_equiv (f : I → ℝ) (e : I ≃ J) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    av f = av g := by
  simp only [av,Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma av_invol (f : I → ℝ) {e : I → I} (he : Function.Involutive e) :
    av (fun i => f (e i)) = av f :=
  av_equiv _ (⟨e,e,he,he⟩ : I ≃ I) _ (fun _ => rfl)

lemma av_indicator (a : Finset I) [DecidableEq I] :
    av (fun i => if i ∈ a then (1 : ℝ) else 0) = a.card / (Fintype.card I : ℝ) := by
  simp [av]

lemma av_exp (f : I → ℝ) [Nonempty I] :
    exp (av f) ≤ av (fun i => exp (f i)) := by
  have tang (i : I) : (f i - av f + 1) * exp (av f) ≤ exp (f i) := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (f i - av f)) (exp_pos _).le)
    rw [← Real.exp_add,sub_add_cancel]
  have h := av_mono tang
  rwa [av_rmul,av_add,av_sub,av_const,av_const,sub_self,zero_add,one_mul] at h

lemma exists_small [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ av f := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨i,le_av fun j => hi j (mem_univ _)⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
variable (A : P → P → Prop) (a : P → ℝ)

def Line (C : Finset P) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

def Path (x : P) (C : Finset P) : Prop :=
  Line C ∧ ∀ y ∈ C, x ≤ y ∧ A x y

def Ceiling (h : P → ℝ) : Prop := ∀ x C, Path A x C → ∑ y ∈ C, a y ≤ h x

def Best (x : P) (C : Finset P) : Prop :=
  Path A x C ∧ ∀ D, Path A x D → ∑ y ∈ D, a y ≤ ∑ y ∈ C, a y

omit [DecidableEq P] in
lemma paths : ∃ C : P → Finset P, ∀ x, Best A a x (C x) := by
  classical
  have k (x : P) : ∃ c, Best A a x c := by
    obtain ⟨c,hc,t⟩ := (univ.filter (Path A x)).exists_max_image
      (fun b => ∑ y ∈ b, a y) ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Path,Line]⟩⟩
    exact ⟨c,(mem_filter.mp hc).2,fun D hd => t D (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩
  exact Classical.axiomOfChoice k

omit [Fintype P] [DecidableEq P] in
lemma single {x : P} {C : Finset P} (h : Best A a x C) (r : A x x) :
    a x ≤ ∑ y ∈ C, a y := by
  simpa using h.2 {x} (by simp [Path,Line,r])

omit [Fintype P] in
lemma prepend {x y : P} {C : Finset P} (r : A x x) (e : x < y) (h : Path A y C)
    [DecidablePred (A x)] : Path A x (insert x (C.filter (A x))) := by
  have k (u) (hu : u ∈ C.filter (A x)) : x ≤ u :=
    e.le.trans (h.2 u (mem_filter.mp hu).1).1
  constructor
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|a₁ <;> rcases mem_insert.mp hv with rfl|b₁
    · exact Or.inl le_rfl
    · exact Or.inl (k v b₁)
    · exact Or.inr (k u a₁)
    · exact h.1 u (mem_filter.mp a₁).1 v (mem_filter.mp b₁).1
  · intro u hu
    rcases mem_insert.mp hu with rfl|g
    · exact ⟨le_rfl,r⟩
    · exact ⟨k u g,(mem_filter.mp g).2⟩

omit [Fintype P] in
lemma one_step {x y : P} {C D : Finset P} (r : A x x) (e : x < y)
    (hx : Best A a x C) (hy : Path A y D) [DecidablePred (A x)] :
    a x + ∑ z ∈ D with A x z, a z ≤ ∑ z ∈ C, a z := by
  have n : x ∉ D.filter (A x) := fun h =>
    e.not_ge (hy.2 x (mem_filter.mp h).1).1
  have b := hx.2 _ (prepend A r e hy)
  rwa [sum_insert n] at b
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
variable (A : P → P → Prop) (a : P → ℝ)
variable [DecidableRel A] (w : P → ℝ) (f : P → P → ℝ) (b : P → ℝ)

structure Budget : Prop where
  nn : ∀ x y, 0 ≤ f x y
  up : ∀ x y, f x y ≠ 0 → x < y
  spend : ∀ x, ∑ y, f x y ≤ w x
  get : ∀ y z, A y z → y ≤ z → b y ≤ ∑ x, if A x z then f x y else 0

variable (C : P → Finset P)

def sent (x y : P) := ∑ z ∈ C y, (if A x z then f x y else 0)*a z

lemma at_source (r : ∀ x, A x x) (hc : ∀ x, Best A a x (C x))
    (hf : Budget A w f b) (x : P) :
    w x*a x + ∑ y, sent A a f C x y ≤ w x*∑ z ∈ C x, a z := by
  have e (y : P) : sent A a f C x y ≤ f x y*((∑ z ∈ C x, a z)-a x) := by
    by_cases n : f x y = 0
    · simp [sent,n]
    have s := one_step A a (r x) (hf.up x y n) (hc x) (hc y).1
    have h : (∑ z ∈ C y with A x z, a z) ≤ (∑ z ∈ C x, a z)-a x := by
      linarith only [s]
    have v := mul_le_mul_of_nonneg_left h (hf.nn x y)
    simpa only [sent,sum_filter,mul_sum,ite_mul,zero_mul,mul_ite,mul_zero] using v
  have le := sum_le_sum (s := univ) fun y _ => e y
  rw [← sum_mul] at le
  have t := le.trans (mul_le_mul_of_nonneg_right (hf.spend x)
    (sub_nonneg.mpr (single A a (hc x) (r x))))
  linarith only [t]

omit [DecidableEq P] in
lemma at_sink (ha : ∀ x, 0 ≤ a x) (hc : ∀ x, Best A a x (C x))
    (hf : Budget A w f b) (y : P) :
    b y*(∑ z ∈ C y, a z) ≤ ∑ x, sent A a f C x y := by
  unfold sent
  rw [mul_sum,sum_comm (s := univ)]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨le,accept⟩ := (hc y).1.2 z hz
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hf.get y z accept le) (ha z)

theorem charge (h : P → ℝ) (r : ∀ x, A x x) (ha : ∀ x, 0 ≤ a x)
    (hh : Ceiling A a h) (hf : Budget A w f b) :
    ∑ x, w x*a x ≤ ∑ y, max (w y-b y) 0 * h y := by
  obtain ⟨c,hc⟩ := paths A a
  have l := sum_le_sum (s := univ) fun x _ => at_source A a w f b c r hc hf x
  rw [sum_add_distrib,sum_comm (f := sent A a f c)] at l
  have m := sum_le_sum (s := univ) fun y _ => at_sink A a w f b c ha hc hf y
  have u : ∑ x, w x*a x ≤ ∑ y, (w y-b y)*(∑ z ∈ c y, a z) := by
    simp only [sub_mul,sum_sub_distrib]
    linarith only [l,m]
  refine u.trans (sum_le_sum fun y _ => ?_)
  exact mul_le_mul (le_max_left _ _) (hh y (c y) (hc y).1)
    (sum_nonneg fun z _ => ha z) (le_max_right _ _)
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P]
variable (A : P → P → Prop) (F : Finset P) (h : ℕ)

def flag [DecidableEq P] (F : Finset P) (x : P) : ℝ :=
  if x ∈ F then 1 else 0

def Limited : Prop :=
  ∀ y ∈ F, ∀ C ⊆ F, Line C → (∀ x ∈ C, x ≤ y ∧ A x y) → C.card ≤ h

structure Labels (t : P → ℕ) : Prop where
  inc : ∀ x ∈ F, ∀ y ∈ F, x < y → t x < t y
  short : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → A x y → t y < t x + h

lemma from_labels {t : P → ℕ} (e : Labels A F h t) : Limited A F h := by
  intro y hy C sub line k
  have inj : Set.InjOn t (↑C) := by
    intro u hu v hv eq
    rcases line u hu v hv with a|a
    · by_contra ne
      exact (e.inc _ (sub hu) _ (sub hv) (lt_of_le_of_ne a ne)).ne eq
    · by_contra ne
      exact (e.inc _ (sub hv) _ (sub hu) (lt_of_le_of_ne a (Ne.symm ne))).ne eq.symm
  have hs : C.image t ⊆ Ico (t y + 1 - h) (t y + 1) := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    obtain ⟨le,a⟩ := k u hu
    have b := e.short u (sub hu) y hy le a
    have c : t u ≤ t y := by
      rcases le.eq_or_lt with eq|lt
      · rw [eq]
      · exact (e.inc u (sub hu) y hy lt).le
    rw [mem_Ico]
    omega
  have m := card_le_card hs
  rw [card_image_of_injOn inj,Nat.card_Ico] at m
  omega

lemma line_top (C : Finset P) (line : Line C) (h : C.Nonempty) :
    ∃ y ∈ C, ∀ z ∈ C, z ≤ y := by
  obtain ⟨y,hy,top⟩ := C.exists_maximal h
  refine ⟨y,hy,fun z hz => ?_⟩
  exact (line z hz y hy).elim id (top hz)

variable [DecidableEq P]

def Nested (A : P → P → Prop) :=
  ∀ x y z, x ≤ y → y ≤ z → A x z → A y z

lemma from_limited (n : Nested A) (l : Limited A F h) :
    Ceiling A (flag F) (fun _ => h) := by
  intro x C g
  simp only [flag,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  by_cases emp : C ∩ F = ∅
  · simp [emp]
  have sub : C ∩ F ⊆ C := inter_subset_left
  have line : Line (C ∩ F) := fun a ha b hb => g.1 a (sub ha) b (sub hb)
  obtain ⟨y,hy,top⟩ := line_top _ line (nonempty_iff_ne_empty.mpr emp)
  apply l y (mem_inter.mp hy).2 _ inter_subset_right line
  intro z hz
  exact ⟨top z hz,n x z y (g.2 _ (sub hz)).1 (top z hz) (g.2 _ (sub hy)).2⟩

theorem measure [Fintype P] [DecidableRel A] (w : P → ℝ) {f : P → P → ℝ} {b : P → ℝ}
    (r : ∀ x, A x x) (n : Nested A) (l : Limited A F h) (hf : Budget A w f b) :
    ∑ x ∈ F, w x ≤ h * ∑ y, max (w y-b y) 0 := by
  have e := charge A (flag F) w f b _ r (fun x => by unfold flag; split <;> norm_num)
    (from_limited A F h n l) hf
  simpa only [flag,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,← sum_mul,
    mul_comm (h:ℝ)] using e
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
lemma base_nonneg {m : ℕ} (h : 1 ≤ m) : (0:ℝ) ≤ 1-1/(m:ℝ) := by
  have a : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  exact sub_nonneg.mpr (div_le_self zero_le_one a)

lemma exp_charge {m : ℕ} (h : 1 ≤ m) :
    (1:ℝ) ≤ Real.exp 1 * (1-1/(m:ℝ))^(m-1) := by
  obtain _|n := m
  · omega
  by_cases a : n = 0
  · simp [a]
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero a)
  have v : (1:ℝ) ≤ Real.exp (1/(n:ℝ)) * (1-1/↑(n+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(n:ℝ))) (base_nonneg h))
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have d := pow_le_pow_left₀ (by norm_num) v n
  rw [one_pow,mul_pow,← Real.exp_nat_mul,mul_one_div_cancel p.ne'] at d
  simpa only [Nat.add_sub_cancel] using d

lemma power_gap {x y : ℝ} {m : ℕ} (h : 1 ≤ m) (yx : y ≤ x)
    (b : 1-1/(m:ℝ) ≤ y) :
    m * (x-y) ≤ Real.exp 1 * (x^m-y^m) := by
  have c := base_nonneg h
  have e (i) (hi : i ∈ range m) : (1:ℝ) ≤ Real.exp 1 * (x^i*y^(m-1-i)) := by
    refine (exp_charge h).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have t := mem_range.mp hi
    have p : (1-1/(m:ℝ))^(m-1) = (1-1/(m:ℝ))^i * (1-1/(m:ℝ))^(m-1-i) := by
      rw [← pow_add,show i+(m-1-i) = m-1 by omega]
    rw [p]
    exact mul_le_mul (pow_le_pow_left₀ c (b.trans yx) _)
      (pow_le_pow_left₀ c b _) (pow_nonneg c _) (pow_nonneg (c.trans (b.trans yx)) _)
  have k := sum_le_sum e
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum] at k
  have a := mul_le_mul_of_nonneg_right k (sub_nonneg.mpr yx)
  rw [mul_assoc (Real.exp 1),geom_sum₂_mul] at a
  exact a
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J]

def joint (p : J → ℝ) (x : T → J) : ℝ := ∏ t, p (x t)

omit [DecidableEq T] [Fintype J] in
lemma joint_nn {p : J → ℝ} (nn : ∀ j, 0 ≤ p j) (x : T → J) :
    0 ≤ joint p x := prod_nonneg fun t _ => nn (x t)

lemma joint_total {p : J → ℝ} (unit : ∑ j, p j = 1) :
    ∑ x : T → J, joint p x = 1 := by
  rw [show (∑ x : T → J, joint p x) = ∏ _t : T, ∑ j, p j from
    (Fintype.prod_sum (κ := fun _ : T => J) (fun _ j => p j)).symm]
  simp [unit]

lemma scatter (p : J → ℝ) (unit : ∑ j, p j = 1) (S : Finset T)
    (ok : J → Prop) [DecidablePred ok] :
    (∑ x : T → J, if (∀ t ∈ S, ok (x t)) then joint p x else 0) =
      (∑ j, if ok j then p j else 0)^S.card := by
  classical
  let b (t : T) (j : J) := if t ∈ S → ok j then p j else 0
  have l (x : T → J) :
      (if (∀ t ∈ S, ok (x t)) then joint p x else 0) = ∏ t, b t (x t) := by
    split
    · rename_i hx
      exact prod_congr rfl fun t _ => (ite_eq_left (hx t)).symm
    · rename_i hx
      push Not at hx
      obtain ⟨t,ht,f⟩ := hx
      symm
      exact prod_eq_zero (mem_univ t) (by simp [b,ht,f])
  have r (t : T) : (∑ j, b t j) = if t ∈ S then ∑ j, (if ok j then p j else 0) else 1 := by
    by_cases ht : t ∈ S
    · simp [b,ht]
    · simp [b,ht,unit]
  simp_rw [l]
  rw [← Fintype.prod_sum (κ := fun _ : T => J) b]
  simp_rw [r]
  rw [prod_ite_mem,univ_inter,prod_const]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
abbrev Grade (z n : ℕ) := ↥(Icc z n)

structure Decay (z n : ℕ) (u : ℕ → ℝ) : Prop where
  low : z ≤ n
  left : u z = 1
  last : u (n+1) = 0
  fall : ∀ i j, z ≤ i → i ≤ j → j ≤ n+1 → u j ≤ u i

variable {z n : ℕ} {u : ℕ → ℝ}

def prob (u : ℕ → ℝ) (j : Grade z n) := u j.val - u (j.val+1)

lemma prob_nn (m : Decay z n u) (j : Grade z n) : 0 ≤ prob u j := by
  obtain ⟨a,b⟩ := mem_Icc.mp j.property
  exact sub_nonneg.mpr (m.fall _ _ a (Nat.le_succ _) (by omega))

lemma prob_below (m : Decay z n u) {j : ℕ} (lo : z ≤ j) (hi : j ≤ n+1) :
    (∑ i : Grade z n, if i.val < j then prob u i else 0) = 1-u j := by
  have e : (Icc z n).filter (· < j) = Ico z j := by
    ext i
    simp only [mem_filter,mem_Icc,mem_Ico]
    omega
  unfold prob
  rw [sum_coe_sort (Icc z n) (fun i => if i < j then u i-u (i+1) else 0),← sum_filter,e]
  have h := sum_Ico_sub u lo
  rw [sum_sub_distrib,m.left] at h
  rw [sum_sub_distrib]
  linarith only [h]

lemma prob_one (m : Decay z n u) : ∑ i : Grade z n, prob u i = 1 := by
  have v := prob_below m (j := n+1) (m.low.trans (Nat.le_succ _)) le_rfl
  rw [m.last,sub_zero] at v
  exact (sum_congr rfl fun i _ =>
    (ite_eq_left (show i.val < n+1 from Nat.lt_succ_of_le (mem_Icc.mp i.property).2)).symm).trans v

variable {T : Type} [Fintype T] [DecidableEq T]

def highest (x : T → Grade z n) (S : Finset T) := S.sup (fun t => (x t).val)

omit [Fintype T] [DecidableEq T] in
lemma highest_below (x : T → Grade z n) {S : Finset T} (h : S.Nonempty) (j : ℕ) :
    highest x S < j ↔ ∀ t ∈ S, (x t).val < j := by
  constructor
  · exact fun a t ht => lt_of_le_of_lt (le_sup (f := fun t => (x t).val) ht) a
  · intro a
    obtain ⟨t,ht,e⟩ := exists_mem_eq_sup S h (fun t => (x t).val)
    rw [highest,e]
    exact a _ ht

lemma below (m : Decay z n u) {S : Finset T} (h : S.Nonempty)
    {j : ℕ} (lo : z ≤ j) (hi : j ≤ n+1) :
    (∑ x : T → Grade z n, if highest x S < j then joint (prob u) x else 0) =
      (1-u j)^S.card := by
  simp_rw [highest_below _ h]
  rw [scatter _ (prob_one m) S (fun i => i.val < j),prob_below m lo hi]

lemma grade_exact (m : Decay z n u) {S : Finset T} (h : S.Nonempty)
    {j : ℕ} (hj : j ∈ Icc z n) :
    (∑ x : T → Grade z n, if highest x S = j then joint (prob u) x else 0) =
      (1-u (j+1))^S.card - (1-u j)^S.card := by
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  rw [← below m h (j := j+1) (by omega) (by omega),← below m h a (by omega),
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy (highest x S) j with v|v|v
  · simp [v.ne,v,show highest x S < j+1 by omega]
  · simp [v]
  · simp [v.ne',v.not_gt,show ¬ highest x S < j+1 by omega]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P] [DecidableEq P]

structure Trail (P : Type) where
  here : P
  home : P
  seen : Finset P
  deriving DecidableEq, Fintype

def beginAt (x : P) : Trail P := ⟨x,x,{x}⟩

def descend (s : Trail P) (y : P) : Trail P := ⟨y,s.home,insert y s.seen⟩

def Highest (F : Finset P) (s : Trail P) (z : P) : Prop :=
  z ∈ s.seen ∧ z ∈ F ∧ (∀ u ∈ s.seen, u ∈ F → u ≤ z)

structure Good (r : P → ℕ) (A : P → P → Prop) (F : Finset P)
    (k : ℕ) (s : Trail P) : Prop where
  rank : r s.here = k
  leaf : s.here ∈ s.seen
  root : s.home ∈ s.seen
  line : Line s.seen
  low : ∀ y ∈ s.seen, s.here ≤ y
  high : ∀ y ∈ s.seen, y ≤ s.home
  span : ∀ i, k ≤ i → i ≤ r s.home → ∃ x ∈ s.seen, r x = i
  mark : ∀ z, Highest F s z → A s.here z

variable {r : P → ℕ} {A : P → P → Prop} {F : Finset P} {k : ℕ} {s : Trail P}

omit [DecidableEq P] in
lemma good_begin (refl : ∀ x, A x x) (x : P) (rk : r x = k) :
    Good r A F k (beginAt x) := by
  refine ⟨rk,by simp [beginAt],by simp [beginAt],by simp [beginAt,Line],
    by simp [beginAt],by simp [beginAt],?_,?_⟩
  · intro i a b
    change i ≤ r x at b
    exact ⟨x,by simp [beginAt],by omega⟩
  · intro z hz
    have e : z = x := mem_singleton.mp hz.1
    subst z
    exact refl x

omit [DecidableEq P] in
lemma one_leader (refl : ∀ x, A x x) (h : Good r A F k s) :
    ∃ t, s.here ≤ t ∧ A s.here t ∧ ∀ z, Highest F s z → z = t := by
  by_cases hit : ∃ z, Highest F s z
  · obtain ⟨t,ht⟩ := hit
    refine ⟨t,h.low _ ht.1,h.mark t ht,fun z hz => ?_⟩
    exact le_antisymm (ht.2.2 z hz.1 hz.2.1) (hz.2.2 t ht.1 ht.2.1)
  · exact ⟨s.here,le_rfl,refl _,fun z hz => (hit ⟨z,hz⟩).elim⟩

lemma good_descend (refl : ∀ x, A x x) (e : Good r A F (k+1) s)
    {y : P} (lo : y < s.here) (j : r y = k)
    (ok : ∀ z, Highest F s z → A y z) :
    Good r A F k (descend s y) := by
  refine ⟨j,mem_insert_self _ _,mem_insert_of_mem e.root,?_,?_,?_,?_,?_⟩
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact Or.inl le_rfl
    · exact Or.inl (lo.le.trans (e.low _ v))
    · exact Or.inr (lo.le.trans (e.low _ u))
    · exact e.line _ u _ v
  · intro a ha
    rcases mem_insert.mp ha with rfl|u
    · exact le_rfl
    · exact lo.le.trans (e.low _ u)
  · intro a ha
    rcases mem_insert.mp ha with rfl|u
    · exact lo.le.trans (e.high _ e.leaf)
    · exact e.high _ u
  · intro i a b
    rcases a.eq_or_lt with q|q
    · exact ⟨y,mem_insert_self _ _,j.trans q⟩
    · obtain ⟨x,hx,u⟩ := e.span i q b
      exact ⟨x,mem_insert_of_mem hx,u⟩
  · intro z hz
    rcases mem_insert.mp hz.1 with rfl|u
    · exact refl _
    · exact ok _ ⟨u,hz.2.1,fun x hx => hz.2.2 x (mem_insert_of_mem hx)⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P]
variable (r : P → ℕ) (m : P → ℝ) (k : ℕ) (A : P → P → Prop) (F : Finset P)

def level (r : P → ℕ) (m : P → ℝ) (k : ℕ) (x : P) : ℝ :=
  if r x = k then m x else 0

structure Drop [DecidableRel A] (g : P → P → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ g x y
  down : ∀ x, r x = k+1 → ∀ y, g x y ≠ 0 → y < x ∧ r y = k
  keep : ∀ x, r x = k+1 → ∀ t, x ≤ t → A x t →
    1 ≤ ∑ y, if A y t then g x y else 0
  cap : ∀ y, ∑ x, level r m (k+1) x * g x y ≤ level r m k y

variable [DecidableEq P]
variable {r m k A F} {g : P → P → ℝ}

structure Journey (r : P → ℕ) (k : ℕ) (A : P → P → Prop) (F : Finset P)
    (g : P → P → ℝ) (p : Trail P → P → ℝ) : Prop where
  nn : ∀ s y, 0 ≤ p s y
  cap : ∀ s y, p s y ≤ g s.here y
  unit : ∀ s, Good r A F (k+1) s → ∑ y, p s y = 1
  move : ∀ s, Good r A F (k+1) s → ∀ y, p s y ≠ 0 →
    y ∉ s.seen ∧ Good r A F k (descend s y)

variable [DecidableRel A]

lemma choose_row (refl : ∀ x, A x x) (e : Drop r m k A g) (s : Trail P) :
    ∃ p : P → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, p y ≤ g s.here y) ∧
      (Good r A F (k+1) s → ∑ y, p y = 1) ∧
      (Good r A F (k+1) s → ∀ y, p y ≠ 0 →
        y ∉ s.seen ∧ Good r A F k (descend s y)) := by
  by_cases h : Good r A F (k+1) s
  · obtain ⟨t,le,accept,uniq⟩ := one_leader refl h
    let a (y : P) : ℝ := if A y t then g s.here y else 0
    have u : 1 ≤ ∑ y, a y := e.keep _ h.rank t le accept
    have v : 0 < ∑ y, a y := zero_lt_one.trans_le u
    have nn (y) : 0 ≤ a y := ite_nonneg (e.nn _ _) le_rfl
    refine ⟨fun y => a y / ∑ x, a x,fun y => div_nonneg (nn y) v.le,?_,?_,?_⟩
    · intro y
      apply (div_le_self (nn y) u).trans
      unfold a
      split
      · exact le_rfl
      · exact e.nn _ _
    · intro _
      rw [← sum_div,div_self v.ne']
    · intro _ y py
      have b : A y t := by
        by_contra n
        exact py (by simp [a,n])
      have nz : g s.here y ≠ 0 := fun f => py (by simp [a,f])
      obtain ⟨lt,j⟩ := e.down _ h.rank y nz
      exact ⟨fun hy => lt.not_ge (h.low _ hy),
        good_descend refl h lt j (fun z hz => by rwa [uniq z hz])⟩
  · exact ⟨fun _ => 0,fun _ => le_rfl,e.nn _,fun q => (h q).elim,fun q => (h q).elim⟩

theorem journey (F : Finset P) (refl : ∀ x, A x x) (e : Drop r m k A g) :
    ∃ p, Journey r k A F g p := by
  choose p nn cap unit move using choose_row (F := F) refl e
  exact ⟨p,nn,cap,unit,move⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def send (m : I → ℝ) (p : I → J) (j : J) : ℝ :=
  ∑ i, if p i = j then m i else 0

omit [Fintype J] in
lemma send_nn {m : I → ℝ} {p : I → J} (u : ∀ i, 0 ≤ m i) (j : J) :
    0 ≤ send m p j := sum_nonneg fun i _ => ite_nonneg (u i) le_rfl

omit [Fintype J] in
lemma send_hit {m : I → ℝ} {p : I → J} {j : J} (a : send m p j ≠ 0) :
    ∃ i, m i ≠ 0 ∧ p i = j := by
  by_contra! n
  apply a
  apply sum_eq_zero
  intro i _
  split
  · exact by_contradiction fun g => n i g (by assumption)
  · rfl

lemma send_sum (m : I → ℝ) (p : I → J) (f : J → ℝ) :
    ∑ j, send m p j * f j = ∑ i, m i * f (p i) := by
  unfold send
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

variable {K : Type} [Fintype K]

def dispatch (m : I → ℝ) (p : I → K → ℝ) (t : I → K → J) : J → ℝ :=
  send (fun v : I × K => m v.1 * p v.1 v.2) (fun v => t v.1 v.2)

lemma dispatch_sum (m : I → ℝ) (p : I → K → ℝ) (t : I → K → J) (f : J → ℝ) :
    ∑ j, dispatch m p t j * f j = ∑ i, m i * ∑ x, p i x * f (t i x) := by
  rw [dispatch,send_sum,Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

omit [Fintype J] in
lemma dispatch_hit {m : I → ℝ} {p : I → K → ℝ} {t : I → K → J} {j : J}
    (a : dispatch m p t j ≠ 0) :
    ∃ i x, m i ≠ 0 ∧ p i x ≠ 0 ∧ t i x = j := by
  obtain ⟨⟨i,x⟩,b,e⟩ := send_hit a
  exact ⟨i,x,left_ne_zero_of_mul b,right_ne_zero_of_mul b,e⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]

def full (r : P → ℕ) (m : P → ℝ) (k : ℕ) (f : P → ℝ) : ℝ :=
  ∑ x, if k ≤ r x then m x * f x else 0

structure Stage (r : P → ℕ) (m : P → ℝ) (A : P → P → Prop) (F : Finset P)
    (k : ℕ) (q : Trail P → ℝ) : Prop where
  nn : ∀ s, 0 ≤ q s
  route : ∀ s, q s ≠ 0 → Good r A F k s
  front : ∀ f : P → ℝ, ∑ s, q s * f s.here = ∑ x, level r m k x * f x
  cover : ∀ f : P → ℝ, ∑ s, q s * ∑ x ∈ s.seen, f x = full r m k f

variable {r : P → ℕ} {m : P → ℝ} {A : P → P → Prop} {F : Finset P} {n k : ℕ}

omit [PartialOrder P] [DecidableEq P] in
lemma full_step (r : P → ℕ) (m : P → ℝ) (k : ℕ) (f : P → ℝ) :
    full r m k f = full r m (k+1) f + ∑ x, level r m k x * f x := by
  unfold full
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold level
  rcases lt_trichotomy (r x) k with a|a|a
  · simp [a.not_ge,show ¬ k+1 ≤ r x by omega,a.ne]
  · simp [a]
  · simp [a.le,show k+1 ≤ r x from a,a.ne']

omit [PartialOrder P] [Fintype P] [DecidableEq P] in
lemma level_nn (r : P → ℕ) (nn : ∀ x, 0 ≤ m x) (k : ℕ) (x : P) :
    0 ≤ level r m k x := ite_nonneg (nn _) le_rfl

lemma first_stage (refl : ∀ x, A x x) (nn : ∀ x, 0 ≤ m x)
    (top : ∀ x, r x ≤ n) (F : Finset P) :
    Stage r m A F n (send (level r m n) beginAt) := by
  refine ⟨send_nn (level_nn r nn n),?_,?_,?_⟩
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := send_hit hs
    apply good_begin refl
    exact by_contradiction fun e => hx (by simp [level,e])
  · intro f
    exact send_sum (level r m n) beginAt (fun s : Trail P => f s.here)
  · intro f
    rw [send_sum,full]
    refine sum_congr rfl fun x _ => ?_
    have v : n ≤ r x ↔ r x = n := ⟨fun a => le_antisymm (top x) a,fun a => a.ge⟩
    simp [level,beginAt,v,ite_mul]

variable {q : Trail P → ℝ} {p : Trail P → P → ℝ} {g : P → P → ℝ}

def arrival (q : Trail P → ℝ) (p : Trail P → P → ℝ) (y : P) :=
  ∑ s, q s * p s y

lemma fits [DecidableRel A] (e : Stage r m A F (k+1) q)
    (d : Drop r m k A g) (j : Journey r k A F g p) (y : P) :
    arrival q p y ≤ level r m k y := by
  calc
    _ ≤ ∑ s, q s * g s.here y :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (j.cap s y) (e.nn s)
    _ = ∑ x, level r m (k+1) x * g x y := e.front (fun x => g x y)
    _ ≤ _ := d.cap y
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable (r : P → ℕ) (m : P → ℝ) (k : ℕ) (q : Trail P → ℝ) (p : Trail P → P → ℝ)

def rest (r : P → ℕ) (m : P → ℝ) (k : ℕ) (q : Trail P → ℝ) (p : Trail P → P → ℝ) (y : P) :=
  level r m k y - arrival q p y

def advance (r : P → ℕ) (m : P → ℝ) (k : ℕ) (q : Trail P → ℝ) (p : Trail P → P → ℝ)
    (s : Trail P) : ℝ :=
  dispatch q p descend s + send (rest r m k q p) beginAt s

lemma advance_sum (f : Trail P → ℝ) :
    ∑ s, advance r m k q p s * f s =
      (∑ s, q s * ∑ y, p s y * f (descend s y)) +
      ∑ y, rest r m k q p y * f (beginAt y) := by
  simp only [advance,add_mul,sum_add_distrib,dispatch_sum,send_sum]

lemma advance_front (f : P → ℝ) :
    ∑ s, advance r m k q p s * f s.here = ∑ y, level r m k y * f y := by
  rw [advance_sum r m k q p (fun s => f s.here)]
  simp only [descend,beginAt,mul_sum,rest,arrival,sub_mul,sum_mul,mul_assoc,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun s y => q s * (p s y * f y))]
  ring

variable [PartialOrder P] {A : P → P → Prop} {F : Finset P}
variable {r m k q p} {g : P → P → ℝ}

lemma advance_cover (e : Stage r m A F (k+1) q) (j : Journey r k A F g p) (f : P → ℝ) :
    ∑ s, advance r m k q p s * ∑ x ∈ s.seen, f x = full r m k f := by
  let a (s : Trail P) := (∑ x ∈ s.seen, f x) - f s.here
  have seed (y : P) : a (beginAt y) = 0 := by simp [a,beginAt]
  have row (s : Trail P) (b : q s ≠ 0) :
      (∑ y, p s y * a (descend s y)) = ∑ x ∈ s.seen, f x := by
    have good := e.route s b
    calc
      _ = ∑ y, p s y * ∑ x ∈ s.seen, f x := by
        refine sum_congr rfl fun y _ => ?_
        by_cases v : p s y = 0
        · rw [v,zero_mul,zero_mul]
        · simp only [a,descend,sum_insert (j.move s good y v).1,add_sub_cancel_left]
      _ = _ := by rw [← sum_mul,j.unit s good,one_mul]
  have eq : ∑ s, advance r m k q p s * a s = full r m (k+1) f := by
    rw [advance_sum]
    simp only [seed,mul_zero,sum_const_zero,add_zero]
    rw [← e.cover f]
    refine sum_congr rfl fun s _ => ?_
    by_cases b : q s = 0
    · rw [b,zero_mul,zero_mul]
    · rw [row s b]
  simp only [a,mul_sub,sum_sub_distrib] at eq
  rw [full_step,← advance_front r m k q p f,← eq]
  exact (sub_add_cancel _ _).symm
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
variable {r : P → ℕ} {m : P → ℝ} {A : P → P → Prop} {F : Finset P}
variable [DecidableRel A] {n k z : ℕ} {q : Trail P → ℝ}
variable {p : Trail P → P → ℝ} {g : P → P → ℝ}

theorem next_stage (refl : ∀ x, A x x) (e : Stage r m A F (k+1) q)
    (d : Drop r m k A g) (j : Journey r k A F g p) :
    Stage r m A F k (advance r m k q p) := by
  have b (y : P) : 0 ≤ rest r m k q p y := sub_nonneg.mpr (fits e d j y)
  have reach (y : P) : 0 ≤ arrival q p y :=
    sum_nonneg fun s _ => mul_nonneg (e.nn s) (j.nn s y)
  have born (y : P) (v : rest r m k q p y ≠ 0) : r y = k := by
    have a := lt_of_le_of_ne (b y) (Ne.symm v)
    have c := (reach y).trans_lt (sub_pos.mp a)
    by_contra m'
    simp [level,m'] at c
  refine ⟨?_,?_,advance_front r m k q p,advance_cover e j⟩
  · intro s
    unfold advance dispatch
    apply add_nonneg _ (send_nn b s)
    exact send_nn (fun v : Trail P × P => mul_nonneg (e.nn v.1) (j.nn v.1 v.2)) s
  · intro s hs
    by_cases a : dispatch q p descend s = 0
    · rw [advance,a,zero_add] at hs
      obtain ⟨y,v,rfl⟩ := send_hit hs
      exact good_begin refl _ (born _ v)
    · obtain ⟨t,y,hm,hy,rfl⟩ := dispatch_hit a
      exact (j.move t (e.route t hm) y hy).2

theorem chain_cover (F : Finset P) (refl : ∀ x, A x x) (nn : ∀ x, 0 ≤ m x)
    (top : ∀ x, r x ≤ n) (le : z ≤ n)
    (d : ∀ k, z ≤ k → k < n → ∃ g, Drop r m k A g) :
    ∃ q, Stage r m A F z q := by
  suffices aux : ∀ v i : ℕ, i+v = n → z ≤ i → ∃ q, Stage r m A F i q by
    exact aux (n-z) z (by omega) le_rfl
  intro v
  induction v with
  | zero =>
    intro i h _
    have j : i = n := by omega
    subst i
    exact ⟨_,first_stage refl nn top F⟩
  | succ v ih =>
    intro i h l
    obtain ⟨q,e⟩ := ih (i+1) (by omega) (by omega)
    obtain ⟨g,cap⟩ := d i l (by omega)
    obtain ⟨p,j⟩ := journey F refl cap
    exact ⟨_,next_stage refl e cap j⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P] [DecidableEq P]

def Allowed (A : P → P → Prop) (r : P → ℕ) (F : Finset P) (I : Finset ℕ → Prop) :=
  I ∅ ∧ ∀ y ∈ F, ∀ C ⊆ F, Line C → (∀ x ∈ C, x ≤ y ∧ A x y) → I (C.image r)

def pattern (r : P → ℕ) (F : Finset P) (s : Trail P) :=
  (s.seen ∩ F).image r

variable {r : P → ℕ} {A : P → P → Prop} {F : Finset P} {I : Finset ℕ → Prop}
variable {z : ℕ} {s : Trail P}

lemma pattern_ok (nestedA : Nested A) (ok : Allowed A r F I) (e : Good r A F z s) :
    I (pattern r F s) := by
  have l : Line (s.seen ∩ F) :=
    fun x hx y hy => e.line _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
  rcases (s.seen ∩ F).eq_empty_or_nonempty with b|b
  · rw [pattern,b,image_empty]
    exact ok.1
  obtain ⟨t,ht,top⟩ := line_top _ l b
  obtain ⟨t1,t2⟩ := mem_inter.mp ht
  have m := e.mark t ⟨t1,t2,fun x hx fx => top _ (mem_inter.mpr ⟨hx,fx⟩)⟩
  exact ok.2 t t2 _ inter_subset_right l (fun x hx =>
    ⟨top _ hx,nestedA _ _ _ (e.low _ (mem_inter.mp hx).1) (top _ hx) m⟩)

lemma pattern_range (inc : Monotone r) (e : Good r A F z s) (B : Finset P) :
    pattern r B s ⊆ Icc z (r s.home) := by
  intro i hi
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  have a := (mem_inter.mp m).1
  exact mem_Icc.mpr ⟨e.rank.ge.trans (inc (e.low _ a)),inc (e.high _ a)⟩

omit [DecidableEq P] in
lemma rank_injective (inc : StrictMono r) {C : Finset P} (l : Line C) :
    Set.InjOn r (↑C) := by
  intro x hx y hy e
  by_contra n
  rcases l _ hx _ hy with a|a
  · exact (inc (lt_of_le_of_ne a n)).ne e
  · exact (inc (lt_of_le_of_ne a (Ne.symm n))).ne e.symm

lemma pattern_sum (inc : StrictMono r) (e : Good r A F z s) (B : Finset P) (w : ℕ → ℝ) :
    ∑ i ∈ pattern r B s, w i = ∑ x ∈ s.seen, if x ∈ B then w (r x) else 0 := by
  have sub : (↑(s.seen ∩ B) : Set P) ⊆ ↑s.seen := fun x hx => (mem_inter.mp hx).1
  rw [pattern,sum_image ((rank_injective inc e.line).mono sub),sum_ite_mem]

omit [DecidableEq P] in
lemma exact_ranks (inc : Monotone r) (e : Good r A F z s) :
    s.seen.image r = Icc z (r s.home) := by
  ext i
  rw [mem_image,mem_Icc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e.rank.ge.trans (inc (e.low _ hx)),inc (e.high _ hx)⟩
  · exact fun a => e.span _ a.1 a.2
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P T : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
variable {z n : ℕ} {r : P → ℕ} {B : P → Finset T} {D : ℕ → Finset ℕ}
variable {I : Finset ℕ → Prop}

def ClosedUnder (I : Finset ℕ → Prop) := ∀ S, I S → ∀ R ⊆ S, I R

def Markable (B : P → Finset T) (r : P → ℕ) (F : Finset P) (I : Finset ℕ → Prop) :=
  ∀ Y ∈ F, ∃ t ∈ B Y, ∀ C ⊆ F, Line C →
    (∀ X ∈ C, X ≤ Y ∧ t ∈ B X) → I (C.image r)

def chooseFamily (B : P → Finset T) (r : P → ℕ) (D : ℕ → Finset ℕ) (x : T → Grade z n) :=
  univ.filter (fun Y => (B Y).Nonempty ∧ r Y ∈ D (highest x (B Y)))

omit [PartialOrder P] [DecidableEq P] in
@[simp] lemma mem_choose {Y : P} {x : T → Grade z n} :
    Y ∈ chooseFamily B r D x ↔ (B Y).Nonempty ∧ r Y ∈ D (highest x (B Y)) := by
  simp only [chooseFamily,mem_filter,mem_univ,true_and]

omit [DecidableEq P] in
theorem choose_legal (x : T → Grade z n) (r : P → ℕ)
    (mono : Monotone B) (her : ClosedUnder I) (ok : ∀ j ∈ Icc z n, I (D j)) :
    Markable B r (chooseFamily B r D x) I := by
  intro Y hy
  obtain ⟨s,hs,e⟩ := exists_mem_eq_sup (B Y) (mem_choose.mp hy).1 (fun t => (x t).val)
  have eq : highest x (B Y) = (x s).val := e
  refine ⟨s,hs,?_⟩
  intro C sub _ line
  apply her _ (ok (x s).val (x s).property)
  intro j hj
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hj
  obtain ⟨low,keep⟩ := line U hu
  have l : highest x (B U) ≤ highest x (B Y) :=
    sup_mono (mono low)
  have g : (x s).val ≤ highest x (B U) := le_sup (f := fun t => (x t).val) keep
  have same := le_antisymm (l.trans eq.le) g
  rw [← same]
  exact (mem_choose.mp (sub hu)).2
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P T : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]
variable {z n : ℕ} {u : ℕ → ℝ}

def portion (u : ℕ → ℝ) (j count : ℕ) :=
  (1-u (j+1))^count-(1-u j)^count

def chance (u : ℕ → ℝ) (z n : ℕ) (D : ℕ → Finset ℕ) (k count : ℕ) :=
  ∑ j ∈ Icc z n, if k ∈ D j then portion u j count else 0

omit [Fintype T] [DecidableEq T] in
lemma highest_grade (x : T → Grade z n) {S : Finset T} (h : S.Nonempty) :
    highest x S ∈ Icc z n := by
  obtain ⟨t,_,e⟩ := exists_mem_eq_sup S h (fun t => (x t).val)
  rw [highest,e]
  exact (x t).property

lemma choose_chance (B : P → Finset T) (r : P → ℕ) (D : ℕ → Finset ℕ)
    (m : Decay z n u) (Y : P) :
    (∑ x : T → Grade z n, if Y ∈ chooseFamily B r D x then joint (prob u) x else 0) =
      chance u z n D (r Y) (B Y).card := by
  rcases (B Y).eq_empty_or_nonempty with e|e
  · simp [chance,portion,e]
  have each (x : T → Grade z n) :
      (if Y ∈ chooseFamily B r D x then joint (prob u) x else 0) =
      ∑ j ∈ Icc z n, if highest x (B Y) = j then
        (if r Y ∈ D j then joint (prob u) x else 0) else 0 := by
    rw [sum_ite_eq _ (highest x (B Y)) (fun j => if r Y ∈ D j then joint (prob u) x else 0),
      ite_eq_left (highest_grade x e)]
    simp [e]
  simp_rw [each]
  rw [sum_comm,chance]
  refine sum_congr rfl fun j hj => ?_
  by_cases b : r Y ∈ D j
  · simp only [ite_eq_left b,portion]
    exact grade_exact m e hj
  · simp [b]

theorem average_score (B : P → Finset T) (r : P → ℕ) (D : ℕ → Finset ℕ)
    (m : Decay z n u) (v : P → ℝ) :
    (∑ x : T → Grade z n, joint (prob u) x * ∑ Y ∈ chooseFamily B r D x, v Y) =
      ∑ Y, chance u z n D (r Y) (B Y).card * v Y := by
  calc
    _ = ∑ x : T → Grade z n, ∑ Y,
        (if Y ∈ chooseFamily B r D x then joint (prob u) x else 0) * v Y := by
      refine sum_congr rfl fun x _ => ?_
      simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun Y _ => ?_
      rw [← sum_mul,choose_chance B r D m Y]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {z n k j : ℕ} {u : ℕ → ℝ}

lemma one_part (m : Decay z n u) (hz : z ≤ k) (kj : k ≤ j) (jn : j ≤ n)
    {b : ℕ} (pos : 1 ≤ b) (cap : u k ≤ 1/(b:ℝ)) :
    (u j-u (j+1)) * b ≤ Real.exp 1 * portion u j b := by
  have eq : u j-u (j+1) = (1-u (j+1))-(1-u j) := by ring
  have bc := (m.fall k j hz kj (by omega)).trans cap
  rw [portion,mul_comm,eq]
  exact power_gap pos
    (sub_le_sub_left (m.fall _ _ (hz.trans kj) (Nat.le_succ _) (by omega)) _)
    (sub_le_sub_left bc _)

variable {T P : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]
variable [PartialOrder P] {I : Finset ℕ → Prop} {D : ℕ → Finset ℕ} {B : P → Finset T}

theorem realize (m : Decay z n u) (mono : Monotone B) (her : ClosedUnder I)
    (r : P → ℕ) (ok : ∀ j ∈ Icc z n, I (D j)) (v : P → ℝ) :
    ∃ F : Finset P, Markable B r F I ∧
      (∑ Y, chance u z n D (r Y) (B Y).card * v Y) ≤ ∑ Y ∈ F, v Y := by
  have ne : (univ : Finset (T → Grade z n)).Nonempty :=
    ⟨fun _ => ⟨z,mem_Icc.mpr ⟨le_rfl,m.low⟩⟩,mem_univ _⟩
  obtain ⟨x,_,best⟩ := univ.exists_max_image
    (fun x : T → Grade z n => ∑ Y ∈ chooseFamily B r D x, v Y) ne
  refine ⟨_,choose_legal x r mono her ok,?_⟩
  rw [← average_score B r D m v]
  have b := sum_le_sum (s := univ) (fun y hy =>
    mul_le_mul_of_nonneg_left (best y hy) (joint_nn (prob_nn m) y))
  rw [← sum_mul,joint_total (prob_one m),one_mul] at b
  exact b

def value (B : P → Finset T) (r : P → ℕ) (v : P → ℝ) (S : Finset ℕ) :=
  ∑ Y, if r Y ∈ S then (B Y).card * v Y else 0

omit [DecidableEq P] [PartialOrder P] [DecidableEq T] [Fintype T] in
theorem value_sum (m : Decay z n u)
    (r : P → ℕ) (size : ∀ Y, z ≤ r Y → r Y ≤ n →
      1 ≤ (B Y).card ∧ u (r Y) ≤ 1/((B Y).card:ℝ))
    (pre : ∀ j ∈ Icc z n, D j ⊆ Icc z j)
    (v : P → ℝ) (nn : ∀ Y, 0 ≤ v Y) :
    (∑ j ∈ Icc z n, (u j-u (j+1)) * value B r v (D j)) ≤
      Real.exp 1 * ∑ Y, chance u z n D (r Y) (B Y).card * v Y := by
  simp only [value,chance,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun Y _ => sum_le_sum fun j hj => ?_
  by_cases a : r Y ∈ D j
  · obtain ⟨l,b⟩ := mem_Icc.mp (pre j hj a)
    have hi := (mem_Icc.mp hj).2
    obtain ⟨p,c⟩ := size Y l (b.trans hi)
    rw [ite_eq_left a,ite_eq_left a,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_part m l b hi p c) (nn Y)
  · simp [a]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
variable {r : P → ℕ} {m : P → ℝ} {A : P → P → Prop} {F : Finset P}
variable {z k : ℕ} {q : Trail P → ℝ}

lemma project (inc : StrictMono r) (e : Stage r m A F z q) (B : Finset P) (w : ℕ → ℝ) :
    ∑ s, q s * ∑ i ∈ pattern r B s, w i =
      full r m z (fun x => if x ∈ B then w (r x) else 0) := by
  rw [← e.cover]
  refine sum_congr rfl fun s _ => ?_
  by_cases a : q s = 0
  · simp [a]
  · rw [pattern_sum inc (e.route s a)]

lemma layer_mass (inc : StrictMono r) (e : Stage r m A F z q) (B : Finset P) (b : z ≤ k) :
    ∑ s, (if k ∈ pattern r B s then q s else 0) = ∑ x ∈ B, level r m k x := by
  have v := project inc e B (fun i => if k = i then 1 else 0)
  simp only [sum_ite_eq, mul_ite,mul_one,mul_zero] at v
  rw [v,full]
  rw [← univ_inter B,← sum_ite_mem]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : k = r x
  · have h := b.trans a.le
    simp [level,a,h]
  · simp [level,a,Ne.symm a]

lemma home_above (inc : StrictMono r) (e : Stage r m A F z q) (b : z ≤ k) :
    ∑ s, (if k ≤ r s.home then q s else 0) = ∑ x, level r m k x := by
  rw [← layer_mass inc e univ b]
  refine sum_congr rfl fun s _ => ?_
  by_cases a : q s = 0
  · simp [a]
  · rw [pattern,inter_univ,exact_ranks inc.monotone (e.route s a)]
    simp [b]

theorem home_exact (inc : StrictMono r) (e : Stage r m A F z q) (b : z ≤ k) :
    ∑ s, (if r s.home = k then q s else 0) =
      (∑ x, level r m k x) - ∑ x, level r m (k+1) x := by
  rw [← home_above inc e b,← home_above inc e (b.trans (Nat.le_succ _)),← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases lt_trichotomy (r s.home) k with a|a|a
  · simp [a.ne,a.not_ge,show ¬ k+1 ≤ r s.home by omega]
  · simp [a]
  · simp [a.ne',a.le,show k+1 ≤ r s.home from a]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]

def loadRank (r : P → ℕ) (m : P → ℝ) (k : ℕ) := ∑ x, level r m k x

structure Mixture (r : P → ℕ) (m : P → ℝ) (z n : ℕ) (F : Finset P)
    (I : Finset ℕ → Prop) (q : Trail P → ℝ) : Prop where
  nn : ∀ s, 0 ≤ q s
  valid : ∀ s, q s ≠ 0 → r s.home ∈ Icc z n ∧
    pattern r F s ⊆ Icc z (r s.home) ∧ I (pattern r F s)
  profile : ∀ k, z ≤ k → ∑ s, (if k ∈ pattern r F s then q s else 0) = ∑ x ∈ F, level r m k x
  group : ∀ k, z ≤ k → ∑ s, (if r s.home = k then q s else 0) =
    loadRank r m k - loadRank r m (k+1)

variable {r : P → ℕ} {m : P → ℝ} {A : P → P → Prop} {F : Finset P}
variable {z n : ℕ} {q : Trail P → ℝ} {I : Finset ℕ → Prop}

lemma mixture (inc : StrictMono r) (top : ∀ x, r x ≤ n)
    (a : Nested A) (ok : Allowed A r F I) (e : Stage r m A F z q) :
    Mixture r m z n F I q := by
  refine ⟨e.nn,?_,fun k b => layer_mass inc e F b,fun k b => home_exact inc e b⟩
  intro s b
  have h := e.route s b
  have low := h.rank.ge.trans (inc.monotone (h.high _ h.leaf))
  exact ⟨mem_Icc.mpr ⟨low,top _⟩,pattern_range inc.monotone h F,pattern_ok a ok h⟩

theorem decompose [DecidableRel A] (inc : StrictMono r) (top : ∀ x, r x ≤ n)
    (a : Nested A) (refl : ∀ x, A x x) (ok : Allowed A r F I)
    (nn : ∀ x, 0 ≤ m x) (le : z ≤ n)
    (d : ∀ k, z ≤ k → k < n → ∃ g, Drop r m k A g) :
    ∃ q, Mixture r m z n F I q := by
  obtain ⟨b,e⟩ := chain_cover F refl nn top le d
  exact ⟨b,mixture inc top a ok e⟩

omit [PartialOrder P] in
lemma grouped (e : Mixture r m z n F I q) (Pmax : ℕ → ℝ) :
    ∑ s, q s * Pmax (r s.home) =
      ∑ j ∈ Icc z n, (loadRank r m j-loadRank r m (j+1)) * Pmax j := by
  symm
  calc
    _ = ∑ j ∈ Icc z n, ∑ s, (if r s.home = j then q s * Pmax j else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← e.group j (mem_Icc.mp hj).1,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      by_cases b : q s = 0
      · simp [b]
      · simp [(e.valid s b).1]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {r : P → ℕ} {m : P → ℝ} {F : Finset P}
variable {n z : ℕ} {q : Trail P → ℝ} {I : Finset ℕ → Prop}

def MaxOn (z n : ℕ) (I : Finset ℕ → Prop) (w top : ℕ → ℝ) : Prop :=
  ∀ j ∈ Icc z n, ∀ D ⊆ Icc z j, I D → (∑ k ∈ D, w k) ≤ top j

theorem use_mixture (e : Mixture r m z n F I q) (w top : ℕ → ℝ) (limit : MaxOn z n I w top) :
    ∑ k ∈ Icc z n, (∑ x ∈ F, level r m k x) * w k ≤
      ∑ j ∈ Icc z n, (loadRank r m j-loadRank r m (j+1)) * top j := by
  rw [← grouped e top]
  calc
    _ = ∑ k ∈ Icc z n, ∑ s, if k ∈ pattern r F s then q s * w k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← e.profile k (mem_Icc.mp hk).1,sum_mul]
      simp only [ite_mul,zero_mul]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      by_cases v : q s = 0
      · simp [v]
      obtain ⟨j,sub,t⟩ := e.valid s v
      have b : pattern r F s ⊆ Icc z n :=
        fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (sub hi)).1,
          (mem_Icc.mp (sub hi)).2.trans (mem_Icc.mp j).2⟩
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr b,← mul_sum]
      exact mul_le_mul_of_nonneg_left (limit _ j _ sub t) (e.nn s)

variable [PartialOrder P] {A : P → P → Prop} [DecidableRel A]

theorem prefix_bound (inc : StrictMono r) (hi : ∀ x, r x ≤ n)
    (a : Nested A) (refl : ∀ x, A x x) (ok : Allowed A r F I)
    (nn : ∀ x, 0 ≤ m x) (le : z ≤ n)
    (d : ∀ k, z ≤ k → k < n → ∃ g, Drop r m k A g)
    (w top : ℕ → ℝ) (limit : MaxOn z n I w top) :
    ∑ k ∈ Icc z n, (∑ x ∈ F, level r m k x) * w k ≤
      ∑ j ∈ Icc z n, (loadRank r m j-loadRank r m (j+1)) * top j := by
  obtain ⟨_,e⟩ := decompose inc hi a refl ok nn le d
  exact use_mixture e w top limit
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P]
variable (r : P → ℕ) (μ : P → ℝ) (u : ℕ → ℝ)

def scaled (r : P → ℕ) (μ : P → ℝ) (u : ℕ → ℝ) (x : P) : ℝ := μ x * u (r x)

omit [Fintype P] [PartialOrder P] in
lemma scaled_level (k : ℕ) (x : P) :
    level r (scaled r μ u) k x = level r μ k x * u k := by
  unfold level scaled
  split
  · rename_i e
    rw [e]
  · rw [zero_mul]

structure Kernel (k : ℕ) (A : P → P → Prop) [DecidableRel A] (K : P → P → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ K x y
  down : ∀ x, r x = k+1 → ∀ y, K x y ≠ 0 → y < x ∧ r y = k
  keep : ∀ x, r x = k+1 → ∀ t, x ≤ t → A x t →
    u (k+1) ≤ u k * ∑ y, if A y t then K x y else 0
  balance : ∀ y, ∑ x, level r μ (k+1) x * K x y = level r μ k y

variable {r μ u} {k : ℕ} {K : P → P → ℝ} {A : P → P → Prop} [DecidableRel A]

theorem kernel_drop (a : 0 < u k) (b : 0 < u (k+1))
    (h : Kernel r μ u k A K) :
    Drop r (scaled r μ u) k A (fun x y => u k / u (k+1) * K x y) := by
  refine ⟨fun x y => mul_nonneg (div_nonneg a.le b.le) (h.nn _ _),?_,?_,?_⟩
  · intro x rx y py
    exact h.down x rx y (right_ne_zero_of_mul py)
  · intro x rx t xt atx
    have d := h.keep x rx t xt atx
    calc
      (1:ℝ) ≤ u k / u (k+1) * ∑ y, if A y t then K x y else 0 := by
        rw [div_mul_eq_mul_div,one_le_div b]
        exact d
      _ = _ := by simp only [mul_sum,mul_ite,mul_zero]
  · intro y
    rw [scaled_level,← h.balance,sum_mul]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    rw [scaled_level]
    field_simp

omit [PartialOrder P] in
lemma scale_load (r : P → ℕ) (μ : P → ℝ) (u : ℕ → ℝ) (k : ℕ) :
    loadRank r (scaled r μ u) k = loadRank r μ k * u k := by
  simp only [loadRank,scaled_level,sum_mul]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]
variable {r : P → ℕ} {μ : P → ℝ} {A : P → P → Prop} {u : ℕ → ℝ}
variable {F : Finset P} {n z : ℕ} {I : Finset ℕ → Prop}

omit [PartialOrder P] [DecidableEq P] in
lemma scale_unit (norm : ∀ j ∈ Icc z n, loadRank r μ j = 1)
    (last : u (n+1) = 0) {k : ℕ} (a : z ≤ k) (b : k ≤ n+1) :
    loadRank r (scaled r μ u) k = u k := by
  rw [scale_load]
  rcases b.eq_or_lt with e|e
  · simp [e,last]
  · rw [norm _ (mem_Icc.mpr ⟨a,Nat.le_of_lt_succ e⟩),one_mul]

theorem normalized [DecidableRel A] (inc : StrictMono r) (hi : ∀ x, r x ≤ n)
    (a : Nested A) (refl : ∀ x, A x x) (ok : Allowed A r F I)
    (nn : ∀ x, 0 ≤ μ x) (le : z ≤ n)
    (norm : ∀ j ∈ Icc z n, loadRank r μ j = 1)
    (pos : ∀ j, 0 ≤ u j) (pw : ∀ j ∈ Icc z n, 0 < u j) (last : u (n+1) = 0)
    (d : ∀ k, z ≤ k → k < n → ∃ K, Kernel r μ u k A K)
    (q top : ℕ → ℝ) (lim : MaxOn z n I (fun k => q k / u k) top) :
    ∑ k ∈ Icc z n, (∑ x ∈ F, level r μ k x) * q k ≤
      ∑ j ∈ Icc z n, (u j-u (j+1)) * top j := by
  have e (k) (b : z ≤ k) (c : k < n) : ∃ g, Drop r (scaled r μ u) k A g := by
    obtain ⟨K,h⟩ := d k b c
    exact ⟨_,kernel_drop (pw _ (mem_Icc.mpr ⟨b,c.le⟩))
      (pw _ (mem_Icc.mpr ⟨by omega,c⟩)) h⟩
  have v := prefix_bound (m := scaled r μ u) inc hi a refl ok
    (fun x => mul_nonneg (nn x) (pos (r x))) le e _ _ lim
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (v.trans (le_of_eq (sum_congr rfl ?_)))
  · intro k hk
    have p := pw k hk
    simp only [scaled_level,← sum_mul]
    field_simp
  · intro j hj
    obtain ⟨l,b⟩ := mem_Icc.mp hj
    rw [scale_unit norm last l (by omega),scale_unit norm last (k := j+1) (by omega) (by omega)]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P T : Type} [Fintype P]
variable {z n : ℕ} {u : ℕ → ℝ} {B : P → Finset T} {r : P → ℕ} {μ : P → ℝ}
variable {S : Finset ℕ}

def ticket (r : P → ℕ) (μ : P → ℝ) (z n : ℕ) (q : ℕ → ℝ) (Y : P) :=
  if r Y ∈ Icc z n then μ Y * q (r Y) else 0

omit [Fintype P] in
lemma ticket_sum (q : ℕ → ℝ) (Y : P) :
    (∑ k ∈ S, level r μ k Y * q k) = if r Y ∈ S then μ Y * q (r Y) else 0 := by
  simp only [level,ite_mul,zero_mul,sum_ite_eq]

omit [Fintype P] in
theorem reward (F : Finset P) (r : P → ℕ) (μ : P → ℝ) (z n : ℕ) (q : ℕ → ℝ) :
    (∑ Y ∈ F, ticket r μ z n q Y) =
      ∑ k ∈ Icc z n, (∑ Y ∈ F, level r μ k Y) * q k := by
  simp only [sum_mul]
  rw [sum_comm (s := Icc z n)]
  exact sum_congr rfl fun Y _ => (ticket_sum q Y).symm

lemma value_rank (q : ℕ → ℝ) (sub : S ⊆ Icc z n)
    (norm : ∀ k ∈ Icc z n, loadRank r μ k = 1)
    (sz : ∀ Y, r Y ∈ Icc z n → u (r Y) = 1/((B Y).card:ℝ)) :
    value B r (ticket r μ z n q) S = ∑ k ∈ S, q k/u k := by
  calc
    _ = ∑ Y, ∑ k ∈ S, level r μ k Y * (q k/u k) := by
      refine sum_congr rfl fun Y _ => ?_
      rw [ticket_sum (fun k => q k/u k)]
      by_cases y : r Y ∈ S
      · rw [ite_eq_left y,ite_eq_left y,ticket,ite_eq_left (sub y),sz Y (sub y)]
        rw [one_div,div_eq_mul_inv,inv_inv]
        ring
      · simp [y]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_mul,show (∑ Y, level r μ k Y) = 1 from norm k (sub hk),one_mul]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
def Estimate (u : ℕ → ℝ) (z n : ℕ) (q : ℕ → ℝ) (D : ℕ → Finset ℕ) :=
  ∑ j ∈ Icc z n, (u j-u (j+1)) * ∑ k ∈ D j, q k/u k

def objective {P : Type} (r : P → ℕ) (μ : P → ℝ) (z n : ℕ)
    (q : ℕ → ℝ) (F : Finset P) :=
  ∑ k ∈ Icc z n, (∑ X ∈ F, level r μ k X) * q k

structure Optimal (z n : ℕ) (I : Finset ℕ → Prop) (w : ℕ → ℝ) (D : ℕ → Finset ℕ) : Prop where
  pre : ∀ j ∈ Icc z n, D j ⊆ Icc z j
  ok : ∀ j ∈ Icc z n, I (D j)
  high : MaxOn z n I w (fun j => ∑ k ∈ D j, w k)

lemma best_patterns (z n : ℕ) {I : Finset ℕ → Prop} (empty : I ∅) (w : ℕ → ℝ) :
    ∃ D, Optimal z n I w D := by
  classical
  let valid (j : ℕ) := (Icc z j).powerset.filter I
  have ne (j : ℕ) : (valid j).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  choose D mem high using fun j =>
    (valid j).exists_max_image (fun S => ∑ k ∈ S, w k) (ne j)
  exact ⟨D,fun j _ => mem_powerset.mp (mem_filter.mp (mem j)).1,
    fun j _ => (mem_filter.mp (mem j)).2,fun j _ S sub ok =>
      high j S (mem_filter.mpr ⟨mem_powerset.mpr sub,ok⟩)⟩

variable {P T : Type} [Fintype P] [PartialOrder P] [DecidableEq P] [Fintype T] [DecidableEq T]
variable {z n : ℕ} {B : P → Finset T} {r : P → ℕ} {μ : P → ℝ} {u : ℕ → ℝ}
variable {D : ℕ → Finset ℕ} {I : Finset ℕ → Prop}

theorem lower_bound (q : ℕ → ℝ) (pos : ∀ k ∈ Icc z n, 0 ≤ q k)
    (m : Decay z n u) (mono : Monotone B) (her : ClosedUnder I)
    (norm : ∀ k ∈ Icc z n, loadRank r μ k = 1) (nn : ∀ Y, 0 ≤ μ Y)
    (size : ∀ Y, r Y ∈ Icc z n → 1 ≤ (B Y).card ∧ u (r Y) = 1/((B Y).card:ℝ))
    (pre : ∀ j ∈ Icc z n, D j ⊆ Icc z j) (ok : ∀ j ∈ Icc z n, I (D j)) :
    ∃ F, Markable B r F I ∧ Estimate u z n q D ≤ Real.exp 1 * objective r μ z n q F := by
  let v := ticket r μ z n q
  obtain ⟨F,legal,w⟩ := realize m mono her r ok v
  have plus (Y : P) : 0 ≤ v Y := by
    unfold v ticket
    split
    · rename_i h
      exact mul_nonneg (nn _) (pos _ h)
    · exact le_rfl
  have low (Y) (a : z ≤ r Y) (b : r Y ≤ n) :=
    And.intro (size Y (mem_Icc.mpr ⟨a,b⟩)).1 (size Y (mem_Icc.mpr ⟨a,b⟩)).2.le
  have e := value_sum m r low pre v plus
  have h := e.trans (mul_le_mul_of_nonneg_left w (Real.exp_pos _).le)
  refine ⟨F,legal,?_⟩
  unfold v at h
  rw [reward] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro j hj
  have sub : D j ⊆ Icc z n := fun i hi =>
    let a := mem_Icc.mp (pre j hj hi)
    mem_Icc.mpr ⟨a.1,a.2.trans (mem_Icc.mp hj).2⟩
  rw [value_rank q sub norm (fun Y hy => (size Y hy).2)]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P T : Type} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableEq T]

structure Step (r : P → ℕ) (μ : P → ℝ) (u : ℕ → ℝ)
    (B : P → Finset T) (k : ℕ) (K : P → P → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ K x y
  down : ∀ x, r x = k+1 → ∀ y, K x y ≠ 0 → y < x ∧ r y = k
  unit : ∀ x, r x = k+1 → ∑ y, K x y = 1
  keep : ∀ x, r x = k+1 → ∀ t ∈ B x, u (k+1) ≤ u k * ∑ y, if t ∈ B y then K x y else 0
  balance : ∀ y, ∑ x, level r μ (k+1) x * K x y = level r μ k y

structure Regular (r : P → ℕ) (μ : P → ℝ) (u : ℕ → ℝ)
    (B : P → Finset T) (z n : ℕ) : Prop where
  inc : StrictMono r
  hi : ∀ x, r x ≤ n
  nn : ∀ x, 0 ≤ μ x
  norm : ∀ k ∈ Icc z n, loadRank r μ k = 1
  decay : Decay z n u
  pos : ∀ k, 0 ≤ u k
  positive : ∀ k ∈ Icc z n, 0 < u k
  mono : Monotone B
  size : ∀ Y, r Y ∈ Icc z n → 1 ≤ (B Y).card ∧ u (r Y) = 1/((B Y).card:ℝ)
  step : ∀ k, z ≤ k → k < n → ∃ K, Step r μ u B k K

variable {z n : ℕ} {B : P → Finset T} {r : P → ℕ} {μ : P → ℝ} {u : ℕ → ℝ}
variable {D : ℕ → Finset ℕ} {I : Finset ℕ → Prop} {F : Finset P}

theorem upper_bound (reg : Regular r μ u B z n) (q : ℕ → ℝ)
    (empty : I ∅) (lim : Optimal z n I (fun k => q k / u k) D)
    (f : Markable B r F I) :
    objective r μ z n q F ≤ Estimate u z n q D := by
  classical
  choose t tag law using fun y : ↥F => f y.val y.property
  let A (x y : P) := ∀ h : y ∈ F, t ⟨y,h⟩ ∈ B x
  have keep : Nested A := by
    intro x y v h _ e p
    exact reg.mono h (e p)
  have refl (x) : A x x := fun h => tag ⟨x,h⟩
  have ok : Allowed A r F I := ⟨empty,fun y hy C sub l e =>
    law ⟨y,hy⟩ C sub l (fun x hx => ⟨(e x hx).1,(e x hx).2 hy⟩)⟩
  have d (k) (a : z ≤ k) (b : k < n) : ∃ K, Kernel r μ u k A K := by
    obtain ⟨K,v⟩ := reg.step k a b
    refine ⟨K,v.nn,v.down,?_,v.balance⟩
    intro x hx y _ h
    by_cases hy : y ∈ F
    · simpa [A,hy] using v.keep x hx (t ⟨y,hy⟩) (h hy)
    · simp only [show ∀ a, A a y from fun a h => (hy h).elim,ite_true,v.unit x hx,mul_one]
      exact reg.decay.fall k (k+1) a (Nat.le_succ _) (by omega)
  exact normalized reg.inc reg.hi keep refl ok reg.nn reg.decay.low reg.norm
    reg.pos reg.positive reg.decay.last d q _ lim.high
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P T : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
variable [Fintype T] [DecidableEq T]
variable {z n : ℕ} {B : P → Finset T} {r : P → ℕ} {μ : P → ℝ} {u : ℕ → ℝ}
variable {I : Finset ℕ → Prop} {D : ℕ → Finset ℕ}

def Quality (B : P → Finset T) (r : P → ℕ) (μ : P → ℝ) (z n : ℕ)
    (I : Finset ℕ → Prop) (q : ℕ → ℝ) (Q : ℝ) : Prop :=
  (∀ F, Markable B r F I → objective r μ z n q F ≤ Q) ∧
  (∃ F, Markable B r F I ∧ Q / Real.exp 1 ≤ objective r μ z n q F)

theorem two_sided (reg : Regular r μ u B z n) (q : ℕ → ℝ)
    (nn : ∀ k ∈ Icc z n, 0 ≤ q k) (empty : I ∅) (her : ClosedUnder I)
    (p : Optimal z n I (fun k => q k / u k) D) :
    Quality B r μ z n I q (Estimate u z n q D) := by
  refine ⟨fun _ => upper_bound reg q empty p,?_⟩
  obtain ⟨F,a,b⟩ := lower_bound q nn reg.decay reg.mono her reg.norm reg.nn reg.size p.pre p.ok
  rw [mul_comm] at b
  exact ⟨F,a,(div_le_iff₀ (Real.exp_pos 1)).mpr b⟩

theorem approximate (reg : Regular r μ u B z n) (q : ℕ → ℝ)
    (nn : ∀ k ∈ Icc z n, 0 ≤ q k) (empty : I ∅) (her : ClosedUnder I) :
    ∃ D, Optimal z n I (fun k => q k / u k) D ∧
      Quality B r μ z n I q (Estimate u z n q D) := by
  obtain ⟨D,p⟩ := best_patterns z n empty (fun k => q k/u k)
  exact ⟨D,p,two_sided reg q nn empty her p⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {P : Type} [PartialOrder P]

def Height (S : Finset P) (d : ℕ) : Prop :=
  ∀ C ⊆ S, Line C → C.card ≤ d

lemma longest (S : Finset P) :
    ∃ C ⊆ S, Line C ∧ Height S C.card := by
  classical
  obtain ⟨C,hC,hm⟩ := (S.powerset.filter Line).exists_max_image Finset.card
    ⟨∅, by simp [Line]⟩
  obtain ⟨sub,h⟩ := mem_filter.mp hC
  exact ⟨C,mem_powerset.mp sub,h,
    fun D hD l => hm D (mem_filter.mpr ⟨mem_powerset.mpr hD,l⟩)⟩

lemma heights (S : Finset P) {d : ℕ} (ht : Height S d) :
    ∃ t : P → ℕ, (∀ a ∈ S, t a ∈ Icc 1 d) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → t a < t b) := by
  classical
  let seg (a : P) := S.filter (· ≤ a)
  choose C sub line top using fun a => longest (seg a)
  refine ⟨fun a => (C a).card,?_,?_⟩
  · intro a ha
    rw [mem_Icc]
    have l : Line ({a} : Finset P) := by simp [Line]
    have s : ({a} : Finset P) ⊆ seg a := by simp [seg,ha]
    exact ⟨by simpa only [card_singleton] using top a {a} s l,
      ht _ ((sub a).trans (filter_subset _ _)) (line a)⟩
  · intro a _ b hb e
    have bound : ∀ x ∈ C a, x < b := fun x hx =>
      lt_of_le_of_lt (mem_filter.mp (sub a hx)).2 e
    have s : insert b (C a) ⊆ seg b := by
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact mem_filter.mpr ⟨hb,le_rfl⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (sub a m)).1,(bound x m).le⟩
    have l : Line (insert b (C a)) := by
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|m <;> rcases mem_insert.mp hy with rfl|k
      · exact Or.inl le_rfl
      · exact Or.inr (bound _ k).le
      · exact Or.inl (bound _ m).le
      · exact line a _ m _ k
    have k := top b _ s l
    rw [card_insert_of_notMem (fun h => (bound b h).false)] at k
    exact k

theorem by_height (S : Finset P) (w : P → ℝ) {d : ℕ} (ht : Height S d)
    (bound : ∀ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b) → ∑ a ∈ A, w a ≤ 1) :
    ∑ a ∈ S, w a ≤ d := by
  obtain ⟨t,tag,inc⟩ := heights S ht
  rw [← sum_fiberwise_of_maps_to tag w]
  have e : # (Icc 1 d) = d := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _j ∈ Icc 1 d, (1:ℝ) := by
      refine sum_le_sum fun j _ => bound _ (filter_subset _ _) ?_
      intro a ha b hb le
      obtain ⟨fa,ta⟩ := mem_filter.mp ha
      obtain ⟨fb,tb⟩ := mem_filter.mp hb
      by_contra ne
      exact (inc a fa b fb (lt_of_le_of_ne le ne)).ne (ta.trans tb.symm)
    _ = _ := by simp [e]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section

def Lym : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b) →
    ∑ a ∈ F, (1:ℝ) / (n.choose a.card:ℝ) ≤ 1

variable {V : Type} [DecidableEq V]

def strip (A B X : Finset V) : Finset (Fin (B \ A).card) :=
  ((X \ A).subtype (· ∈ B \ A)).map
    (Fintype.equivFinOfCardEq (Fintype.card_coe (B \ A))).toEmbedding

lemma strip_card {A B X : Finset V} (a : A ⊆ X) (b : X ⊆ B) :
    (strip A B X).card = X.card - A.card := by
  have m : (X \ A).filter (· ∈ B \ A) = X \ A := by
    exact filter_true_of_mem (fun t ht =>
      mem_sdiff.mpr ⟨b (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩)
  rw [strip,card_map,card_subtype,m,card_sdiff_of_subset a]

lemma strip_sub {A B X Y : Finset V} (b : X ⊆ B) (a : A ⊆ Y)
    (e : strip A B X ⊆ strip A B Y) : X ⊆ Y := by
  unfold strip at e
  rw [map_subset_map] at e
  intro t ht
  by_cases h : t ∈ A
  · exact a h
  have p : t ∈ B \ A := mem_sdiff.mpr ⟨b ht,h⟩
  have v : (⟨t,p⟩ : ↥(B \ A)) ∈ (X \ A).subtype (· ∈ B \ A) :=
    mem_subtype.mpr (mem_sdiff.mpr ⟨ht,h⟩)
  exact (mem_sdiff.mp (mem_subtype.mp (e v))).1

def arc (a b k : ℕ) : ℝ := (1:ℝ) / ((b-a).choose (k-a):ℝ)

lemma arc_nonneg (a b k : ℕ) : 0 ≤ arc a b k := by unfold arc; positivity

theorem interval (lym : Lym) {A B : Finset V} {S : Finset (Finset V)} {d : ℕ}
    (s : ∀ X ∈ S, A ⊆ X ∧ X ⊆ B) (ht : Height S d) :
    ∑ X ∈ S, arc A.card B.card X.card ≤ d := by
  apply by_height S (fun X => arc A.card B.card X.card) ht
  intro F sub anti
  have r (X) (hx : X ∈ F) := s X (sub hx)
  have pair (X) (hx : X ∈ F) (Y) (hy : Y ∈ F)
      (le : strip A B X ⊆ strip A B Y) : X = Y :=
    anti _ hx _ hy (strip_sub (r _ hx).2 (r _ hy).1 le)
  have i : Set.InjOn (strip A B) (↑F) :=
    fun X hx Y hy e => pair X hx Y hy (subset_of_eq e)
  have b := lym (B \ A).card (F.image (strip A B)) (by
    intro x hx y hy e
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    exact congrArg _ (pair X hX Y hY e))
  rw [sum_image i] at b
  refine le_trans (le_of_eq (sum_congr rfl ?_)) b
  intro X hx
  obtain ⟨ax,xb⟩ := r _ hx
  rw [strip_card ax xb,card_sdiff_of_subset (ax.trans xb)]
  rfl
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def slice (A B : Finset V) (k : ℕ) : Finset (Finset V) :=
  (B.powersetCard k).filter (A ⊆ ·)

@[simp] lemma mem_slice {A B X : Finset V} {k : ℕ} :
    X ∈ slice A B k ↔ A ⊆ X ∧ X ⊆ B ∧ X.card = k := by
  simp only [slice,mem_filter,mem_powersetCard]
  tauto

lemma count_slice {A B : Finset V} {k : ℕ} (ab : A ⊆ B) (lo : A.card ≤ k) :
    (slice A B k).card = (B.card-A.card).choose (k-A.card) := by
  let D := (B \ A).powersetCard (k-A.card)
  let f (X : Finset V) := X ∪ A
  have dis (X) (hx : X ∈ D) : Disjoint X A :=
    Disjoint.mono_left (mem_powersetCard.mp hx).1 sdiff_disjoint
  have i : Set.InjOn f (↑D) := by
    intro X hx Y hy e
    have v := congrArg (fun s => s \ A) e
    change (X ∪ A) \ A = (Y ∪ A) \ A at v
    rwa [union_sdiff_cancel_right (dis _ hx),union_sdiff_cancel_right (dis _ hy)] at v
  have eq : slice A B k = D.image f := by
    ext X
    rw [mem_slice,mem_image]
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨X \ A,mem_powersetCard.mpr ⟨fun t ht =>
        mem_sdiff.mpr ⟨b (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩,
        by rw [card_sdiff_of_subset a,e]⟩,sdiff_union_of_subset a⟩
    · rintro ⟨Y,hY,rfl⟩
      obtain ⟨s,t⟩ := mem_powersetCard.mp hY
      exact ⟨subset_union_right,union_subset (s.trans sdiff_subset) ab,
        by unfold f; rw [card_union_of_disjoint (dis Y hY),t,Nat.sub_add_cancel lo]⟩
  rw [eq,card_image_of_injOn i]
  unfold D
  rw [card_powersetCard,card_sdiff_of_subset ab]

def band (A B : Finset V) (L : Finset ℕ) : Finset (Finset V) :=
  B.powerset.filter (fun X => A ⊆ X ∧ X.card ∈ L)

@[simp] lemma mem_band {A B X : Finset V} {L : Finset ℕ} :
    X ∈ band A B L ↔ A ⊆ X ∧ X ⊆ B ∧ X.card ∈ L := by
  simp only [band,mem_filter,mem_powerset]
  tauto

lemma band_total {A B : Finset V} {L : Finset ℕ} (ab : A ⊆ B)
    (r : ∀ k ∈ L, A.card ≤ k ∧ k ≤ B.card) :
    ∑ X ∈ band A B L, arc A.card B.card X.card = L.card := by
  have t : ∀ X ∈ band A B L, X.card ∈ L := fun X h => (mem_band.mp h).2.2
  rw [← sum_fiberwise_of_maps_to t (fun X => arc A.card B.card X.card)]
  have one (k) (hk : k ∈ L) :
      ∑ X ∈ (band A B L).filter (fun X => X.card = k), arc A.card B.card X.card = 1 := by
    have e : (band A B L).filter (fun X => X.card = k) = slice A B k := by
      ext X
      rw [mem_filter,mem_band,mem_slice]
      constructor
      · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.1,by rwa [h.2.2]⟩,h.2.2⟩
    have p : (0:ℝ) < ↑((B.card-A.card).choose (k-A.card)) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right (r k hk).2 _))
    rw [e]
    calc
      _ = ∑ _X ∈ slice A B k, arc A.card B.card k :=
        sum_congr rfl fun X hx => by rw [(mem_slice.mp hx).2.2]
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,count_slice ab (r k hk).1,arc]
        field_simp
  rw [sum_congr rfl one]
  simp
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable (T : Finset V → Finset V)

def Inside (X Y : Finset V) : Prop := T Y ⊆ X

instance decideInside : DecidableRel (Inside T) := fun X Y =>
  inferInstanceAs (Decidable (T Y ⊆ X))

omit [DecidableEq V] in
lemma nested : Nested (Inside T) := fun _ _ _ a _ b => Subset.trans b a

variable (q : Finset V → V → ℝ)

def edge (X Y : Finset V) := ∑ i ∈ Y, if Y.erase i = X then q Y i else 0

lemma increasing {X Y : Finset V} (h : edge q X Y ≠ 0) : X < Y := by
  by_contra n
  refine h (sum_eq_zero fun i hi => ?_)
  rw [ite_eq_right (show Y.erase i ≠ X from fun e => n (by rw [← e];exact erase_ssubset hi))]

lemma edge_nn (h : ∀ Y i, i ∈ Y → 0 ≤ q Y i) (X Y : Finset V) :
    0 ≤ edge q X Y := sum_nonneg fun i hi => ite_nonneg (h Y i hi) le_rfl

lemma erase_fiber (X Y : Finset V) (i : V) :
    (if i ∈ Y then (if Y.erase i = X then q Y i else 0) else 0) =
      if i ∈ X then 0 else if Y = insert i X then q Y i else 0 := by
  by_cases hy : i ∈ Y
  · rw [ite_eq_left hy]
    by_cases e : Y.erase i = X
    · subst X
      simp [hy]
    · have ne : Y ≠ insert i X ∨ i ∈ X := by
        by_contra! b
        apply e
        rw [b.1,erase_insert b.2]
      rcases ne with n|h
      · simp [e,n]
      · simp [e,h]
  · have ne : Y ≠ insert i X := fun e => hy (by rw [e]; simp)
    simp [hy,ne]

variable [Fintype V]

lemma outgoing (X : Finset V) :
    (∑ Y, edge q X Y) = ∑ i, if i ∈ X then 0 else q (insert i X) i := by
  have e (Y : Finset V) : edge q X Y =
      ∑ i, if i ∈ X then 0 else if Y = insert i X then q Y i else 0 := by
    simp only [← erase_fiber q,sum_ite_mem,univ_inter,edge]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ X <;> simp [h]

lemma incoming (Y Z : Finset V) :
    (∑ X, if Inside T X Z then edge q X Y else 0) =
      ∑ i ∈ Y, if Inside T (Y.erase i) Z then q Y i else 0 := by
  rw [← sum_filter]
  unfold edge
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

lemma accepted {Y Z : Finset V} (h : Inside T Y Z) :
    (∑ X, if Inside T X Z then edge q X Y else 0) =
      ∑ i ∈ Y \ T Z, q Y i := by
  rw [incoming]
  have k (i) : Inside T (Y.erase i) Z ↔ i ∉ T Z := by
    refine ⟨fun b hi => notMem_erase _ _ (b hi),fun n j hj => ?_⟩
    exact mem_erase.mpr ⟨fun e => n (e ▸ hj),h hj⟩
  have e : Y.filter (fun i => i ∉ T Z) = Y \ T Z := by ext; simp
  simp only [k,← sum_filter,e]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def late (T : Finset V → Finset V) (F : Finset (Finset V)) (R : Finset ℕ) (X : Finset V) :=
  F.filter (fun Y => T Y ⊆ X ∧ X ⊆ Y ∧ Y.card ∈ R)

def holes (F : Finset (Finset V)) (L : Finset ℕ) (X : Finset V) :=
  (band ∅ X L).filter (· ∉ F)

variable {T : Finset V → Finset V} {F : Finset (Finset V)}
variable {R L : Finset ℕ} {X Y Z : Finset V} {C : Finset (Finset V)} {h : ℕ}

@[simp] lemma mem_late :
    Y ∈ late T F R X ↔ Y ∈ F ∧ T Y ⊆ X ∧ X ⊆ Y ∧ Y.card ∈ R := mem_filter

@[simp] lemma mem_holes :
    Y ∈ holes F L X ↔ Y ⊆ X ∧ Y.card ∈ L ∧ Y ∉ F := by
  simp only [holes,mem_filter,mem_band,empty_subset,true_and]
  tauto

lemma bridge (lim : Limited (Inside T) F h)
    (lo : ∀ i ∈ L, i < X.card) (s : C ⊆ late T F R X) (l : Line C)
    (p : Z ∈ C) (q : ∀ Y ∈ C, Y ≤ Z)
    (D : Finset (Finset V)) (d : D ⊆ (band (T Z) X L).filter (· ∈ F)) (a : Line D) :
    D.card + C.card ≤ h := by
  have cd (U) (hu : U ∈ D) : T Z ⊆ U ∧ U ⊆ X ∧ U.card ∈ L :=
    mem_band.mp (mem_filter.mp (d hu)).1
  have up (Y) (hy : Y ∈ C) : X ⊆ Y := (mem_late.mp (s hy)).2.2.1
  have diff : Disjoint D C := by
    apply disjoint_left.mpr
    intro U hd hc
    exact (lo _ (cd U hd).2.2).not_ge (card_le_card (up U hc))
  rw [← card_union_of_disjoint diff]
  have sub : D ∪ C ⊆ F := union_subset
    (fun _ hu => (mem_filter.mp (d hu)).2) (fun _ hu => (mem_late.mp (s hu)).1)
  apply lim Z (mem_late.mp (s p)).1 _ sub
  · intro u hu v hv
    rcases mem_union.mp hu with m|m <;> rcases mem_union.mp hv with t|t
    · exact a u m v t
    · exact Or.inl ((cd u m).2.1.trans (up v t))
    · exact Or.inr ((cd v t).2.1.trans (up u m))
    · exact l u m v t
  · intro u hu
    rcases mem_union.mp hu with m|m
    · exact ⟨(cd u m).2.1.trans (up _ p),(cd u m).1⟩
    · exact ⟨q _ m,((mem_late.mp (s p)).2.1).trans (up _ m)⟩

lemma bridge_bound (lim : Limited (Inside T) F h)
    (lo : ∀ i ∈ L, i < X.card) (s : C ⊆ late T F R X) (l : Line C)
    (p : Z ∈ C) (q : ∀ Y ∈ C, Y ≤ Z) :
    C.card ≤ h ∧ Height ((band (T Z) X L).filter (· ∈ F)) (h-C.card) := by
  have b := bridge lim lo s l p q
  have e := b ∅ (empty_subset _) (by simp [Line])
  rw [card_empty,zero_add] at e
  exact ⟨e,fun D hd dl => Nat.le_sub_of_add_le (b D hd dl)⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable {T : Finset V → Finset V} {F : Finset (Finset V)}
variable {R L : Finset ℕ} {X Z : Finset V} {z : ℕ}

lemma lower_loss (lym : Lym)
    (lim : Limited (Inside T) F (L.card+1))
    (lo : ∀ i ∈ L, z ≤ i ∧ i < X.card)
    {C : Finset (Finset V)} (s : C ⊆ late T F R X) (l : Line C)
    (p : Z ∈ C) (q : ∀ Y ∈ C, Y ≤ Z) (tags : (T Z).card = z) :
    (C.card:ℝ) ≤ 1 + ∑ U ∈ holes F L X, arc z X.card U.card := by
  have sub := (mem_late.mp (s p)).2.1
  obtain ⟨ch,ht⟩ := bridge_bound lim (fun i hi => (lo i hi).2) s l p q
  have lost := interval lym (A := T Z) (B := X) (fun U hu =>
    let v := mem_band.mp (mem_filter.mp hu).1
    ⟨v.1,v.2.1⟩) ht
  have all := band_total (L := L) sub (fun i hi => by
    rw [tags]
    exact ⟨(lo i hi).1,(lo i hi).2.le⟩)
  rw [tags] at lost all
  rw [← sum_filter_add_sum_filter_not _ (· ∈ F)] at all
  have sel : ((band (T Z) X L).filter (· ∉ F)) ⊆ holes F L X := by
    intro U hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    obtain ⟨_,e,f⟩ := mem_band.mp a
    exact mem_holes.mpr ⟨e,f,b⟩
  have g := sum_le_sum_of_subset_of_nonneg sel
    (fun U _ _ => arc_nonneg z X.card U.card)
  rw [Nat.cast_sub ch,Nat.cast_add,Nat.cast_one] at lost
  linarith only [lost,all,g]

theorem pivot [Fintype V] (lym : Lym)
    (lim : Limited (Inside T) F (L.card+1))
    (lo : ∀ i ∈ L, z ≤ i ∧ i < X.card)
    (tags : ∀ Y ∈ F, Y.card ∈ R → (T Y).card = z) :
    ∑ Y ∈ late T F R X, arc X.card (Fintype.card V) Y.card ≤
      1 + ∑ U ∈ holes F L X, arc z X.card U.card := by
  obtain ⟨C,s,l,ht⟩ := longest (late T F R X)
  have b := interval lym (A := X) (B := univ) (fun Y hy =>
    ⟨(mem_late.mp hy).2.2.1,subset_univ _⟩) ht
  rw [card_univ] at b
  apply b.trans
  rcases C.eq_empty_or_nonempty with he|ne
  · rw [he,card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (sum_nonneg (fun U _ => arc_nonneg _ _ _))
  obtain ⟨Z,p,q⟩ := line_top C l ne
  obtain ⟨f,_,_,r⟩ := mem_late.mp (s p)
  exact lower_loss lym lim lo s l p q (tags Z f r)
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
def units (n z j : ℕ) : ℝ := ↑(n.choose j * j.choose z)

def toll (z j : ℕ) : ℝ := 1 / (j.choose z:ℝ)

def rate (n z j : ℕ) : ℝ := 1 / units n z j

lemma rate_nn (n z j : ℕ) : 0 ≤ rate n z j := by unfold rate units; positivity
lemma toll_nn (z j : ℕ) : 0 ≤ toll z j := by unfold toll; positivity

variable {n z j k : ℕ}

lemma units_pos (a : z ≤ j) (b : j ≤ n) : 0 < units n z j := by
  exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos b) (Nat.choose_pos a))

lemma units_step (a : z ≤ j) (b : j ≤ k) (n : ℕ) :
    units n z k * ↑((k-z).choose (j-z)) =
      units n z j * ↑((n-j).choose (k-j)) := by
  have e : n.choose k * k.choose z * (k-z).choose (j-z) =
      n.choose j * j.choose z * (n-j).choose (k-j) := by
    rw [Nat.choose_mul (a.trans b),Nat.choose_mul (n := n) a,
      mul_assoc,Nat.choose_mul (Nat.sub_le_sub_right b z),
      show n-z-(j-z) = n-j by omega,show k-z-(j-z) = k-j by omega,mul_assoc]
  unfold units
  exact_mod_cast e

lemma late_factor (a : z ≤ j) (b : j ≤ k) (c : k ≤ n) :
    (↑((k-z).choose (j-z)):ℝ) * arc j n k = units n z j * rate n z k := by
  have h := units_pos (a.trans b) c
  have v : (0:ℝ) < ↑((n-j).choose (k-j)) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right c _))
  unfold arc rate
  field_simp
  linarith only [units_step a b n]

lemma early_factor (a : z ≤ k) (b : k ≤ j) (c : j ≤ n) :
    (↑((n-k).choose (j-k)):ℝ) * arc z j k = units n z j * rate n z k := by
  have h := units_pos a (b.trans c)
  have v : (0:ℝ) < ↑((j-z).choose (k-z)) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right b _))
  unfold arc rate
  field_simp
  linarith only [units_step a b n]

lemma units_toll (a : z ≤ j) (n : ℕ) : units n z j * toll z j = n.choose j := by
  have h : (0:ℝ) < ↑(j.choose z) := Nat.cast_pos.mpr (Nat.choose_pos a)
  rw [units,toll,Nat.cast_mul]
  field_simp

lemma rate_full (a : z ≤ j) (b : j ≤ n) : (n.choose j:ℝ) * rate n z j = toll z j := by
  rw [rate,← units_toll a n]
  have h := units_pos a b
  field_simp
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section

theorem reverse_incidence {P Q : Type} [DecidableEq P]
    (A : Finset P) (B : Finset Q) (U : P → Finset Q) (W : Q → Finset P) (w : Q → ℝ)
    (e : ∀ x ∈ A, U x = B.filter (fun y => x ∈ W y))
    (r : ∀ y ∈ B, W y ⊆ A) :
    ∑ x ∈ A, ∑ y ∈ U x, w y = ∑ y ∈ B, (W y).card * w y := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if x ∈ W y then w y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [e x hx,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have f : A.filter (· ∈ W y) = W y := by
        ext x
        exact mem_filter.trans (and_iff_right_of_imp (show x ∈ W y → x ∈ A from fun m => r y hy m))
      rw [← sum_filter,f,sum_const,nsmul_eq_mul]

variable {V : Type} [DecidableEq V]

def bloc (F : Finset (Finset V)) (R : Finset ℕ) :=
  F.filter (fun Y => Y.card ∈ R)

omit [DecidableEq V] in
@[simp] lemma mem_bloc {Y : Finset V} {F : Finset (Finset V)} {R : Finset ℕ} :
    Y ∈ bloc F R ↔ Y ∈ F ∧ Y.card ∈ R := mem_filter

variable [Fintype V] {z j : ℕ} {R L : Finset ℕ}
variable (T : Finset V → Finset V) (F : Finset (Finset V))

def total (F : Finset (Finset V)) (z : ℕ) (R : Finset ℕ) : ℝ :=
  ∑ Y ∈ bloc F R, rate (Fintype.card V) z Y.card

lemma slice_sub (A B : Finset V) (j : ℕ) :
    slice A B j ⊆ powersetCard j (univ : Finset V) :=
  fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_slice.mp h).2.2⟩

theorem sum_late (lo : z ≤ j) (hi : ∀ k ∈ R, j ≤ k)
    (tags : ∀ Y ∈ F, Y.card ∈ R → T Y ⊆ Y ∧ (T Y).card = z) :
    (∑ X ∈ powersetCard j (univ : Finset V),
      ∑ Y ∈ late T F R X, arc j (Fintype.card V) Y.card) =
    units (Fintype.card V) z j * total F z R := by
  have e (X) (hx : X ∈ powersetCard j (univ : Finset V)) :
      late T F R X = (bloc F R).filter (fun Y => X ∈ slice (T Y) Y j) := by
    ext Y
    rw [mem_late,mem_filter,mem_bloc,mem_slice,(mem_powersetCard.mp hx).2]
    tauto
  rw [reverse_incidence _ _ _ (fun Y => slice (T Y) Y j) _ e
    (fun Y _ => slice_sub (T Y) Y j),total,mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  obtain ⟨f,m⟩ := mem_bloc.mp hy
  obtain ⟨s,t⟩ := tags _ f m
  have c : Y.card ≤ Fintype.card V := card_le_univ _
  rw [count_slice s (t.le.trans lo),t]
  exact late_factor lo (hi _ m) c

theorem sum_holes (b : j ≤ Fintype.card V) (lo : ∀ k ∈ L, z ≤ k ∧ k < j) :
    (∑ X ∈ powersetCard j (univ : Finset V),
      ∑ Y ∈ holes F L X, arc z j Y.card) =
    units (Fintype.card V) z j * total (univ \ F) z L := by
  have e (X) (hx : X ∈ powersetCard j (univ : Finset V)) :
      holes F L X = (bloc (univ \ F) L).filter (fun Y => X ∈ slice Y univ j) := by
    ext Y
    rw [mem_holes,mem_filter,mem_bloc,mem_sdiff,mem_slice,(mem_powersetCard.mp hx).2]
    simp only [mem_univ,true_and,subset_univ,and_true]
    tauto
  rw [reverse_incidence _ _ _ (fun Y => slice Y univ j) _ e
    (fun Y _ => slice_sub Y univ j),total,mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  obtain ⟨a,v⟩ := lo Y.card (mem_bloc.mp hy).2
  rw [count_slice (subset_univ _) v.le,card_univ]
  exact early_factor a v.le b
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
variable (F : Finset (Finset V)) {z : ℕ} {L R : Finset ℕ}

def bill (z : ℕ) (L : Finset ℕ) := ∑ k ∈ L, toll z k

lemma total_add (d : Disjoint L R) :
    total F z (L ∪ R) = total F z L + total F z R := by
  have e : bloc F (L ∪ R) = bloc F L ∪ bloc F R := by
    ext Y
    rw [mem_bloc,mem_union,mem_union,mem_bloc,mem_bloc]
    tauto
  have v : Disjoint (bloc F L) (bloc F R) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp d (mem_bloc.mp a).2 (mem_bloc.mp b).2
  unfold total
  rw [e,sum_union v]

omit [DecidableEq V] in
lemma total_eq (r : ∀ i ∈ L, z ≤ i ∧ i ≤ Fintype.card V) :
    total (univ : Finset (Finset V)) z L = bill z L := by
  have t : ∀ X ∈ bloc (univ : Finset (Finset V)) L, X.card ∈ L :=
    fun X h => (mem_bloc.mp h).2
  rw [total,bill,← sum_fiberwise_of_maps_to t (fun X => rate (Fintype.card V) z X.card)]
  refine sum_congr rfl fun k hk => ?_
  have e : (bloc (univ : Finset (Finset V)) L).filter (fun X => X.card = k) =
      powersetCard k (univ : Finset V) := by
    ext X
    rw [mem_filter,mem_bloc,mem_powersetCard]
    simp only [mem_univ,subset_univ,true_and]
    exact and_iff_right_of_imp (fun eq => by rwa [eq])
  rw [e]
  calc
    _ = ∑ _X ∈ powersetCard k (univ : Finset V), rate (Fintype.card V) z k :=
      sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
      exact rate_full (r k hk).1 (r k hk).2

lemma total_compl (r : ∀ i ∈ L, z ≤ i ∧ i ≤ Fintype.card V) :
    total F z L + total (univ \ F) z L = bill z L := by
  rw [← total_eq r]
  have e : bloc F L ∪ bloc (univ \ F) L = bloc univ L := by
    ext Y
    simp only [mem_union,mem_bloc,mem_sdiff,mem_univ,true_and]
    tauto
  have d : Disjoint (bloc F L) (bloc (univ \ F) L) := by
    apply disjoint_left.mpr
    intro Y h g
    exact (mem_sdiff.mp (mem_bloc.mp g).1).2 (mem_bloc.mp h).1
  unfold total
  rw [← sum_union d,e]

lemma total_le (r : ∀ i ∈ L, z ≤ i ∧ i ≤ Fintype.card V) :
    total F z L ≤ bill z L := by
  rw [← total_compl F r]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => rate_nn _ _ _)
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
variable (T : Finset V → Finset V) (F : Finset (Finset V))
variable {z j : ℕ} {L R : Finset ℕ}

theorem split_bound (lym : Lym) (lim : Limited (Inside T) F (L.card+1))
    (a : z ≤ j) (b : j ≤ Fintype.card V)
    (lo : ∀ k ∈ L, z ≤ k ∧ k < j) (hi : ∀ k ∈ R, j ≤ k)
    (tags : ∀ Y ∈ F, Y.card ∈ R → T Y ⊆ Y ∧ (T Y).card = z) :
    total F z (L ∪ R) ≤ bill z L + toll z j := by
  have point (X) (hx : X ∈ powersetCard j (univ : Finset V)) :
      ∑ Y ∈ late T F R X, arc j (Fintype.card V) Y.card ≤
      1 + ∑ U ∈ holes F L X, arc z j U.card := by
    have e := (mem_powersetCard.mp hx).2
    rw [← e]
    exact pivot lym lim (fun i hi => by rw [e]; exact lo i hi)
      (fun Y hy p => (tags Y hy p).2)
  have s := sum_le_sum point
  rw [sum_late T F a hi tags,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    card_powersetCard,card_univ,sum_holes F b lo,← units_toll a,
    ← mul_add] at s
  have v := le_of_mul_le_mul_left s (units_pos a b)
  have dis : Disjoint L R :=
    disjoint_left.mpr fun i m n => (lo i m).2.not_ge (hi i n)
  have k := total_compl F (z := z) (L := L)
    (fun i m => ⟨(lo i m).1,(lo i m).2.le.trans b⟩)
  rw [total_add F dis]
  linarith only [k,v]

lemma pivot_exists {S : Finset ℕ} {m : ℕ} (h : m < S.card) :
    ∃ j ∈ S, (S.filter (· < j)).card = m := by
  induction m generalizing S with
  | zero =>
    have e := card_pos.mp h
    refine ⟨S.min' e,S.min'_mem e,card_eq_zero.mpr ?_⟩
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (mem_filter.mp hx).2.not_ge (S.min'_le _ (mem_filter.mp hx).1)
  | succ m ih =>
    have e : S.Nonempty := card_pos.mp (by omega)
    let v := S.min' e
    have hv : v ∈ S := S.min'_mem e
    obtain ⟨j,t,b⟩ := ih (S := S.erase v) (by rw [card_erase_of_mem hv]; omega)
    obtain ⟨ne,y⟩ := mem_erase.mp t
    have lt : v < j := lt_of_le_of_ne (S.min'_le _ y) (Ne.symm ne)
    have eq : S.filter (· < j) = insert v ((S.erase v).filter (· < j)) := by
      conv => lhs; rw [← insert_erase hv]
      rw [filter_insert,ite_eq_left lt]
    refine ⟨j,y,?_⟩
    rw [eq,card_insert_of_notMem (by simp),b]

def firstRanks (S : Finset ℕ) (h : ℕ) :=
  S.filter (fun k => (S.filter (· < k)).card < h)

lemma precede {S : Finset ℕ} {j : ℕ} (p : j ∈ S) :
    firstRanks S ((S.filter (· < j)).card+1) = insert j (S.filter (· < j)) := by
  ext k
  simp only [firstRanks,mem_filter,mem_insert]
  constructor
  · rintro ⟨a,b⟩
    rcases lt_trichotomy k j with m|m|m
    · exact Or.inr ⟨a,m⟩
    · exact Or.inl m
    · have sub : insert j (S.filter (· < j)) ⊆ S.filter (· < k) := by
        intro t ht
        rcases mem_insert.mp ht with rfl|n
        · exact mem_filter.mpr ⟨p,m⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp n).1,(mem_filter.mp n).2.trans m⟩
      have c := card_le_card sub
      rw [card_insert_of_notMem (by simp)] at c
      omega
  · rintro (rfl|⟨a,b⟩)
    · exact ⟨p,by omega⟩
    · refine ⟨a,Nat.lt_succ_of_le (card_le_card ?_)⟩
      exact fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.trans b⟩
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable (T : Finset V → Finset V) (F : Finset (Finset V)) {z h : ℕ}

lemma pad (tags : ∀ Y ∈ F, T Y ⊆ Y ∧ (T Y).card ≤ z) :
    ∃ W : Finset V → Finset V, (∀ Y, T Y ⊆ W Y) ∧
      (∀ Y ∈ F, z ≤ Y.card → W Y ⊆ Y ∧ (W Y).card = z) := by
  have e (Y : Finset V) : ∃ X, T Y ⊆ X ∧
      (Y ∈ F → z ≤ Y.card → X ⊆ Y ∧ X.card = z) := by
    by_cases p : Y ∈ F ∧ z ≤ Y.card
    · obtain ⟨a,b⟩ := tags Y p.1
      obtain ⟨D,sub,c⟩ := exists_subset_card_eq (show z - (T Y).card ≤ (Y \ T Y).card by
        rw [card_sdiff_of_subset a]; exact Nat.sub_le_sub_right p.2 _)
      have dis : Disjoint D (T Y) := Disjoint.mono_left sub sdiff_disjoint
      exact ⟨D ∪ T Y,subset_union_right,fun _ _ =>
        ⟨union_subset (sub.trans sdiff_subset) a,by rw [card_union_of_disjoint dis,c,Nat.sub_add_cancel b]⟩⟩
    · exact ⟨T Y,Subset.rfl,fun x y => (p ⟨x,y⟩).elim⟩
  choose W t u using e
  exact ⟨W,t,u⟩

lemma first_all {S : Finset ℕ} (m : S.card ≤ h) : firstRanks S h = S := by
  apply filter_true_of_mem
  intro k hk
  have sub : S.filter (· < k) ⊆ S.erase k :=
    fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne,(mem_filter.mp hi).1⟩
  have b := card_le_card sub
  have p := card_pos.mpr (show S.Nonempty from ⟨k,hk⟩)
  rw [card_erase_of_mem hk] at b
  omega

variable [Fintype V]

theorem selected (lym : Lym) (pos : 0 < h) (lim : Limited (Inside T) F h)
    (tags : ∀ Y ∈ F, T Y ⊆ Y ∧ (T Y).card ≤ z)
    (S : Finset ℕ) (r : ∀ i ∈ S, z ≤ i ∧ i ≤ Fintype.card V) :
    total F z S ≤ bill z (firstRanks S h) := by
  by_cases m : S.card ≤ h
  · rw [first_all m]
    exact total_le F r
  obtain ⟨j,p,c⟩ := pivot_exists (S := S) (m := h-1) (by omega)
  obtain ⟨a,b⟩ := r j p
  obtain ⟨W,sub,t⟩ := pad T F tags
  have hq : h = (S.filter (· < j)).card + 1 := by omega
  have lim' : Limited (Inside W) F ((S.filter (· < j)).card+1) := by
    intro Y hy D d l s
    rw [← hq]
    exact lim Y hy D d l (fun X hx => ⟨(s X hx).1,(sub Y).trans (s X hx).2⟩)
  have lo (i) (hi : i ∈ S.filter (· < j)) :=
    And.intro (r i (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
  have up (i) (hi : i ∈ S.filter (fun k => ¬ k < j)) : j ≤ i :=
    le_of_not_gt (mem_filter.mp hi).2
  have v := split_bound W F lym lim' a b lo up
    (fun Y hy g => t Y hy (a.trans (up _ g)))
  rw [filter_union_filter_not_eq] at v
  rw [hq,precede p,bill,sum_insert (by simp),add_comm]
  exact v
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

def massAt (n k : ℕ) := 1 / (n.choose k:ℝ)

def cubeMass (X : Finset V) := massAt (Fintype.card V) X.card

def keepRate (n z k : ℕ) := if k ≤ n then toll z k else 0

def removeOne (k : ℕ) (X Y : Finset V) : ℝ :=
  if Y ⊆ X ∧ Y.card = k then 1 / (↑(k+1):ℝ) else 0

omit [DecidableEq V] in
lemma cube_level (X : Finset V) (k : ℕ) :
    level card cubeMass k X =
      if X.card = k then massAt (Fintype.card V) k else 0 := by
  unfold level cubeMass
  split
  · rename_i h
    rw [h]
  · rfl

omit [DecidableEq V] in
lemma cube_unit {k : ℕ} (b : k ≤ Fintype.card V) :
    loadRank card (cubeMass (V := V)) k = 1 := by
  have e : univ.filter (fun X : Finset V => X.card = k) = powersetCard k univ := by
    ext X
    simp
  have p : (0:ℝ) < ↑((Fintype.card V).choose k) := Nat.cast_pos.mpr (Nat.choose_pos b)
  unfold loadRank
  simp only [cube_level]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,massAt]
  field_simp

lemma down_row {k : ℕ} {X : Finset V} (A : Finset V) (s : A ⊆ X) (b : A.card ≤ k)
    (c : X.card = k+1) :
    (∑ Y, if A ⊆ Y then removeOne k X Y else 0) =
      (↑(k+1-A.card):ℝ) * (1/(↑(k+1):ℝ)) := by
  have e : univ.filter (fun Y : Finset V => A ⊆ Y ∧ Y ⊆ X ∧ Y.card = k) = slice A X k := by
    ext Y
    simp only [mem_filter,mem_univ,true_and,mem_slice]
  have a : (k+1-A.card).choose (k-A.card) = k+1-A.card := by
    have h : 1 ≤ k+1-A.card := by omega
    rw [show k-A.card = k+1-A.card-1 by omega,Nat.choose_symm h,Nat.choose_one_right]
  calc
    _ = ∑ Y : Finset V, if A ⊆ Y ∧ Y ⊆ X ∧ Y.card = k then 1/(↑(k+1):ℝ) else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      by_cases h : A ⊆ Y <;> simp [removeOne,h]
    _ = _ := by rw [← sum_filter,e,sum_const,nsmul_eq_mul,count_slice s b,c,a]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
lemma mass_balance {n k : ℕ} (b : k < n) :
    (↑(n-k):ℝ) * (massAt n (k+1) * (1/(↑(k+1):ℝ))) = massAt n k := by
  have v : (↑(n.choose (k+1)):ℝ) * ↑(k+1) = ↑(n.choose k) * ↑(n-k) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have p : (0:ℝ) < ↑(n.choose (k+1)) := Nat.cast_pos.mpr (Nat.choose_pos b)
  have q : (0:ℝ) < ↑(n.choose k) := Nat.cast_pos.mpr (Nat.choose_pos b.le)
  unfold massAt
  field_simp
  linarith only [v]

lemma keep_ratio {n z k : ℕ} (a : z ≤ k) (b : k < n) :
    keepRate n z (k+1) =
      keepRate n z k * (↑(k+1-z) * (1/(↑(k+1):ℝ))) := by
  have v : (↑(k.choose z):ℝ) * ↑(k+1) = ↑((k+1).choose z) * ↑(k+1-z) := by
    exact_mod_cast Nat.choose_mul_succ_eq k z
  have p : (0:ℝ) < ↑(k.choose z) := Nat.cast_pos.mpr (Nat.choose_pos a)
  have q : (0:ℝ) < ↑((k+1).choose z) :=
    Nat.cast_pos.mpr (Nat.choose_pos (a.trans (Nat.le_succ _)))
  rw [keepRate,keepRate,ite_eq_left (show k+1 ≤ n from b),ite_eq_left b.le,toll,toll]
  field_simp
  linarith only [v]

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

lemma cube_balance (b : k < Fintype.card V) (Y : Finset V) :
    ∑ X, level card cubeMass (k+1) X * removeOne k X Y = level card cubeMass k Y := by
  by_cases h : Y.card = k
  · have c : (slice Y univ (k+1)).card = Fintype.card V-k := by
      rw [count_slice (subset_univ _) (by omega),h,card_univ,
        show k+1-k = 1 by omega,Nat.choose_one_right]
    let u := massAt (Fintype.card V) (k+1) * (1/(↑(k+1):ℝ))
    calc
      _ = ∑ X : Finset V, if X ∈ slice Y univ (k+1) then u else 0 := by
        refine sum_congr rfl fun X _ => ?_
        by_cases a : Y ⊆ X <;> by_cases d : X.card = k+1 <;>
          simp [cube_level,removeOne,u,h,a,d]
      _ = _ := by
        rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,c,cube_level,ite_eq_left h]
        exact mass_balance b
  · simp [removeOne,h,cube_level]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (T : Finset V → Finset V) {z k : ℕ}

lemma cube_kernel (sz : ∀ X, (T X).card ≤ z)
    (a : z ≤ k) (b : k < Fintype.card V) :
    Kernel card cubeMass (keepRate (Fintype.card V) z) k (Inside T) (removeOne k) := by
  refine ⟨?_,?_,?_,cube_balance b⟩
  · intro X Y
    unfold removeOne
    split <;> positivity
  · intro X h Y e
    have p : Y ⊆ X ∧ Y.card = k := by
      by_contra v
      exact e (by simp [removeOne,v])
    refine ⟨lt_of_le_of_ne p.1 ?_,p.2⟩
    intro v
    have t := p.2
    rw [v,h] at t
    omega
  · intro X h Z _ u
    change T Z ⊆ X at u
    have v : (T Z).card ≤ k := (sz Z).trans a
    change keepRate _ z (k+1) ≤ keepRate _ z k *
      ∑ Y, if T Z ⊆ Y then removeOne k X Y else 0
    rw [down_row _ u v h,keep_ratio a b]
    have pos : 0 ≤ keepRate (Fintype.card V) z k := by
      unfold keepRate
      split
      · exact toll_nn _ _
      · exact le_rfl
    apply mul_le_mul_of_nonneg_left _ pos
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (sz Z) _)

omit [DecidableEq V] [Fintype V] in
lemma rank_strict : StrictMono (fun X : Finset V => X.card) :=
  fun _ _ h => card_lt_card h

theorem cube_patterns (F : Finset (Finset V))
    (tags : ∀ Y, T Y ⊆ Y) (sz : ∀ Y, (T Y).card ≤ z) (le : z ≤ Fintype.card V)
    {I : Finset ℕ → Prop} (ok : Allowed (Inside T) card F I)
    (q top : ℕ → ℝ) (lim : MaxOn z (Fintype.card V) I
      (fun k => q k / keepRate (Fintype.card V) z k) top) :
    ∑ k ∈ Icc z (Fintype.card V), (∑ X ∈ F, level card cubeMass k X) * q k ≤
      ∑ j ∈ Icc z (Fintype.card V),
        (keepRate (Fintype.card V) z j-keepRate (Fintype.card V) z (j+1)) * top j := by
  refine normalized rank_strict (fun X => card_le_univ X) (nested T)
    tags ok (fun X => by unfold cubeMass massAt; positivity) le
    (fun j h => cube_unit (mem_Icc.mp h).2) ?_ ?_ ?_
    (fun k h g => ⟨_,cube_kernel T sz h g⟩) q top lim
  · intro j
    unfold keepRate
    split
    · exact toll_nn _ _
    · exact le_rfl
  · intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    rw [keepRate,ite_eq_left b,toll]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos a))
  · simp [keepRate]
end
end PartitionCuts.Guard
end

section
namespace PartitionCuts.Guard

open Finset
noncomputable section
lemma keep_decay {n z : ℕ} (lo : z ≤ n) : Decay z n (keepRate n z) := by
  refine ⟨lo,?_,?_,?_⟩
  · simp [keepRate,toll,lo]
  · simp [keepRate]
  · intro i j h e _
    by_cases b : j ≤ n
    · have a : i ≤ n := e.trans b
      rw [keepRate,keepRate,ite_eq_left b,ite_eq_left a,toll,toll]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.choose_pos h))
        (Nat.cast_le.mpr (Nat.choose_le_choose _ e))
    · simp only [keepRate,b,ite_false]
      split
      · exact toll_nn _ _
      · exact le_rfl

variable {V : Type} [Fintype V] [DecidableEq V]

def subsetsOf (z : ℕ) (X : Finset V) := X.powersetCard z

lemma cube_step {z k : ℕ} (a : z ≤ k) (b : k < Fintype.card V) :
    Step card cubeMass (keepRate (Fintype.card V) z) (subsetsOf (V := V) z) k (removeOne k) := by
  have l := cube_kernel (fun _ : Finset V => ∅) (fun X => by simp) a b
  refine ⟨l.nn,l.down,?_,?_,l.balance⟩
  · intro X hx
    have u := down_row (X := X) ∅ (empty_subset _) (Nat.zero_le k) hx
    simp only [empty_subset,ite_true,card_empty,Nat.sub_zero] at u
    rw [u]
    field_simp
  · intro X hx t ht
    obtain ⟨s,c⟩ := mem_powersetCard.mp ht
    have g : t.card ≤ k := c.le.trans a
    simp only [subsetsOf,mem_powersetCard,c,and_true]
    rw [down_row _ s g hx,c,keep_ratio a b]

theorem cube_regular {z : ℕ} (le : z ≤ Fintype.card V) :
    Regular card cubeMass (keepRate (Fintype.card V) z)
      (subsetsOf (V := V) z) z (Fintype.card V) := by
  refine ⟨rank_strict,fun X => card_le_univ X,
    fun X => by unfold cubeMass massAt; positivity,
    fun j h => cube_unit (mem_Icc.mp h).2,keep_decay le,?_,?_,?_,?_,
    fun k h g => ⟨_,cube_step h g⟩⟩
  · intro j
    unfold keepRate
    split
    · exact toll_nn _ _
    · exact le_rfl
  · intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    rw [keepRate,ite_eq_left b,toll]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos a))
  · intro X Y e t ht
    obtain ⟨s,c⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨s.trans e,c⟩
  · intro Y h
    obtain ⟨a,b⟩ := mem_Icc.mp h
    rw [subsetsOf,card_powersetCard,keepRate,ite_eq_left b]
    exact ⟨Nat.choose_pos a,rfl⟩

theorem boolean {z : ℕ} (le : z ≤ Fintype.card V) {I : Finset ℕ → Prop}
    (q : ℕ → ℝ) (nn : ∀ k ∈ Icc z (Fintype.card V), 0 ≤ q k)
    (empty : I ∅) (her : ClosedUnder I) :
    ∃ D, Optimal z (Fintype.card V) I (fun k => q k / keepRate (Fintype.card V) z k) D ∧
      Quality (subsetsOf (V := V) z) card cubeMass z (Fintype.card V) I q
        (Estimate (keepRate (Fintype.card V) z) z (Fintype.card V) q D) :=
  approximate (cube_regular le) q nn empty her
end
end PartitionCuts.Guard
end

theorem Conjectures.ArxivProblems.MarkedBooleanPrefixBound :
  (by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (z : ℕ) (q : ℕ → ℝ) (I : Finset ℕ → Prop),
    let n := Fintype.card V
    let J := Finset.Icc z n
    let rate := fun k : ℕ => if k ≤ n then 1 / (k.choose z : ℝ) else 0
    let ok := fun F : Finset (Finset V) => ∀ Y ∈ F, ∃ t ∈ Y.powersetCard z,
      ∀ C ⊆ F, (∀ X ∈ C, ∀ Z ∈ C, X ≤ Z ∨ Z ≤ X) →
      (∀ X ∈ C, X ≤ Y ∧ t ∈ X.powersetCard z) → I (C.image Finset.card)
    let val := fun F : Finset (Finset V) =>
      ∑ k ∈ J, (∑ X ∈ F, if X.card = k then 1 / (n.choose X.card : ℝ) else 0) * q k
    z ≤ n → (∀ k ∈ J, 0 ≤ q k) → I ∅ → (∀ S, I S → ∀ R ⊆ S, I R) →
    ∃ D : ℕ → Finset ℕ,
      (∀ j ∈ J, D j ⊆ Finset.Icc z j) ∧ (∀ j ∈ J, I (D j)) ∧
      (∀ j ∈ J, ∀ S ⊆ Finset.Icc z j, I S →
        (∑ k ∈ S, q k / rate k) ≤ ∑ k ∈ D j, q k / rate k) ∧
      let Q := ∑ j ∈ J, (rate j-rate (j+1)) * ∑ k ∈ D j, q k / rate k
      (∀ F, ok F → val F ≤ Q) ∧ (∃ F, ok F ∧ Q / Real.exp 1 ≤ val F)) := by
  classical
  intro V _ _ z q I n J rate ok val h nn empty her
  obtain ⟨D,⟨pre,adm,best⟩,bounds⟩ :=
    PartitionCuts.Guard.boolean (V:=V) (z:=z) (I:=I) h q nn empty her
  exact ⟨D,pre,adm,best,bounds⟩
