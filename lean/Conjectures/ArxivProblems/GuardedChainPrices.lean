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
variable {P J : Type} [PartialOrder P] [DecidableEq P] [Fintype J]
variable {A : P → P → Prop} {r : P → ℕ} {F : Finset P} {I : Finset ℕ → Prop}
variable [DecidableRel A] {C : J → Finset P} {lo : J → P}

def paidPart (A : P → P → Prop) [DecidableRel A] (F C : Finset P) (x : P) :=
  F.filter fun y => y ∈ C ∧ A x y

lemma paid_ok (n : Nested A) (ok : Allowed A r F I)
    {D : Finset P} {x : P} (line : Line D) (low : ∀ z ∈ D, x ≤ z) :
    I ((paidPart A F D x).image r) := by
  have sub : paidPart A F D x ⊆ F := filter_subset _ _
  have edge (y) (hy : y ∈ paidPart A F D x) := (mem_filter.mp hy).2
  have l : Line (paidPart A F D x) := fun _ ha _ hb =>
    line _ (edge _ ha).1 _ (edge _ hb).1
  rcases (paidPart A F D x).eq_empty_or_nonempty with h|h
  · rw [h,image_empty]
    exact ok.1
  obtain ⟨t,ht,top⟩ := line_top _ l h
  exact ok.2 t (sub ht) _ sub l fun y hy =>
    ⟨top _ hy,n _ _ _ (low _ (edge _ hy).1) (top _ hy) (edge _ ht).2⟩

theorem price_bound (n : Nested A) (inc : StrictMono r) (ok : Allowed A r F I)
    (line : ∀ j, Line (C j)) (low : ∀ j, ∀ y ∈ C j, lo j ≤ y)
    (w : P → ℝ) (cost : J → ℝ) (rates : J → ℕ → ℝ)
    (pay : ∀ y ∈ F, w y ≤ ∑ j, if y ∈ C j ∧ A (lo j) y then rates j (r y) else 0)
    (cap : ∀ j S, I S → S ⊆ (C j).image r → ∑ i ∈ S, rates j i ≤ cost j) :
    ∑ y ∈ F, w y ≤ ∑ j, cost j := by
  refine (sum_le_sum pay).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  let D := paidPart A F (C j) (lo j)
  have sub : D ⊆ C j := fun _ h => (mem_filter.mp h).2.1
  have nj : Set.InjOn r (↑D) := (rank_injective inc (line j)).mono sub
  have h := cap j _ (paid_ok n ok (line j) (low j)) (image_mono r sub)
  rw [sum_image nj] at h
  simpa only [D,paidPart,sum_filter] using h
end
end PartitionCuts.Guard
end

theorem Conjectures.ArxivProblems.GuardedChainPrices :
  (by
  classical
  exact ∀ (P J : Type) [PartialOrder P] [DecidableEq P] [Fintype J]
    (A : P → P → Prop) [DecidableRel A] (r : P → ℕ) (F : Finset P)
    (I : Finset ℕ → Prop) (C : J → Finset P) (lo : J → P),
    let line := fun D : Finset P => ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x
    (∀ x y z, x ≤ y → y ≤ z → A x z → A y z) → StrictMono r →
    I ∅ → (∀ y ∈ F, ∀ D ⊆ F, line D → (∀ x ∈ D, x ≤ y ∧ A x y) → I (D.image r)) →
    (∀ j, line (C j)) → (∀ j, ∀ y ∈ C j, lo j ≤ y) →
    ∀ (w : P → ℝ) (cost : J → ℝ) (rates : J → ℕ → ℝ),
    (∀ y ∈ F, w y ≤ ∑ j, if y ∈ C j ∧ A (lo j) y then rates j (r y) else 0) →
    (∀ j S, I S → S ⊆ (C j).image r → ∑ i ∈ S, rates j i ≤ cost j) →
    ∑ y ∈ F, w y ≤ ∑ j, cost j) := by
  intro P J _ _ _ A _ r F I C lo line n inc emp ok chains low w cost rates pay cap
  exact PartitionCuts.Guard.price_bound (A:=A) (C:=C) (lo:=lo) (F:=F) (I:=I)
    n inc ⟨emp,ok⟩ chains low w cost rates pay cap
