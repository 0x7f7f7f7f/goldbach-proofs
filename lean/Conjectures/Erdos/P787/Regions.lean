import Conjectures.Erdos.P787.Interface
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod

/-!
The region choice argument in Samuel Korsky, §6 of Hexagon Math 2612.09193v1,
https://hexagonmath.org/abs/2612.09193v1. All estimates are stated for the
abstract finite-frame interface. No results about a particular frame are used.
-/


/-! The high-degree vertices of (12), following Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §6. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {A F U : Finset (ZMod m)} {o : ZMod m}

def pt (o y : ZMod m) : ZMod m := o+(y+y)

theorem double_inj (ho : Odd m) : Function.Injective (fun x : ZMod m => x+x) := by
  have h := IsUnit.isUnit_iff_mulLeft_bijective.mp
    ((ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.mpr ho))
  simpa [two_mul] using h.1

theorem pt_inj (ho : Odd m) (o : ZMod m) : Function.Injective (pt o) :=
  fun _ _ h => double_inj ho (add_left_cancel h)

def mates (o : ZMod m) (F U : Finset (ZMod m)) (y : ZMod m) :=
  U.filter fun u => o+y+u ∈ F

def heavy (o : ZMod m) (F U : Finset (ZMod m)) (z : ℝ) :=
  U.filter fun y => z ≤ ((mates o F U y).card:ℝ)

def clean (o : ZMod m) (F S : Finset (ZMod m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → o+a+b ∉ F

theorem low_cover (o : ZMod m) (F L : Finset (ZMod m)) :
    ∃ S ⊆ L, clean o F S ∧ L ⊆ S.biUnion (fun a => insert a (mates o F L a)) := by
  classical
  let family := L.powerset.filter (clean o F)
  have he : (∅ : Finset (ZMod m)) ∈ family := by simp [family,clean]
  obtain ⟨S,hS,hmax⟩ := exists_max_image family card ⟨_,he⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  refine ⟨S,hs',hc,?_⟩
  intro y hy
  by_contra hn
  have hnot : y ∉ S := fun h => hn (mem_biUnion.mpr ⟨y,h,mem_insert_self _ _⟩)
  have hn' : ∀ a ∈ S, o+a+y ∉ F := fun a ha h =>
    hn (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_filter.mpr ⟨hy,h⟩)⟩)
  have hgood : insert y S ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hs'),?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with hEq|ha'
    · subst a
      rcases mem_insert.mp hb with rfl|hb'
      · exact (hab rfl).elim
      · rw [add_right_comm]; exact hn' _ hb'
    · rcases mem_insert.mp hb with rfl|hb'
      · exact hn' _ ha'
      · exact hc a ha' b hb' hab
  have hh := hmax _ hgood
  rw [card_insert_of_notMem hnot] at hh
  omega

theorem clean_bound {K : ℝ} (ho : Odd m)
    (hd : DensePairs A F K) (ha : ∀ y ∈ U, pt o y ∈ A)
    (hs : clean o F U) : (U.card:ℝ) ≤ K := by
  by_contra! hn
  have he : (U.image (pt o)).card = U.card := card_image_of_injective U (pt_inj ho _)
  obtain ⟨a,ha',b,hb',hne,w,hw,heq⟩ := hd (U.image (pt o))
    (image_subset_iff.mpr ha) (by rwa [he])
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  have hf : o+x+y = w := by
    apply double_inj ho
    change _+_ = w+w
    rw [←heq]
    unfold pt
    abel
  exact hs x hx y hy (fun h => hne (congrArg (pt o) h)) (hf.symm ▸ hw)

theorem many_heavy {K s : ℝ} (ho : Odd m)
    (hd : DensePairs A F K) (ha : ∀ y ∈ U, pt o y ∈ A)
    (hK : 0 < K) (hs : K ≤ s/10) (hu : s/2 ≤ U.card) :
    s/4 ≤ ((heavy o F U (s/(10*K))).card:ℝ) := by
  classical
  let z := s/(10*K)
  let H := heavy o F U z
  let L := U.filter (fun y => ¬ z ≤ ((mates o F U y).card:ℝ))
  have hu' : H.card+L.card = U.card := card_filter_add_card_filter_not (s:=U) (fun y => z ≤ ((mates o F U y).card:ℝ))
  have hL : L ⊆ U := filter_subset _ _
  obtain ⟨S,hS,hc,hcover⟩ := low_cover o F L
  have hsc : (S.card:ℝ) ≤ K := clean_bound ho hd (fun y hy => ha y (hL (hS hy))) hc
  have hbound : (L.card:ℝ) ≤ K*(1+z) := by
    have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
    calc
      _ ≤ ∑ a ∈ S, ((insert a (mates o F L a)).card:ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _a ∈ S, (1+z) := by
        apply sum_le_sum
        intro a h
        have hn : ((mates o F U a).card:ℝ) < z := lt_of_not_ge (mem_filter.mp (hS h)).2
        have hm : mates o F L a ⊆ mates o F U a := filter_subset_filter _ hL
        have hw : ((insert a (mates o F L a)).card:ℝ) ≤ (mates o F U a).card + (1:ℝ) := by
          exact_mod_cast (card_insert_le a (mates o F L a)).trans
            (Nat.add_le_add_right (card_le_card hm) 1)
        linarith
      _ = (S.card:ℝ)*(1+z) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsc (by positivity)
  have hz' : K*(1+z) = K+s/10 := by unfold z; field_simp
  rw [hz'] at hbound
  have hw : (H.card:ℝ)+(L.card:ℝ)=U.card := by exact_mod_cast hu'
  change _ ≤ (H.card:ℝ)
  linarith

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section
variable {m : ℕ}
variable {P Q : Finset (ZMod m)} {f g : (ZMod m) → ℝ} {c : ℝ}

lemma card_p (hp : P.Nonempty) : 0 < (P.card:ℝ) :=
  by exact_mod_cast card_pos.mpr hp

lemma av_mono (h : ∀ y ∈ P, f y ≤ g y) : av P f ≤ av P g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_eq (h : ∀ y ∈ P, f y = g y) : av P f = av P g :=
  congrArg (fun z : ℝ => z / P.card) (sum_congr rfl h)

lemma av_const (hP : P.Nonempty) (c : ℝ) : av P (fun _ => c) = c := by
  have h := card_p hP
  unfold av
  rw [sum_const,nsmul_eq_mul]
  field_simp

lemma av_nonneg (h : ∀ x ∈ P, 0 ≤ f x) : 0 ≤ av P f :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma av_upper (hp : P.Nonempty) (h : ∀ x ∈ P, f x ≤ c) : av P f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const hp c)

lemma av_lower (hp : P.Nonempty) (h : ∀ x ∈ P, c ≤ f x) : c ≤ av P f :=
  (av_const hp c).symm.trans_le (av_mono (f := fun _ => c) h)

lemma av_pick_lower (hp : P.Nonempty) (f : (ZMod m) → ℝ) : ∃ x ∈ P, av P f ≤ f x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image P f hp
  exact ⟨x,hx,av_upper hp hm⟩

lemma av_pick_upper (hp : P.Nonempty) (f : (ZMod m) → ℝ) : ∃ x ∈ P, f x ≤ av P f := by
  obtain ⟨x,hx,hm⟩ := exists_min_image P f hp
  exact ⟨x,hx,av_lower hp hm⟩

lemma av_add (P : Finset (ZMod m)) (f g : (ZMod m) → ℝ) :
    av P (fun y => f y + g y) = av P f + av P g := by
  simp only [av,sum_add_distrib,add_div]

lemma av_sub (P : Finset (ZMod m)) (f g : (ZMod m) → ℝ) :
    av P (fun y => f y - g y) = av P f - av P g := by
  simp only [av,sum_sub_distrib,sub_div]

lemma av_mul (P : Finset (ZMod m)) (b : ℝ) (f : (ZMod m) → ℝ) :
    av P (fun y => b * f y) = b * av P f := by
  simp only [av,←mul_sum,mul_div_assoc]

lemma av_div (P : Finset (ZMod m)) (f : (ZMod m) → ℝ) (b : ℝ) :
    av P (fun y => f y / b) = av P f / b := by
  simp only [av,←sum_div,div_div,mul_comm]

lemma av_sum {α : Type} (P : Finset (ZMod m)) (s : Finset α) (f : α → (ZMod m) → ℝ) :
    av P (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, av P (f i) := by
  unfold av
  rw [sum_comm, sum_div]

lemma av_swap (P Q : Finset (ZMod m)) (f : (ZMod m) → (ZMod m) → ℝ) :
    av P (fun x => av Q (f x)) = av Q (fun y => av P (fun x => f x y)) := by
  unfold av
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]

lemma av_prod (P Q : Finset (ZMod m)) (f : (ZMod m) → (ZMod m) → ℝ) :
    (∑ i : ↥P × ↥Q, f i.1 i.2) / (Fintype.card (↥P × ↥Q):ℝ) =
      av P (fun x => av Q (f x)) := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
    Nat.cast_mul]
  have he : (∑ x : ↥P, ∑ y : ↥Q, f x y) =
      ∑ x ∈ P, ∑ y ∈ Q, f x y := by
    simp_rw [sum_coe_sort]
    exact sum_coe_sort P (fun x => ∑ y ∈ Q, f x y)
  rw [he]
  unfold av
  rw [←sum_div,div_div,mul_comm]

lemma av_abs (P : Finset (ZMod m)) (f : (ZMod m) → ℝ) :
    |av P f| ≤ av P (fun y => |f y|) := by
  unfold av
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma av_gap {c' : ℝ} (hp : P.Nonempty) (h : ∀ x ∈ P, |f x - c| ≤ c') :
    |av P f - c| ≤ c' := by
  calc
    _ = |av P (fun x => f x-c)| := by rw [av_sub P f (fun _ => c), av_const hp]
    _ ≤ _ := (av_abs _ _).trans (av_upper hp h)

def ind (A : Finset (ZMod m)) (x : (ZMod m)) : ℝ := if x∈A then 1 else 0

lemma ind_lo (A : Finset (ZMod m)) (x : (ZMod m)) : 0 ≤ ind A x := by unfold ind;split <;> norm_num
lemma ind_hi (A : Finset (ZMod m)) (x : (ZMod m)) : ind A x ≤ 1 := by unfold ind;split <;> norm_num
lemma ind_one {A : Finset (ZMod m)} {x : (ZMod m)} (hx : x ∈ A) : ind A x = 1 := by simp [ind,hx]
lemma ind_zero {A : Finset (ZMod m)} {x : (ZMod m)} (hx : x ∉ A) : ind A x = 0 := by simp [ind,hx]

lemma sum_ind (P A : Finset (ZMod m)) : ∑ x ∈ P, ind A x = ((P ∩ A).card:ℝ) := by
  simp only [ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2

lemma den_av (P A : Finset (ZMod m)) : den P A = av P (ind A) := by rw [den,av,sum_ind]

lemma den_lo (P A : Finset (ZMod m)) : 0 ≤ den P A := by unfold den;positivity
lemma den_hi (P A : Finset (ZMod m)) : den P A ≤ 1 := by
  rcases P.eq_empty_or_nonempty with he|he
  · rw [den,he,card_empty,Nat.cast_zero,div_zero];norm_num
  rw [den_av]
  exact av_upper he (fun x _ => ind_hi _ x)

lemma den_image (P A : Finset (ZMod m)) (p : (ZMod m) → (ZMod m)) (hp : Function.Injective p) :
    den (P.image p) A = av P (fun x => ind A (p x)) := by
  rw [den_av]
  simp only [av,card_image_of_injective _ hp, sum_image hp.injOn]

lemma translated {P Q : Finset (ZMod m)} {ε : ℝ} (hp : smallShift ε P Q)
    {y : (ZMod m)} (hy : y∈Q) (f : (ZMod m) → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av P (fun x => f (x + (y+y))) - av P f| ≤ ε/10 + ε/10 := by
  have h := hp.2 y hy f hl hu
  have h' := hp.2 y hy (fun x => f (x+y)) (fun x => hl _) (fun x => hu _)
  simp only [add_assoc] at h'
  exact (abs_sub_le _ _ _).trans (add_le_add h' h)

lemma gap_av (hp : P.Nonempty) (h : ∀ x∈P, |f x - g x| ≤ c) :
    |av P f - av P g| ≤ c := by
  rw [←av_sub]
  exact (av_abs _ _).trans (av_upper hp h)

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {ε : ℝ}
variable {P C D W : Finset (ZMod m)}

def zone (o b : ZMod m) (W : Finset (ZMod m)) :=
  W.image fun w => pt o (b+w)

/-- Mean number of potential forbidden partners in the small coordinate set. -/
def grad (C F : Finset (ZMod m)) (o y : ZMod m) : ℝ :=
  av C (fun u => ind F (o+y+u))

def cross (F : Finset (ZMod m)) (o b : ZMod m) (W : Finset (ZMod m)) (y : ZMod m) : ℝ :=
  av W (fun w => ind F (o+b+y+w))

lemma grad_nn (C F : Finset (ZMod m)) (o y : ZMod m) : 0 ≤ grad C F o y :=
  av_nonneg (fun _ _ => ind_lo _ _)

lemma cross_nn (F : Finset (ZMod m)) (o b : ZMod m) (W : Finset (ZMod m)) (y : ZMod m) :
    0 ≤ cross F o b W y := av_nonneg (fun _ _ => ind_lo _ _)

lemma grad_shift (h : smallShift ε C D) (F : Finset (ZMod m)) (o y : ZMod m)
    {w : ZMod m} (hw : w ∈ D) :
    |grad C F o (y+w)-grad C F o y| ≤ ε/10 := by
  have he := h.2 w hw (fun t => ind F (o+y+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  unfold grad
  simpa only [add_assoc,add_comm w] using he

lemma cross_shift (h : smallShift ε W D) (F : Finset (ZMod m)) (o b y : ZMod m)
    {w : ZMod m} (hw : w ∈ D) :
    |cross F o b W (y+w)-cross F o b W y| ≤ ε/10 := by
  have he := h.2 w hw (fun t => ind F (o+b+y+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  unfold cross
  simpa only [add_assoc,add_comm w] using he

lemma cross_av (h : smallShift ε C W) (hw : W.Nonempty)
    (F : Finset (ZMod m)) (o b : ZMod m) :
    |av C (cross F o b W) - grad C F o b| ≤ ε/10 := by
  unfold cross grad
  rw [av_swap C W (fun y w => ind F (o+b+y+w))]
  refine av_gap hw ?_
  intro w hw'
  have he := h.2 w hw' (fun t => ind F (o+b+t))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
  simpa only [add_assoc] using he

lemma zone_inj (ho : Odd m) (o b : ZMod m) :
    Function.Injective (fun w => pt o (b+w)) :=
  fun _ _ h => add_left_cancel (pt_inj ho o h)

lemma zone_av (ho : Odd m) (o b : ZMod m) (W F : Finset (ZMod m)) :
    den (zone o b W) F = av W (fun w => ind F (pt o (b+w))) :=
  den_image W F _ (zone_inj ho o b)

lemma hits_cross (ho : Odd m) (o b y : ZMod m) (W F : Finset (ZMod m)) :
    hits (zone o b W) F (pt o y) = cross F o b W y := by
  have iff (w : ZMod m) : (∃ a∈F, pt o (b+w) + pt o y = a+a) ↔ o+b+y+w ∈ F := by
    constructor
    · rintro ⟨a,ha,h⟩
      have hh : o+b+y+w = a := by
        apply double_inj ho
        change _+_ = a+a
        rw [←h]
        unfold pt
        abel
      exact hh.symm ▸ ha
    · intro h
      exact ⟨_,h,by unfold pt; abel⟩
  have hfi : (zone o b W).filter (fun x => ∃ a ∈ F, x + pt o y = a+a) =
      (W.filter (fun w => o+b+y+w ∈ F)).image (fun w => pt o (b+w)) := by
    ext x
    simp only [zone,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hh⟩
      exact ⟨w,⟨hw,(iff w).mp hh⟩,rfl⟩
    · rintro ⟨w,⟨hw,hh⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,(iff w).mpr hh⟩
  unfold hits
  rw [hfi,card_image_of_injective _ (zone_inj ho _ _)]
  unfold cross av zone
  rw [card_image_of_injective _ (zone_inj ho _ _)]
  simp only [ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma av_shift (hs : smallShift ε C W) (hw : W.Nonempty)
    (f : ZMod m → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av C (fun y => av W (fun w => f (y+w))) - av C f| ≤ ε/10 := by
  rw [av_swap C W (fun y w => f (y+w))]
  exact av_gap hw (fun w h => hs.2 _ h f hl hu)

lemma avg_angle (hs : smallShift ε P C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (fun y => ind F (pt o y))) - den P F| ≤ ε/10 + ε/10 := by
  rw [den_av, av_swap P C (fun o y => ind F (pt o y))]
  exact av_gap hc (fun y h => translated hs h _ (ind_lo F) (ind_hi F))

lemma avg_grad (hs : smallShift ε P C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (grad C F o)) - den P F| ≤ ε/10 + ε/10 := by
  let b := fun t => av C (fun u => ind F (t+u))
  have hb : |av P b - den P F| ≤ ε/10 := by
    rw [den_av]
    exact av_shift hs hc _ (ind_lo F) (ind_hi F)
  have h' : |av P (fun o => av C (grad C F o)) - av P b| ≤ ε/10 :=
    av_shift hs hc b (fun y => av_nonneg (fun _ _ => ind_lo _ _))
      (fun y => av_upper hc (fun _ _ => ind_hi _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add h' hb)

lemma descend {W' : Finset (ZMod m)} (h : smallShift ε W W') (h' : D ⊆ W') :
    smallShift ε W D := ⟨h'.trans h.1,fun _ hv => h.2 _ (h' hv)⟩

variable [NeZero m] {r : ℕ} {K l : ℝ} {b : Frame m r K ε}

lemma zone_reg (hw : b.ball W l) (o a : ZMod m) : b.reg (zone o a W) l := by
  refine ⟨pt o a,_,b.double hw,?_⟩
  unfold zone
  rw [image_image]
  apply image_congr
  intro i _
  unfold pt
  simp only [Function.comp_apply]
  abel

end
end AV787.Split


/-! Choosing one origin for every local scale, following (9) and (10)
in Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §6. -/

namespace AV787.Split
open Finset
noncomputable section

variable {m : ℕ} {P B C : Finset (ZMod m)} {ε : ℝ}

lemma av_image_add (B : Finset (ZMod m)) (a : ZMod m) (f : ZMod m → ℝ) :
    av (B.image (fun x => a+x)) f = av B (fun x => f (a+x)) := by
  have hh : Function.Injective (fun x => a+x) := fun _ _ h => add_left_cancel h
  simp only [av,card_image_of_injective _ hh,sum_image hh.injOn]

lemma at_origin (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (f : ZMod m → ℝ)
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    |av P (fun x => av C (fun y => f (x+y))) - av P f| ≤ ε/10 := by
  rw [hP,av_image_add,av_image_add]
  simpa only [add_assoc] using av_shift h hc (fun x => f (a+x))
    (fun _ => hl _) (fun _ => hu _)

lemma base_angle (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (fun y => ind F (pt o y))) - den P F| ≤ ε/10 + ε/10 := by
  rw [den_av,hP,av_image_add,av_image_add,
    av_swap B C (fun x y => ind F (pt (a+x) y))]
  refine av_gap hc ?_
  intro y hy
  simpa only [pt,add_assoc] using translated h hy (fun x => ind F (a+x))
    (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)

lemma base_grad (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (h : smallShift ε B C) (hc : C.Nonempty) (F : Finset (ZMod m)) :
    |av P (fun o => av C (grad C F o)) - den P F| ≤ ε/10 + ε/10 := by
  let g := fun o => av C (fun y => ind F (o+y))
  have h₁ : |av P g - den P F| ≤ ε/10 := by
    rw [den_av]
    exact at_origin a hP h hc _ (ind_lo F) (ind_hi F)
  have h₂ : |av P (fun o => av C (grad C F o)) - av P g| ≤ ε/10 :=
    at_origin a hP h hc g (fun _ => av_nonneg (fun _ _ => ind_lo _ _))
      (fun _ => av_upper hc (fun _ _ => ind_hi _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)

lemma three_choices {f g k : ZMod m → ℝ} {x y z : ℝ} (hp : P.Nonempty)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hk : ∀ i, 0 ≤ k i)
    (hu : av P f ≤ x) (hv : av P g ≤ y) (hw : av P k ≤ z) :
    ∃ o ∈ P, f o ≤ 100*x ∧ g o ≤ 100*y ∧ k o ≤ 100*z := by
  obtain ⟨o,ho,he⟩ := av_pick_upper hp (fun i => f i/x+g i/y+k i/z)
  rw [av_add,av_add,av_div,av_div,av_div] at he
  have ha := div_le_one_of_le₀ hu hx.le
  have hb := div_le_one_of_le₀ hv hy.le
  have hc := div_le_one_of_le₀ hw hz.le
  have h₁ := div_nonneg (hf o) hx.le
  have h₂ := div_nonneg (hg o) hy.le
  have h₃ := div_nonneg (hk o) hz.le
  exact ⟨o,ho,(div_le_iff₀ hx).mp (by linarith),
    (div_le_iff₀ hy).mp (by linarith),(div_le_iff₀ hz).mp (by linarith)⟩

variable [NeZero m] {r : ℕ} {K l : ℝ} {b : Frame m r K ε}
variable {A F E : Finset (ZMod m)}

def variation (P C A : Finset (ZMod m)) (o : ZMod m) (W : Finset (ZMod m)) : ℝ :=
  av C (fun y => |den (zone o y W) A - den P A|)

def Scale (b : Frame m r K ε) (l : ℝ) (C W : Finset (ZMod m)) : Prop :=
    smallShift ε C W ∧ ∃ l', b.ball W l' ∧ l' ≤ l + (r:ℝ)^12

structure Origin (b : Frame m r K ε) (l : ℝ) (P C A F E : Finset (ZMod m))
    (o : ZMod m) : Prop where
  g : av C (grad C F o) ≤ 100*(den P F + ε)
  e : av C (fun y => ind E (pt o y)) ≤ 100*(den P E + ε)
  var : ∀ W, Scale b l C W → variation P C A o W ≤ den P A / 50

theorem stable_variation (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (hp : P.Nonempty) (hc : C.Nonempty) (h : smallShift ε B C) (he : 0 ≤ ε)
    (ho : Odd m) (hs : Stable r ε b.reg P l A)
    (W : ZMod m → Finset (ZMod m)) (hw : ∀ o, Scale b l C (W o)) :
    av P (fun o => variation P C A o (W o)) ≤ den P A / 10000 := by
  let _ : Nonempty ↥P := hp.to_subtype
  let _ : Nonempty ↥C := hc.to_subtype
  let Q (i : ↥P × ↥C) := zone i.1.val i.2.val (W i.1.val)
  have hr : ∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12 := by
    intro i
    obtain ⟨l',hl',hu⟩ := (hw i.1.val).2
    exact ⟨l',zone_reg hl' _ _,hu⟩
  have href : ∀ J, |((∑ i, den (Q i) J) / (Fintype.card (↥P × ↥C):ℝ)) - den P J| ≤ 10*ε := by
    intro J
    unfold Q
    rw [av_prod P C (fun o y => den (zone o y (W o)) J)]
    have h₁ : ∀ o, |av C (fun y => den (zone o y (W o)) J) -
        av C (fun y => ind J (pt o y))| ≤ ε/10 := by
      intro o
      obtain ⟨_,hw',_⟩ := (hw o).2
      simp_rw [zone_av ho]
      exact av_shift (hw o).1 (b.nonempty hw') (fun y => ind J (pt o y))
        (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
    have h₂ := gap_av hp (fun o _ => h₁ o)
    refine (abs_sub_le _ _ _).trans ((add_le_add h₂ (base_angle a hP h hc J)).trans ?_)
    linarith
  have hh := hs (↥P × ↥C) Q hr href
  unfold Q at hh
  rw [av_prod P C (fun o y => |den (zone o y (W o)) A-den P A|)] at hh
  exact hh

theorem choose_origin (a : ZMod m) (hP : P = B.image (fun x => a+x))
    (hp : P.Nonempty) (hc : C.Nonempty) (h : smallShift ε B C) (he : 0 < ε)
    (ho : Odd m) (hs : Stable r ε b.reg P l A) (hα : 0 < den P A)
    (F E : Finset (ZMod m)) (hW : ∃ W, Scale b l C W) :
    ∃ o : ZMod m, Origin b l P C A F E o := by
  classical
  let R := C.powerset.filter (Scale b l C)
  have hr (W : Finset (ZMod m)) : W ∈ R ↔ Scale b l C W := by
    exact ⟨fun hh => (mem_filter.mp hh).2,
      fun hh => mem_filter.mpr ⟨mem_powerset.mpr hh.1.1,hh⟩⟩
  obtain ⟨W₀,hw₀⟩ := hW
  have hr' : R.Nonempty := ⟨W₀,(hr _).mpr hw₀⟩
  have ex (o : ZMod m) := exists_max_image R (variation P C A o) hr'
  choose W hR hmax using ex
  have hvar := stable_variation a hP hp hc h he.le ho hs W (fun o => (hr _).mp (hR o))
  have h₁ : av P (fun o => av C (grad C F o)) ≤ den P F + ε := by
    linarith only [he,(abs_le.mp (base_grad a hP h hc F)).2]
  have h₂ : av P (fun o => av C (fun y => ind E (pt o y))) ≤ den P E + ε := by
    linarith only [he,(abs_le.mp (base_angle a hP h hc E)).2]
  obtain ⟨o,_,hF,hE,hV⟩ := three_choices hp
    (add_pos_of_nonneg_of_pos (den_lo P F) he) (add_pos_of_nonneg_of_pos (den_lo P E) he)
    (show 0 < den P A / 10000 by positivity)
    (fun o => av_nonneg (fun y _ => grad_nn C F o y))
    (fun o => av_nonneg (fun y _ => ind_lo E (pt o y)))
    (fun o => av_nonneg (fun y _ => abs_nonneg (den (zone o y (W o)) A - den P A)))
    h₁ h₂ hvar
  refine ⟨o,hF,hE,?_⟩
  intro L hL
  exact (hmax o L ((hr _).mpr hL)).trans (hV.trans (by linarith))

end
end AV787.Split


/-! The density argument in (11). Use one weighted sum of the earlier tests.
A point outside C is temporarily allowed in the shifted average, and the
small shift estimate returns to the uniform distribution on C at the end. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m j : ℕ} {K J ε : ℝ} {C L : Finset (ZMod m)}
variable {g : ZMod m → ℝ} {q : ℕ → ZMod m → ℝ}

def loss (K : ℝ) (j : ℕ) (g : ZMod m → ℝ) (q : ℕ → ZMod m → ℝ) (y : ZMod m) : ℝ :=
  K^2*g y + ∑ i ∈ range j, q i y

lemma loss_nn (K : ℝ) (j : ℕ) (hg : ∀ y, 0 ≤ g y) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (y : ZMod m) : 0 ≤ loss K j g q y := by
  unfold loss
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hg y))
    (sum_nonneg (fun i hi => hq i (mem_range.mp hi) y))

lemma loss_parts {y : ZMod m} (hK : 0 < K) (hg : ∀ y, 0 ≤ g y)
    (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (h : loss K j g q y ≤ K^4*J) :
    g y ≤ K^2*J ∧ ∀ i < j, q i y ≤ K^4*J := by
  unfold loss at h
  have hn : ∀ i ∈ range j, 0 ≤ q i y := fun i hi => hq i (mem_range.mp hi) y
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hK)
    nlinarith only [h,sum_nonneg hn]
  · intro i hi
    exact (single_le_sum hn (mem_range.mpr hi)).trans
      (le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hg y))) h)

lemma loss_mean (hK : 10000 ≤ K) (hj : (j:ℝ) ≤ K) (hJ : 0 ≤ J)
    (hg : av C g ≤ 100*J)
    (hq : ∀ i < j, av C (q i) ≤ 3*K^2*J) :
    av C (loss K j g q) ≤ K^4*J/10 := by
  have h₁ : 100 + 3*K ≤ K^2/10 := by nlinarith
  have h₂ : (∑ i ∈ range j, av C (q i)) ≤ K*(3*K^2*J) := by
    calc
      _ ≤ ∑ _i ∈ range j, 3*K^2*J :=
        sum_le_sum (fun i hi => hq i (mem_range.mp hi))
      _ = (j:ℝ)*(3*K^2*J) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  unfold loss
  rw [av_add,av_mul,av_sum]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left hg (sq_nonneg K),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg K) hJ)]

lemma loss_move (hK : 10000 ≤ K) (hj : (j:ℝ) ≤ K) (he : 0 ≤ ε) (hJ : ε ≤ J)
    {y w : ZMod m} (hg : |g (y+w)-g y| ≤ ε/10)
    (hq : ∀ i < j, |q i (y+w)-q i y| ≤ ε/10) :
    loss K j g q (y+w) ≤ loss K j g q y + K^4*J/2 := by
  have hd : (∑ i ∈ range j, (q i (y+w)-q i y)) ≤ K*(ε/10) := by
    calc
      _ ≤ ∑ _i ∈ range j, ε/10 := sum_le_sum (fun i hi => (abs_le.mp (hq i (mem_range.mp hi))).2)
      _ = (j:ℝ)*(ε/10) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_sub_distrib] at hd
  have hu : K^2+K ≤ 5*K^4 := by
    have h : 1 ≤ K := by linarith
    have h₂ : K^2 ≤ K^4 := pow_le_pow_right₀ h (by norm_num)
    nlinarith
  unfold loss
  nlinarith only [hd,mul_le_mul_of_nonneg_left (abs_le.mp hg).2 (sq_nonneg K),
    mul_le_mul_of_nonneg_right hu he,mul_le_mul_of_nonneg_left hJ (pow_nonneg (by linarith : 0 ≤ K) 4)]

variable [NeZero m] {A : Finset (ZMod m)} {o : ZMod m} {α R : ℝ} {cost : ZMod m → ℝ}

def passed (o : ZMod m) (A : Finset (ZMod m)) (cost : ZMod m → ℝ) (R : ℝ) :=
  univ.filter fun y => pt o y ∈ A ∧ cost y ≤ R

theorem passed_den (ho : Odd m) (hc : C.Nonempty) (hl : L.Nonempty)
    (hshift : smallShift ε C L) (hs : ε ≤ α) (ha : 0 < α)
    (hR : 0 < R) (hn : ∀ y, 0 ≤ cost y) (hprice : av C cost ≤ R/10)
    (hvar : av C (fun y => |den (zone o y L) A - α|) ≤ α/50)
    (hm : ∀ y, ∀ w∈L, cost (y+w) ≤ cost y + R/2) :
    α/2 ≤ den C (passed o A cost R) ∧ den C (passed o A cost R) ≤ 2*α := by
  let V := passed o A cost R
  let p := fun y => den (zone o y L) A
  let t := fun y => av L (fun w => ind V (y+w))
  let d := fun y => |p y - α|
  have hdiff : |av C t - den C V| ≤ ε/10 := by
    rw [den_av]
    exact av_shift hshift hl (ind V) (ind_lo _) (ind_hi _)
  have hup : ∀ y, t y ≤ p y := by
    intro y
    unfold p t
    rw [zone_av ho]
    apply av_mono
    intro w _
    by_cases hh : y+w∈V
    · rw [ind_one hh,ind_one (mem_filter.mp hh).2.1]
    · rw [ind_zero hh];exact ind_lo _ _
  have hpass : ∀ y, cost y ≤ R/2 → p y ≤ t y := by
    intro y hy
    unfold p t
    rw [zone_av ho]
    apply av_mono
    intro w hw
    by_cases hh : pt o (y+w) ∈ A
    · have hh' : y+w ∈ V := mem_filter.mpr ⟨mem_univ _,hh,by linarith only [hy,hm y w hw]⟩
      rw [ind_one hh,ind_one hh']
    · rw [ind_zero hh]; exact ind_lo _ _
  have hlow : ∀ y, α ≤ t y+d y+(2*α/R)*cost y := by
    intro y
    have hy : α - p y ≤ d y := by unfold d; linarith only [neg_le_abs (p y-α)]
    rcases le_or_gt (cost y) (R/2) with h|h
    · linarith only [hy,hpass y h,mul_nonneg (show 0 ≤ 2*α/R by positivity) (hn y)]
    · have hh : α ≤ (2*α/R)*cost y := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hR]
        nlinarith only [mul_le_mul_of_nonneg_left h.le ha.le]
      have ht : 0 ≤ t y := av_nonneg (fun _ _ => ind_lo _ _)
      exact hh.trans (le_add_of_nonneg_left (add_nonneg ht (abs_nonneg _)))
  have hb := av_lower hc (fun y _ => hlow y)
  rw [av_add,av_add,av_mul] at hb
  have ht : av C t ≤ av C (fun y => α + d y) := by
    apply av_mono
    intro y _
    unfold d
    linarith only [hup y, le_abs_self (p y-α)]
  rw [av_add C (fun _ => α) d,av_const hc] at ht
  have hpc : 2*α/R * av C cost ≤ α/5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR]
    nlinarith only [mul_le_mul_of_nonneg_left hprice ha.le]
  change av C d ≤ α/50 at hvar
  change α/2 ≤ den C V ∧ den C V ≤ 2*α
  constructor <;> linarith only [hs,ha,hb,ht,hpc,hvar,(abs_le.mp hdiff).1,(abs_le.mp hdiff).2]

end
end AV787.Split


namespace AV787.Split
noncomputable section

structure Budget (r : ℕ) (K ε α : ℝ) : Prop where
  hr : 20 ≤ r
  hK : 10000 ≤ K
  rK : (r:ℝ) ≤ K
  ep : 0 < ε
  ap : 0 < α
  tiny : ε*K^5 ≤ α/100
  count : 1/K^(10*r) ≤ α/8

variable {r : ℕ} {K ε α τ : ℝ}

theorem mk_budget (hr : 20 ≤ r) (hK : K = (2:ℝ)^r)
    (he : ε = 1/K^(r^2)) (ha : 1/K^(9*r) ≤ α) : Budget r K ε α := by
  have hb : (10000:ℝ) ≤ K := by
    rw [hK]
    exact le_trans (by norm_num : (10000:ℝ) ≤ (2:ℝ)^20)
      (pow_le_pow_right₀ (by norm_num) hr)
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  have hu : (r:ℝ) ≤ K := by
    rw [hK]
    exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have hep : 0 < ε := he.symm ▸ (by positivity : 0 < 1/K^(r^2))
  have hap : 0 < α := lt_of_lt_of_le (by positivity) ha
  refine ⟨hr,hb,hu,hep,hap,?_,?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha (by norm_num))
    rw [he]
    have ht : 100*K^5*K^(9*r) ≤ K^(r^2) := by
      calc
        _ ≤ K*K^5*K^(9*r) := by gcongr;linarith
        _ = K^(1+5+9*r) := by rw [pow_add,pow_add,pow_one]
        _ ≤ _ := pow_le_pow_right₀ hk (by nlinarith)
    field_simp
    linarith only [ht]
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha (by norm_num))
    have ht : 8*K^(9*r) ≤ K^(10*r) := by
      calc
        _ ≤ K*K^(9*r) := by gcongr;linarith
        _ = K^(1+9*r) := by rw [pow_add,pow_one]
        _ ≤ _ := pow_le_pow_right₀ hk (by omega)
    field_simp
    linarith only [ht]

namespace Budget

variable (b : Budget r K ε α)
include b

lemma kp : 0 < K := by linarith [b.hK]
lemma one : 1 ≤ K := by linarith [b.hK]
lemma small : ε*K ≤ α/100 :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ b.one (show (5:ℕ) ≠ 0 by decide)) b.ep.le).trans b.tiny
lemma eps : ε ≤ α := by
  have h := mul_le_mul_of_nonneg_left b.one b.ep.le
  linarith only [h,b.small,b.ap]
lemma eps' : ε ≤ α/(20*K) := by
  have hp := b.kp
  rw [le_div_iff₀ (by positivity)]
  linarith only [b.small,b.ap]

lemma enough {c : ℝ} (hc : 1/ε ≤ c) : K ≤ α*c/10 := by
  have hp := b.ep
  have h := mul_le_mul_of_nonneg_left hc b.ap.le
  rw [← mul_div_assoc,mul_one] at h
  have h' : 100*K ≤ α/ε := by
    rw [le_div_iff₀ hp]
    linarith only [b.small]
  linarith only [h,h',b.kp]

lemma sq_big : 100 ≤ K^2 := by nlinarith only [b.hK]

lemma tau_bound (h : α/(10*K) ≤ K^2*(τ+ε)) : (1/K^5)*α ≤ τ := by
  have hk := b.kp
  have he := b.ep
  have ha := b.ap
  rw [div_le_iff₀ (by positivity)] at h
  have ht : 0 < τ+ε := pos_of_mul_pos_right
    (show 0 < (10*K^3)*(τ+ε) by nlinarith only [h,ha]) (by positivity)
  have hw := mul_le_mul_of_nonneg_right b.sq_big (mul_nonneg (pow_nonneg hk.le 3) ht.le)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [hw,h,b.tiny,ha]

lemma final_cost (ht : (1/K^5)*α ≤ τ) : 2*K^4*(τ+ε) ≤ K^20*τ := by
  have hk := b.kp
  have ha := b.ap
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) ht
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at ht
  have he : ε ≤ τ := by
    apply le_of_mul_le_mul_right _ (show 0 < K^5 by positivity)
    linarith only [b.tiny,ht,ha]
  have hm : 4*K^4 ≤ K^20 := by
    calc
      _ ≤ K*K^4 := by gcongr;linarith [b.hK]
      _ = K^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ b.one (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hk.le 4),
    mul_le_mul_of_nonneg_right hm ht'.le]

lemma e_pay : 1/K^10 + 2020*K/K^20 ≤ 1/K^9 := by
  have hk := b.kp
  have ha : (2020:ℝ) ≤ K^9 := by
    refine le_trans (show (2020:ℝ) ≤ K by linarith [b.hK]) ?_
    exact le_self_pow₀ b.one (by norm_num)
  have hc : 2*K^9 ≤ K^10 := by
    calc
      _ ≤ K*K^9 := by gcongr;linarith [b.hK]
      _ = K^10 := by ring
  field_simp
  linarith only [hc,ha]

end Budget

end
end AV787.Split


/-! The transition from (12) to the hypotheses of the correlation lemma. -/
namespace AV787.Split
open Finset
noncomputable section

variable {m r : ℕ} {K ε α τ : ℝ} {o y : ZMod m}
variable {C D F U Y A : Finset (ZMod m)}

lemma av_taken (C Y : Finset (ZMod m)) (f : ZMod m → ZMod m) :
    av C (fun x => ind Y (f x)) = ((C.filter fun x => f x ∈ Y).card:ℝ)/C.card := by
  simp only [av,ind,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma partner_price (o y : ZMod m) (C F : Finset (ZMod m)) :
    grad C F o y = ((mates o F C y).card:ℝ)/C.card := av_taken C F (fun x => o+y+x)

lemma many_shifts (hC : C.Nonempty) (hD : D.Nonempty)
    (hs : smallShift ε C D) (he : ε ≤ α) (ha : 0 < α)
    (hY : Y ⊆ C) (hy : α*C.card/4 ≤ (Y.card:ℝ)) :
    ∃ y₀ ∈ C, α/8*D.card ≤ ((D.filter fun v => y₀+v ∈ Y).card:ℝ) := by
  obtain ⟨x,hx,hh⟩ := av_pick_lower hC (fun y => av D (fun v => ind Y (y+v)))
  have hd : av C (ind Y) = (Y.card:ℝ) / C.card := by
    rw [←den_av,den,inter_eq_right.mpr hY]
  have hl : α/4 ≤ av C (ind Y) := by
    rw [hd,le_div_iff₀ (card_p hC)]
    linarith only [hy]
  have hε := (abs_le.mp (av_shift hs hD (ind Y) (ind_lo _) (ind_hi _))).1
  refine ⟨x,hx,?_⟩
  have he' : α/8 ≤ av D (fun v => ind Y (x+v)) := by linarith only [hh,hl,he,hε,ha]
  rw [av_taken,le_div_iff₀ (card_p hD)] at he'
  exact he'

lemma escaped (hc : C.Nonempty) (hs : smallShift ε C D)
    {v : ZMod m} (hv : v ∈ D) :
    ((C.filter fun u => u+v ∉ C).card:ℝ) ≤ (ε/10)*C.card := by
  have h := (abs_le.mp (hs.2 v hv (ind C) (ind_lo _) (ind_hi _))).1
  have hself : av C (ind C) = 1 := by
    rw [←den_av,den,inter_self,div_self (card_p hc).ne']
  rw [hself,av_taken] at h
  have hu := (le_div_iff₀ (card_p hc)).mp
    (show 1-ε/10 ≤ ((C.filter fun u => u+v ∈ C).card:ℝ)/C.card by linarith only [h])
  have he : ((C.filter fun u => u+v ∈ C).card:ℝ) +
      (C.filter fun u => u+v ∉ C).card = C.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=C) (fun u => u+v ∈ C)
  linarith only [hu,he]

lemma lost_partners {v : ZMod m} (o y : ZMod m) (F : Finset (ZMod m))
    (hu : U ⊆ C) :
    (mates o F U (y+v)).card ≤
      ((mates o F C y).filter (fun f => f-v∈U)).card +
        (C.filter fun u => u+v∉C).card := by
  let S := mates o F U (y+v)
  have h₁ : (S.filter (fun u => u+v∈C)).card ≤
      ((mates o F C y).filter fun f => f-v∈U).card := by
    apply card_le_card_of_injOn (fun u => u+v)
    · intro u hu'
      obtain ⟨hx,hC⟩ := mem_filter.mp hu'
      obtain ⟨hU,hF⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hC,?_⟩,by simpa using hU⟩
      rwa [show o+y+(u+v) = o+(y+v)+u by abel]
    · intro a _ b _ hh; exact add_right_cancel hh
  have h₂ : (S.filter fun u => u+v∉C).card ≤ (C.filter fun u => u+v∉C).card :=
    card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hu))
  have h := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not] at h
  exact h

lemma kept (bg : Budget r K ε α) (hc : C.Nonempty) (hs : smallShift ε C D)
    (hu : U ⊆ C) {v : ZMod m} (hv : v ∈ D)
    (hv' : y+v ∈ heavy o F U (α*C.card/(10*K))) :
    α*C.card/(20*K) ≤ (((mates o F C y).filter (fun f => f-v∈U)).card:ℝ) := by
  have hh : α*C.card/(10*K) ≤ ((mates o F U (y+v)).card:ℝ) := (mem_filter.mp hv').2
  have h : ((mates o F U (y+v)).card:ℝ) ≤
      ((mates o F C y).filter (fun f => f-v∈U)).card + ((C.filter fun u => u+v∉C).card:ℝ) := by
    exact_mod_cast lost_partners (v:=v) o y F hu
  have he := escaped hc hs hv
  have hb := mul_le_mul_of_nonneg_right bg.eps' (Nat.cast_nonneg (α:=ℝ) C.card)
  rw [div_mul_eq_mul_div] at hb
  have ht : α*C.card/(10*K) = 2*(α*C.card/(20*K)) := by ring
  have hp : 0 ≤ ε*(C.card:ℝ) := mul_nonneg bg.ep.le (by positivity)
  linarith only [hh,h,he,hb,ht,hp]

lemma origin_tau (bg : Budget r K ε α) (hc : C.Nonempty) (hu : U ⊆ C)
    (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε))
    (hy : y ∈ heavy o F U (α*C.card/(10*K))) :
    (1/K^5)*α ≤ τ := by
  have hp := card_p hc
  have h₁ : α*C.card/(10*K) ≤ ((mates o F U y).card:ℝ) := (mem_filter.mp hy).2
  have h₂ : ((mates o F U y).card:ℝ) ≤ (mates o F C y).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun u => o+y+u∈F) hu)
  apply bg.tau_bound
  apply le_trans _ (hg y (mem_filter.mp hy).1)
  rw [partner_price,le_div_iff₀ hp,div_mul_eq_mul_div]
  exact h₁.trans h₂

lemma t_bound (bg : Budget r K ε α) (hs : smallShift ε C D)
    (ht : τ ≤ 2*α) (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε))
    {v : ZMod m} (hv : v∈D) (hx : y+v∈U) (hc : C.Nonempty) :
    ((mates o F C y).card:ℝ) ≤ 4*K^2*α*C.card := by
  have hh := (abs_le.mp (grad_shift hs F o y hv)).1
  have hg' := hg _ hx
  have h₁ := mul_le_mul_of_nonneg_left (show τ+ε ≤ 3*α by linarith [bg.eps]) (sq_nonneg K)
  have h₂ := mul_le_mul_of_nonneg_right bg.sq_big bg.ap.le
  have h₃ : grad C F o y ≤ 4*K^2*α := by linarith only [hh,hg',h₁,h₂,bg.eps,bg.ap]
  rw [partner_price,div_le_iff₀ (card_p hc)] at h₃
  exact h₃


theorem ready (bg : Budget r K ε α) (hc : C.Nonempty) (hD : D.Nonempty)
    (hs : smallShift ε C D) (ht : τ ≤ 2*α) (hu : U ⊆ C)
    (hstar : α*C.card/4 ≤ ((heavy o F U (α*C.card/(10*K))).card:ℝ))
    (hu' : (U.card:ℝ) ≤ 2*α*C.card)
    (hg : ∀ x∈U, grad C F o x ≤ K^2*(τ+ε)) :
    (1/K^5)*α ≤ τ ∧ ∃ T ⊆ C, T.Nonempty ∧
      α*C.card/(20*K) ≤ (T.card:ℝ) ∧ (U.card:ℝ) ≤ K^3*T.card ∧
      1/K^(10*r)*D.card ≤ ((D.filter fun v => 1/K^5 ≤ corr U T v).card:ℝ) := by
  let Y := heavy o F U (α*C.card/(10*K))
  have hy : Y ⊆ C := (filter_subset _ _).trans hu
  obtain ⟨x,_,h₁⟩ := many_shifts hc hD hs bg.eps bg.ap hy hstar
  let V := D.filter (fun v => x+v∈Y)
  have ha := bg.ap
  have hk := bg.kp
  have hd := card_p hD
  have hp := card_p hc
  have hv0 : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨v,hv⟩ := card_pos.mp (by exact_mod_cast hv0 : 0 < V.card)
  obtain ⟨hvD,hvy⟩ := mem_filter.mp hv
  let T := mates o F C x
  have hupper : (T.card:ℝ) ≤ 4*K^2*α*C.card :=
    t_bound bg hs ht hg hvD (mem_filter.mp hvy).1 hc
  have hl : α*C.card/(20*K) ≤ (T.card:ℝ) :=
    (kept bg hc hs hu hvD hvy).trans (Nat.cast_le.mpr (card_filter_le _ _))
  have htp : 0 < (T.card:ℝ) := lt_of_lt_of_le (by positivity) hl
  refine ⟨origin_tau bg hc hu hg hvy,T, filter_subset _ _,
    card_pos.mp (by exact_mod_cast htp),hl,?_,?_⟩
  · calc
      _ ≤ 2*α*C.card := hu'
      _ ≤ K^3*(α*C.card/(20*K)) := by
        field_simp
        linarith only [bg.sq_big]
      _ ≤ K^3*T.card := mul_le_mul_of_nonneg_left hl (by positivity)
  · have hsub : V ⊆ D.filter fun v => 1/K^5 ≤ corr U T v := by
      intro w hw
      obtain ⟨hwD,hwy⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hwD,?_⟩
      rw [corr,le_div_iff₀ htp]
      calc
        _ ≤ 1/K^5 * (4*K^2*α*C.card) :=
          mul_le_mul_of_nonneg_left hupper (by positivity)
        _ ≤ α*C.card/(20*K) := by
          field_simp
          linarith only [bg.sq_big]
        _ ≤ _ := kept bg hc hs hu hwD hwy
    exact (mul_le_mul_of_nonneg_right bg.count hd.le).trans
      (h₁.trans (Nat.cast_le.mpr (card_le_card hsub)))

end
end AV787.Split


/-! Pick a translate with high retained density and small loss to E. -/
namespace AV787.Split
open Finset
open scoped Pointwise
noncomputable section

variable {m r : ℕ} {K ε α d : ℝ}
variable {C D W U T A E : Finset (ZMod m)} {o z : ZMod m}

theorem shift_three (hs : smallShift ε C D) (hz : z ∈ D+D) {w : ZMod m} (hw : w ∈ D)
    (f : ZMod m → ℝ) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    av C (fun x => f (z+x+w)) ≤ av C f + 3*(ε/10) := by
  obtain ⟨v,hv,u,hu',rfl⟩ := mem_add.mp hz
  have h₁ := (abs_le.mp (hs.2 w hw f hl hu)).2
  have h₂ := (abs_le.mp (hs.2 u hu' (fun x => f (x+w)) (fun _ => hl _) (fun _ => hu _))).2
  have h₃ := (abs_le.mp (hs.2 v hv (fun x => f (x+u+w)) (fun _ => hl _) (fun _ => hu _))).2
  have he (x : ZMod m) : v+u+x+w = x+v+u+w := by abel
  simp_rw [he]
  linarith only [h₁,h₂,h₃]

lemma weigh_av {P : Finset (ZMod m)} (hp : P.Nonempty) (f : ZMod m → ℝ) :
    P.card * av P f = ∑ x ∈ P, f x := by
  have := card_p hp
  unfold av
  field_simp

theorem price_E (bg : Budget r K ε α) (ho : Odd m) (hs : smallShift ε C D)
    (hc : C.Nonempty) (hz : z ∈ D+D) (hw : W.Nonempty) (hwD : W ⊆ D)
    (ht : T ⊆ C) (ht' : T.Nonempty) (hsize : α*C.card/(20*K) ≤ (T.card:ℝ))
    (he : av C (fun x => ind E (pt o x)) ≤ 100*(d+ε)) (hd : 0 ≤ d) :
    α * av T (fun f => den (zone o (z+f) W) E) ≤ 2020*K*(d+ε) := by
  let e := fun f => den (zone o (z+f) W) E
  have hub : av C e ≤ 101*(d+ε) := by
    unfold e
    simp_rw [zone_av ho]
    rw [av_swap C W (fun f w => ind E (pt o (z+f+w)))]
    apply av_upper hw
    intro w hw'
    have h := shift_three hs hz (hwD hw') (fun x => ind E (pt o x))
      (fun _ => ind_lo _ _) (fun _ => ind_hi _ _)
    linarith only [he,h,bg.ep,hd]
  have hq : α*C.card/(20*K) * av T e ≤ C.card * (101*(d+ε)) := by
    calc
      _ ≤ T.card * av T e := mul_le_mul_of_nonneg_right hsize
        (av_nonneg (fun _ _ => den_lo _ _))
      _ = ∑ f∈T,e f := weigh_av ht' e
      _ ≤ ∑ f∈C,e f := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => den_lo _ _)
      _ = C.card * av C e := (weigh_av hc e).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hub (by positivity)
  change α * av T e ≤ _
  have hk := bg.kp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hq
  apply le_of_mul_le_mul_left _ (card_p hc)
  linarith only [hq]

lemma pick_profitable (bg : Budget r K ε α) (hd : 0 ≤ d)
    (ht : T.Nonempty) {p e : ZMod m → ℝ}
    (hp : ∀ f, p f ≤ 1) (he : ∀ f, 0 ≤ e f)
    (hpi : 1/K^9 ≤ av T p) (hei : α*av T e ≤ 2020*K*(d+ε)) :
    ∃ f ∈ T, 1/K^10 ≤ p f ∧ e f ≤ K^20*(d+ε)/α := by
  have hk := bg.kp
  have ha := bg.ap
  have hpos := add_pos_of_nonneg_of_pos hd bg.ep
  let c := α/(K^20*(d+ε))
  have hc : 0 < c := by unfold c;positivity
  have hcost : c*av T e ≤ 2020*K/K^20 := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hei (by positivity : 0 ≤ K^20)]
  obtain ⟨f,hf,h⟩ := av_pick_lower ht (fun y => p y-c*e y)
  rw [av_sub,av_mul] at h
  have h' : 1/K^10 ≤ p f - c*e f := by linarith only [hpi,h,hcost,bg.e_pay]
  refine ⟨f,hf,?_,?_⟩
  · linarith only [h',mul_nonneg hc.le (he f)]
  · have hce : c*e f ≤ 1 := by linarith only [hp f,h',show 0 ≤ 1/K^10 by positivity]
    unfold c at hce
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at hce
    rw [le_div_iff₀ ha,mul_comm]
    exact hce

theorem pick_translate (bg : Budget r K ε α) (ho : Odd m)
    (hs : smallShift ε C D) (hc : C.Nonempty) (hz : z ∈ D+D)
    (hw : W.Nonempty) (hwD : W ⊆ D)
    (ht : T ⊆ C) (ht' : T.Nonempty) (hsize : α*C.card/(20*K) ≤ (T.card:ℝ))
    (he : av C (fun x => ind E (pt o x)) ≤ 100*(d+ε)) (hd : 0 ≤ d)
    (hu : ∀ u∈U, pt o u∈A)
    (hconc : 1/K^9 ≤ av T (fun f => den (W.image fun w => z+f+w) U)) :
    ∃ x, 1/K^10 ≤ den (zone o x W) A ∧
      den (zone o x W) E ≤ K^20*(d+ε)/α ∧ ∃ w∈W, x+w∈U := by
  have hcost := price_E bg ho hs hc hz hw hwD ht ht' hsize he hd
  obtain ⟨f,_,hU,hE⟩ := pick_profitable bg hd ht' (fun _ => den_hi _ _)
    (fun _ => den_lo _ _) hconc hcost
  refine ⟨z+f,?_,hE,?_⟩
  · rw [zone_av ho]
    rw [den_image _ _ _ (fun _ _ h => add_left_cancel h)] at hU
    refine hU.trans (av_mono ?_)
    intro w _
    by_cases hh : z+f+w ∈ U
    · rw [ind_one hh,ind_one (hu _ hh)]
    · rw [ind_zero hh]; exact ind_lo _ _
  · have hk := bg.kp
    have hu' : 0 < den (W.image fun w => z+f+w) U := lt_of_lt_of_le (by positivity) hU
    have hne : ((W.image fun w => z+f+w) ∩ U).Nonempty := by
      by_contra hempty
      rw [den,not_nonempty_iff_eq_empty.mp hempty,card_empty,Nat.cast_zero,zero_div] at hu'
      exact lt_irrefl _ hu'
    obtain ⟨y,hy⟩ := hne
    obtain ⟨hw',hy'⟩ := mem_inter.mp hy
    obtain ⟨w,hw'',rfl⟩ := mem_image.mp hw'
    exact ⟨w,hw'',hy'⟩

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m r j : ℕ} [NeZero m] {K ε l lD : ℝ} {b : Frame m r K ε}
variable {P C D A F E : Finset (ZMod m)} {o : ZMod m} {q : ℕ → ZMod m → ℝ}

def Quiet (D : Finset (ZMod m)) (ε : ℝ) (f : ZMod m → ℝ) : Prop :=
  ∀ (L : Finset (ZMod m)), smallShift ε D L →
    ∀ y, ∀ v ∈ L, |f (y+v)-f y| ≤ ε/10

theorem retain (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hC : C.Nonempty) (hD : smallShift ε C D)
    (hL : ∃ L, Scale b l C L ∧ smallShift ε D L)
    (hbase : Origin b l P C A F E o)
    (hj : j < r) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (hav : ∀ i < j, av C (q i) ≤ 3*K^2*(den P F + ε))
    (hquiet : ∀ i < j, Quiet D ε (q i)) :
    ∃ U ⊆ C,
      (∀ u ∈ U, pt o u ∈ A) ∧
      den P A*C.card/2 ≤ U.card ∧ (U.card:ℝ) ≤ 2*den P A*C.card ∧
      (∀ u∈U, grad C F o u ≤ K^2*(den P F+ε)) ∧
      (∀ u∈U, ∀ i < j, q i u ≤ K^4*(den P F+ε)) := by
  obtain ⟨L,hscale,hl⟩ := hL
  obtain ⟨_,hl',_⟩ := hscale.2
  have hg := grad_nn C F o
  have he : ε ≤ den P F+ε := le_add_of_nonneg_left (den_lo _ _)
  have hJ := bg.ep.trans_le he
  have hjk : (j:ℝ) ≤ K := (Nat.cast_le.mpr hj.le).trans bg.rK
  have hk := bg.kp
  let cost := loss K j (grad C F o) q
  let R := K^4*(den P F+ε)
  have hm : ∀ y, ∀ w∈L, cost (y+w) ≤ cost y + R/2 := by
    intro y w hw
    exact loss_move bg.hK hjk bg.ep.le he (grad_shift (descend hD hl.1) F o y hw)
      (fun i hi => hquiet i hi L hl y w hw)
  have hpass := passed_den ho hC (b.nonempty hl') hscale.1 bg.eps bg.ap
    (show 0 < R by unfold R; positivity) (loss_nn K j hg hq)
    (loss_mean bg.hK hjk hJ.le hbase.g hav) (hbase.var L hscale) hm
  let U := C ∩ passed o A cost R
  have h₁ : den P A/2 ≤ (U.card:ℝ)/C.card := hpass.1
  have h₂ : (U.card:ℝ)/C.card ≤ 2*den P A := hpass.2
  have hy : ∀ y∈U, pt o y∈A ∧ cost y ≤ R := fun y h =>
    (mem_filter.mp (mem_inter.mp h).2).2
  refine ⟨U,inter_subset_left,fun u hu => (hy u hu).1,?_,
    (div_le_iff₀ (card_p hC)).mp h₂,?_,?_⟩
  · linarith only [(le_div_iff₀ (card_p hC)).mp h₁]
  · exact fun u hu => (loss_parts hk hg hq (hy u hu).2).1
  · exact fun u hu => (loss_parts hk hg hq (hy u hu).2).2

theorem region_step (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hc : C.Nonempty) (hsize : 1/ε ≤ C.card)
    (hd : b.ball D lD) (hlevel : lD ≤ 2*(r:ℝ)^19) (hD : smallShift ε C D)
    (hL : ∃ L, Scale b l C L ∧ smallShift ε D L)
    (hbase : Origin b l P C A F E o) (ht : den P F ≤ 2*den P A)
    (hdense : DensePairs A F K)
    (hj : j < r) (hq : ∀ i < j, ∀ y, 0 ≤ q i y)
    (hav : ∀ i < j, av C (q i) ≤ 3*K^2*(den P F + ε))
    (hquiet : ∀ i < j, Quiet D ε (q i)) :
    (1/K^5)*den P A ≤ den P F ∧
    ∃ W l' x, b.ball W l' ∧ l' ≤ lD + (r:ℝ)^10 ∧
      smallShift ε D W ∧
      grad C F o x ≤ 2*K^2*(den P F+ε) ∧
      1/K^10 ≤ den (zone o x W) A ∧ den (zone o x W) E ≤ K^20*(den P E+ε)/den P A ∧
      ∀ i < j, ∀ v∈W, q i (x+v) ≤ K^20*den P F := by
  obtain ⟨U,hu,ha,h₁,h₂,hg,hq'⟩ := retain bg ho hc hD hL hbase hj hq hav hquiet
  have hh := many_heavy ho hdense ha bg.kp (bg.enough hsize) h₁
  obtain ⟨htau,T,hTC,hT,hlo,hU,hshifts⟩ :=
    ready bg hc (b.nonempty hd) hD ht hu hh h₂ hg
  have hUne : U.Nonempty := card_pos.mp (by
    have h := lt_of_lt_of_le (show (0:ℝ) < den P A*C.card/2 from
      div_pos (mul_pos bg.ap (card_p hc)) (by norm_num)) h₁
    exact_mod_cast h)
  obtain ⟨W,l',z,hW,hWl,hs,hz,hconc⟩ := b.concentrate hd hlevel hUne hT hU hshifts
  obtain ⟨x,hA,hE,w,hw,hx⟩ := pick_translate bg ho hD hc hz (b.nonempty hW)
    hs.1 hTC hT hlo hbase.e (den_lo _ _) ha hconc
  have he : ε ≤ den P F+ε := le_add_of_nonneg_left (den_lo P F)
  have hJ : 0 ≤ den P F+ε := bg.ep.le.trans he
  refine ⟨htau,W,l',x,hW,hWl,hs,?_,hA,hE,?_⟩
  · have hshift := (abs_le.mp (grad_shift hD F o x (hs.1 hw))).1
    have hh₁ := mul_le_mul_of_nonneg_right bg.sq_big hJ
    linarith only [hshift,hg _ hx,hh₁,he,bg.ep]
  · intro i hi v hv
    have h₃ := (abs_le.mp (hquiet i hi W hs x v hv)).2
    have h₄ := (abs_le.mp (hquiet i hi W hs x w hw)).1
    have h₅ := mul_le_mul_of_nonneg_right (one_le_pow₀ bg.one (n:=4)) hJ
    refine le_trans ?_ (bg.final_cost htau)
    linarith only [h₃,h₄,h₅,hq' _ hx i hi,he,bg.ep]

end
end AV787.Split


namespace AV787.Split
open Finset
noncomputable section

variable {m r j : ℕ} [NeZero m] {l lD K ε : ℝ} {b : Frame m r K ε}
variable {P A F E C D : Finset (ZMod m)} {o : ZMod m}

/-- Complexity after the first two auxiliary shrinks and j applications of
the concentration lemma. -/
def cap (r : ℕ) (l : ℝ) (j : ℕ) : ℝ :=
  l + 2*(r:ℝ)^4 + (j:ℝ)*(r:ℝ)^10

lemma cap_next (r j : ℕ) (l : ℝ) : cap r l (j+1) = cap r l j + (r:ℝ)^10 := by
  simp only [cap,Nat.cast_add,Nat.cast_one]
  ring

lemma cap_room (hr : 20 ≤ r) (hj : j ≤ r) (l : ℝ) :
    cap r l j + (r:ℝ)^4 ≤ l + (r:ℝ)^12 := by
  have hp : (20:ℝ) ≤ r := by exact_mod_cast hr
  have hu : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h₁ : (r:ℝ)^4 ≤ (r:ℝ)^11 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hp (show 0 ≤ (r:ℝ)^11 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ (r:ℝ)^10 by positivity)
  unfold cap
  linarith only [h₁,h₂,h₃,show 0 ≤ (r:ℝ)^11 by positivity]

lemma room (hr : 20 ≤ r) (hl : l ≤ (r:ℝ)^19) :
    l + (r:ℝ)^12 ≤ 2*(r:ℝ)^19 ∧ 2*(r:ℝ)^19 ≤ (r:ℝ)^20 := by
  have hp : (20:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (r:ℝ)^12 ≤ (r:ℝ)^19 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hp (show 0 ≤ (r:ℝ)^19 by positivity)
  constructor <;> linarith only [hl,h₁,h₂,show 0 ≤ (r:ℝ)^19 by positivity]

def test (o : ZMod m) (F Q : Finset (ZMod m)) (y : ZMod m) :=
  hits Q F (pt o y)

omit [NeZero m] in
lemma test_nn (o y : ZMod m) (F Q : Finset (ZMod m)) : 0 ≤ test o F Q y := by
  unfold test hits
  positivity

structure Prefix (b : Frame m r K ε) (l : ℝ) (P A F E C : Finset (ZMod m))
    (o : ZMod m) (j : ℕ) (Q : ℕ → Finset (ZMod m))
    (D : Finset (ZMod m)) (lD : ℝ) : Prop where
  ball : b.ball D lD
  paid : lD ≤ cap r l j
  shift : smallShift ε C D
  lower : 0 < j → (1/K^5)*den P A ≤ den P F
  reg : ∀ i < j, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12
  val : ∀ i < j, 1/K^10 ≤ den (Q i) A ∧ den (Q i) E ≤ K^20*(den P E + ε)/den P A
  mean : ∀ i < j, av C (test o F (Q i)) ≤ 3*K^2*(den P F+ε)
  quiet : ∀ i < j, Quiet D ε (test o F (Q i))
  cross : ∀ i k, i < k → k < j → ∀ v ∈ Q k, hits (Q i) F v ≤ K^20*den P F

theorem extend_prefix (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hc : C.Nonempty) (hsize : 1/ε ≤ C.card)
    (base : Origin b l P C A F E o) (hl : l ≤ (r:ℝ)^19)
    (ht : den P F ≤ 2*den P A) (hdense : DensePairs A F K)
    {Q : ℕ → Finset (ZMod m)} (pre : Prefix b l P A F E C o j Q D lD) (hj : j < r) :
    ∃ Q' W l', Prefix b l P A F E C o (j+1) Q' W l' := by
  have hr := bg.hr
  have hlev : lD + (r:ℝ)^4 ≤ l + (r:ℝ)^12 :=
    (add_le_add_left pre.paid _).trans (cap_room hr hj.le l)
  have hlev' : lD ≤ 2*(r:ℝ)^19 := by
    linarith only [hlev,(room hr hl).1, show 0 ≤ (r:ℝ)^4 by positivity]
  obtain ⟨L,lL,hball,hlL,hsh⟩ := b.shrink pre.ball (hlev'.trans (room hr hl).2)
  have hL : ∃ L, Scale b l C L ∧ smallShift ε D L :=
    ⟨L,⟨descend pre.shift hsh.1, lL, hball,hlL.trans hlev⟩,hsh⟩
  let q := fun i => test o F (Q i)
  obtain ⟨htau,W,l',x,hw,hw',hsmall,hg,ha,he,hcross⟩ :=
    region_step (q:=q) bg ho hc hsize pre.ball hlev' pre.shift hL base ht hdense hj
      (fun i _ y => test_nn o y F (Q i)) pre.mean pre.quiet
  let Q' := fun i => if i=j then zone o x W else Q i
  have hw0 : smallShift ε C W := descend pre.shift hsmall.1
  have hw₁ : l' ≤ cap r l (j+1) := by rw [cap_next]; linarith only [hw',pre.paid]
  have hnew : test o F (zone o x W) = cross F o x W :=
    funext (fun y => hits_cross ho o x y W F)
  refine ⟨Q',W,l',hw,hw₁,hw0,fun _ => htau,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      have ht' := cap_room hr hj l
      refine ⟨l',?_,by linarith only [hw₁,ht',show 0 ≤ (r:ℝ)^4 by positivity]⟩
      simpa only [Q',ite_true] using zone_reg hw o x
    · simpa only [Q',ite_eq_right hei.ne] using pre.reg i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simpa only [Q',ite_true] using And.intro ha he
    · simpa only [Q',ite_eq_right hei.ne] using pre.val i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simp only [Q',ite_true,hnew]
      have hh := (abs_le.mp (cross_av hw0 (b.nonempty hw) F o x)).2
      have hp := mul_le_mul_of_nonneg_right bg.sq_big (add_nonneg (den_lo P F) bg.ep.le)
      linarith only [hh,hp,hg,den_lo P F,bg.ep]
    · simpa only [Q',ite_eq_right hei.ne] using pre.mean i hei
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hei|hei
    · subst i
      simp only [Q',ite_true,hnew]
      exact fun _ h y _ hv => cross_shift h F o x y hv
    · simp only [Q',ite_eq_right hei.ne]
      exact fun _ h => pre.quiet i hei _ (descend hsmall h.1)
  · intro i k hik hk
    have hij : i < j := by omega
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with hek|hek
    · subst k
      simp only [Q',ite_true,ite_eq_right hij.ne]
      intro v hv
      obtain ⟨w,hw'',rfl⟩ := mem_image.mp hv
      exact hcross i hij w hw''
    · simpa only [Q',ite_eq_right hij.ne,ite_eq_right hek.ne] using pre.cross i k hik hek


theorem at_region (bg : Budget r K ε (den P A)) (ho : Odd m)
    (hP : b.reg P l) (hl : l ≤ (r:ℝ)^19) (hs : Stable r ε b.reg P l A)
    (ht : den P F ≤ 2*den P A) (hdense : DensePairs A F K) (E : Finset (ZMod m)) :
    (1/K^5)*den P A ≤ den P F ∧
    ∃ Q : Fin r → Finset (ZMod m),
      (∀ i, ∃ l', b.reg (Q i) l' ∧ l' ≤ l + (r:ℝ)^12) ∧
      (∀ i, 1/K^10 ≤ den (Q i) A ∧ den (Q i) E ≤ K^20*(den P E+ε)/den P A) ∧
      ∀ i j, i < j → ∀ v ∈ Q j, hits (Q i) F v ≤ K^20*den P F := by
  obtain ⟨a,B,hB,hP'⟩ := hP
  have hr := bg.hr
  have h0 := cap_room hr (Nat.zero_le _) l
  have hpow : 0 ≤ (r:ℝ)^4 := by positivity
  have hub := (room hr hl).1.trans (room hr hl).2
  have hbase : l + 2*(r:ℝ)^4 ≤ l + (r:ℝ)^12 := by
    simpa [cap] using (le_trans (le_add_of_nonneg_right hpow) h0)
  have hinit : l ≤ (r:ℝ)^20 := by linarith only [hub,hbase,hpow]
  obtain ⟨C,lC,hC,hC',hsh⟩ := b.shrink hB hinit
  have hlC : lC ≤ (r:ℝ)^20 := by linarith only [hC',hub,hbase,hpow]
  obtain ⟨D,lD,hd,hd',hsmall⟩ := b.shrink hC hlC
  have hcap : lD ≤ cap r l 0 := by simp [cap];linarith only [hd',hC']
  have hscale : Scale b l C D := ⟨hsmall,lD,hd,by linarith only [hd',hC',hbase]⟩
  have hp : P.Nonempty := hP'.symm ▸ (b.nonempty hB).image _
  obtain ⟨o,hbase'⟩ := choose_origin a hP' hp (b.nonempty hC) hsh bg.ep ho hs bg.ap F E ⟨D,hscale⟩
  have hall (i : ℕ) (hi : i ≤ r) :
      ∃ Q W l', Prefix b l P A F E C o i Q W l' := by
    induction i with
    | zero =>
      exact ⟨fun _ => ∅,D,lD,hd,hcap,hsmall,by omega,by simp,by simp,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨Q,W,l',pre⟩ := ih (by omega)
      exact extend_prefix bg ho (b.nonempty hC) (b.large hC hlC) hbase' hl ht hdense pre hi
  obtain ⟨Q,_,_,pre⟩ := hall r le_rfl
  refine ⟨pre.lower (by omega),fun i => Q i.val,fun i => pre.reg _ i.isLt,
    fun i => pre.val _ i.isLt,?_⟩
  exact fun i j hij => pre.cross _ _ hij j.isLt

end
end AV787.Split

namespace AV787
open Filter

/-- Lemma 3.2 of Samuel Korsky, Hexagon Math 2612.09193v1, §6,
using only the finite-frame assumptions. -/
theorem splitter : CanSplit := by
  filter_upwards [eventually_ge_atTop (20:ℕ)] with r hr
  intro m hm ho K ε b P l A F hP hl hs ha ht hdense
  have bg : Split.Budget r K ε (den P A) := Split.mk_budget hr rfl rfl ha
  have h := Split.at_region bg ho hP hl hs ht hdense
  exact ⟨(h ∅).1,fun E => (h E).2⟩

end AV787
