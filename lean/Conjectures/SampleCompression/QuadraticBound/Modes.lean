import Conjectures.SampleCompression.QuadraticBound.BoxFixed
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Powerset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Modes

open Finset SampleCompression.ActivationPrices
variable {I A X : Type*} [DecidableEq I] [DecidableEq A]
variable (g : A → I) (r : A → ℝ)

def hi (s : Finset A) (i : I) : ℝ :=
  (s.filter (fun a => g a = i)).fold min 1 r
def lo (s : Finset A) (i : I) : ℝ :=
  (s.filter (fun a => g a = i)).fold max 0 r

def interval (yes no : Finset A) (i : I) : ℝ :=
  max 0 (hi g r yes i - lo g r no i)

lemma split_width (h l t : ℝ) :
    max 0 (min t h - l) + max 0 (h - max t l) = max 0 (h - l) := by
  rcases le_total t l with htl|hlt
  · rw [max_eq_right htl, max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans htl)),zero_add]
  rcases le_total h t with hht|hth
  · rw [min_eq_right hht, max_eq_left hlt, max_eq_left (sub_nonpos.mpr hht), add_zero]
  rw [min_eq_left hth, max_eq_left hlt, max_eq_right (sub_nonneg.mpr hlt),
    max_eq_right (sub_nonneg.mpr hth), max_eq_right (sub_nonneg.mpr (hlt.trans hth))]
  ring

omit [DecidableEq A] in
theorem continuous_interval (s t : Finset A) (i : I) :
    Continuous (fun r => interval g r s t i) := by
  classical
  have hu (B : Finset A) : Continuous fun r : A → ℝ => B.fold min 1 r := by
    induction B using Finset.induction_on with
    | empty => simp only [fold_empty]; exact continuous_const
    | @insert a b ha ih =>
      simp only [fold_insert ha]
      exact (continuous_apply a).min ih
  have hl (B : Finset A) : Continuous fun r : A → ℝ => B.fold max 0 r := by
    induction B using Finset.induction_on with
    | empty => simp only [fold_empty]; exact continuous_const
    | @insert a b ha ih =>
      simp only [fold_insert ha]
      exact (continuous_apply a).max ih
  exact continuous_const.max ((hu _).sub (hl _))

variable [Fintype I]

def volume (yes no : Finset A) := ∏ i, interval g r yes no i

omit [DecidableEq A] in
theorem continuous_volume (s t : Finset A) : Continuous (fun r => volume g r s t) :=
  continuous_finsetProd _ (fun i _ => continuous_interval g s t i)

theorem split (s t : Finset A) (a : A) (hs : a ∉ s) (ht : a ∉ t) :
    volume g r (insert a s) t + volume g r s (insert a t) = volume g r s t := by
  have eq₁ (i : I) (h : g a ≠ i) :
      interval g r (insert a s) t i = interval g r s t i := by
    simp [interval,hi,filter_insert,h]
  have eq₂ (i : I) (h : g a ≠ i) :
      interval g r s (insert a t) i = interval g r s t i := by
    simp [interval,lo,filter_insert,h]
  let B := univ.erase (g a)
  have same₁ : ∏ i ∈ B, interval g r (insert a s) t i =
       ∏ i ∈ B, interval g r s t i := by
    exact prod_congr rfl (fun i hi => eq₁ i (mem_erase.mp hi).1.symm)
  have same₂ : ∏ i ∈ B, interval g r s (insert a t) i =
       ∏ i ∈ B, interval g r s t i := by
    exact prod_congr rfl (fun i hi => eq₂ i (mem_erase.mp hi).1.symm)
  have split' : interval g r (insert a s) t (g a) +
      interval g r s (insert a t) (g a) = interval g r s t (g a) := by
    have h₁ : a ∉ s.filter (fun b => g b = g a) := fun h => hs (mem_filter.mp h).1
    have h₂ : a ∉ t.filter (fun b => g b = g a) := fun h => ht (mem_filter.mp h).1
    simp only [interval,hi,lo,filter_insert,if_true,fold_insert h₁,fold_insert h₂]
    exact split_width _ _ _
  unfold volume
  rw [← prod_erase_mul _ _ (mem_univ (g a)),
    ← prod_erase_mul _ (interval g r s (insert a t)) (mem_univ (g a)),
    ← prod_erase_mul _ (interval g r s t) (mem_univ (g a))]
  rw [same₁, same₂, ← mul_add, split']

lemma sum_insert (f : Finset A → ℝ) (s : Finset A) (a : A) (ha : a ∉ s) :
    ∑ w ∈ (insert a s).powerset, f w =
      ∑ w ∈ s.powerset, (f (insert a w) + f w) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw'
    exact ha (mem_powerset.mp hw (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (↑s.powerset : Set (Finset A)) := by
    intro b hb c hc heq
    have hb' : a ∉ b := notMem_of_mem_powerset_of_notMem hb ha
    have hc' : a ∉ c := notMem_of_mem_powerset_of_notMem hc ha
    simpa [hb',hc'] using congrArg (fun v : Finset A => v.erase a) heq
  rw [powerset_insert, sum_union hd, sum_image inj, sum_add_distrib, add_comm]

theorem partition (s yes no : Finset A)
    (hy : ∀ a ∈ s, a ∉ yes) (hn : ∀ a ∈ s, a ∉ no) :
    ∑ w ∈ s.powerset, volume g r (w ∪ yes) ((s \ w) ∪ no) = volume g r yes no := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert _ _ _ ha]
    refine Eq.trans ?_ (ih (fun b hb => hy b (mem_insert_of_mem hb))
      (fun b hb => hn b (mem_insert_of_mem hb)))
    apply sum_congr rfl
    intro w hw
    have hav : a ∉ w := notMem_of_mem_powerset_of_notMem hw ha
    have hey : a ∉ w ∪ yes := by simp [hav,hy a (mem_insert_self a s)]
    have hen : a ∉ (s \ w) ∪ no := by simp [ha,hn a (mem_insert_self a s)]
    have e₁ : insert a s \ insert a w = s \ w := by
      ext b
      by_cases h : b = a <;> simp [h,ha]
    have e₂ : insert a s \ w = insert a (s \ w) := by
      ext b
      by_cases h : b = a <;> simp [h,hav]
    rw [e₁,e₂,insert_union,insert_union]
    exact split g r _ _ _ hey hen

variable [Fintype A]

def prob (w : Finset A) := volume g r w (univ \ w)
def active (w : Finset A) (a : A) := decide (a ∈ w)

theorem continuous_prob (w : Finset A) : Continuous fun r => prob g r w :=
  continuous_volume g w _

theorem prob_nonneg (w : Finset A) : 0 ≤ prob g r w :=
  prod_nonneg (fun _ _ => le_max_left _ _)

theorem prob_total : ∑ w, prob g r w = 1 := by
  have he : (univ : Finset A).powerset = univ := by ext; simp
  have hh := partition g r univ ∅ ∅ (by simp) (by simp)
  rw [he] at hh
  simpa [prob,volume,interval,hi,lo] using hh

theorem marginal (a : A) (ha : 0 ≤ r a) (ha' : r a ≤ 1) :
    (∑ w, if active w a then prob g r w else 0) = r a := by
  let s := (univ : Finset A).erase a
  have hs : a ∉ s := notMem_erase _ _
  have he : (insert a s).powerset = univ := by
    rw [show insert a s = univ from insert_erase (mem_univ _)]
    ext; simp
  rw [← he, sum_insert _ _ _ hs]
  calc
    _ = ∑ w ∈ s.powerset, volume g r (w ∪ {a}) ((s \ w) ∪ ∅) := by
      refine sum_congr rfl (fun w hw => ?_)
      have hw' : a ∉ w := notMem_of_mem_powerset_of_notMem hw hs
      have he' : univ \ insert a w = s \ w := by
        ext b
        simp [s]
      simp [prob,active,hw',he',union_comm]
    _ = volume g r {a} ∅ := partition g r _ _ _
      (by intro b hb; simp [(mem_erase.mp hb).1]) (by simp)
    _ = r a := by
      have hi' (i : I) (h : i ≠ g a) : interval g r {a} ∅ i = 1 := by
        simp [interval,hi,lo,filter_singleton,Ne.symm h]
      unfold volume
      rw [prod_eq_single (g a) (fun i _ h => hi' i h) (by simp)]
      simp [interval,hi,lo,filter_singleton,min_eq_left ha',max_eq_right ha]

variable [Fintype X] [DecidableEq X]

theorem select {π : A → ℝ} {D : ℝ}
    (lower : ∀ a, 0 < D * π a) (width : ∀ a, D * π a < 1 / 4)
    (E : A → Finset X) (p : A → ℝ) (c : X → ℝ) (ε : ℝ) :
    ∃ z : Profile A X (Finset A),
      update E active p π c D ε (fun x w => prob g x w) z = z ∧
      InBox π D z ∧ (∀ w, 0 ≤ prob g z.1 w) ∧
      (∑ w, prob g z.1 w) = 1 ∧
      ∀ a, (∑ w, if active w a then prob g z.1 w else 0) = z.1 a := by
  obtain ⟨z,hz⟩ := fixed_update lower width (continuous_prob g) E active p c ε
  have box : InBox π D z := hz ▸ update_in_box width z
  refine ⟨z,hz,box,prob_nonneg _ _,prob_total _ _,fun a => ?_⟩
  exact marginal _ _ a ((lower a).le.trans (box.1 a).1)
    ((box.1 a).2.trans (by norm_num))

end SampleCompression.Modes
end
