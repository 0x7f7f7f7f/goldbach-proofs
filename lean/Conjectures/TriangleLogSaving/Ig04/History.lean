import Conjectures.TriangleLogSaving.Ig04.Z17PriceTest
import Conjectures.TriangleLogSaving.Ig04.Bridge

/- Finite selection and diagonal extraction adapted from quietsmile's
   Conjectures.TriangleLogSaving.Is2.Z17PriceTest. Normalization uses
   Is2.Z18FirstOrder and Shape.Fill.bound_limit. Here we retain the row
   histories before rejecting collisions, with a uniform weighted error. -/

noncomputable section

namespace Weave

open Shape Quarter Finset BH04 Filter
open scoped Classical Topology

section Counting

private def tally {ι : Type} (f : ι → ℕ) (u : Finset ι) (n : ℕ) : ℝ :=
  ∑ i ∈ u, if f i = n then (1 : ℝ) else 0

private lemma tally_nn {ι : Type} (f : ι → ℕ) (u : Finset ι) (n : ℕ) :
    0 ≤ tally f u n :=
  sum_nonneg fun _ _ => by split <;> norm_num

private lemma tally_inj {ι : Type} {f : ι → ℕ} {u : Finset ι}
    (hi : Set.InjOn f u) (n : ℕ) :
    tally f u n = if n ∈ u.image f then (1 : ℝ) else 0 := by
  calc
    _ = ∑ p ∈ u.image f, if p = n then (1 : ℝ) else 0 := (sum_image hi).symm
    _ = _ := by simp

private lemma tally_id (u : Finset ℕ) (n : ℕ) :
    tally id u n = if n ∈ u then (1 : ℝ) else 0 := by
  simp [tally]

private lemma tally_weight {ι : Type} (f : ι → ℕ) (u : Finset ι) (N : ℕ) :
    (∑ n ∈ Icc 2 N, light n * tally f u n) ≤ ∑ i ∈ u, light (f i) := by
  simp only [tally, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : f i ∈ Icc 2 N
  · simp [mul_ite, hi]
  · simp [mul_ite, hi, (light_pos (f i)).le]

/-- The counts on a row are exact since the map to integers is injective
within the row. Across rows, repeated choices are counted separately. -/
private lemma row_tally {ι : Type} [Fintype ι] (p d : ι → ℕ) (ω : ι → Bool)
    (hd : ∀ i, 1 ≤ d i) (hp : ∀ i, d i ≤ p i)
    (hi : ∀ j, Set.InjOn p (↑(univ.filter fun i => d i = j) : Set ι))
    {n N : ℕ} (hn : n ≤ N) :
    Ig04Core.multiplicity
      (fun j => ((univ.filter fun i => d i = j).filter fun i => ω i = true).image p)
      N n = tally p (voted ω) n := by
  unfold Ig04Core.multiplicity
  calc
    _ = ∑ j ∈ Icc 1 N, tally p
        ((univ.filter fun i => d i = j).filter fun i => ω i = true) n := by
      refine sum_congr rfl fun j _ => (tally_inj ?_ n).symm
      exact fun i h k g e => hi j (mem_filter.mp h).1 (mem_filter.mp g).1 e
    _ = _ := by
      simp only [tally, voted, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases he : p i = n
      · have hm : d i ∈ Icc 1 N := mem_Icc.mpr ⟨hd i, (hp i).trans (he.le.trans hn)⟩
        simp [he, hm]
      · simp [he]

private lemma count_loss {ι : Type} [DecidableEq ι]
    (p : ι → ℕ) (u v : Finset ι) (h : u ⊆ v) (hi : Set.InjOn p u)
    (e : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Icc 2 N, light n *
      |(if n ∈ u.image p ∪ e then (1 : ℝ) else 0) - tally p v n|) ≤
      (∑ i ∈ v \ u, light (p i)) + ∑ n ∈ e, light n := by
  apply le_trans _ (add_le_add (tally_weight p (v \ u) N) (tally_weight id e N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (light_pos n).le
  have ht : tally p (v \ u) n + tally p u n = tally p v n :=
    sum_sdiff h
  rw [tally_inj hi] at ht
  rw [tally_id, ← ht]
  have hn := tally_nn p (v \ u) n
  by_cases h₁ : n ∈ u.image p <;> by_cases h₂ : n ∈ e <;>
    simp only [mem_union, h₁, h₂, or_true, or_false, ite_true, ite_false] <;>
    apply abs_le.mpr <;> constructor <;> linarith only [hn]

end Counting

namespace ArrayP

variable {K M N : ℕ} (a : ArrayP K)

private lemma index_le (i : a.key) : a.d i ≤ a.p i := by
  have he : (a.d i : ℝ) ≤ ledge K (a.d i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [a.scale.vast])
  have hi : a.p i ∈ yard K (a.d i) := a.row_prime (i := i) (a.in_row.mpr rfl)
  have hx : Real.exp (ledge K (a.d i)) ≤ (a.p i : ℝ) :=
    (in_zone.mp (in_yard.mp hi).1).1
  exact Nat.cast_le.mp (he.trans
    ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hx)))

private lemma ensemble_tally (ω : a.Toss) {n : ℕ} (hn : n ≤ N) :
    Ig04Core.multiplicity (a.ensemble ω) N n = tally a.p (voted ω) n :=
  row_tally a.p a.d ω a.pos a.index_le a.row_inj hn

private lemma ensemble_yard (ω : a.Toss) (j : ℕ) : a.ensemble ω j ⊆ yard K j := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  exact a.row_prime (mem_filter.mp hi).1

variable {a} {ω : a.Toss}

private lemma Good.collect_error (hg : a.Good M ω) {p : ℕ}
    {v : (hg.toPanel.bank M).key → Bool} (hv : hg.toPanel.Result p M v) (N : ℕ) :
    (∑ n ∈ Icc 2 N, light n *
      |(if n ∈ hg.toPanel.collect M v then (1 : ℝ) else 0) -
        Ig04Core.multiplicity (a.ensemble ω) N n|) ≤ 1/50 := by
  refine le_trans (le_of_eq ?_)
    ((count_loss a.p (a.keep ω) (voted ω) (a.keep_sub ω) (a.inj_keep ω)
      ((hg.toPanel.bank M).extra v) N).trans
        ((add_le_add hg.rejected_light hv.candidates).trans (by norm_num)))
  refine sum_congr rfl fun n hn => ?_
  rw [a.ensemble_tally ω (mem_Icc.mp hn).2]
  rfl

end ArrayP

section PartFinite

def capital (K : ℕ) := Real.exp (0.27*blockL K)
lemma capital_pos (K : ℕ) : 0 < capital K := Real.exp_pos _

structure Ready (K : ℕ) : Prop extends Fit K where
  gridding : 4*(∑' i, summand i) ≤ blockL K
  cheap : callCost (tick K) ≤ 2
  scaleCost : ∃ p : ℕ, 1 ≤ p ∧ 1 ≤ (p:ℝ)*chip ∧ reserveCost K*finalCost p ≤ capital K

lemma ready_event (hRH : RiemannHypothesis) : ∀ᶠ K in atTop, Ready K := by
  obtain ⟨p,hp,hc⟩ := p_exists
  filter_upwards [fit_event hRH,head_event.eventually (eventually_ge_atTop (4*(∑' i, summand i))),
    (call_event 1).eventually (ge_mem_nhds (show (0:ℝ)<2 by norm_num)),
    head_event.eventually (eventually_ge_atTop (100*finalCost p))] with K h hg ht hu
  refine ⟨h,hg,by simpa using ht,p,hp,hc,?_⟩
  have hh : finalCost p ≤ Real.exp (0.01*blockL K) :=
    (by linarith : finalCost p ≤ 0.01*blockL K+1).trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left hh (reserveCost_pos K).le).trans_eq
  rw [reserveCost,capital,←Real.exp_add];congr 1;ring

structure Trial (K M : ℕ) (s : Finset ℕ) : Prop where
  info : ∀ n ∈ s, eligible n ∧ (tick K:ℝ) ≤ Real.log n
  decay : (∑ n ∈ s, shadow n) ≤ 1/50
  counts : ∀ b : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ M →
    |scanAF b (changes s) m| ≤ capital K*(m:ℝ)^thetaB
  trace : ∃ E : ℕ → Finset ℕ, (∀ j, E j ⊆ yard K j) ∧
    (∀ j ∈ Icc 1 M, ∀ t : ℝ,
      ‖(∑ n ∈ E j, Shape.atom (Real.log n) t) - layer K j t‖ ≤
        Real.exp (0.26 * ledge K j) * growth t) ∧
    ∀ N : ℕ, (∑ n ∈ Icc 2 N, light n *
      |(if n ∈ s then (1:ℝ) else 0) - Ig04Core.multiplicity E N n|) ≤ 1/50

variable {K M : ℕ}
lemma finite_good (hr : Ready K) (M : ℕ) : ∃ s, Trial K M s := by
  let a := table hr.toStrong M
  obtain ⟨ω,hg⟩ := ArrayP.good_exists (table_exact hr.toStrong M) (table_priced hr.toStrong M)
    hr.toFit hr.gridding
  obtain ⟨p,hp,hc,hb⟩ := hr.scaleCost
  obtain ⟨v,hv⟩ := hg.draw hr.cheap hp hc
  refine ⟨hg.toPanel.collect M v,fun _ hn => ArrayP.Panel.collect_info hn,
    hv.shadow_cost hg.store_cost,?_,?_⟩
  · intro b m hh hl
    exact (hv.real.tracks.bound hv.checked b hh hl).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  exact ⟨a.ensemble ω, a.ensemble_yard ω,
    fun _ hj t => hg.ensemble_close (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 t,
    hg.collect_error hv⟩

end PartFinite

section PartInfinite

variable {K M N : ℕ} {s : Finset ℕ} {R : ℕ → Bool}

structure Stack (K : ℕ) (R : ℕ → Bool) : Prop where
  ready : Ready K
  info : ∀ n, R n = true → eligible n ∧ (tick K:ℝ) ≤ Real.log n
  decay : ∀ N, ∑ n ∈ sectionAt R N, shadow n ≤ 1/50
  test : tested (capital K) (quotient R)
  history : Ig04Core.History K R

lemma Trial.extract (h : Trial K M s) (he : ∀ n ≤ N, n ∈ s ↔ R n = true) :
    (∑ n ∈ sectionAt R N, shadow n) ≤ 1/50 ∧ Agree N (changes s) (quotient R) := by
  have hh : sectionAt R N ⊆ s := fun i hi =>
    (he i (mem_section.mp hi).2.1).mpr (mem_section.mp hi).2.2
  have hl (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide : 2 ≤ 10) (h.info i hi).1.1
  exact ⟨(sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => (shadow_pos i).le)).trans h.decay,
    (changes_subset hh hl (fun i hi hu => mem_section.mpr ⟨hl i hi,hu,(he i hu).mp hi⟩)).trans
      (local_quotient R N)⟩

theorem stack_exists (h : Ready K) : ∃ R, Stack K R := by
  choose s hs using finite_good h
  obtain ⟨R,hr⟩ := diagonal s
  refine ⟨R,h,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨B,_,he⟩ := hr n
    exact (hs B).info n ((he n le_rfl).mpr hn)
  · intro N
    obtain ⟨B,_,he⟩ := hr N
    exact ((hs B).extract he).1
  · intro b m hm
    obtain ⟨B,hB,he⟩ := hr m
    rw [←((hs B).extract he).2.scan b le_rfl]
    exact (hs B).counts b m hm hB
  refine ⟨1,le_rfl,?_⟩
  intro N _
  obtain ⟨B,hB,he⟩ := hr N
  obtain ⟨E,hE,hclose,hcost⟩ := (hs B).trace
  refine ⟨E,fun j _ => hE j,?_,?_⟩
  · intro j hj t
    exact hclose j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hB⟩) t
  refine le_trans (le_of_eq ?_) ((hcost N).trans (by norm_num))
  refine sum_congr rfl fun n hn => ?_
  have hi := he n (mem_Icc.mp hn).2
  by_cases hmem : n ∈ s B
  · rw [ite_eq_left hmem, ite_eq_left (hi.mp hmem)]
  · rw [ite_eq_right hmem, ite_eq_right (mt hi.mpr hmem)]

namespace Stack

variable (h : Stack K R)
include h

lemma valid (n : ℕ) (hn : R n = true) : eligible n := (h.info n hn).1
lemma small_one (M : ℕ) : massOne M (quotient R) ≤ 1.1 := by
  have hh : massOne M (quotient R) = massOne M (changes (sectionAt R M)) :=
    sum_congr rfl fun n hn => by rw [local_quotient R M n (mem_Icc.mp hn).2]
  rw [hh]
  apply (mass_product M _ (fun n hn => (mem_section.mp hn).1)).trans
  apply (Real.exp_le_exp.mpr (show 2 * ∑ n ∈ sectionAt R M, shadow n ≤ 0.04 by
    linarith [h.decay M])).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

lemma summable : Summable (fun i : ℕ => |quotient R i| / i) := summable_mass_one h.small_one

end Stack

end PartInfinite

section SlotError

private lemma shifted_weight {N : ℕ} {R V : ℕ → Bool} {B : ℝ}
    {E : ℕ → Finset ℕ} (u : Finset ℕ)
    (hd : ∀ n ≤ N, V n ≠ R n → n ∈ u)
    (h : (∑ n ∈ Icc 2 N, light n *
      |(if R n then (1:ℝ) else 0) - Ig04Core.multiplicity E N n|) ≤ B) :
    (∑ n ∈ Icc 2 N, light n *
      |(if V n then (1:ℝ) else 0) - Ig04Core.multiplicity E N n|) ≤
      B + ∑ n ∈ u, light n := by
  apply le_trans _ (add_le_add h (tally_weight id u N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (light_pos n).le
  rw [add_comm]
  refine (abs_sub_le _ (if R n then (1:ℝ) else 0) _).trans (add_le_add ?_ le_rfl)
  by_cases hh : V n = R n
  · rw [hh, sub_self, abs_zero]
    exact tally_nn _ _ _
  rw [tally_id, ite_eq_left (hd n (mem_Icc.mp hn).2 hh)]
  cases V n <;> cases R n <;> norm_num

end SlotError

section Normalization

open Shape.Fill
variable {K : ℕ} {R : ℕ → Bool}

private lemma slots_weight (N : ℕ) :
    (∑ n ∈ insert 7 ((range N).image Fill.slot), light n) ≤ light 7 + fixedB := by
  have h7 : 7 ∉ (range N).image Fill.slot := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have := slot_big i
    omega
  rw [sum_insert h7]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (Swing.slots N))
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  rw [Extend.increase, ite_eq_right (slot_comp i)]

private lemma augmentHistory (h : Ig04Core.History K R) (α : ℝ) :
    Ig04Core.History K (addSet R α) := by
  obtain ⟨B,hB,hR⟩ := h
  refine ⟨B + (light 7 + fixedB), hB.trans
    (le_add_of_nonneg_right (add_nonneg (light_pos _).le fixed_pos.le)), ?_⟩
  intro N hN
  obtain ⟨E,hE,hc,he⟩ := hR N hN
  refine ⟨E,hE,hc,?_⟩
  apply le_trans (shifted_weight (insert 7 ((range N).image Fill.slot)) ?_ he)
    (add_le_add le_rfl (slots_weight N))
  intro n hn hd
  have hv : addSet R α n = true := by
    cases hR : R n
    · exact Bool.eq_true_of_not_eq_false (by simpa only [hR] using hd)
    · simp [addSet,hR]
  rw [addSet, decide_eq_true_eq] at hv
  rcases hv with h|h|⟨j,_,hj⟩
  · exact False.elim (hd (by simp [addSet,h]))
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert_of_mem (mem_image.mpr
      ⟨j, mem_range.mpr ((slot_gt j).trans_le (hj.le.trans hn)), hj⟩)

theorem Stack.normalize (h : Stack K R) :
    ∃ (R' : ℕ → Bool) (D : ℝ), Law R' D ∧ Ig04Core.History K R' := by
  have ⟨hs,ht⟩ := slope_bounds _ (quotient_one R) h.small_one
  have hm := (h.test.control (capital_pos K) h.summable (by linarith)).delete_seven
  exact ⟨addSet R (slopeAF (quotient R)*(1-1/7)), _,
    ⟨mul_pos (hm.pos.trans_le hm.le) (Real.exp_pos _),
      bound_limit h.valid (by linarith) (by linarith) hm⟩,
    augmentHistory h.history _⟩

end Normalization

end Weave

namespace Ig04Core

theorem history_exists (hrh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in Filter.atTop, ∃ (R : ℕ → Bool) (D : ℝ), Shape.Law R D ∧ History K R := by
  filter_upwards [Weave.ready_event hrh] with K h
  obtain ⟨R,hR⟩ := Weave.stack_exists h
  exact hR.normalize

end Ig04Core
