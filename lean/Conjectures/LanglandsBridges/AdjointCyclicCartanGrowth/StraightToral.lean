import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StraightShape
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Toral

noncomputable section
open scoped Classical
open EIC
namespace ACG

namespace PBW

variable (K : Type) [Field K]

private def entry (r : Root) (i j : I) (w : ℤ) (s t : Root) : ↥(Cone K) → K :=
  if s.val + t.val = r.val then
    (sign K s.val t.val * (diff i j w s.val t.val : K)) • pairV K (.inl s) (.inl t)
  else 0

private def total (r : Root) (i j : I) (w : ℤ) : ↥(Cone K) → K :=
  ∑ s : Root, ∑ t : Root, entry K r i j w s t

private def chargeProd (r : Root) (x : ↥(Cone K)) : K :=
  charge r.val x.val.1 * x.val.2 r

private theorem pair_rr (s t : Root) (x : ↥(Cone K)) :
    pairV K (.inl s) (.inl t) x = x.val.2 s * x.val.2 t := rfl

private theorem pair_hr (i : I) (r : Root) (x : ↥(Cone K)) :
    pairV K (.inr i) (.inl r) x = x.val.1 i * x.val.2 r := rfl

private theorem charge_mem (r : Root) {h : ℕ} (hh : h < cost (.inl r)) :
    chargeProd K r ∈ high K h := by
  have he : chargeProd K r =
      ∑ i : I, (ip r.val (e i) : K) • pairV K (.inr i) (.inl r) := by
    funext x
    simp only [chargeProd, charge, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pair_hr, mul_assoc]
  rw [he]
  refine (high K h).sum_mem fun i _ => (high K h).smul_mem _ ?_
  exact pair_high K _ _ (by rw [cost_inr_eq, zero_add]; exact hh)

private theorem total_add (r : Root) (i j : I) (w : ℤ) :
    total K r i j w = total K r i i 0 + (w : K) • total K r j j 0 := by
  unfold total
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases he : s.val + t.val = r.val
  · simp only [entry, ite_eq_left he, diff, zero_mul, add_zero, Int.cast_add, Int.cast_mul,
      smul_smul, ← add_smul]
    congr 1
    ring
  · simp [entry, he]

private theorem entry_sum (r : Root) (i j : I) (w : ℤ) (a b : Root)
    (h : a.val + b.val = r.val) :
    ∑ t, entry K r i j w a t = entry K r i j w a b := by
  refine Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun t _ ht => ?_
  rw [entry, ite_eq_right]
  exact fun e => ht (Subtype.ext (add_left_cancel (e.trans h.symm)))

private theorem entry_symm (r : Root) (i j : I) (w : ℤ) (a b : Root)
    (h : a.val + b.val = r.val) :
    entry K r i j w b a = entry K r i j w a b := by
  have h' : b.val + a.val = r.val := (add_comm _ _).trans h
  have hw : diff i j w b.val a.val = -diff i j w a.val b.val := by unfold diff; ring
  have hs := sign_swap K b.property a.property (by rw [h']; exact r.property)
  rw [entry, entry, ite_eq_left h', ite_eq_left h, hs, hw, Int.cast_neg, neg_mul_neg,
    pairV_comm K (.inl b) (.inl a)]

variable [CharZero K]

private theorem total_formula (r : Root) (i : I) :
    total K r i i 0 =
      (2 * (r.val i : K)) • chargeProd K r - (4 : K) • pairV K (.inr i) (.inl r) := by
  funext x
  have h : total K r i i 0 x = (∑ s : Root, ∑ t : Root, if s.val + t.val = r.val then
        sign K s.val t.val * ((s.val i : K) - (t.val i : K)) * x.val.2 s * x.val.2 t else 0) := by
    unfold total
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases he : s.val + t.val = r.val
    · simp only [entry, ite_eq_left he, diff, zero_mul, add_zero, Int.cast_sub, Pi.smul_apply,
        smul_eq_mul, pair_rr, mul_assoc]
    · rw [entry, ite_eq_right he, ite_eq_right he]
      rfl
  rw [h, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pair_hr, chargeProd]
  linear_combination toral_eq x r i

private theorem total_mem (r : Root) (i : I) {h : ℕ} (hh : h < cost (.inl r)) :
    total K r i i 0 ∈ high K h := by
  rw [total_formula]
  exact (high K h).sub_mem ((high K h).smul_mem _ (charge_mem K r hh))
    ((high K h).smul_mem _ (pair_high K _ _ (by rw [cost_inr_eq, zero_add]; exact hh)))

theorem straight_toral (r : Root) (i : I) (he : r.val i = 0) :
    pairV K (.inr i) (.inl r) ∈ high K (cost (.inl r)) := by
  let H := high K (cost (.inl r))
  have hm : total K r i i 0 ∈ H := by
    refine H.sum_mem fun s _ => H.sum_mem fun t _ => ?_
    by_cases hr : s.val + t.val = r.val
    · rw [entry, ite_eq_left hr]
      by_cases hst : s.val i - t.val i = 0
      · simp only [diff, hst, add_zero, Int.cast_zero, mul_zero, zero_smul]
        exact H.zero_mem
      · exact H.smul_mem _ (pair_high K _ _ (mixed_cost hr i he hst))
    · rw [entry, ite_eq_right hr]
      exact H.zero_mem
  rw [total_formula, he, Int.cast_zero, mul_zero, zero_smul, zero_sub] at hm
  exact (H.smul_mem_iff (show (4 : K) ≠ 0 by norm_num)).mp (H.neg_mem_iff.mp hm)

private theorem isolate_pair (H : Submodule K (↥(Cone K) → K))
    (f : Root → ↥(Cone K) → K) (a b : Root) (hne : a ≠ b) (ht : ∑ s, f s ∈ H)
    (he : f b = f a) (hs : ∀ s, s ≠ a → s ≠ b → f s ∈ H) : f a ∈ H := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  have hr : ∑ s ∈ (Finset.univ.erase a).erase b, f s ∈ H := by
    refine H.sum_mem fun s h => ?_
    obtain ⟨hsb,h'⟩ := Finset.mem_erase.mp h
    exact hs s (Finset.mem_erase.mp h').1 hsb
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a), ← Finset.add_sum_erase _ f hb,
    ← add_assoc, H.add_mem_iff_left hr, he, ← two_smul K] at ht
  exact (H.smul_mem_iff (show (2 : K) ≠ 0 by norm_num)).mp ht

theorem straight_root (a b : Root) (hr : Rt (a.val + b.val))
    (hp : 0 < ht a.val * ht b.val) (hw : Witness a.val b.val) :
    pairV K (.inl a) (.inl b) ∈ high K (cost (.inl a) + cost (.inl b)) := by
  let r : Root := ⟨a.val + b.val, hr⟩
  let H := high K (cost (.inl a) + cost (.inl b))
  obtain ⟨i,j,w,hd,hs⟩ := hw
  have hne : a ≠ b := by intro h; subst b; simp [diff] at hd
  have he : a.val + b.val = r.val := rfl
  have hh := total_cost (a := a) (b := b) (r := r) rfl hp
  have ht : total K r i j w ∈ H := by
    rw [total_add]
    exact H.add_mem (total_mem K r i hh) (H.smul_mem _ (total_mem K r j hh))
  have hm : ∑ t, entry K r i j w a t ∈ H := by
    refine isolate_pair K H (fun s => ∑ t, entry K r i j w s t) a b hne ht ?_ ?_
    · rw [entry_sum K r i j w b a ((add_comm _ _).trans he), entry_sum K r i j w a b he,
        entry_symm K r i j w a b he]
    intro s hsa hsb
    refine H.sum_mem fun t _ => ?_
    by_cases hc : s.val + t.val = r.val
    · rw [entry, ite_eq_left hc]
      by_cases hst : diff i j w s.val t.val = 0
      · rw [hst, Int.cast_zero, mul_zero, zero_smul]
        exact H.zero_mem
      · have ho := hs s.val t.val s.property t.property hc (fun h => hsa (Subtype.ext h))
          (fun h => hsb (Subtype.ext h)) hst
        exact H.smul_mem _ (pair_high K _ _ (cost_lt_of_outside (hc.trans he.symm) ho))
    · rw [entry, ite_eq_right hc]
      exact H.zero_mem
  rw [entry_sum K r i j w a b he, entry, ite_eq_left he] at hm
  exact (H.smul_mem_iff (mul_ne_zero (sign_ne_zero K a.val b.val)
    (Int.cast_ne_zero.mpr hd))).mp hm

end PBW
end ACG
