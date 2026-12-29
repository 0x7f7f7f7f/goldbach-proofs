import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Form

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K]

private def orderedTerm (x : Space K) (r : Root) (i : I) (s t : Root) : K :=
  if s.val + t.val = r.val then
    sign K s.val t.val * (s.val i : K) * x.2 s * x.2 t else 0

private theorem toral_ad (x y : Space K) (i : I) :
    (ad x y).1 i = ∑ s : Root, -(x.2 s * coord y (-s.val) * (s.val i : K)) := by
  rw [ad, LinearMap.add_apply, LinearMap.sum_apply, Prod.fst_add, Pi.add_apply,
    Prod.fst_sum, Finset.sum_apply]
  change 0 + _ = _
  rw [zero_add]
  apply Finset.sum_congr rfl
  intro s _
  change x.2 s * -(coord y (-s.val) * (s.val i : K)) = _
  ring

private theorem coord_as_sum (x : Space K) (a : L) :
    coord x a = ∑ t : Root, if t.val = a then x.2 t else 0 := by
  by_cases ha : Rt a
  · rw [coord_rt _ ha, Finset.sum_eq_single (⟨a, ha⟩ : Root)]
    · rw [ite_eq_left rfl]
    · exact fun t _ ht => ite_eq_right (fun h => ht (Subtype.ext h))
    · simp
  · rw [coord_not _ ha]
    symm
    apply Finset.sum_eq_zero
    intro t _
    exact ite_eq_right (fun h : t.val = a => ha (h ▸ t.property))

-- For an ordered splitting r = s + t, the inner action contributes sign r t.
-- The diagonal sign of t changes this factor to the negative of sign s t.
private theorem ordered_sum (x : Space K) (r : Root) (i : I) (s : Root) :
    (∑ t : Root, orderedTerm x r i s t) =
      -(x.2 s * (sign K r.val (r.val - s.val) * coord x (r.val - s.val)) * (s.val i : K)) := by
  rw [coord_as_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have iff' : t.val = r.val - s.val ↔ s.val + t.val = r.val := by
    rw [eq_sub_iff_add_eq, add_comm t.val]
  by_cases h : s.val + t.val = r.val
  · have hs : sign K r.val (r.val - s.val) = -sign K s.val t.val := by
      rw [← iff'.mpr h, ← h, sign_add_left, sign_self K t.property, mul_neg_one]
    rw [orderedTerm, ite_eq_left h, ite_eq_left (iff'.mpr h), hs]
    ring
  · rw [orderedTerm, ite_eq_right h, ite_eq_right (mt iff'.mp h)]
    ring

private theorem toral_square (x : Space K) (r : Root) (i : I) :
    (ad x (ad x (rv K (-r.val)))).1 i = (r.val i : K) * charge r.val x.1 * x.2 r -
      ∑ s : Root, ∑ t : Root, orderedTerm x r i s t := by
  have hdiag : (r.val i : K) * charge r.val x.1 * x.2 r =
      ∑ s : Root, if s = r then (r.val i : K) * charge r.val x.1 * x.2 r else 0 := by
    simp
  rw [toral_ad, ad_rv_right x (rt_neg r.property), hdiag, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hsub : -s.val - -r.val = r.val - s.val := by abel
  rw [coord_neg, coord_rootOp _ _ (rt_neg s.property), charge_neg_left, neg_neg,
    hsub, sign_neg_left, ordered_sum]
  by_cases h : s = r
  · subst s
    rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · have hn : -s.val ≠ -r.val := fun e => h (Subtype.ext (neg_inj.mp e))
    rw [ite_eq_right hn, ite_eq_right h]
    ring

-- Pair the two orders of each splitting to replace twice the first coordinate by a difference.
private theorem toral_sym (x : Space K) (r : Root) (i : I) :
    (∑ s : Root, ∑ t : Root, if s.val + t.val = r.val then
      sign K s.val t.val * ((s.val i : K) - (t.val i : K)) * x.2 s * x.2 t else 0) =
      2 * ∑ s : Root, ∑ t : Root, orderedTerm x r i s t := by
  calc
    _ = ∑ s : Root, ∑ t : Root, (orderedTerm x r i s t + orderedTerm x r i t s) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      unfold orderedTerm
      rw [add_comm t.val s.val]
      by_cases h : s.val + t.val = r.val
      · have hr : Rt (s.val + t.val) := h.symm ▸ r.property
        simp only [ite_eq_left h, sign_swap K s.property t.property hr]
        ring
      · simp [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun s t => orderedTerm x r i t s), two_mul]

theorem toral_eq [CharZero K] (x : ↥(Cone K)) (r : Root) (i : I) :
    2 * (2 * x.val.1 i - (r.val i : K) * charge r.val x.val.1) * x.val.2 r +
      (∑ s : Root, ∑ t : Root, if s.val + t.val = r.val then
        sign K s.val t.val * ((s.val i : K) - (t.val i : K)) * x.val.2 s * x.val.2 t else 0) = 0 := by
  have he := congrArg (fun v : Space K => v.1 i) (extremal_rv_neg x r)
  change (ad x.val (ad x.val (rv K (-r.val)))).1 i = (2 * x.val.2 r) * x.val.1 i at he
  rw [toral_square] at he
  rw [toral_sym]
  linear_combination -2 * he

end ACG
