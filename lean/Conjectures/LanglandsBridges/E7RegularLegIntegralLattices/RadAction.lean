import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Translation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Radical

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K] {S : Finset L} {a : L} {m n : Space K}

theorem radOp_apply (n v : Space K) : radOp n v = expAct (-n) v := by
  simp only [radOp, expAct, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.smul_apply, mul_apply_eq_comp, ad_neg,
    LinearMap.neg_apply, map_neg, neg_neg, sub_eq_add_neg]

theorem radOp_zero (K : Type) [Field K] : radOp (0 : Space K) = 1 := by
  simp [radOp]

theorem radOp_fixed (hm : top m) (hn : top n) : radOp m n = n := by
  rw [radOp_apply, expAct, ad_top (top_neg hm) hn, map_zero, smul_zero, add_zero, add_zero]

theorem rad_sub {K : Type} [CommRing K] (S : Finset L) (f g : L → K) :
    rad S (f - g) = rad S f - rad S g := by
  simp only [rad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

variable [CharP K 3]

theorem radOp_root (ha : Rt a) (z : K) : radOp (z • rv K a) = x a (-z) := by
  apply LinearMap.ext
  intro v
  rw [radOp_apply, ← neg_smul, expAct_root ha]

theorem radOp_add (hm : top m) (hn : top n) : radOp (m + n) = radOp m * radOp n := by
  apply LinearMap.ext
  intro v
  rw [radOp_apply, neg_add, expAct_add (top_neg hm) (top_neg hn),
    mul_apply_eq_comp, radOp_apply, radOp_apply]

private theorem outer_top {g : Op K} (hg : g ∈ Outer K) :
    ∃ n : Space K, top n ∧ g = radOp n := by
  unfold Outer words at hg
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨a, ha, z, rfl⟩ := h
    refine ⟨(-z) • rv K a, top_smul _ (top_rv K ha), ?_⟩
    rw [radOp_root ha.1, neg_neg]
  | one => exact ⟨0, top_zero K, (radOp_zero K).symm⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨m, hm, rfl⟩ := ihg
    obtain ⟨n, hn, rfl⟩ := ihh
    exact ⟨m + n, top_add hm hn, (radOp_add hm hn).symm⟩

theorem outer_exists (hS : table S) {g : Op K} (hg : g ∈ Outer K) :
    ∃ n : L → K, g = radOp (rad S n) := by
  obtain ⟨n, hn, rfl⟩ := outer_top hg
  exact ⟨coord n, congrArg radOp (top_decomp hS hn)⟩

private theorem radOp_list (n : L → K) (w : List L) (hw : ∀ a ∈ w, out a) :
    top (w.map (fun b => n b • rv K b)).sum ∧
    action (w.map (fun b => (b, -(n b)))) = radOp (w.map (fun b => n b • rv K b)).sum := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.sum_nil, action, List.reverse_nil, List.prod_nil, radOp_zero]
    exact ⟨top_zero K, trivial⟩
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht := top_smul (n a) (top_rv K ha)
    obtain ⟨hm, he⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨top_add ht hm, ?_⟩
    have hcons (v : List (L × K)) : action ((a, -n a) :: v) = action v * x a (-n a) := by
      simp [action]
    rw [hcons, he, ← radOp_root ha.1, ← radOp_add hm ht, add_comm]

theorem radOp_prod (hS : table S) (n : L → K) : action (steps S n) = radOp (rad S n) := by
  have h := radOp_list n S.toList (fun a ha => (hS a).mp (Finset.mem_toList.mp ha))
  simpa only [steps, rad, Finset.sum_map_toList] using h.2

end ERL
