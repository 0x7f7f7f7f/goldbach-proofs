import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Translation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Grading
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Skew

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [CommRing K] {S : Finset L}

theorem drift_sub (c : K) (n z : L → K) : drift c (n - z) = drift c n - drift c z := by
  have he (a : L) : readOut (n - z) a = readOut n a - readOut z a := by
    by_cases ha : out a <;> simp [readOut, ha]
  funext b
  simp only [Pi.sub_apply, drift, he, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem coord_readOut (hS : table S) (n : L → K) (a : L) :
    coord (rad S n) a = readOut n a := by
  by_cases ha : out a
  · rw [coord_rad hS n ha, readOut, ite_eq_left ha]
  · rw [(top_rad hS n).2 a ha, readOut, ite_eq_right ha]

private theorem rad_ext_out (hS : table S) {n z : L → K}
    (h : ∀ b, out b → n b = z b) : rad S n = rad S z := by
  unfold rad
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [h b ((hS b).mp hb)]

private theorem negative_levi (i : Fin 6) : (-e i.castSucc) 6 = 0 := by
  have h : i.castSucc ≠ (6 : I) := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
    omega
  simp [e, h]

/-- The six negative simple root operators and the highest Levi root
operator preserve the outer space. Their coefficient action is drift. -/
private theorem levi_drift (hS : table S) (c : K) (n : L → K) :
    ad (f K + c • rv K beta) (rad S n) = rad S (drift c n) := by
  have hr (i : Fin 6) : ad (rv K (-e i.castSucc)) = rootOp K (-e i.castSucc) :=
    ad_rv _ (rt_neg (rt_e _))
  simp only [f, ad_add, ad_smul, ad_sum, hr, ad_rv K rt_beta, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply]
  have hn := top_rad hS n
  have ht : top ((∑ i : Fin 6, rootOp K (-e i.castSucc) (rad S n)) +
      c • rootOp K beta (rad S n)) :=
    top_add (top_sum _ _ fun i _ => top_levi (rt_neg (rt_e _)) (negative_levi i) hn)
      (top_smul c (top_levi rt_beta rfl hn))
  rw [top_decomp hS ht]
  apply rad_ext_out hS
  intro b hb
  simp only [coord_add, coord_sum, coord_smul, coord_rootOp _ _ hb.1, hn.1, charge_zero,
    neg_zero, ite_self, zero_add, sub_neg_eq_add, coord_readOut hS, drift]

variable {k : Type} [Field k]

theorem radOp_psi (hS : table S) (c : O k) (n : L → F k) :
    radOp (rad S n) (psi c) = psi c + rad S (drift (inc k c) n) := by
  have he : ad (rad S n) (psi c) = -rad S (drift (inc k c) n) := by
    rw [ad_skew, psi, levi_drift hS]
  rw [radOp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
    mul_apply_eq_comp, he, map_neg, ad_top (top_rad hS n) (top_rad hS _),
    neg_zero, smul_zero, add_zero, sub_neg_eq_add]

theorem radOp_field (hS : table S) (c : O k) (l : L → O k) (n : L → F k) :
    radOp (rad S n) (fieldAt S c l) =
      psi c + rad S (fun b => inc k (l b) + drift (inc k c) n b) := by
  have he : radOp (rad S n) (rad S (inc k ∘ l)) = rad S (inc k ∘ l) := by
    rw [radOp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      mul_apply_eq_comp, ad_top (top_rad hS n) (top_rad hS _), map_zero, smul_zero, add_zero, sub_zero]
  rw [fieldAt, map_add, he, radOp_psi hS, add_assoc, add_comm (rad S (drift _ _))]
  simp only [rad, add_smul, Finset.sum_add_distrib, Function.comp_apply]

theorem central_iff (hS : table S) (c : O k) (n : L → F k) :
    central S c n ↔ (∀ a, a ∉ S → n a = 0) ∧ ∀ b, out b → drift (inc k c) n b = 0 := by
  rw [central, radOp_psi hS, add_eq_left]
  apply and_congr_right
  intro _
  constructor
  · intro he b hb
    rw [← coord_rad hS (drift (inc k c) n) hb, he, coord_zero]
  · intro he
    unfold rad
    exact Finset.sum_eq_zero (fun b hb => by rw [he b ((hS b).mp hb), zero_smul])

end ERL
