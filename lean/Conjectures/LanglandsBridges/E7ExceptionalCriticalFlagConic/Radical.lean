import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Data
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Conjugate
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Grading

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {a : L} {m n : Space K}

theorem expAct_zero (v : Space K) : expAct 0 v = v := by
  simp [expAct]

/- Each successive summand has degree one. The induction also tracks the
   support of the sum so that the exponential addition law applies. -/
private theorem rad_induction (hS : table S) (hn : top n) (P : Space K → Prop)
    (h0 : P 0)
    (hstep : ∀ a, out a → ∀ (t : K) (m : Space K), top m → P m → P (t • rv K a + m)) :
    P n := by
  have aux (T : Finset L) (hT : ∀ a ∈ T, out a) :
      top (rad T (coord n)) ∧ P (rad T (coord n)) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [rad, Finset.sum_empty]
      exact ⟨top_zero K, h0⟩
    | @insert a T ha ih =>
      have ho := hT a (Finset.mem_insert_self a T)
      obtain ⟨hm, hp⟩ := ih (fun b hb => hT b (Finset.mem_insert_of_mem hb))
      rw [rad, Finset.sum_insert ha]
      exact ⟨top_add (top_smul _ (top_rv K ho)) hm, hstep a ho _ _ hm hp⟩
  rw [top_decomp hS hn]
  exact (aux S (fun a ha => (hS a).mp ha)).2

variable [CharP K 3]

private theorem radical_two_ne_zero (K : Type) [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  have h : ((2 : ℕ) : K) ≠ 0 := (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide)
  exact_mod_cast h

theorem expAct_root (ha : Rt a) (t : K) (v : Space K) :
    expAct (t • rv K a) v = x a t v := by
  have hs : ad (t • rv K a) * ad (t • rv K a) = (2 : K) • (t ^ 2 • quad K a) := by
    rw [ad_smul, ad_rv K ha, smul_mul_smul_comm, rootOp_sq K ha, ← sq, smul_comm]
  rw [expAct, ← mul_apply_eq_comp, hs, LinearMap.smul_apply,
    inv_smul_smul₀ (radical_two_ne_zero K), ad_smul, ad_rv K ha]
  rfl

theorem expAct_add (hm : top m) (hn : top n) (v : Space K) :
    expAct (m + n) v = expAct m (expAct n v) := by
  have hc := ad_bracket m n
  rw [ad_top hm hn, ad_zero] at hc
  have hmn : ad m (ad n v) = ad n (ad m v) :=
    LinearMap.congr_fun (sub_eq_zero.mp hc.symm) v
  have hs : ad (m + n) (ad (m + n) v) =
      ad m (ad m v) + ad n (ad n v) + (2 : K) • ad m (ad n v) := by
    simp only [ad_add, LinearMap.add_apply, map_add, hmn, two_smul]
    abel
  rw [expAct, hs, smul_add, smul_add, inv_smul_smul₀ (radical_two_ne_zero K)]
  simp only [expAct, ad_add, LinearMap.add_apply, map_add, map_smul,
    positive_triple hm hm hn, positive_triple hm hn hn, smul_zero, add_zero]
  abel

theorem expAct_cancel (hn : top n) (v : Space K) : expAct (-n) (expAct n v) = v := by
  rw [← expAct_add (top_neg hn) hn, neg_add_cancel, expAct_zero]

theorem expAct_eq_zero_iff (hn : top n) (v : Space K) : expAct n v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← expAct_cancel hn v, h]
    simp [expAct]
  · rintro rfl
    simp [expAct]

theorem point_flag (hS : table S) (hn : top n) : flag (point n) := by
  apply rad_induction hS hn (fun m => flag (point m))
  · refine ⟨[], 1, one_ne_zero, by simp, ?_⟩
    rw [point, expAct_zero, one_smul]
    rfl
  · intro a ha t m hm ih
    obtain ⟨w, r, hr, hw, he⟩ := ih
    refine ⟨w.concat (a, t), r, hr, ?_, ?_⟩
    · intro p hp
      rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hw p hp
      · exact ha.1
    · rw [point] at he
      rw [point, expAct_add (top_smul t (top_rv K ha)) hm, expAct_root ha.1,
        he, map_smul, List.concat_eq_append, List.foldl_concat]

theorem expAct_ad (hS : table S) (hn : top n) (v w : Space K) :
    expAct n (ad v w) = ad (expAct n v) (expAct n w) := by
  apply rad_induction hS hn (fun m => expAct m (ad v w) = ad (expAct m v) (expAct m w))
  · simp only [expAct_zero]
  · intro a ha t m hm ih
    simp only [expAct_add (top_smul t (top_rv K ha)) hm, expAct_root ha.1, ih]
    exact LinearMap.congr_fun (x_ad ha.1 t (expAct m v)) (expAct m w)

end EFC
