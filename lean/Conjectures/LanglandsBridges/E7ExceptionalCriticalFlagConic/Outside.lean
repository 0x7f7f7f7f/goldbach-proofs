import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.OutsideDefs

noncomputable section
open scoped Classical
namespace EFC

theorem row_eq {K : Type} [CommRing K] {a : L} (n : Space K) (ha : reg a) :
    coord (ad (f K) n) a =
      ∑ i : Fin 6, sign K (-e i.castSucc) (a + e i.castSucc) * coord n (a + e i.castSucc) := by
  rw [f, ad_sum, LinearMap.sum_apply, coord_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : a ≠ -e i.castSucc := by
    intro h
    have hp := ha.1.2
    rw [h, Pi.neg_apply, e] at hp
    split at hp <;> omega
  rw [ad_rv K (rt_neg (rt_e i.castSucc)), coord_rootOp _ _ ha.1.1, ite_eq_right hn,
    zero_add, sub_neg_eq_add]

variable {a : L}

private theorem rows_reg (h : rows a) : reg a := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold reg out
    decide +kernel

-- The displayed rows are closed under subtraction of any of the six simple roots
-- whenever the difference remains regular.
private theorem rows_sub (h : rows a) (i : Fin 6) :
    reg (a - e i.castSucc) → rows (a - e i.castSucc) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    revert i
    unfold reg out rows
    decide +kernel

private theorem not_top (ha : Rt a) (hn : a ≠ theta) : a 3 ≤ 1 := by
  have hp := norm_pos (a - theta) (sub_ne_zero.mpr hn)
  have hid : D (a - theta) (a - theta) = D a a + 1 - a 3 := by
    simp [D, theta, Fin.sum_univ_succ]
    ring
  rw [hid, ha] at hp
  omega

-- A regular root other than theta has a negative pairing with some simple root.
private theorem simple_step (ha : reg a) (hn : a ≠ theta) :
    ∃ i : Fin 6, reg (a + e i.castSucc) := by
  have h₃ := not_top ha.1.1 hn
  have h₆ := ha.1.2
  have hpos := ha.2
  by_contra! hnot
  have hp (i : Fin 6) : 0 ≤ ip a (e i.castSucc) := by
    have hi : e i.castSucc 6 = 0 := ite_eq_right (Fin.castSucc_ne_last i)
    have he : (a + e i.castSucc) 6 = 1 := by rw [Pi.add_apply, h₆, hi, add_zero]
    have hg : 0 < (a + e i.castSucc) 3 := by
      rw [Pi.add_apply, e]
      split <;> omega
    have hm : e i.castSucc ≠ -a := by
      intro h
      rw [h, Pi.neg_apply, h₆] at hi
      omega
    have hne : e i.castSucc ≠ a := by
      intro h
      rw [h, h₆] at hi
      omega
    have hb := ip_bound ha.1.1 (rt_e i.castSucc) hne hm
    have hx : ip a (e i.castSucc) ≠ -1 := by
      intro heq
      exact hnot i ⟨⟨(rt_add_iff ha.1.1 (rt_e _)).mpr heq, he⟩, hg⟩
    omega
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  norm_num [ip, D, e, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  have hcentral : a 0 = 3 := by omega
  have harm : 2 ≤ a 1 := by omega
  have hbranch : 3 ≤ a 4 := by omega
  omega

theorem reg_iff (a : L) : reg a ↔ rows a := by
  refine ⟨fun ha => ?_, rows_reg⟩
  by_contra hn
  -- A missing row of maximal height contradicts the simple step and closure.
  let S : Set Root := {b | reg b.val ∧ ¬ rows b.val}
  have hs : S.Nonempty := ⟨⟨a, ha.1.1⟩, ha, hn⟩
  obtain ⟨⟨b, hb⟩, ⟨hreg, hrow⟩, hmax⟩ :=
    Set.Finite.exists_maximalFor (fun b : Root => ht b.val) S S.toFinite hs
  change reg b at hreg
  change ¬ rows b at hrow
  have hne : b ≠ theta := by
    rintro rfl
    apply hrow
    unfold rows theta
    decide +kernel
  obtain ⟨i, hi⟩ := simple_step hreg hne
  have hbad : ¬ rows (b + e i.castSucc) := by
    intro hr
    have h := rows_sub hr i
    rw [add_sub_cancel_right] at h
    exact hrow (h hreg)
  have hmem : (⟨b + e i.castSucc, hi.1.1⟩ : Root) ∈ S := ⟨hi, hbad⟩
  have hgt : ht b < ht (b + e i.castSucc) := by
    rw [ht_add]
    have he : ht (e i.castSucc) = 1 := by simp [ht, e]
    omega
  exact (not_le.mpr hgt) (hmax hmem hgt.le)

end EFC
