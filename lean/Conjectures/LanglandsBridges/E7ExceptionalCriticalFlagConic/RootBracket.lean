import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RootAction
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Signs

noncomputable section
open scoped Classical
namespace EFC

variable (K : Type) [CommRing K] {a b c : L}

private lemma skew_rv (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = -rootOp K b (rv K a) := by
  rw [rootOp_rv K ha hb, rootOp_rv K hb ha]
  by_cases h : b = -a
  · subst b
    simp only [ite_true, neg_neg, cor_neg]
  have h' : a ≠ -b := by
    intro he
    apply h
    rw [he, neg_neg]
  rw [ite_eq_right h, ite_eq_right h', add_comm b a]
  by_cases hab : Rt (a + b)
  · rw [ite_eq_left hab, ite_eq_left hab, sign_swap K ha hb hab, neg_smul]
  · rw [ite_eq_right hab, ite_eq_right hab, neg_zero]

private def rootJac (a b c : L) : Space K :=
  rootOp K a (rootOp K b (rv K c)) + rootOp K b (rootOp K c (rv K a)) +
    rootOp K c (rootOp K a (rv K b))

private lemma rootJac_cycle (a b c : L) :
    rootJac K a b c = rootJac K b c a := by
  unfold rootJac
  abel

private lemma lower_after_raise (ha : Rt a) (hc : Rt c) :
    rootOp K (-a) (rootOp K a (rv K c)) =
      if c = -a then (-2 : K) • rv K c else if ip a c = -1 then -rv K c else 0 := by
  rw [rootOp_rv K ha hc]
  by_cases he : c = -a
  · rw [ite_eq_left he, ite_eq_left he, map_neg, rootOp_cor, ip_neg_left, ip_self ha, he]
    norm_num
  rw [ite_eq_right he, ite_eq_right he]
  by_cases h : ip a c = -1
  · have hac := (rt_add_iff ha hc).mpr h
    have hn : a + c ≠ - -a := by
      rw [neg_neg]
      intro ht
      apply rt_ne_zero hc
      exact add_left_cancel (ht.trans (add_zero a).symm)
    rw [ite_eq_left hac, ite_eq_left h, map_smul, rootOp_rv K (rt_neg ha) hac, ite_eq_right hn,
      neg_add_cancel_left, ite_eq_left hc, smul_smul, sign_mul_neg_add K ha c, neg_one_smul]
  · rw [ite_eq_right (mt (rt_add_iff ha hc).mp h), ite_eq_right h, map_zero]

private lemma rootJac_opposite (ha : Rt a) (hc : Rt c) :
    rootJac K a (-a) c = 0 := by
  have hp := lower_after_raise K (rt_neg ha) hc
  rw [neg_neg, ip_neg_left] at hp
  unfold rootJac
  rw [skew_rv K hc ha, map_neg, rootOp_rv K ha (rt_neg ha), ite_eq_left rfl,
    map_neg, rootOp_cor, ip_comm c a, hp, lower_after_raise K ha hc]
  by_cases h : c = a
  · subst c
    have hn : a ≠ -a := by
      intro he
      have hi := congrArg (ip a) he
      rw [ip_self ha, ip_neg_right, ip_self ha] at hi
      omega
    norm_num [hn, ip_self ha, neg_smul]
  by_cases h' : c = -a
  · subst c
    norm_num [h, ip_neg_right, ip_self ha, neg_smul]
  have hb := ip_bound ha hc h h'
  have hv : ip a c = -1 ∨ ip a c = 0 ∨ ip a c = 1 := by omega
  rcases hv with hi | hi | hi <;> norm_num [h, h', hi, neg_smul]

private lemma nested_zero (ha : Rt a) (hb : Rt b) (hc : Rt c) (hz : a + b + c = 0) :
    rootOp K a (rootOp K b (rv K c)) = -(sign K b c • cor K a) ∧
      sign K b c = sign K a b := by
  have hab : Rt (a + b) := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact rt_neg hc
  have he : b + c = -a := eq_neg_of_add_eq_zero_right ((add_assoc a b c).symm.trans hz)
  have hbc : Rt (b + c) := he.symm ▸ rt_neg ha
  have hn : c ≠ -b := by
    intro h
    apply rt_ne_zero hbc
    rw [h, add_neg_cancel]
  constructor
  · rw [rootOp_rv K hb hc, ite_eq_right hn, ite_eq_left hbc, map_smul,
      rootOp_rv K ha hbc, ite_eq_left he, smul_neg]
  · rw [eq_neg_of_add_eq_zero_right hz, sign_neg_right, sign_add_right, sign_self K hb,
      sign_swap K ha hb hab]
    ring

private lemma rootJac_zero_total (ha : Rt a) (hb : Rt b) (hc : Rt c) (hz : a + b + c = 0) :
    rootJac K a b c = 0 := by
  obtain ⟨h₁, s₁⟩ := nested_zero K ha hb hc hz
  obtain ⟨h₂, s₂⟩ := nested_zero K hb hc ha (by rw [add_comm _ a, ← add_assoc, hz])
  obtain ⟨h₃, _⟩ := nested_zero K hc ha hb (by rw [add_assoc, add_comm c, hz])
  rw [rootJac, h₁, h₂, h₃, s₂, s₁, eq_neg_of_add_eq_zero_right hz, cor_neg, cor_add,
    smul_neg, smul_add]
  abel

private lemma nested_regular (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hn : c ≠ -b) (hz : a + b + c ≠ 0) :
    rootOp K a (rootOp K b (rv K c)) =
      if Rt (a + b + c) ∧ ip b c = -1 then
        (sign K b c * (sign K a b * sign K a c)) • rv K (a + b + c) else 0 := by
  rw [rootOp_rv K hb hc, ite_eq_right hn]
  by_cases h : Rt (b + c)
  · have ht : b + c ≠ -a := by
      intro he
      apply hz
      rw [add_assoc, he, add_neg_cancel]
    rw [ite_eq_left h, map_smul, rootOp_rv K ha h, ite_eq_right ht,
      ← add_assoc, sign_add_right]
    by_cases hr : Rt (a + b + c)
    · rw [ite_eq_left hr, smul_smul, ite_eq_left ⟨hr, (rt_add_iff hb hc).mp h⟩]
    · rw [ite_eq_right hr, smul_zero, ite_eq_right (fun hh => hr hh.1)]
  · rw [ite_eq_right h, map_zero, ite_eq_right (fun hh => h ((rt_add_iff hb hc).mpr hh.2))]

private lemma ip_lower_bound (ha : Rt a) (hb : Rt b) (hn : b ≠ -a) : -1 ≤ ip a b := by
  by_cases he : b = a
  · rw [he, ip_self ha]
    decide
  exact (ip_bound ha hb he hn).1

private lemma ip_triple (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c) (hr : Rt (a + b + c)) :
    (ip a b = 0 ∧ ip b c = -1 ∧ ip c a = -1) ∨
    (ip b c = 0 ∧ ip c a = -1 ∧ ip a b = -1) ∨
    (ip c a = 0 ∧ ip a b = -1 ∧ ip b c = -1) := by
  have h₁ := ip_lower_bound ha hb hab
  have h₂ := ip_lower_bound hb hc hbc
  have h₃ := ip_lower_bound hc ha hca
  have h := ip_self hr
  simp only [ip_add_left, ip_add_right, ip_self ha, ip_self hb, ip_self hc,
    ip_comm b a, ip_comm c b, ip_comm a c] at h
  omega

private lemma sign_cancel (ha : Rt a) (hc : Rt c) (hab : ip a b = 0) (hca : ip c a = -1) :
    sign K b c * (sign K a b * sign K a c) =
      -(sign K c a * (sign K b c * sign K b a)) := by
  have he : sign K a b = sign K b a := sign_even K (by rw [hab]; decide)
  rw [he, sign_swap K hc ha ((rt_add_iff hc ha).mpr hca)]
  ring

private lemma rootJac_regular (ha : Rt a) (hb : Rt b) (hc : Rt c)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c) (hz : a + b + c ≠ 0) :
    rootJac K a b c = 0 := by
  have hc₁ : b + c + a = a + b + c := by abel
  have hc₂ : c + a + b = a + b + c := by abel
  rw [rootJac, nested_regular K ha hb hc hbc hz,
    nested_regular K hb hc ha hca (by rw [hc₁]; exact hz),
    nested_regular K hc ha hb hab (by rw [hc₂]; exact hz), hc₁, hc₂]
  by_cases hr : Rt (a + b + c)
  · rcases ip_triple ha hb hc hab hbc hca hr with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K ha hc h₁ h₃]
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K hb ha h₁ h₃]
    · simp [ite_eq_left hr, h₁, h₂, h₃, sign_cancel K hc hb h₁ h₃]
  · simp [hr]

private lemma rootJac_eq_zero (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    rootJac K a b c = 0 := by
  by_cases hab : b = -a
  · rw [hab, rootJac_opposite K ha hc]
  by_cases hbc : c = -b
  · rw [rootJac_cycle, hbc, rootJac_opposite K hb ha]
  by_cases hca : a = -c
  · rw [rootJac_cycle, rootJac_cycle K b, hca, rootJac_opposite K hc hb]
  by_cases hz : a + b + c = 0
  · exact rootJac_zero_total K ha hb hc hz
  exact rootJac_regular K ha hb hc hab hbc hca hz

private lemma opposite_action (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
       sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) =
      -rootOp K c (rootOp K a (rv K b)) := by
  rw [rootOp_rv K ha hb]
  split_ifs with he hs
  · rw [LinearMap.neg_apply, torOp_rv, charge_cor, map_neg, neg_neg, rootOp_cor, neg_smul]
  · rw [LinearMap.smul_apply, map_smul, skew_rv K hc hs, smul_neg, neg_neg]
  · simp

theorem root_bracket_rv_ring (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (rootOp K a * rootOp K b - rootOp K b * rootOp K a) (rv K c) =
      (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) := by
  rw [opposite_action K ha hb hc, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, skew_rv K ha hc, map_neg, sub_neg_eq_add]
  exact eq_neg_of_add_eq_zero_left (rootJac_eq_zero K ha hb hc)

theorem root_bracket_rv (K : Type) [Field K] [CharP K 3] {a b c : L}
    (ha : Rt a) (hb : Rt b) (hc : Rt c) :
    (rootOp K a * rootOp K b - rootOp K b * rootOp K a) (rv K c) =
      (if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K)) (rv K c) :=
  root_bracket_rv_ring K ha hb hc

end EFC
