import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Data
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Bruhat
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.GroupComm
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Bounds

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {g : Op K} {a b : L}

private theorem word_of_mem (hg : g ∈ rootWords (x (K := K))) :
    ∃ w : List (L × K), (∀ p ∈ w, Rt p.1) ∧
      ∀ v : Space K, g v = w.foldl (fun y p => x p.1 p.2 y) v := by
  unfold rootWords at hg
  induction hg using Submonoid.closure_induction_right with
  | one => exact ⟨[], by simp, fun _ => rfl⟩
  | mul_right _ _ y hy ih =>
    obtain ⟨c, hc, z, rfl⟩ := hy
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨(c, z) :: w, ?_, fun v => he (x c z v)⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact hc
    · exact hw p h

private theorem mem_of_word (w : List (L × K)) (hw : ∀ p ∈ w, Rt p.1) :
    ∃ g ∈ rootWords (x (K := K)), ∀ v : Space K,
      w.foldl (fun y p => x p.1 p.2 y) v = g v := by
  induction w with
  | nil => exact ⟨1, (rootWords _).one_mem, fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨g, hg, he⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have hp : x p.1 p.2 ∈ rootWords (x (K := K)) :=
      Submonoid.subset_closure ⟨p.1, hw p List.mem_cons_self, p.2, rfl⟩
    exact ⟨g * x p.1 p.2, (rootWords _).mul_mem hg hp, fun v => he (x p.1 p.2 v)⟩

theorem flag_rootWords (hg : g ∈ rootWords (x (K := K))) {r : K} (hr : r ≠ 0) :
    flag (r • g (start K)) := by
  obtain ⟨w, hw, he⟩ := word_of_mem hg
  exact ⟨w, r, hr, hw, congrArg (fun v => r • v) (he (start K))⟩

theorem flag_of_rootWords (hg : g ∈ rootWords (x (K := K))) : flag (g (start K)) := by
  simpa only [one_smul] using flag_rootWords hg (one_ne_zero : (1 : K) ≠ 0)

namespace Cell

private theorem fixed (ha : Rt a) (hb : Rt b) (hne : b ≠ -a) (hs : ¬ Rt (a + b)) (t : K) :
    x a t (rv K b) = rv K b := by
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hne, ite_eq_right hs,
    coord_rv K b (rt_neg ha), ite_eq_right (Ne.symm hne),
    zero_smul, smul_zero, smul_zero, add_zero, add_zero]

private theorem raise (ha : Rt a) (hb : Rt b) (hd : Rt (b - a)) (t : K) :
    x (b - a) (t * sign K (b - a) a) (rv K a) = rv K a + t • rv K b := by
  have hn : a ≠ -(b - a) := by
    intro h
    apply rt_ne_zero hb
    calc
      b = (b - a) + a := (sub_add_cancel _ _).symm
      _ = 0 := (congrArg (fun y => b - a + y) h).trans (add_neg_cancel _)
  have hs : Rt (b - a + a) := by rwa [sub_add_cancel]
  rw [x_apply, rootOp_rv K hd ha, ite_eq_right hn, ite_eq_left hs,
    coord_rv K a (rt_neg hd), ite_eq_right (Ne.symm hn),
    zero_smul, smul_zero, add_zero, sub_add_cancel, smul_smul, mul_assoc, sign_sq, mul_one]

/-- Two elementary root operations transport one end of a root string to the other. -/
private theorem exchange (K : Type) [Field K] (ha : Rt a) (hb : Rt b) (hd : Rt (b - a)) :
    ∃ u ∈ rootWords (x (K := K)), u (rv K a) = rv K b := by
  have hr : Rt (a - b) := by simpa only [neg_sub] using rt_neg hd
  have hip : ip (a - b) a = 1 := by
    rw [ip_sub_left, ip_self ha, (rt_sub_iff hb ha).mp hd]
    norm_num
  have hn : a ≠ -(a - b) := by
    intro h
    have hz := ip_neg_right (a - b) (a - b)
    rw [ip_self hr, ← h, hip] at hz
    omega
  have hs : ¬ Rt (a - b + a) := by rw [rt_add_iff hr ha, hip]; omega
  let z := (1 : K) * sign K (b - a) a
  let t := (-1 : K) * sign K (a - b) b
  have hm : x (a - b) t ∈ rootWords (x (K := K)) :=
    Submonoid.subset_closure ⟨a - b, hr, t, rfl⟩
  have hp : x (b - a) z ∈ rootWords (x (K := K)) :=
    Submonoid.subset_closure ⟨b - a, hd, z, rfl⟩
  refine ⟨_, (rootWords _).mul_mem hm hp, ?_⟩
  rw [mul_apply_eq_comp, raise ha hb hd, one_smul, map_add, fixed hr ha hn hs,
    raise hb ha hr, neg_one_smul]
  abel

private theorem exchange_both (K : Type) [Field K] (ha : Rt a) (hb : Rt b)
    (hd : Rt (b - a)) :
    (∃ u ∈ rootWords (x (K := K)), u (rv K a) = rv K b) ∧
    (∃ u ∈ rootWords (x (K := K)), u (rv K b) = rv K a) :=
  ⟨exchange K ha hb hd, exchange K hb ha (by simpa only [neg_sub] using rt_neg hd)⟩

/-- The intermediate root −β is a single root step from each endpoint. -/
private theorem start_last (K : Type) [Field K] :
    (∃ u ∈ rootWords (x (K := K)), u (start K) = last K) ∧
    (∃ u ∈ rootWords (x (K := K)), u (last K) = start K) := by
  have hθ := rt_neg rt_theta
  have hβ := rt_neg rt_beta
  obtain ⟨⟨u, hu, eu⟩, ⟨u', hu', eu'⟩⟩ := exchange_both K hθ hβ (by decide +kernel)
  obtain ⟨⟨v, hv, ev⟩, ⟨v', hv', ev'⟩⟩ := exchange_both K hβ (rt_e 6) (by decide +kernel)
  constructor
  · refine ⟨_, (rootWords _).mul_mem hv hu, ?_⟩
    rw [mul_apply_eq_comp, start, eu, ev]
    rfl
  · refine ⟨_, (rootWords _).mul_mem hu' hv', ?_⟩
    rw [mul_apply_eq_comp, last, ev', eu']
    rfl

private theorem lower_last (hg : g ∈ lower (x (K := K))) : g (last K) = last K := by
  unfold lower at hg
  induction hg using Submonoid.closure_induction_left with
  | one => rfl
  | mul_left y hy _ _ ih =>
    obtain ⟨c, hc, hl, z, rfl⟩ := hy
    rw [mul_apply_eq_comp, ih]
    have hc₀ : 0 ≤ c 6 := by
      have := (height_bound hc).1
      unfold level at hl
      omega
    apply fixed hc (rt_e 6) _ _ z
    · intro h
      have he := congrFun h 6
      change 1 = -c 6 at he
      omega
    · intro hs
      have hm := (degree_bound hs).2
      change c 6 + 1 ≤ 1 at hm
      have hneg : ht (c + e 6) < 0 := by
        have hn := root_ht_ne hs
        unfold level at hl
        rw [ht_add, ht_e] at hn ⊢
        omega
      have hn := rt_neg_coord hs hneg 6
      change c 6 + 1 ≤ 0 at hn
      omega

private theorem normal_last [CharP K 3] (hg : g ∈ normalizer (x (K := K))) :
    ∃ (r : K) (b : L), r ≠ 0 ∧ Rt b ∧ g (last K) = r • rv K b := by
  unfold normalizer at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    refine ⟨1, e 6, one_ne_zero, rt_e 6, ?_⟩
    rw [one_smul]
    rfl
  | mul_left y hy _ _ ih =>
    obtain ⟨i, t, ht, rfl⟩ := hy
    obtain ⟨s, d, hs, hd, he⟩ := ih
    obtain ⟨u, hu, hv⟩ := nRep_rv i t ht d hd
    refine ⟨s * u, _, mul_ne_zero hs hu, rt_refl (rt_base i) hd, ?_⟩
    rw [mul_apply_eq_comp, he, map_smul, hv, smul_smul]

end Cell

theorem last_flag (K : Type) [Field K] [CharP K 3] : flag (last K) := by
  obtain ⟨u, hu, he⟩ := (Cell.start_last K).1
  rw [← he]
  exact flag_of_rootWords hu

/-- Apply the negative Bruhat decomposition after moving the base vector to the lowest line. -/
theorem flag_cell [CharP K 3] {v : Space K} (hv : flag v) :
    ∃ (r : K) (b : L) (g : Op K), r ≠ 0 ∧ Rt b ∧ g ∈ lower (x (K := K)) ∧
      v = r • g (rv K b) := by
  obtain ⟨w, t, ht, hw, he⟩ := hv
  obtain ⟨g, hg, eg⟩ := mem_of_word w hw
  obtain ⟨u, hu, eu⟩ := (Cell.start_last K).2
  obtain ⟨p, hp, n, hn, q, hq, en⟩ := bruhat bruhatRoots (x (K := K))
    (fun a _ => x_zero K a) x_add x_comm nRep_x _ ((rootWords _).mul_mem hg hu)
  obtain ⟨s, b, hs, hb, eb⟩ := Cell.normal_last hn
  refine ⟨t * s, b, p, mul_ne_zero ht hs, hb, hp, ?_⟩
  rw [he, eg, ← eu, ← mul_apply_eq_comp, en, mul_apply_eq_comp,
    Cell.lower_last hq, mul_apply_eq_comp, eb, map_smul, smul_smul]

end EFC
