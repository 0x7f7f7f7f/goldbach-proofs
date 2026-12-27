import Conjectures.TriangleLogSaving.Pf06Tail.Part12
import Conjectures.TriangleLogSaving.Pf06Tail.Part11

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

theorem column_cap : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 → (cols X t:ℝ) ≤ 6*L X := by
  filter_upwards [eventually_size] with X h
  obtain ⟨hx,hl,hn,hu⟩ := h
  intro t ht
  have z : 0 < L X := by unfold L; linarith
  have f : 0 ≤ F X := Real.log_nonneg (by unfold L; linarith)
  have v : log (size X) ≤ L X :=
    log_le_log (by linarith : (0:ℝ)<size X) (Nat.cast_le.mpr (size_le X))
  have w : (log (size X)+t*F X)/log 2 ≤ 6*L X := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    have r : F X ≤ L X-1 := Real.log_le_sub_one_of_pos z
    linarith [mul_le_mul_of_nonneg_right ht f,
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 z]
  by_cases u : 0 ≤ (log (size X)+t*F X)/log 2
  · exact (Nat.floor_le u).trans w
  · unfold F L at u
    rw [cols, Nat.floor_of_nonpos (le_of_not_ge u),Nat.cast_zero]
    positivity

theorem critical_rankin {X k : ℕ} (p : 0 < X) (l : 0 < L X) (f : 1 ≤ F X)
    (h : log (F X) ≤ F X/2) (v : (k:ℝ) ≤ 6*L X) :
    log (volume X k) ≤ (2*log (F X)+12)*L X/F X := by
  let s := log (F X)/F X
  have fp : 0 < F X := zero_lt_one.trans_le f
  have g : 0 ≤ s := div_nonneg (log_nonneg f) fp.le
  have g' : s ≤ 1/2 := (div_le_iff₀ fp).mpr (by linarith)
  have a : s < 1 := by linarith
  have e : (L X)^s = F X := by
    rw [Real.rpow_def_of_pos l,show log (L X) = F X from rfl,
      show F X*s = log (F X) by unfold s;field_simp,Real.exp_log fp]
  have d : (k:ℝ)^(1-s) ≤ 6*(L X/F X) := calc
    _ ≤ (6*L X)^(1-s) := Real.rpow_le_rpow (by positivity) v (by linarith)
    _ = 6^(1-s)*(L X/F X) := by
      rw [Real.mul_rpow (by norm_num) l.le,Real.rpow_sub l,Real.rpow_one,e]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6)
        (show 1-s ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have b : sumPrime k s ≤ 12*(L X/F X) := by
    apply (sumPrime_simple g a k).trans
    rw [div_le_iff₀ (by linarith : 0 < 1-s)]
    nlinarith [mul_le_mul_of_nonneg_right g' (show 0 ≤ L X/F X by positivity)]
  apply (rankin p k g).trans
  exact (add_le_add_right b _).trans_eq (by unfold s;ring)

theorem critical_masks :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 →
      log (volume X (cols X t)) ≤ (2*log (F X)+12)*L X/F X := by
  have d := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp F_top
  filter_upwards [column_cap,good_logs,F_top.eventually (eventually_ge_atTop 1),
    d.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with X u h f w
  intro t ht
  change log (F X)/F X < 1/2 at w
  exact critical_rankin (by linarith [h.1]) h.2.1 f
    (by linarith [(div_lt_iff₀ h.2.2).mp w]) (u t ht)

theorem subpower_masks {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 → (volume X (cols X t):ℝ) ≤ (X:ℝ)^ε := by
  have d : Tendsto (fun X => log (F X)/F X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp F_top
  have b := (d.const_mul 2).add (F_top.const_div_atTop 12)
  rw [mul_zero,zero_add] at b
  filter_upwards [critical_masks,good_logs,b.eventually (gt_mem_nhds he)] with X u h g
  intro t ht
  have x : 0 < X := by linarith [h.1]
  have p := volume_pos x (cols X t)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
  apply (u t ht).trans
  change _ ≤ ε*L X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g.le h.2.1.le)
  exact le_of_eq (by ring)

theorem critical_barrier {B : ℝ} (hB : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 →
      (size X:ℝ) * volume X (cols X t) < B * (X:ℝ)^2 := by
  have d : Tendsto (fun X : ℕ => B * (X:ℝ)^(1/2:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hB
  filter_upwards [subpower_masks (by norm_num : (0:ℝ)<1/2),
    d.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with X h t z
  intro u hu
  have e : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/2:ℝ) = X := by
    rw [← Real.rpow_add (by positivity),show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]
  calc
    _ ≤ (X:ℝ) * (X:ℝ)^(1/2:ℝ) := mul_le_mul (Nat.cast_le.mpr (size_le _)) (h u hu)
      (by positivity) (by positivity)
    _ < (B*(X:ℝ)^(1/2:ℝ)) * ((X:ℝ)*(X:ℝ)^(1/2:ℝ)) := lt_mul_of_one_lt_left (by positivity) t
    _ = _ := by
      rw [mul_mul_mul_comm,e]
      ring

end
end GoldbachResearchTail.PF06.Strata

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

theorem critical_width : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
    (cols X t:ℝ)*log 2 ≤ L X+2*F X := by
  filter_upwards [good_logs,eventually_size] with X h z
  intro t a b
  have r : log (size X) ≤ L X :=
    log_le_log (by linarith [z.2.2.1] : (0:ℝ) < size X) (Nat.cast_le.mpr (size_le _))
  have v : 0 ≤ log (size X) := log_nonneg (by linarith [z.2.2.1])
  have s := h.2.2
  have u := log_pos (by norm_num : (1:ℝ)<2)
  exact ((le_div_iff₀ u).mp (Nat.floor_le (show 0 ≤ (log (size X)+t*F X)/log 2 by
    positivity))).trans (add_le_add r (mul_le_mul_of_nonneg_right b s.le))

theorem tame_critical : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 →
    Valid X (cols X t) ∧ Tame (F X) (testPrimes (cols X t) 8) := by
  filter_upwards [column_cap,eventually_valid,good_logs,
    F_top.eventually (eventually_ge_atTop 1000),L_top.eventually (eventually_ge_atTop 1)]
      with X cap ok h f b
  intro t ht
  refine ⟨ok t ht,?_⟩
  let y := ⌈16*L X*F X⌉₊
  have l := h.2.1
  have z := h.2.2
  have g : 16*L X*F X ≤ y := Nat.le_ceil _
  have big : 7 ≤ (y:ℝ) := by nlinarith
  have u : (y:ℝ) ≤ 17*L X*F X := by
    have c : (y:ℝ) < 16*L X*F X+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have a : log y ≤ F X+log (F X)+5 := by
    have v := log_le_log (by linarith) u
    rw [log_mul (by positivity) z.ne',log_mul (by norm_num) l.ne',
      show log (L X) = F X from rfl] at v
    have le := log_le_log (by norm_num : (0:ℝ)<17) (by norm_num : (17:ℝ) ≤ 2^5)
    rw [log_pow] at le
    push_cast at le
    linarith [Real.log_two_lt_d9]
  have p := (Chebyshev.psi_ge_of_seven_le (by exact_mod_cast big : 7 ≤ y)).trans
    (Chebyshev.psi_le_primeCounting_mul_log y)
  have v : (cols X t:ℝ)*log y ≤ y.primeCounting*log y := by
    apply le_trans _ p
    have e := a.trans (log_ceiling f)
    apply le_trans (mul_le_mul (cap t ht) e (log_nonneg (by linarith)) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) y)]
  have valid : Valid y (cols X t) :=
    valid_count (by exact_mod_cast le_of_mul_le_mul_right v (log_pos (by linarith)))
  intro p hp
  obtain ⟨w,e,r⟩ := test_info (dvd_refl 8) valid hp
  exact ⟨w,e,(Nat.cast_le.mpr r).trans ((log_le_iff_le_exp (by linarith)).mp a)⟩

variable {α ρ γ : ℝ}

theorem width_fraction (h : 0 < α) (e : α < ρ * log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      α*(cols X t:ℝ) ≤ ρ * L X := by
  have a := (F_small.const_mul (2*α)).const_add α
  rw [mul_zero,add_zero] at a
  filter_upwards [good_logs,critical_width,a.eventually (gt_mem_nhds e)] with X g w u
  intro t p q
  rw [← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ g.2.1] at u
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [u,mul_le_mul_of_nonneg_left (w t p q) h.le]

theorem cover_critical (h : 0 < α) (g : 0 < γ) (v : α+γ < 1) :
    ∃ (ρ : ℝ) (D : Layout ρ γ), ∀ᶠ X : ℕ in atTop, Ready D X ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
        Valid X (cols X t) ∧ Tame (F X) (testPrimes (cols X t) 8) ∧
        α*(cols X t:ℝ) ≤ ρ*L X := by
  obtain ⟨b,u,y⟩ := exists_between (show α < 1-γ by linarith)
  let ρ := b/log 2
  have z := log_pos (by norm_num : (1:ℝ)<2)
  have c : ρ*log 2 = b := div_mul_cancel₀ _ z.ne'
  have p : 0 < ρ := div_pos (h.trans u) z
  obtain ⟨D⟩ := layout_exists p (show γ+ρ*log 2 < 1 by linarith)
  refine ⟨ρ,D,?_⟩
  filter_upwards [ready_eventually D g (by linarith),tame_critical,width_fraction h (u.trans_eq c.symm)]
      with X w k a
  exact ⟨w,fun t p q => ⟨(k t q).1,(k t q).2,a t p q⟩⟩

theorem critical_interval (h : 0 < α) (g : 0 < γ) (v : α+γ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ T ⊆ testPrimes (cols X t) 8, (T.card:ℝ) ≤ α*(cols X t:ℝ) →
      ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (X:ℝ)^τ → (∀ p ∈ T, ¬ p ∣ d) →
      ∀ l r : ℕ, l ≤ r → r ≤ 2*X →
        |(∑ x ∈ Ico l r, onMultiples d (signal (shifted 0) T) x) -
         (↑(r-l:ℕ):ℝ)/d/PF.modP T| ≤ 200*X * exp (-((log X)^γ))/d := by
  obtain ⟨ρ,D,u⟩ := cover_critical h g v
  refine ⟨D.τ,D.level,?_⟩
  filter_upwards [u] with X z
  intro t p q T s a d b c e l r hl hr
  obtain ⟨_,j,k⟩ := z.2 t p q
  have x : 0 < X := by linarith [z.1.logs.1]
  rw [Real.rpow_def_of_pos (by positivity),mul_comm] at c
  rw [show log X = L X from rfl,Real.rpow_def_of_pos z.1.logs.2.1,mul_comm _ γ]
  exact z.1.interval ⟨b,c⟩ (j.subset s) (a.trans k) hl hr e

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def hit (d x : ℕ) : ℝ := if d ∣ x then 1 else 0
def clean (S : Finset ℕ) (x : ℕ) : ℝ := if ∀ p ∈ S, ¬p ∣ x then 1 else 0
def signAt (T : Finset ℕ) := signal (shifted 0) T

variable {S T U V : Finset ℕ} {d x : ℕ}

theorem hit_cases (d x : ℕ) : hit d x = 0 ∨ hit d x = 1 := by
  unfold hit
  split <;> simp

theorem clean_cases (S : Finset ℕ) (x : ℕ) : clean S x = 0 ∨ clean S x = 1 := by
  unfold clean
  split <;> simp

theorem coprime_product (h : ∀ p ∈ S, p.Prime) (a : ∀ p ∈ S, ¬p ∣ d) :
    d.Coprime (PF.modP S) := by
  induction S using Finset.induction_on with
  | empty => simp [PF.modP]
  | @insert p S ne ih =>
    have q := (h p (mem_insert_self _ _)).coprime_iff_not_dvd.mpr (a p (mem_insert_self _ _))
    rw [PF.modP,prod_insert ne]
    exact q.symm.mul_right (ih (fun z e => h z (mem_insert_of_mem e))
      (fun z e => a z (mem_insert_of_mem e)))

theorem prod_hit (h : ∀ p ∈ S, p.Prime) (x : ℕ) :
    ∏ p ∈ S, hit p x = hit (PF.modP S) x := by
  induction S using Finset.induction_on with
  | empty => simp [PF.modP,hit]
  | @insert p S ne ih =>
    have u (q : ℕ) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    have c := modP_coprime (h p (mem_insert_self _ _)) u ne
    rw [prod_insert ne,ih u,show PF.modP (insert p S) = p*PF.modP S from prod_insert ne]
    have e : p*PF.modP S ∣ x ↔ p ∣ x ∧ PF.modP S ∣ x :=
      ⟨fun a => ⟨(dvd_mul_right _ _).trans a,(dvd_mul_left _ _).trans a⟩,
        fun a => c.mul_dvd_of_dvd_of_dvd a.1 a.2⟩
    unfold hit
    simp only [e]
    split_ifs <;> simp_all

theorem union_hit (h : ∀ p ∈ U ∪ V, p.Prime) (x : ℕ) :
    hit (PF.modP U) x * hit (PF.modP V) x = hit (PF.modP (U ∪ V)) x := by
  rw [← prod_hit (fun p e => h p (mem_union_left _ e) : ∀ p ∈ U, p.Prime),
    ← prod_hit (fun p e => h p (mem_union_right _ e) : ∀ p ∈ V, p.Prime),
    ← prod_hit h,← prod_union_inter]
  by_cases a : ∀ p ∈ U ∩ V, hit p x = 1
  · rw [prod_eq_one a,mul_one]
  push Not at a
  obtain ⟨p,e,b⟩ := a
  have z := (hit_cases p x).resolve_right b
  rw [prod_eq_zero (mem_union_left _ (mem_inter.mp e).1 : p ∈ U ∪ V) z,zero_mul]

theorem clean_expand (h : ∀ p ∈ S, p.Prime) (x : ℕ) :
    clean S x = ∑ U ∈ S.powerset, (-1:ℝ)^U.card * hit (PF.modP U) x := by
  have e : clean S x = ∏ p ∈ S, (1 + (-1:ℝ)*hit p x) := by
    unfold clean
    split
    · rename_i u
      exact (prod_eq_one fun p e => by simp [hit,u p e]).symm
    · rename_i u
      push Not at u
      obtain ⟨p,e,b⟩ := u
      exact (prod_eq_zero e (by simp [hit,b])).symm
  rw [e,prod_one_add]
  refine sum_congr rfl fun U e => ?_
  rw [prod_mul_distrib,prod_const,prod_hit (S := U) (fun p z => h p (mem_powerset.mp e z))]

theorem remove_hit (h : ∀ p ∈ T, p.Prime) (a : PF.modP U ∣ x) :
    signAt T x = signAt (T \ U) x := by
  have z (p : ℕ) (e : p ∈ T ∩ U) : shifted 0 p x = 1 := by
    let : Fact p.Prime := ⟨h p (mem_inter.mp e).1⟩
    have v := (ZMod.natCast_eq_zero_iff x p).mpr ((dvd_prod_of_mem id (mem_inter.mp e).2).trans a)
    simp [shifted,v,rootBit_value]
  have eq : T \ U ∪ (T ∩ U) = T := by ext; simp
  have sep : Disjoint (T \ U) (T ∩ U) := disjoint_left.mpr fun _ e u =>
    (mem_sdiff.mp e).2 (mem_inter.mp u).2
  unfold signAt signal
  calc
    _ = ∏ p ∈ T \ U ∪ (T ∩ U), shifted 0 p x := by rw [eq]
    _ = _ := by rw [prod_union sep,prod_eq_one z,mul_one]

theorem unit_term (h : ∀ p ∈ T ∪ U, p.Prime) (a : ∀ p ∈ U, ¬p ∣ d) (x : ℕ) :
    hit d x * hit (PF.modP U) x * signAt T x =
      onMultiples (d*PF.modP U) (signAt (T \ U)) x := by
  have c := coprime_product (S := U) (fun p e => h p (mem_union_right _ e)) a
  have e : d*PF.modP U ∣ x ↔ d ∣ x ∧ PF.modP U ∣ x :=
    ⟨fun z => ⟨(dvd_mul_right _ _).trans z,(dvd_mul_left _ _).trans z⟩,
      fun z => c.mul_dvd_of_dvd_of_dvd z.1 z.2⟩
  unfold hit onMultiples
  simp only [e]
  by_cases b : PF.modP U ∣ x
  · rw [remove_hit (fun p z => h p (mem_union_left _ z) : ∀ p ∈ T, p.Prime) b]
    by_cases v : d ∣ x <;> simp [b,v]
  · simp [b]

theorem unit_zero (h : T ⊆ S) (a : T.Nonempty) (N : ℝ) (d : ℕ) :
    ∑ U ∈ S.powerset, (-1:ℝ)^U.card * (N/(d*PF.modP U)/PF.modP (T \ U)) = 0 := by
  have e (U : Finset ℕ) : N/(d*PF.modP U)/PF.modP (T \ U) =
      N/d/PF.modP (T ∪ U) := by
    have u : PF.modP (T ∪ U) = PF.modP (T \ U) * PF.modP U := by
      unfold PF.modP
      rw [← prod_union sdiff_disjoint,sdiff_union_self_eq_union]
    rw [u,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [e]
  obtain ⟨p,hp⟩ := a
  have g := h hp
  conv_lhs => arg 1; rw [← insert_erase g]
  rw [sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_eq_zero fun U u => ?_
  have f : p ∉ U := fun v => notMem_erase p S (mem_powerset.mp u v)
  have t : T ∪ insert p U = T ∪ U := by
    ext x
    simp only [mem_union,mem_insert]
    grind
  rw [card_insert_of_notMem f,pow_succ,t]
  ring

theorem unit_expand (hs : ∀ p ∈ S, p.Prime) (h : T ⊆ S)
    (hd : ∀ p ∈ S, ¬p ∣ d) (A : Finset ℕ) :
    ∑ x ∈ A, hit d x * clean S x * signAt T x =
      ∑ U ∈ S.powerset, (-1:ℝ)^U.card *
        ∑ x ∈ A, onMultiples (d*PF.modP U) (signAt (T \ U)) x := by
  simp only [clean_expand hs,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => sum_congr rfl fun x _ => ?_
  have c := mem_powerset.mp hu
  rw [← unit_term (fun p e => hs p (union_subset h c e)) (fun p e => hd p (c e))]
  ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {ρ γ : ℝ} {D : Layout ρ γ} {X d l r : ℕ} {S T U : Finset ℕ}

theorem decay (g : 0 < γ) : Tendsto (fun X => F X / saving γ X) atTop (𝓝 0) := by
  have a := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (saving_large g)).div_const γ
  rw [zero_div] at a
  refine a.congr' ?_
  filter_upwards with X
  simp only [Function.comp_apply,saving,log_exp,id_eq]
  field_simp

theorem small_tail (D : Layout ρ γ) (u : γ < 1) :
    ∀ᶠ X : ℕ in atTop, saving γ X * ceiling X ≤ (D.τ*L X/2)*log 2 := by
  have v := (decay (sub_pos.mpr u)).mul ceiling_limit
  rw [zero_mul] at v
  have e := mul_pos (half_pos D.level) (log_pos (by norm_num : (1:ℝ)<2))
  filter_upwards [good_logs,v.eventually (gt_mem_nhds e)] with X h z
  have l := h.2.1
  have f := h.2.2
  have a : saving (1-γ) X = L X / saving γ X := by
    rw [saving,saving,sub_mul,one_mul,exp_sub,F,exp_log l]
  rw [a] at z
  have s : 0 < saving γ X := exp_pos _
  field_simp at z
  linarith

theorem many_columns (w : Ready D X)
    (h : saving γ X * ceiling X ≤ (D.τ*L X/2)*log 2)
    (y : (d:ℝ) ≤ exp (D.τ*L X/2)) (t : Tame (F X) U)
    (b : exp (D.τ*L X) < (d:ℝ)*PF.modP U) :
    1 ≤ exp (-(saving γ X)) * (2:ℝ)^U.card := by
  have z := b.trans_le (mul_le_mul y (tame_product_exact t) (Nat.cast_nonneg _) (exp_pos _).le)
  rw [← exp_add,exp_lt_exp] at z
  change _ < _ + U.card * ceiling X at z
  have f : D.τ * L X / 2 ≤ U.card * ceiling X := by linarith
  have a : saving γ X ≤ U.card * log 2 := by
    apply le_of_mul_le_mul_right _ w.cost
    linarith only [h,mul_le_mul_of_nonneg_right f (show 0 ≤ log 2 by positivity)]
  rw [← log_le_log_iff (by norm_num) (by positivity),log_one,
    log_mul (by positivity) (by positivity),log_exp,log_pow]
  linarith

theorem multiple_count (hd : 0 < d) (hl : 1 ≤ l) (hr : r ≤ 2*X) :
    ((Ico l r).filter (fun x => d ∣ x)).card ≤ 2*X/d := by
  let A := (Ico l r).filter (fun x => d ∣ x)
  have inc : A ⊆ (Icc 1 (2*X/d)).image (fun y => d*y) := by
    intro x hx
    obtain ⟨h,a⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_Ico.mp h
    obtain ⟨y,rfl⟩ := a
    have z : 1 ≤ y := Nat.pos_of_ne_zero (fun e => by subst y;simp at u;omega)
    exact mem_image.mpr ⟨y,mem_Icc.mpr ⟨z,(Nat.le_div_iff_mul_le hd).mpr (by
      rw [mul_comm];omega)⟩,rfl⟩
  apply (card_le_card inc).trans
  exact card_image_le.trans (by simp)

theorem trivial_error (hd : 0 < d) (hl : 1 ≤ l) (hr : r ≤ 2*X) (a : 0 < PF.modP T) :
    |(∑ x ∈ Ico l r, onMultiples d (signAt T) x) - (↑(r-l:ℕ):ℝ)/d/PF.modP T| ≤
      4*X/(d:ℝ) := by
  have v : |∑ x ∈ Ico l r, onMultiples d (signAt T) x| ≤ 2*X/(d:ℝ) := by
    unfold onMultiples
    rw [← sum_filter]
    apply (abs_sum_le_sum_abs _ _).trans
    have s (x : ℕ) : |signAt T x| = 1 := signal_abs (shifted_binary 0 T) (Subset.refl _) x
    simp only [s,sum_const,nsmul_eq_mul,mul_one]
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le hd).mp (multiple_count hd hl hr)
  have t : (↑(r-l:ℕ):ℝ)/d/PF.modP T ≤ 2*X/(d:ℝ) :=
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ PF.modP T from a))).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le r l).trans hr) (by positivity))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (↑(r-l:ℕ):ℝ)/d/PF.modP T)]
  exact (add_le_add v t).trans_eq (by ring)

theorem Ready.unit_piece (w : Ready D X)
    (a : saving γ X * ceiling X ≤ (D.τ*L X/2)*log 2)
    (z : Tame (F X) S) (ht : T ⊆ S) (hu : U ⊆ S) (b : (T.card:ℝ) ≤ ρ*L X)
    (hd : 1 ≤ d) (y : (d:ℝ) ≤ exp (D.τ*L X/2)) (cop : ∀ p ∈ S, ¬p ∣ d)
    (hl : 1 ≤ l) (hr : l ≤ r) (hx : r ≤ 2*X) :
    |(∑ x ∈ Ico l r, onMultiples (d*PF.modP U) (signAt (T \ U)) x) -
       (↑(r-l:ℕ):ℝ)/(d*PF.modP U)/PF.modP (T \ U)| ≤
      200*X*exp (-(saving γ X))/d * ((2:ℝ)^U.card/PF.modP U) := by
  have hp := z.subset ((sdiff_subset (t := U)).trans ht)
  have u : 0 < PF.modP U := modP_pos fun p e => (z p (hu e)).1
  have v := Nat.mul_pos hd u
  have x := w.logs.1
  have eq : (200:ℝ)*X*exp (-(saving γ X))/d * ((2:ℝ)^U.card/PF.modP U) =
      200*X*exp (-(saving γ X)) * (2:ℝ)^U.card/(↑(d*PF.modP U:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    ring
  rw [eq,← Nat.cast_mul]
  rcases le_or_gt (↑(d*PF.modP U:ℕ):ℝ) (exp (D.τ*L X)) with e|e
  · have c (p : ℕ) (r : p ∈ T \ U) : ¬ p ∣ d*PF.modP U := by
      have g := (hp p r).1
      exact fun t => (g.dvd_mul.mp t).elim (cop p (ht (mem_sdiff.mp r).1))
        (g.coprime_iff_not_dvd.mp (modP_coprime g (fun p a => (z p (hu a)).1)
          (mem_sdiff.mp r).2))
    apply (w.interval ⟨v,e⟩ hp ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans b) hr hx c).trans
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) (by positivity)
  · rw [Nat.cast_mul] at e
    have g := many_columns w a y (z.subset hu) e
    apply (trivial_error v hl hx (modP_pos (fun p a => (hp p a).1))).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) X),
      Nat.cast_nonneg (α := ℝ) X]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {ρ γ : ℝ} {D : Layout ρ γ} {X d l r : ℕ} {S T : Finset ℕ}

theorem Ready.unit_bound (w : Ready D X)
    (a : saving γ X * ceiling X ≤ (D.τ*L X/2)*log 2) (z : Tame (F X) S)
    (ht : T ⊆ S) (ne : T.Nonempty) (b : (T.card:ℝ) ≤ ρ*L X)
    (hd : 1 ≤ d) (y : (d:ℝ) ≤ exp (D.τ*L X/2))
    (hl : 1 ≤ l) (hr : l ≤ r) (hx : r ≤ 2*X) :
    |∑ x ∈ Ico l r, hit d x * clean S x * signAt T x| ≤
      200*X*exp (-(saving γ X))/d * exp (2*harmonicMass S) := by
  by_cases h : ∀ p ∈ S, ¬ p ∣ d
  · have hp (p : ℕ) (e : p ∈ S) := (z p e).1
    have t := weighted_products hp (by norm_num : (-1:ℝ) ≤ 2)
    rw [unit_expand hp ht h,← sub_zero (∑ _ ∈ _, _),
      ← unit_zero ht ne (↑(r-l:ℕ):ℝ) d,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left t
      (show 0 ≤ 200*(X:ℝ)*exp (-(saving γ X))/d by positivity))
    rw [mul_sum]
    refine sum_le_sum fun U u => ?_
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact w.unit_piece a z ht (mem_powerset.mp u) b hd y h hl hr hx
  · push Not at h
    obtain ⟨p,h,u⟩ := h
    have e (x : ℕ) : hit d x * clean S x * signAt T x = 0 := by
      by_cases c : d ∣ x
      · have f : ¬ ∀ p ∈ S, ¬ p ∣ x := fun r => r p h (u.trans c)
        simp [clean,f]
      simp [hit,c]
    rw [sum_eq_zero fun x _ => e x,abs_zero]
    positivity

theorem harmonic_bound {n : ℕ} (h : S ⊆ Icc 1 n) :
    harmonicMass S ≤ 1+log n := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
  have u := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at u
  simpa only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using u

theorem Ready.mass (w : Ready D X) (z : Tame (F X) S) :
    harmonicMass S ≤ 1+ceiling X := by
  let n := ⌊exp (ceiling X)⌋₊
  have i : 1 ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ exp (ceiling X) by
      rw [Nat.cast_one];exact one_le_exp w.cost.le))
  have g : S ⊆ Icc 1 n := by
    intro p e
    exact mem_Icc.mpr ⟨(z p e).1.pos,Nat.le_floor (z p e).2.2⟩
  apply (harmonic_bound g).trans
  exact add_le_add le_rfl ((log_le_iff_le_exp (by linarith : 0 < (n:ℝ))).mpr
    (Nat.floor_le (exp_pos _).le))

theorem unit_saving (g : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, 200 * exp (-(saving γ X)) * exp (2*(1+ceiling X)) ≤
      exp (-(saving γ X)/2) := by
  have t := ((saving_large g).const_div_atTop (log 200 + 2)).add
    ((ceiling_limit.mul (decay g)).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at t
  filter_upwards [good_logs,t.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with X h u
  have f := h.2.2
  have r : 0 < saving γ X := exp_pos _
  field_simp at u
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp,log_exp]
  linarith

theorem unit_sums {α : ℝ} (h : 0 < α) (g : 0 < γ) (v : α+γ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ T ⊆ testPrimes (cols X t) 8, T.Nonempty → (T.card:ℝ) ≤ α*(cols X t:ℝ) →
      ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (X:ℝ)^τ → ∀ l r : ℕ, 1 ≤ l → l ≤ r → r ≤ 2*X →
        |∑ x ∈ Ico l r, hit d x * clean (testPrimes (cols X t) 8) x * signAt T x| ≤
          X * exp (-((log X)^γ)/2)/d := by
  obtain ⟨ρ,D,u⟩ := cover_critical h g v
  refine ⟨D.τ/2,half_pos D.level,?_⟩
  filter_upwards [u,small_tail D (by linarith),unit_saving g] with X z a b
  intro t p q T s ne y d i j l r hl hr hx
  obtain ⟨_,e,k⟩ := z.2 t p q
  have x : 0 < X := by linarith [z.1.logs.1]
  rw [Real.rpow_def_of_pos (by positivity),show log X * (D.τ/2) = D.τ*L X/2 by unfold L;ring] at j
  rw [show log X = L X from rfl,Real.rpow_def_of_pos z.1.logs.2.1,mul_comm _ γ]
  apply (z.1.unit_bound a e s ne (y.trans k) i j hl hr hx).trans
  have f := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (z.1.mass e) (by norm_num : (0:ℝ) ≤ 2))
  have m := (mul_le_mul_of_nonneg_left f
    (show 0 ≤ 200 * exp (-(saving γ X)) by positivity)).trans b
  rw [show - (exp (γ*log (L X))) / 2 = -(saving γ X)/2 by rfl]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) X)) (Nat.cast_nonneg (α := ℝ) d))
  exact le_of_eq (by ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def divisors (z : ℕ) : Finset (Finset ℕ) :=
  (z.primesLE).powerset.filter fun U => PF.modP U ≤ z
def mass (z : ℕ) := ∑ U ∈ divisors z, (PF.modP U:ℝ)⁻¹

variable {z : ℕ} {U V : Finset ℕ}

theorem div_mem : U ∈ divisors z ↔ U ⊆ z.primesLE ∧ PF.modP U ≤ z := by
  simp [divisors]

theorem div_prime (h : U ∈ divisors z) (p : ℕ) (hp : p ∈ U) : p.Prime :=
  (Nat.mem_primesLE.mp ((div_mem.mp h).1 hp)).2

theorem divisor_pos (h : U ∈ divisors z) : 1 ≤ PF.modP U := modP_pos (div_prime h)

theorem div_le (h : U ∈ divisors z) : PF.modP U ≤ z := (div_mem.mp h).2

theorem div_subset (h : U ∈ divisors z) (v : V ⊆ U) : V ∈ divisors z := by
  have d : PF.modP V ∣ PF.modP U := prod_dvd_prod_of_subset _ _ _ v
  exact div_mem.mpr ⟨v.trans (div_mem.mp h).1,(Nat.le_of_dvd (divisor_pos h) d).trans (div_le h)⟩

theorem div_inj (z : ℕ) : Set.InjOn PF.modP (divisors z : Set (Finset ℕ)) :=
  fun _ a _ b e => modP_inj (P := z.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2)
    (div_mem.mp a).1 (div_mem.mp b).1 e

theorem div_image (z : ℕ) : (divisors z).image PF.modP ⊆ Icc 1 z := by
  intro n h
  obtain ⟨U,u,rfl⟩ := mem_image.mp h
  exact mem_Icc.mpr ⟨divisor_pos u,div_le u⟩

theorem div_count (z : ℕ) : (divisors z).card ≤ z := by
  rw [← card_image_of_injOn (div_inj z)]
  simpa using card_le_card (div_image z)

theorem mass_nonneg (z : ℕ) : 0 ≤ mass z := sum_nonneg fun _ _ => by positivity

theorem mass_upper (z : ℕ) : mass z ≤ 1 + log z := by
  have u := harmonic_bound (div_image z)
  rwa [harmonicMass,sum_image (div_inj z)] at u

theorem sum_inverse_square (z : ℕ) : ∑ n ∈ Icc 1 z, ((n:ℝ)⁻¹)^2 ≤ 2 := by
  have a : ∑ n ∈ Icc 1 z, ((n:ℝ)⁻¹)^2 ≤ 2-(z:ℝ)⁻¹ := by
    induction z with
    | zero => norm_num
    | succ z ih =>
      rw [sum_Icc_succ_top (by omega)]
      by_cases h : z = 0
      · subst z;norm_num
      push_cast
      apply le_trans (add_le_add ih le_rfl)
      field_simp
      linarith
  exact a.trans (sub_le_self _ (by positivity))

theorem mass_lower (z : ℕ) : log ((z:ℝ)+1) ≤ 2 * mass z := by
  let A := Icc 1 z ×ˢ divisors z
  let proj (q : ℕ × Finset ℕ) := q.1^2 * PF.modP q.2
  have sub : Icc 1 z ⊆ A.image proj := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    obtain ⟨b,a,e,sf⟩ := exists_sq_mul_squarefree n
    have bp : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl;norm_num at e;omega)
    have t : a ≤ z :=
      (Nat.le_of_dvd lo (show a ∣ n by rw [← e];exact dvd_mul_left _ _)).trans hi
    have r : b ≤ z :=
      (Nat.le_of_dvd lo (show b ∣ n by rw [← e,sq,mul_assoc];exact dvd_mul_right _ _)).trans hi
    have f : PF.modP a.primeFactors = a := Nat.prod_primeFactors_of_squarefree sf
    have u : a.primeFactors ∈ divisors z := div_mem.mpr
      ⟨fun p h => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors h).trans t,
        Nat.prime_of_mem_primeFactors h⟩,f.le.trans t⟩
    exact mem_image.mpr ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨bp,r⟩,u⟩,
      by change b^2*PF.modP a.primeFactors = n;rw [f,e]⟩
  have a := log_add_one_le_harmonic z
  simp only [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at a
  apply a.trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
  apply le_trans (sum_image_le_of_nonneg fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_inverse_square z) (mass_nonneg z))
  simp only [A,proj,sum_product,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,inv_pow,mass,
    sum_mul,mul_sum]
  exact le_of_eq (by simp [mul_comm];rw [sum_comm])

theorem union_divisor (h : U ∈ divisors z) (b : V ∈ divisors z) :
    1 ≤ PF.modP (U ∪ V) ∧ PF.modP (U ∪ V) ≤ z^2 := by
  have a := div_subset h (sdiff_subset (t := V))
  have e : PF.modP (U ∪ V) = PF.modP (U \ V) * PF.modP V := by
    unfold PF.modP
    rw [← prod_union sdiff_disjoint,sdiff_union_self_eq_union]
  rw [e,sq]
  exact ⟨Nat.mul_pos (divisor_pos a) (divisor_pos b),Nat.mul_le_mul (div_le a) (div_le b)⟩

theorem pair_mass (z : ℕ) :
    (∑ U ∈ divisors z, ∑ V ∈ divisors z, (PF.modP (U ∪ V):ℝ)⁻¹) ≤ mass z ^ 3 := by
  let split (q : Finset ℕ × Finset ℕ) := (q.1 \ q.2,q.2 \ q.1,q.1 ∩ q.2)
  let back (q : Finset ℕ × Finset ℕ × Finset ℕ) := (q.1 ∪ q.2.2,q.2.1 ∪ q.2.2)
  have t : Function.LeftInverse back split := by
    rintro ⟨U,V⟩
    apply Prod.ext <;> ext <;> simp [split,back]; tauto
  let A := divisors z
  have sub : (A ×ˢ A).image split ⊆ A ×ˢ A ×ˢ A := by
    intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨s,b⟩ := mem_product.mp h
    exact mem_product.mpr ⟨div_subset s sdiff_subset,mem_product.mpr
      ⟨div_subset b sdiff_subset,div_subset s inter_subset_left⟩⟩
  let f (q : Finset ℕ × Finset ℕ × Finset ℕ) :=
    (PF.modP q.1:ℝ)⁻¹ * ((PF.modP q.2.1:ℝ)⁻¹ * (PF.modP q.2.2:ℝ)⁻¹)
  have a := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => by unfold f;positivity)
  rw [sum_image t.injective.injOn,sum_product,sum_product] at a
  apply le_trans _ (a.trans_eq ?_)
  · refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have e : PF.modP (u ∪ v) = PF.modP (u \ v) * (PF.modP (v \ u) * PF.modP (u ∩ v)) := by
      have s : v \ u ∪ (u ∩ v) = v := by ext;simp;tauto
      have h : Disjoint (v \ u) (u ∩ v) :=
        disjoint_left.mpr fun _ r q => (mem_sdiff.mp r).2 (mem_inter.mp q).1
      unfold PF.modP
      rw [← prod_union h,s,← prod_union sdiff_disjoint,sdiff_union_self_eq_union]
    simp only [e,Nat.cast_mul,mul_inv_rev,f,split]
    exact le_of_eq (by ring)
  · simp only [sum_product,f,mass,A,← mul_sum,← sum_mul]
    ring

end
end GoldbachResearchTail.PF06.Balance
