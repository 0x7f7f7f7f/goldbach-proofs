import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Origin

noncomputable section
namespace Hist
open MX8 AffO

variable {k : Type} [Field k] {u v : D} {x y z : F k}
variable {W A B : EndM (F k)} {n m : ℕ}

inductive Charged : ℕ → EndM (F k) → Prop where
  | one : Charged 0 1
  | un {n : ℕ} {W : EndM (F k)} {v : D} {z : F k}
      (hw : Charged n W) (hv : root v) (hz : z ≠ 0) (ho : z.order = 0) :
      Charged n (W * N v z)
  | aff {n : ℕ} {W : EndM (F k)} (hw : Charged n W) :
      Charged (n+1) (W * N θ (t k))
  | skip {n : ℕ} {W : EndM (F k)} (hw : Charged n W) : Charged (n+1) W

lemma rt_all (hu : root u) : rt false u :=
  ⟨hu, fun _ h => (h (.inl rfl)).elim⟩

lemma Charged.weyl (hw : Charged n W) : BNW false W := by
  induction hw with
  | one => exact .one
  | un _ hr hx _ ih => exact .mul ih (.gen (rt_all hr) hx)
  | aff _ ih => exact .mul ih (.gen (rt_all root_theta) (by simp [t]))
  | skip _ ih => exact ih

def CBru (n : ℕ) (A : EndM (F k)) : Prop :=
  ∃ P W Q, Pos false P ∧ Charged n W ∧ Pos false Q ∧ A = P * W * Q

lemma CBru.one : CBru 0 (1 : EndM (F k)) :=
  ⟨1,1,1,.one,.one,.one,by rw [one_mul,one_mul]⟩

lemma CBru.pos (ha : CBru n A) (hb : Pos false B) : CBru n (A * B) := by
  obtain ⟨P,W,Q,hp,hw,hq,rfl⟩ := ha
  exact ⟨P,W,Q*B,hp,hw,hq.mul hb,mul_assoc _ _ _⟩

private lemma cb_diag (hu : rt false u) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x.order = y.order) : Pos false (N (-u) y⁻¹ * N u x) := by
  have h := ids (F k)
  obtain ⟨c,hc,ho,_,_,hcj⟩ := bn_shift_pair h hu.1 hu.1 hy
  have hj := hcj y
  rw [σ_self hu.1] at hj
  have ht : N (-u) (c*y) = N u y := by
    have hh := congrArg (fun C => C * N u (-y)) hj.symm
    simpa only [mul_assoc,bn_N_inv h hu.1,mul_one] using hh
  have hz := mul_ne_zero hc hy
  have hp : Pos false (N (-u) y⁻¹ * N (-u) (c*y)) := by
    refine .diag (rt_neg hu) (inv_ne_zero hy) hz ?_
    rw [bn_ord_inv hy,HahnSeries.order_mul hc hy,ho,show b u u = 2 from hu.1]
    ring
  rw [ht] at hp
  have hp' : Pos false (N u (-y) * N u x) :=
    .diag hu (neg_ne_zero.mpr hy) hx (by rw [HahnSeries.order_neg,he])
  have hw := hp.mul hp'
  rwa [mul_assoc,←mul_assoc (N u y),bn_N_inv h hu.1,one_mul] at hw

private lemma cb_short (hu : rt false u) (hx : x ≠ 0) (ha : bdeg false u x = 1)
    (hW : Charged n W) (hs : Short false u y)
    (hn : Charged m (W * N u x)) (hi : Charged m W) :
    CBru m (W * T u y * N u x) := by
  have h := ids (F k)
  rcases hs with rfl|⟨hy,hg⟩
  · exact ⟨1,W*N u x,1,.one,hn,.one,by rw [h.zero,mul_one,one_mul,mul_one]⟩
  obtain ⟨v,z,hv,hz,he,hf⟩ := bn_weyl_pair h hW.weyl hu hy
  rcases lt_or_gt_of_ne (bn_deg_ne hv z) with hl|hl
  · have ht : bdeg false (-u) (-y⁻¹) = -1 := by rw [bn_neg,bn_flip _ _ hy,hg]
    obtain ⟨c,hc',ho',ht',_⟩ := bn_Nright h hu.1 (rt_neg hu).1 hx
    have hyi := neg_ne_zero.mpr (inv_ne_zero hy)
    have hp : 0 < bdeg false (σ u (-u)) (c * -y⁻¹) := by
      rw [bn_shift _ _ _ hc' hyi ho',ht,b_neg_right,show b u u = 2 from hu.1,ha]
      decide
    have hp' : Through false u x (T (-u) (-y⁻¹)) :=
      ⟨_,.gen (σ_rt hu (rt_neg hu)) (mul_ne_zero hc' hyi) hp,ht' _⟩
    obtain ⟨C,hc,hf'⟩ := hp'
    have hj : 0 < bdeg false (-v) (-z⁻¹) := by rw [bn_neg,bn_flip _ _ hz]; omega
    have hd := cb_diag hu hx hy (by unfold bdeg period at ha hg; norm_num at ha hg; omega)
    refine ⟨T (-v) (-z⁻¹),W,(N (-u) y⁻¹*N u x)*C,
      .gen (rt_neg hv) (neg_ne_zero.mpr (inv_ne_zero hz)) hj,hi,hd.mul hc,?_⟩
    rw [bn_exchange h hu y]
    simp only [mul_assoc]
    rw [←mul_assoc W,hf,mul_assoc (T (-v) _),hf']
  · exact ⟨T v z,W*N u x,1,.gen hv hz hl,hn,.one,by rw [he,mul_assoc,mul_one]⟩

lemma CBru.step (hA : CBru n A) (hu : rt false u)
    (hx : x ≠ 0) (ha : bdeg false u x = 1)
    (hi : ∀ {V : EndM (F k)}, Charged n V → Charged m V ∧ Charged m (V * N u x)) :
    CBru m (A*N u x) := by
  obtain ⟨P,W,Q,hp,hw,hq,rfl⟩ := hA
  obtain ⟨y,D',hy,hd,he⟩ := peel (ids _) hu hx ha hq
  obtain ⟨B,V,C,hb,hv,hc,hf⟩ := cb_short hu hx ha hw hy (hi hw).2 (hi hw).1
  refine ⟨P*B,V,C*D',hp.mul hb,hv,hc.mul hd,?_⟩
  rw [mul_assoc,he,mul_assoc P W,← mul_assoc W,← mul_assoc W,hf]
  simp only [mul_assoc]

end Hist
end

noncomputable section
namespace Hist
open MX8 AffO

variable {k : Type} [Field k] {u v : D} {x y z : F k}
variable {W A B : EndM (F k)} {n m : ℕ}

lemma CBru.ustep (hA : CBru n A) (hu : rt false u)
    (hx : x ≠ 0) (ho : x.order = 0) (ha : bdeg false u x = 1) :
    CBru n (A * N u x) :=
  hA.step hu hx ha fun hw => ⟨hw,hw.un hu.1 hx ho⟩

lemma CBru.astep (hA : CBru n A) : CBru (n+1) (A*N θ (t k)) := by
  apply hA.step (rt_all root_theta) (t_ne k) _ (fun hw => ⟨hw.skip,hw.aff⟩)
  rw [bdeg,t_order,ht_theta]
  decide

private lemma cb_sm (ha : CBru n A) (hv : rt false v)
    (hz : z ≠ 0) (ho : z.order = 0) (hg : bdeg false v z = -1) :
    CBru n (A*T v z) := by
  have he : bdeg false (-v) z⁻¹ = 1 := by rw [bn_flip _ _ hz,hg,neg_neg]
  have hp : Pos false (T (-v) (-z⁻¹)) :=
    Pos.gen (rt_neg hv) (neg_ne_zero.mpr (inv_ne_zero hz))
      (show 0 < bdeg false (-v) (-z⁻¹) by rw [bn_neg,he]; decide)
  rw [bn_exchange (ids _) hv z,← mul_assoc,← mul_assoc]
  exact ((ha.pos hp).ustep (rt_neg hv) (inv_ne_zero hz)
    (by rw [bn_ord_inv hz,ho,neg_zero]) he).pos hp

private lemma cb_choose (hv : rt false v) (hl : 0 < ht v) :
    ∃ u, rt false u ∧ bdeg false u (1 : F k) = 1 ∧ b u v < 0 := by
  have hn : 0 ≤ v := by
    rcases rt_sign hv with hn|hn
    · have hz : ht v ≤ 0 := Finset.sum_nonpos fun j _ => hn j
      omega
    · exact hn
  have hi : ∃ i, 0 < C v i := by
    by_contra! h
    have hh : b v v ≤ 0 := Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hn i) (h i)
    rw [show b v v = 2 from hv.1] at hh
    omega
  obtain ⟨i,hi'⟩ := hi
  refine ⟨-e i,rt_neg (rt_all (root_e i)),?_,?_⟩
  · rw [bdeg,HahnSeries.order_one,ht_neg,ht_e]; ring
  · rw [b_neg_left,b_e_left]; omega

private lemma cb_height (j : ℕ) (ha : CBru n A) (hv : rt false v)
    (hz : z ≠ 0) (ho : z.order = 0) (hg : -(j : ℤ) ≤ bdeg false v z) :
    CBru n (A*T v z) := by
  have h := ids (F k)
  induction j generalizing A v z with
  | zero =>
    have hp : 0 < bdeg false v z := by have := bn_deg_ne hv z; omega
    exact ha.pos (.gen hv hz hp)
  | succ j ih =>
    by_cases hl : 0 < bdeg false v z
    · exact ha.pos (.gen hv hz hl)
    by_cases hm : bdeg false v z = -1
    · exact cb_sm ha hv hz ho hm
    have ht' : 0 < ht v := by
      have hn := bn_deg_ne hv z
      rw [bdeg,ho,mul_zero,zero_sub] at hn hl
      omega
    obtain ⟨u,hu,h1,hb⟩ := cb_choose (k := k) hv ht'
    have hx : (1 : F k) ≠ 0 := one_ne_zero
    obtain ⟨c,hc,hc',ht,_⟩ := bn_shift_pair h hu.1 hv.1 hx
    have hg' : -(j : ℤ) ≤ bdeg false (σ u v) (c*z) := by
      rw [bn_shift _ _ _ hc hz hc',h1,mul_one]
      omega
    have ha' := ha.ustep hu (neg_ne_zero.mpr hx) (by simp) (by rw [bn_neg,h1])
    have hi := ih ha' (σ_rt hu hv) (mul_ne_zero hc hz)
      (by rw [HahnSeries.order_mul hc hz,hc',HahnSeries.order_one,mul_zero,ho,add_zero]) hg'
    have hj := hi.ustep hu hx HahnSeries.order_one h1
    rwa [mul_assoc _ (T (σ u v) _),← ht,mul_assoc A (N u (-1)),← mul_assoc (N u (-1)),
      show N u (-1 : F k)*N u 1 = 1 by simpa only [neg_neg] using bn_N_inv h hu.1 (-1),
      one_mul] at hj

lemma CBru.regular (ha : CBru n A) (hv : root v) (ho : 0 ≤ z.order) :
    CBru n (A*T v z) := by
  by_cases hz : z = 0
  · rw [hz,(ids _).zero,mul_one]; exact ha
  rcases ho.eq_or_lt with h|h
  · exact cb_height (-bdeg false v z).toNat ha (rt_all hv) hz h.symm (by omega)
  have hh := (rt_ht (rt_all hv)).2
  refine ha.pos (.gen (rt_all hv) hz ?_)
  norm_num [period] at hh ⊢
  omega

end Hist
end

noncomputable section
namespace Hist
open MX8 AffO

variable {k : Type} [Field k]
variable {W A B : EndM (F k)} {n m : ℕ}

lemma CBru.right (ha : CBru n A) (hb : Origin B) : CBru n (A*B) := by
  obtain ⟨w,hw,rfl⟩ := hb
  induction w generalizing A with
  | nil => simpa [word] using ha
  | cons p w ih =>
    have hp := hw p (by simp)
    have ht := ha.regular hp.1 ((reg_iff _).mp hp.2)
    rw [show word (p :: w) = T p.1 p.2 * word w by simp [word],← mul_assoc]
    exact ih ht (fun q hq => hw q (List.mem_cons_of_mem _ hq))

lemma CBru.cost (ha : CBru n A) (hb : Cost m B) : CBru (n+m) (A*B) := by
  induction hb generalizing n A with
  | origin ho => exact ha.right ho
  | affine => exact ha.astep
  | mul _ _ ih₁ ih₂ =>
    rw [← mul_assoc,← Nat.add_assoc]
    exact ih₂ (ih₁ ha)

private def shuttle (V : EndM (F k)) :=
  ∀ r : D, root r → ∃ s, root s ∧ V * Tor k r = Tor k s * V

private lemma shuttle.step {V : EndM (F k)} {r : D} {x : F k}
    (hv : shuttle V) (hr : root r) (hx : x ≠ 0) : shuttle (V*N r x) := by
  intro u hu
  obtain ⟨s,hs,he⟩ := hv _ (σ_root hr hu)
  exact ⟨s,hs,by rw [mul_assoc,N_Tor hr hx,← mul_assoc,he,mul_assoc]⟩

private lemma charged_form (hw : Charged n W) :
    ∃ d V, Steps n d ∧ Origin V ∧ shuttle V ∧ W = Tor k d * V := by
  induction hw with
  | one =>
    refine ⟨0,1,.zero,.one,?_,by rw [Tor_zero,mul_one]⟩
    intro r hr
    exact ⟨r,hr,by rw [one_mul,mul_one]⟩
  | @un n W r z _ hr hz ho ih =>
    obtain ⟨d,V,hd,hv,hs,rfl⟩ := ih
    exact ⟨d,V*N r z,hd,hv.mul (.N hr hz ho),hs.step hr hz,mul_assoc _ _ _⟩
  | aff _ ih =>
    obtain ⟨d,V,hd,hv,hs,rfl⟩ := ih
    obtain ⟨s,hr,he⟩ := hs _ root_theta
    refine ⟨d+s,V*N θ 1,hd.add (.inl hr),hv.mul (.N root_theta one_ne_zero HahnSeries.order_one),
      hs.step root_theta one_ne_zero,?_⟩
    rw [N_t k root_theta,Tor_add,mul_assoc,← mul_assoc V,he,mul_assoc,mul_assoc]
  | skip _ ih =>
    obtain ⟨d,V,hd,hv,hs,rfl⟩ := ih
    exact ⟨d+0,V,hd.add (.inr rfl),hv,hs,by rw [add_zero]⟩

theorem from_cost {n : ℕ} {g : EndM (F k)} (hg : Cost n g) :
    ∃ U d V, Pos false U ∧ Steps n d ∧ Origin V ∧ g = U * Tor k d * V := by
  have hh := CBru.one.cost hg
  rw [zero_add,one_mul] at hh
  obtain ⟨U,W,Q,hu,hw,hq,rfl⟩ := hh
  obtain ⟨d,V,hd,hv,_,rfl⟩ := charged_form hw
  exact ⟨U,d,V*Q,hu,hd,hv.mul (origin_pos hq),by simp only [mul_assoc]⟩

end Hist
end

noncomputable section
namespace Hist
open MX8 AffO HahnSeries

variable {k : Type} [Field k] {u v : D} {x y z : LaurentSeries k} {a : M (LaurentSeries k)}

private lemma hist_cmul (hx : reg x) (hy : reg y) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have ha := (reg_iff _).mp hx
  have hb := (reg_iff _).mp hy
  by_cases he : x = 0 ∨ y = 0
  · rcases he with rfl|rfl <;> simp
  push Not at he
  rcases ha.eq_or_lt with h|h
  · rcases hb.eq_or_lt with h'|h'
    · have hh := coeff_mul_order_add_order x y
      rwa [leadingCoeff_eq,leadingCoeff_eq,← h,← h',zero_add] at hh
    · rw [coeff_eq_zero_of_lt_order h',mul_zero]
      exact coeff_eq_zero_of_lt_order (by rw [order_mul he.1 he.2]; omega)
  · rw [coeff_eq_zero_of_lt_order h,zero_mul]
    exact coeff_eq_zero_of_lt_order (by rw [order_mul he.1 he.2]; omega)

private def topLayer (a : M (LaurentSeries k)) : Prop :=
  Good a ∧ (∀ i, (a.1 i).coeff 0 = 0) ∧
  (∀ v : D, 0 ≤ ht v → (cf v a).coeff 0 = 0) ∧
  ∀ i : Fin 8, (cf (-(e i)) a).coeff 0 ≠ 0

private lemma layer_initial (ha : Initial a) : topLayer a := by
  refine ⟨⟨fun i => ?_, ha.2.1⟩,fun i => ?_,fun v hv => ?_,fun i => ?_⟩
  · rw [ha.1]; exact .zero
  · rw [ha.1]; rfl
  · by_cases hr : root v
    · rw [cf_apply _ hr,ha.2.2]
      exact ite_eq_right (show ht v ≠ -1 by omega)
    rw [cf_nonroot _ hr]; rfl
  · rw [cf_apply _ ((root_neg_iff _).mpr (root_e i)),ha.2.2]
    simp [ht_neg,ht_e]

private lemma layer_pair (ha : topLayer a) (u : D) : (pair u a).coeff 0 = 0 := by
  rw [pair_apply,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← zsmul_eq_mul,coeff_smul,ha.2.1 i,smul_zero]

private lemma layer_T (ha : topLayer a) (hu : rt false u)
    (ho : 0 < period false * z.order - ht u) : topLayer (T u z a) := by
  have hh := rt_ht hu
  norm_num [period] at hh ho
  have hz : reg z := (reg_iff _).mpr (by omega)
  have hp : z.coeff 0 = 0 ∨ ht u < 0 := by
    rcases lt_or_ge (0:ℤ) z.order with h|h
    · exact .inl (coeff_eq_zero_of_lt_order h)
    exact .inr (by omega)
  have hq : (cf (-u) a).coeff 0 = 0 ∨ z.coeff 0 = 0 := by
    rcases hp with h|h
    · exact .inr h
    exact .inl (ha.2.2.1 _ (by rw [ht_neg]; omega))
  have hg := ha.1
  have ht (v : D) (hv : root v) (hh : -1 ≤ ht v) :
      (cf v (T u z a)).coeff 0 = (cf v a).coeff 0 := by
    rw [T_apply,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      coeff_add,coeff_add,hist_cmul hz ((hg.ad u).cf v),sq,
      hist_cmul ((hz.mul hz).mul (hg.cf _)) ((good_E k u).cf v),
      hist_cmul (hz.mul hz) (hg.cf _),hist_cmul hz hz]
    rcases hp with h|h
    · simp [h]
    have had : (cf v (adE u a)).coeff 0 = 0 := by
      rw [cf_adE _ _ hv,coeff_add]
      have he := ha.2.2.1 (v-u) (by rw [ht_sub]; omega)
      have hf := layer_pair ha u
      unfold sg
      split_ifs <;> simp [he,hf]
    rw [had,ha.2.2.1 (-u) (by rw [ht_neg]; omega)]
    simp
  refine ⟨good_T u hz hg,fun i => ?_,fun v hv => ?_,fun i => ?_⟩
  · have he : (T u z a).1 i = a.1 i + z * (cf (-u) a * (-(u i : LaurentSeries k))) := by
      rw [T_apply]
      simp [adE_fst,H,E]
    rw [he,coeff_add,hist_cmul hz ((hg.cf _).mul (reg_neg (reg.intCast _))),
      hist_cmul (hg.cf _) (reg_neg (reg.intCast _)),ha.2.1 i]
    rcases hq with h|h <;> simp [h]
  · by_cases hr : root v
    · rw [ht v hr (by omega)]; exact ha.2.2.1 _ hv
    rw [cf_nonroot _ hr]; rfl
  · rw [ht _ ((root_neg_iff _).mpr (root_e i)) (by rw [ht_neg,ht_e])]
    exact ha.2.2.2 i

private lemma layer_D (ha : topLayer a) (hu : root u) (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : x.order = y.order) : topLayer ((N u x * N u y) a) := by
  let f (v : D) := eta u v * y ^ (-b u v) * (eta u (σ u v) * x ^ b u v)
  have hf (v : D) : reg (f v) ∧ (f v).coeff 0 ≠ 0 := by
    obtain ⟨he,he',_⟩ := bn_sign (eta_sign (K := LaurentSeries k) u v)
    obtain ⟨hg,hg',_⟩ := bn_sign (eta_sign (K := LaurentSeries k) u (σ u v))
    have ha' := mul_ne_zero he (zpow_ne_zero (-b u v) hy)
    have hb' := mul_ne_zero hg (zpow_ne_zero (b u v) hx)
    have hw : (f v).order = 0 := by
      unfold f
      rw [order_mul ha' hb',order_mul he (zpow_ne_zero _ hy),
        order_mul hg (zpow_ne_zero _ hx),he',hg',bn_ord_zpow hy,bn_ord_zpow hx,ho]
      ring
    refine ⟨(reg_iff _).mpr hw.ge,?_⟩
    rw [← hw, Ne, coeff_order_eq_zero]
    exact mul_ne_zero ha' hb'
  let L : EndM (LaurentSeries k) := LinearMap.prod (LinearMap.fst _ _ _)
    (LinearMap.pi fun v : R => f v.1 • cf v.1)
  have hL (X : M (LaurentSeries k)) : L X = (X.1, fun v => f v.1 * X.2 v) := by
    refine Prod.ext rfl ?_
    funext v
    change f v.1 * cf v.1 X = _
    rw [cf_apply _ v.2]
  have he : N u x * N u y = L := by
    apply root_ext
    · intro v
      rw [mul_apply_eq_comp,N_H hu hy,N_H hu hx,σ_inv hu,hL]
      ext <;> simp [H]
    · intro v hv
      rw [mul_apply_eq_comp,N_E hu hv hy,map_smul,N_E hu (σ_root hu hv) hx,
        σ_inv hu,σ_pair hu,neg_neg,← mul_smul,hL]
      change f v • (E v : M (LaurentSeries k)) = _
      refine Prod.ext ?_ ?_
      · simp [E]
      · funext w
        by_cases he' : w.1 = v <;> simp [E,he']
  have hcc (v : D) (hv : root v) :
      (cf v ((N u x * N u y) a)).coeff 0 = (f v).coeff 0 * (cf v a).coeff 0 := by
    rw [he,cf_apply v hv,hL,cf_apply v hv]
    exact hist_cmul (hf v).1 (ha.1.2 _)
  refine ⟨good_origin (N_reg hu hx hy ho) ha.1,?_,?_,?_⟩
  · rw [he,hL]
    exact ha.2.1
  · intro v hv
    by_cases hr : root v
    · rw [hcc v hr,ha.2.2.1 v hv,mul_zero]
    rw [cf_nonroot v hr]; rfl
  · intro i
    rw [hcc _ ((root_neg_iff _).mpr (root_e i))]
    exact mul_ne_zero (hf _).2 (ha.2.2.2 i)

private lemma layer_pos {P : EndM (LaurentSeries k)} (ha : topLayer a) (hp : Pos false P) :
    topLayer (P a) := by
  induction hp generalizing a with
  | one => exact ha
  | mul _ _ ih₁ ih₂ => exact ih₁ (ih₂ ha)
  | gen hu _ hg => exact layer_T ha hu hg
  | @diag u x y hu hx hy ho =>
    have hw := layer_D (a := a) (u := u) (x := x) (y := y) ha hu.1 hx hy ho
    exact hw

theorem pos_initial {P : EndM (LaurentSeries k)} (ha : Initial a) (hp : Pos false P) :
    Good (P a) ∧ (∀ v : R, 0 < ht v.1 → ((P a).2 v).coeff 0 = 0) ∧
    ∀ i : Fin 8, (cf (-(e i)) (P a)).coeff 0 ≠ 0 := by
  obtain ⟨hg,_,hv,hs⟩ := layer_pos (layer_initial ha) hp
  refine ⟨hg,fun v hl => ?_,hs⟩
  rw [← cf_apply _ v.2]
  exact hv v.1 hl.le

end Hist
end
