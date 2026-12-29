import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Origin
import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Bruhat

namespace Hist
open MX8 AffO

variable {d v u r : D} {n : ℕ}

lemma Steps.snoc (h : Steps n d) (hv : root v ∨ v = 0) : Steps (n+1) (v+d) := by
  rw [add_comm v d]; exact h.add hv

lemma Steps.lower (h : Steps n d) (hr : root r) (ha : 0 < b d r) : Steps n (d-r) := by
  induction h with
  | zero => rw [b_zero_left] at ha; omega
  | @add n d u h hu ih =>
    rw [b_add_left] at ha
    by_cases hl : 0 < b d r
    · rw [add_sub_right_comm]
      exact (ih hl).add hu
    rw [add_sub_assoc]
    apply h.add
    rcases hu with hu|rfl
    · by_cases he : u = r
      · right; rw [he,sub_self]
      left
      have := b_le_one hu hr he
      exact (root_sub_iff hu hr).mpr (by omega)
    rw [b_zero_left] at ha
    omega

lemma Steps.extract (h : Steps n d) (ha : 0 < b d r) :
    ∃ m, n = m+1 ∧ ∃ v, root v ∧ 0 < b v r ∧ Steps m (d-v) := by
  induction h with
  | zero => rw [b_zero_left] at ha; omega
  | @add n d u h hu ih =>
    rw [b_add_left] at ha
    by_cases hl : 0 < b u r
    · rcases hu with hu|rfl
      · exact ⟨n,rfl,u,hu,hl,by simpa only [add_sub_cancel_right] using h⟩
      rw [b_zero_left] at hl
      omega
    obtain ⟨m,rfl,v,hv,hb,hv'⟩ := ih (by omega)
    exact ⟨_,rfl,v,hv,hb,by rw [add_sub_right_comm]; exact hv'.add hu⟩

lemma Steps.peel (h : Steps (n+1) d) (hr : root r) (ha : 0 < b d r)
    (hm : ∀ u, root u → b d u ≤ b d r) : Steps n (d-r) := by
  obtain ⟨m,hn,v,hv,hb,hv'⟩ := h.extract ha
  have : m = n := by omega
  subst m
  by_cases he : v = r
  · rwa [he] at hv'
  have hh := b_le_one hv hr he
  have hs : root (r-v) := (root_sub_iff hr hv).mpr (by rw [b_symm];omega)
  have hc : 0 < b (d-v) (r-v) := by
    rw [b_sub_left,b_sub_right,b_sub_right,show b v v = 2 from hv]
    have := hm v hv
    omega
  convert hv'.lower hs hc using 1
  abel

lemma Steps.target (hd : Dom d) (hu : Steps n u) (hle : d ≤ u) : Steps n d := by
  suffices ∀ l : ℕ, ∀ x, Steps n x → d ≤ x → ht x - ht d ≤ (l : ℤ) → Steps n d from
    this (ht u - ht d).toNat u hu hle (by omega)
  intro l
  induction l with
  | zero =>
    intro x hx hxl h
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxl i)
    have hd' := height_rigid hxl (by change ht d ≤ ht x at hh; omega)
    rwa [hd']
  | succ l ih =>
    intro x hx hxl h
    by_cases he : x = d
    · rwa [he] at hx
    have hp := b_pos (sub_ne_zero.mpr he)
    have hq := hd.nonneg (sub_nonneg.mpr hxl)
    rw [b_sub_left] at hp
    have hs : 0 < b (x-d) x := by rw [b_symm];omega
    have hp' : ∃ i, 0 < (x i - d i) * C x i := by
      by_contra! hc
      exact (not_le.mpr hs) (Finset.sum_nonpos (fun i _ => hc i))
    obtain ⟨i,hi⟩ := hp'
    have hidx : d i ≤ x i := hxl i
    have hi' : d i < x i ∧ 0 < C x i := by
      rcases mul_pos_iff.mp hi with ⟨a,b⟩|⟨a,b⟩ <;> omega
    refine ih (x-e i) (hx.lower (root_e i) (by rw [b_e_right];exact hi'.2)) ?_ ?_
    · intro j
      by_cases hj : j = i
      · subst j
        simp [e]; omega
      simpa [e,hj] using hxl j
    · rw [ht_sub,ht_e];omega

lemma steps_from_bound (hd : Dom d) (hle : ∀ i, d i ≤ (n : ℤ) * θ i) : Steps n d := by
  have h (m : ℕ) : Steps m ((m : ℤ) • θ) := by
    induction m with
    | zero => simp only [Nat.cast_zero,zero_smul];exact .zero
    | succ m ih =>
      rw [Nat.cast_succ,add_smul,one_smul]
      exact ih.add (.inl root_theta)
  exact Steps.target hd (h n) (fun i => by simpa [Pi.smul_apply,smul_eq_mul] using hle i)

end Hist

namespace Hist
open MX8 AffO

private lemma dom_large {d : D} (h : Dom d) (hd : d ≠ 0) : 2 ≤ b d θ := by
  have hn (i : Fin 8) : 0 ≤ C d i := by rw [← b_e_right]; exact h i
  have hp : ∃ i : Fin 8, 0 < C d i := by
    by_contra! hz
    have ho (i : Fin 8) : C d i = 0 := le_antisymm (hz i) (hn i)
    have hh := b_pos hd
    simp [b,ho] at hh
  obtain ⟨i,hi⟩ := hp
  have ht (j : Fin 8) : 2 ≤ θ j := by fin_cases j <;> decide
  rw [b_symm,b]
  calc
    2 = 2 * 1 := by simp
    _ ≤ θ i * C d i := mul_le_mul (ht i) (by omega) (by decide) (by have := ht i; omega)
    _ ≤ ∑ j, θ j * C d j := Finset.single_le_sum (f := fun j => θ j * C d j)
      (fun j _ => mul_nonneg (by have := ht j; omega) (hn j)) (Finset.mem_univ i)

private lemma higher {d : D} {i : Fin 8} (hi : b d (e i) < 0) :
    ht d < ht (σ (e i) d) := by
  have he (z : ℤ) : ht (z • e i) = z := by
    simp [ht,e,Pi.smul_apply]
  rw [σ,ht_sub,he,b_symm (e i)]
  omega

theorem Steps.large {n : ℕ} {d : D} (h : Steps n d) (hd : d ≠ 0) :
    ∃ r : D, root r ∧ 2 ≤ b d r := by
  generalize he : ((n:ℤ)*29 - ht d).toNat = m
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    by_cases ho : Dom d
    · exact ⟨θ,root_theta,dom_large ho hd⟩
    unfold Dom at ho
    push Not at ho
    obtain ⟨i,hi⟩ := ho
    have hs := h.reflect (root_e i)
    have hne : σ (e i) d ≠ 0 := by
      intro hz
      have h0 : σ (e i) 0 = 0 := by simp [σ,b_zero_right]
      exact hd (σ_inj (root_e i) (hz.trans h0.symm))
    have hm : ((n:ℤ)*29 - ht (σ (e i) d)).toNat < m := by
      have := hs.height
      have := higher hi
      omega
    obtain ⟨r,hr,hb⟩ := ih _ hm hs hne rfl
    refine ⟨σ (e i) r,σ_root (root_e i) hr,?_⟩
    rwa [← σ_isometry (root_e i),σ_inv (root_e i)]
end Hist

namespace Hist
open MX8 AffO
variable {d m r : D} {n : ℕ}

def Safe (d m : D) : Prop :=
  ∀ u, root u → 0 < ht u → 0 ≤ b m u ∧ b m u ≤ max (b d u) 1

lemma pick_root (v m : D) :
    ∃ r, root r ∧ (∀ u, root u → b v u ≤ b v r) ∧
      (∀ u, root u → b v u = b v r → b m r ≤ b m u) ∧
      (∀ u, root u → b v u = b v r → b m u = b m r → ht u ≤ ht r) := by
  classical
  let S := root_finite.toFinset
  have hs (u : D) : u ∈ S ↔ root u := Set.Finite.mem_toFinset _
  obtain ⟨a,ha,ma⟩ := S.exists_max_image (b v) ⟨θ,(hs θ).mpr root_theta⟩
  let U := S.filter fun u => b v u = b v a
  obtain ⟨c,hc,mc⟩ := U.exists_min_image (b m) ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  let W := U.filter fun u => b m u = b m c
  obtain ⟨r,hr,mr⟩ := W.exists_max_image ht ⟨c,Finset.mem_filter.mpr ⟨hc,rfl⟩⟩
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsr,he'⟩ := Finset.mem_filter.mp hu
  refine ⟨r,(hs r).mp hsr,?_,?_,?_⟩
  · intro u h
    rw [he']
    exact ma u ((hs u).mpr h)
  · intro u h h'
    rw [he]
    exact mc u (Finset.mem_filter.mpr ⟨(hs u).mpr h,h'.trans he'⟩)
  · intro u h h' h''
    exact mr u (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(hs u).mpr h,h'.trans he'⟩,h''.trans he⟩)

lemma advance (hdom : Dom d) (h : Safe d m) (hd : Steps (n+1) (d-m)) :
    ∃ r, (root r ∨ r = 0) ∧ Safe d (m+r) ∧ Steps n (d-(m+r)) := by
  by_cases he : d-m = 0
  · have hz (j : ℕ) : Steps j 0 := by
      induction j with
      | zero => exact .zero
      | succ j ih => simpa using ih.add (.inr (rfl : (0 : D) = 0))
    exact ⟨0,.inr rfl,by rwa [add_zero],by rw [add_zero,he];exact hz n⟩
  obtain ⟨u,hu,hm⟩ := hd.large he
  obtain ⟨r,hr,hmax,hmin,hht⟩ := pick_root (d-m) m
  have hge := hm.trans (hmax u hu)
  refine ⟨r,.inl hr,?_,?_⟩
  · intro v hv hvp
    obtain ⟨h₀,h₁⟩ := h v hv hvp
    rw [b_add_left]
    by_cases hrv : r = v
    · subst v
      rw [b_sub_left] at hge
      rw [show b r r = 2 from hr]
      omega
    have huh := b_le_one hr hv hrv
    have hz : 0 ≤ b d v := by
      rcases root_sign hv with hh|hh
      · have h0 : ht v ≤ 0 := Finset.sum_nonpos fun i _ => hh i
        omega
      · exact hdom.nonneg hh
    have hrl : r ≠ -v := by
      intro he'
      rw [he',b_neg_right,b_sub_left] at hge
      omega
    have hul := neg_one_le_b hr hv hrl
    constructor
    · by_contra! hn
      have hw := (root_add_iff hr hv).mpr (by omega)
      have hw' := hmax _ hw
      rw [b_add_right,b_sub_left _ _ v] at hw'
      have he' : b (d-m) (r+v) = b (d-m) r := by
        rw [b_add_right,b_sub_left _ _ v];omega
      have := hht _ hw he' (by rw [b_add_right];omega)
      rw [ht_add] at this
      omega
    · by_contra! hn
      have hw := (root_sub_iff hr hv).mpr (by omega)
      have hw' := hmax _ hw
      rw [b_sub_right,b_sub_left _ _ v] at hw'
      have he' : b (d-m) (r-v) = b (d-m) r := by
        rw [b_sub_right,b_sub_left _ _ v];omega
      have := hmin _ hw he'
      rw [b_sub_right] at this
      omega
  · rw [← sub_sub]
    exact hd.peel hr (by omega) hmax

lemma safe_chain (hdom : Dom d) (hs : Safe d m) (hd : Steps n (d-m)) :
    ∃ p : ℕ → D, p 0 = m ∧ p n = d ∧ (∀ i, Safe d (p i)) ∧
      ∀ i, i < n → root (p (i+1)-p i) ∨ p (i+1)-p i = 0 := by
  induction n generalizing m with
  | zero =>
    have hz : d-m = 0 := by
      generalize d - m = v at hd ⊢
      cases hd
      rfl
    refine ⟨fun _ => m,rfl,(sub_eq_zero.mp hz).symm,fun _ => hs,?_⟩
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨r,hr,hs',hd'⟩ := advance hdom hs hd
    obtain ⟨q,hq,hend,h₁,h₂⟩ := ih hs' hd'
    refine ⟨fun i => Nat.casesOn i m q,rfl,hend,?_,?_⟩
    · rintro (_|i)
      · exact hs
      · exact h₁ i
    · rintro (_|i) hi
      · change root (q 0 - m) ∨ q 0 - m = 0
        rwa [hq,add_sub_cancel_left]
      exact h₂ i (by omega)

end Hist

namespace Hist
open MX8 AffO

variable {k : Type} [Field k]

private lemma steps_charge {n : ℕ} {d : D} (k : Type) [Field k] (h : Steps n d) :
    ∃ m, m ≤ n ∧ Cost m (Tor k d) := by
  induction h with
  | zero =>
    rw [Tor_zero]
    exact ⟨0,le_rfl,.origin .one⟩
  | @add n d u _ hu ih =>
    obtain ⟨m,hm,hc⟩ := ih
    rcases hu with hr|rfl
    · rw [Tor_add]
      exact ⟨m+1,Nat.add_le_add_right hm 1,hc.mul (tor_cost k hr)⟩
    rw [add_zero]
    exact ⟨m,hm.trans (Nat.le_succ n),hc⟩

lemma Bound.cost {n : ℕ} {g : EndM (F k)} (h : Bound n g) : ∃ m, m ≤ n ∧ Cost m g := by
  obtain ⟨U,V,d,hu,hv,hd,hle,rfl⟩ := h
  obtain ⟨m,hm,hc⟩ := steps_charge k (steps_from_bound hd hle)
  exact ⟨0+m+0,by simpa using hm,((Cost.origin hu).mul hc).mul (.origin hv)⟩

theorem path_cost (X : ℕ → EndM (F k)) (h : Origin (X 0)) (n : ℕ)
    (hs : ∀ i, i < n → ∃ g, Bound 1 g ∧ X (i+1) = X i * g) :
    ∃ m, m ≤ n ∧ Cost m (X n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,.origin h⟩
  | succ n ih =>
    obtain ⟨m,hm,hc⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    obtain ⟨g,hg,he⟩ := hs n (Nat.lt_succ_self n)
    obtain ⟨l,hl,hg'⟩ := hg.cost
    rw [he]
    exact ⟨m+l,Nat.add_le_add hm hl,hc.mul hg'⟩

private lemma steps_pad {m n : ℕ} {d : D} (hd : Steps m d) (hm : m ≤ n) : Steps n d := by
  induction hm with
  | refl => exact hd
  | step _ ih => simpa only [add_zero] using ih.add (u := 0) (.inr rfl)

lemma refine_cost {n : ℕ} {g : EndM (F k)} (h : ∃ m, m ≤ n ∧ Cost m g) :
    ∃ U d V, Pos false U ∧ Steps n d ∧ Origin V ∧ g = U * Tor k d * V := by
  obtain ⟨m,hm,hc⟩ := h
  obtain ⟨U,d,V,hu,hd,hv,he⟩ := from_cost hc
  exact ⟨U,d,V,hu,steps_pad hd hm,hv,he⟩

end Hist

namespace Hist
open MX8 AffO
variable {k : Type} [Field k] {a z : M (F k)} {d m : D} {U V : EndM (F k)}

lemma tor_regular (d : D) (x : M (F k)) :
    Good (Tor k (-d) x) ↔ (∀ i, reg (x.1 i)) ∧
      ∀ v : R, x.2 v ≠ 0 → b d v.1 ≤ (x.2 v).order := by
  rw [Tor_apply,Good]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  dsimp only
  by_cases h : x.2 v = 0
  · simp [h,reg.zero]
  rw [reg_iff,HahnSeries.order_mul (zpow_ne_zero _ (t_ne k)) h,
    bn_ord_zpow (t_ne k),t_order,b_neg_left,mul_one]
  exact ⟨fun hh _ => by omega,fun hh => by have := hh h;omega⟩

lemma effective (hd : Good (Tor k (-d) z))
    (hs : ∀ i, (cf (-(e i)) z).coeff 0 ≠ 0) : Dom d := by
  intro i
  have hv := (root_neg_iff _).mpr (root_e i)
  have hx := hs i
  rw [cf_apply _ hv] at hx
  have hl := ((tor_regular _ _).mp hd).2 _ (HahnSeries.ne_zero_of_coeff_ne_zero hx)
  rw [show (⟨-e i,hv⟩ : R).1 = -e i from rfl,b_neg_right] at hl
  have := HahnSeries.order_le_of_coeff_ne_zero hx
  omega

lemma safe_regular (hz : Good z) (hd : Good (Tor k (-d) z))
    (hv : ∀ v : R, 0 < ht v.1 → (z.2 v).coeff 0 = 0)
    (hm : Safe d m) : Good (Tor k (-m) z) := by
  rw [tor_regular]
  refine ⟨hz.1,?_⟩
  intro v hn
  have ord := (reg_iff _).mp (hz.2 v)
  by_cases hp : 0 < ht v.1
  · have hc := hv v hp
    have h1 : (z.2 v).order ≠ 0 := by
      intro he
      rw [← he,HahnSeries.coeff_order_eq_zero] at hc
      exact hn hc
    have hu := ((tor_regular _ _).mp hd).2 v hn
    have := (hm v.1 v.2 hp).2
    omega
  have hneg : v.1 ≤ 0 := by
    rcases root_sign v.2 with h|h
    · exact h
    have h' : 0 ≤ ht v.1 := Finset.sum_nonneg fun i _ => h i
    have he : 0 = v.1 := height_rigid h (by rw [show ht 0 = 0 by simp [ht]];omega)
    exact he.ge
  have hd' : Dom m := fun i => (hm (e i) (root_e i) (by rw [ht_e];decide)).1
  have hz' := hd'.nonneg (neg_nonneg.mpr hneg)
  rw [b_neg_right] at hz'
  omega

lemma transport (ha : Initial a) (hp : Pos false U) (hv : Origin V)
    (hg : Integral a (U * Tor k d * V)) :
    Dom d ∧ ∀ m, Safe d m → Integral a (U * Tor k m * V) := by
  obtain ⟨Q,hq,huq,hqu⟩ := Pos.inv (ids _) hp
  obtain ⟨hz,hz₀,hz₁⟩ := pos_initial ha hq
  have hd : Good (Tor k (-d) (Q a)) := by
    obtain ⟨x,hx,he⟩ := hg.2
    rw [← he,← mul_apply_eq_comp,← mul_apply_eq_comp,
      ← mul_assoc _ (U * Tor k d) V,← mul_assoc _ U, mul_assoc _ Q U,hqu,
      mul_one,← Tor_add,neg_add_cancel,Tor_zero,one_mul]
    exact good_origin hv hx
  refine ⟨effective hd hz₁,?_⟩
  intro m hm
  obtain ⟨W,hw,hvw,_⟩ := hv.inv
  refine ⟨((origin_pos hp).acts.mul (tor_acts k m)).mul hv.acts,
    W (Tor k (-m) (Q a)),good_origin hw (safe_regular hz hd hz₀ hm),?_⟩
  rw [← mul_apply_eq_comp, mul_assoc _ V W,hvw,mul_one,← mul_apply_eq_comp,
    mul_assoc U,← Tor_add,add_neg_cancel,Tor_zero,mul_one,
    ← mul_apply_eq_comp,huq]
  rfl

end Hist
