import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup011
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup028
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup060

-- SPDX-License-Identifier: Apache-2.0

section
-- RoundTrail
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}

lemma limits (hL : 0 < L) (n : ℕ) :
    n-2*L ≤ L*(n/L) ∧ L*(n/L) ≤ n ∧ n ≤ L*(n/L+1) ∧ L*(n/L+1) ≤ n+2*L := by
  have h := Nat.div_add_mod n L
  have h' := Nat.mod_lt n hL
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma round_trail (hw : ∀ x, 0 ≤ w x)
    (hp : 0 < t) (ht' : t < 1/4) (hk : t < ((dedekindZeta_residue K)⁻¹))
    (he : ((dedekindZeta_residue K)⁻¹)-ε ≤ (1-2*t)^8 * (((dedekindZeta_residue K)⁻¹)-t)) (hf : (1+2*t)^8 * (((dedekindZeta_residue K)⁻¹)+t) ≤ ((dedekindZeta_residue K)⁻¹)+ε)
    (hL : 0 < L) (hm : L ≤ t*(n:ℝ))
    (hs : ∀ k, n-2*L ≤ L*k → L*k ≤ n+2*L →
      |trail (L*k) y w - ((dedekindZeta_residue K)⁻¹)*((L*k:ℕ):ℝ)^8| ≤ t*((L*k:ℕ):ℝ)^8) :
    |trail n y w - ((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8| ≤ ε*(n:ℝ)^8 := by
  obtain ⟨hl,hl',hu',hu⟩ := limits hL n
  refine flush hp ht' hk he hf hm ?_ ?_
  · have h₁ := (abs_le.mp (hs _ hl (hl'.trans (by omega)))).1
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hl) 8) (sub_nonneg.mpr hk.le)
    linarith only [h₁,h₂,trail_mono hl' hw y]
  · have h₁ := (abs_le.mp (hs _ ((Nat.sub_le _ _).trans hu') hu)).2
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hu) 8)
      (show 0 ≤ ((dedekindZeta_residue K)⁻¹)+t by linarith)
    linarith only [h₁,h₂,trail_mono hu' hw y]

lemma wide_cell_class (hd : d ≠ 0) (hb : IsCoprime b d) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
      ∀ y : O, ht (y-center K c X) ≤ (X:ℝ)/4 →
      |trail n y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8| ≤ ε*(n:ℝ)^8 := by
  obtain ⟨t,hp,hu,hk,hi,hj⟩ := margin he
  have hκ := inv_pos.mpr (dedekindZeta_residue_pos K)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*((dedekindZeta_residue K)⁻¹)/t)
  have hl : 0 < L := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hL.le)
  filter_upwards [expanded hd hb hc (half_pos ha) hp hk hL.le,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (L/(t*a)))]
    with X hs hx n hn hh y hy
  have hm : L ≤ t*(n:ℝ) := by
    linarith only [(div_le_iff₀ (by positivity : 0 < t*a)).mp hx,mul_le_mul_of_nonneg_left hn hp.le]
  have hm' : (4:ℝ)*L ≤ n := by nlinarith
  have hn' : 4*L ≤ n := by exact_mod_cast hm'
  refine round_trail (window_nn _ _) hp hu hk hi hj hl hm fun k hl' hu' => hs k ?_ ?_ _ hy
  · apply le_trans _ (Nat.cast_le.mpr hl')
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [hn,hm']
  · apply le_trans (Nat.cast_le.mpr hu') _
    push_cast
    linarith only [hh,hm']

end
end Sixteen.Front.Angles

end

section
-- UnitClasses
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}

theorem all_classes (hd : d ≠ 0) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : O, IsCoprime b d →
      ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
      ∀ y : O, ht (y-center K c X) ≤ (X:ℝ)/4 →
      |trail n y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8| ≤ ε*(n:ℝ)^8 := by
  let _ := finite_qMod hd
  have hu (j : (QMod d)ˣ) : ∀ᶠ X : ℕ in atTop, ∀ b : O, qModMk d b = j →
      ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
      ∀ y : O, ht (y-center K c X) ≤ (X:ℝ)/4 →
      |trail n y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹)*(n:ℝ)^8| ≤ ε*(n:ℝ)^8 := by
    obtain ⟨w,hw⟩ := qModMk_surjective d j
    have hc' : IsCoprime w d := isUnit_qModMk_iff.mp (hw.symm ▸ j.isUnit)
    filter_upwards [wide_cell_class hd hc' hc ha he] with X hx b hb
    simpa only [trail,windowWeight,hw,hb] using hx
  filter_upwards [eventually_all.mpr hu] with X hu b hb
  exact hu (isUnit_qModMk_iff.mpr hb).unit b rfl

lemma class_count (hd : d ≠ 0) :
    Nat.card (O ⧸ spanI d)ˣ = qTotient d := by
  let _ := finite_qMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  exact Nat.card_eq_fintype_card.trans (card_qMod_units_eq_qTotient hd)

def upper (n : ℕ) (e : ConeIndex) : O :=
  (RingOfIntegers.basis K).equivFun.symm fun i => e i * n + n - 1

lemma coord_upper (n : ℕ) (e : ConeIndex) (i : Idx K) :
    coord (upper n e) i = e i*n+n-1 := by
  change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma upper_mem (hn : 0 < n) (e : ConeIndex) : upper n e ∈ coneCell n e := by
  refine coneCell_mem.mpr fun i => ?_
  rw [coord_upper]
  omega

lemma trail_cone (n : ℕ) (e : ConeIndex) (b : O) (w : O → ℝ) :
    trail n (upper n e + b) w = ∑ x ∈ coneCell n e, w (x+b) := by
  refine sum_bij' (fun x _ => upper n e - x) (fun x _ => upper n e - x) ?_ ?_
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_
  · intro x hx
    refine coneCell_mem.mpr fun i => ?_
    rw [coord_sub,coord_upper]
    have h := (cube_mem _ _).mp hx i
    omega
  · intro x hx
    refine (cube_mem _ _).mpr fun i => ?_
    rw [coord_sub,coord_upper]
    have h := coneCell_mem.mp hx i
    omega
  · intro x _
    rw [add_sub_right_comm]

end
end Sixteen.Front.Angles

end

section
-- RegionLog
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}

def reach (c : ℤ) := |(c:ℝ)| + geoConst K

lemma reach_pos (c : ℤ) : 0 < reach c := add_pos_of_nonneg_of_pos (abs_nonneg _) (geoConst_pos _)

lemma region_bounds (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hx : x ∈ box K c X) :
    ∀ w, (X:ℝ) ≤ ‖emb x w‖ ∧ ‖emb x w‖ ≤ reach c * X := by
  intro w
  have hh := (norm_emb_apply_le _ w).trans
    (mul_le_mul_of_nonneg_left (mem_box.mp hx) (geoConst_pos K).le)
  rw [emb_sub,Pi.sub_apply] at hh
  have hh' := (abs_norm_sub_norm_le _ _).trans hh
  rw [norm_emb_center,abs_le] at hh'
  unfold reach
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) X)]

lemma region_norm (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hx : x ∈ box K c X) :
    (X:ℝ)^8 ≤ nrm x ∧ (nrm x:ℝ) ≤ (reach c * X)^8 := by
  have h := region_bounds hc hx
  have hp := reach_pos c
  simpa only [deg_eq,cone_degree] using And.intro
    (nrm_lower_of_le_emb (by positivity) (fun w => (h w).1))
    (nrm_upper_of_emb_le (by positivity) (fun w => (h w).2))

lemma log_region (hc : geoConst K + 2 ≤ |(c:ℝ)|) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ x ∈ box K c X,
      (1-ε)*Real.log (shellX X) ≤ Real.log (nrm x) ∧
        Real.log (nrm x) ≤ (1+ε)*Real.log (shellX X) := by
  have hp := reach_pos c
  have hx := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp shellX_tendsto)
  filter_upwards [eventually_gt_atTop 0,hx.eventually
      (eventually_ge_atTop (8*Real.log 8/ε)),hx.eventually
      (eventually_ge_atTop ((8*Real.log (reach c)-8*Real.log 8)/ε))] with X hX hl hu x hm
  obtain ⟨h₁,h₂⟩ := region_norm hc hm
  have hy : 0 < (nrm x:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₃ := Real.log_le_log (by positivity : 0 < (X:ℝ)^8) h₁
  have h₄ := Real.log_le_log hy h₂
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  rw [Real.log_pow,Real.log_mul hp.ne' (by positivity),Nat.cast_ofNat] at h₄
  have hs : Real.log (shellX X) = 8*(Real.log 8+Real.log X) := by
    unfold shellX
    push_cast
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Nat.cast_ofNat]
  change 8*Real.log 8/ε ≤ Real.log (shellX X) at hl
  change (8*Real.log (reach c)-8*Real.log 8)/ε ≤ Real.log (shellX X) at hu
  constructor <;> linarith only [hs,h₃,h₄,(div_le_iff₀ he).mp hl,(div_le_iff₀ he).mp hu]

end
end Sixteen.Front.Angles

end

section
-- RateClass
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}
variable {R : Type*} [CommRing R] [Subsingleton R] {φ : O →+* R}
  {W : Ideal O} {e : ConeIndex} {m T : ℕ}

lemma class_ok (d b x z : O) (φ : O →+* R) :
    x ∈ coneLattice (spanI d) z φ ↔ qModMk d (x+b) = qModMk d b := by
  rw [coneLattice_mem,map_add,add_eq_right]
  exact ⟨fun h => h.1,fun h => ⟨h,Subsingleton.elim ..⟩⟩

lemma price_eq (hd : d ≠ 0) (X : ℕ) :
    coneCost (spanI d) ∅ X = (qTotient d:ℝ)*Real.log X := by
  simp [coneCost,class_count hd]

lemma rate_class (hd : d ≠ 0) (b x z : O) (φ : O →+* R)
    (hl : (1-ε)*Real.log X ≤ Real.log (nrm (x+b)))
    (hu : Real.log (nrm (x+b)) ≤ (1+ε)*Real.log X) :
    let v := latticeWeight (coneLattice (spanI d) z φ) b x
    (1-ε)*coneCost (spanI d) ∅ X*v ≤ windowWeight K d b pwt (x+b) ∧
      windowWeight K d b pwt (x+b) ≤ (1+ε)*coneCost (spanI d) ∅ X*v := by
  simp only [latticeWeight,class_ok d b x z φ,windowWeight,pwt,price_eq hd]
  split_ifs <;> first | simp_all only [and_true,true_and,false_and,and_false,not_true_eq_false,
    false_implies,not_false_eq_true,le_refl,mul_zero,mul_one] | skip
  all_goals try tauto
  all_goals constructor <;> linarith only
    [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (qTotient d)),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (qTotient d))]

lemma near_cell (hh : (n:ℝ) ≤ (X:ℝ)/8) (hb : ht b ≤ (X:ℝ)/8)
    (he : center K c X ∈ coneCell n e) (hx : x ∈ coneCell n e) :
    ht (x+b-center K c X) ≤ (X:ℝ)/4 := by
  rw [add_sub_right_comm]
  exact (ht_add_le _ _).trans (by linarith only [coneCell_ht hx he,hh,hb])

end
end Sixteen.Front.Angles

end

section
-- FlatMass
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}
variable {R : Type*} [CommRing R] [Subsingleton R] {φ : O →+* R}
  {W : Ideal O} {e : ConeIndex} {m T : ℕ}

def population (W : Ideal O) (X n : ℕ) (e : ConeIndex) (b z : O) (φ : O →+* R) : ℝ :=
  dedekindZeta_residue K * coneCost W ∅ (shellX X) *
    ∑ x ∈ coneCell n e, latticeWeight (coneLattice W z φ) b x

lemma block_count (hd : d ≠ 0) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : O, IsCoprime b d → ht b ≤ (X:ℝ)/8 →
      ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
      ∀ e, center K c X ∈ coneCell n e → ∀ z : O, ∀ φ : O →+* R,
      (1-ε)*(n:ℝ)^8 ≤ (1+ε)*population (spanI d) X n e b z φ ∧
      (1-ε)*population (spanI d) X n e b z φ ≤ (1+ε)*(n:ℝ)^8 := by
  have hd' := dedekindZeta_residue_pos K
  filter_upwards [all_classes hd hc ha (by positivity : 0 < ε*((dedekindZeta_residue K)⁻¹)),log_region hc he,
    eventually_gt_atTop 0] with X hw hlog hX b hb hB n hn hn' e hy z φ
  have hn₀ : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)
  have hz := hw b hb n hn hn' _ (near_cell hn' hB hy (upper_mem hn₀ _))
  rw [trail_cone,abs_le] at hz
  have h (x : O) (hx : x ∈ coneCell n e) :=
    hlog (x+b) (mem_box.mpr ((near_cell hn' hB hy hx).trans (by linarith)))
  have hr (x : O) (hx : x ∈ coneCell n e) := rate_class hd b x z φ (h x hx).1 (h x hx).2
  have hl := sum_le_sum (s:=coneCell n e) fun x hx => (hr x hx).1
  have hu := sum_le_sum (s:=coneCell n e) fun x hx => (hr x hx).2
  rw [← mul_sum] at hl hu
  unfold population
  constructor
  · have hj := mul_le_mul_of_nonneg_left hz.1 hd'.le
    have hv := mul_le_mul_of_nonneg_left hu hd'.le
    have hk : dedekindZeta_residue K * ((dedekindZeta_residue K)⁻¹) = 1 := mul_inv_cancel₀ hd'.ne'
    linarith only [hj,hv,congrArg (fun s : ℝ => s*(n:ℝ)^8) hk,
      congrArg (fun s : ℝ => ε*s*(n:ℝ)^8) hk]
  · have hj := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hz.2) hd'.le
    have hv := mul_le_mul_of_nonneg_left hl hd'.le
    have hk : dedekindZeta_residue K * ((dedekindZeta_residue K)⁻¹) = 1 := mul_inv_cancel₀ hd'.ne'
    linarith only [hj,hv,congrArg (fun s : ℝ => s*(n:ℝ)^8) hk,
      congrArg (fun s : ℝ => ε*s*(n:ℝ)^8) hk]

end
end Sixteen.Front.Angles

end

section
-- FlatCone
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}
variable {R : Type*} [CommRing R] [Subsingleton R] {φ : O →+* R}
  {W : Ideal O} {e : ConeIndex} {m T : ℕ}

lemma ideal_count (hW : W ≠ ⊥) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : O, IsUnit (Ideal.Quotient.mk W b) → ht b ≤ (X:ℝ)/8 →
      ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
      ∀ e, center K c X ∈ coneCell n e → ∀ z : O, ∀ φ : O →+* R,
      (1-ε)*(n:ℝ)^8 ≤ (1+ε)*population W X n e b z φ ∧
      (1-ε)*population W X n e b z φ ≤ (1+ε)*(n:ℝ)^8 := by
  letI : IsPrincipalIdealRing O := sixteen_pid
  have hd := gen_ne_zero (show W ≠ 0 from hW)
  rw [←spanI_gen W]
  filter_upwards [block_count (R:=R) hd hc ha he] with X hs b hb
  exact hs b (isUnit_qModMk_iff.mp hb)

def portion : ℝ := 1/128

def flatWidth (c : ℤ) := 1 + |(c:ℝ)| * ht (1:O) + reach c

lemma flatWidth_pos (c : ℤ) : 0 < flatWidth c := by
  have hp := reach_pos c
  have hh := ht_nonneg (1:O)
  unfold flatWidth
  positivity

lemma portion_pos : 0 < portion := by norm_num [portion]

lemma flat_balance (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (hh : (n:ℝ) ≤ (X:ℝ)/8) (he : center K c X ∈ coneCell n e) :
    BalancedCell portion (flatWidth c) (8*X) portion n e := by
  intro x hx y hy
  have hb : y ∈ box K c X := by
    rw [mem_box,←sub_add_sub_cancel y x (center K c X)]
    unfold portion at hy
    exact (ht_add_le _ _).trans (by linarith [coneCell_ht hx he])
  have hr := region_bounds hc hb
  have ht' := ht_le_of_mem_box hb
  have hp := mul_nonneg (reach_pos c).le (Nat.cast_nonneg (α:=ℝ) X)
  have hw := mul_nonneg (mul_nonneg (abs_nonneg (c:ℝ)) (ht_nonneg (1:O))) (Nat.cast_nonneg X)
  unfold ConeBalanced flatWidth portion
  constructor
  · linarith
  intro w
  constructor <;> linarith [hr w]


end
end Sixteen.Front.Angles

end

section
-- FlatCover
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}
variable {R : Type*} [CommRing R] [Subsingleton R] {φ : O →+* R}
  {W : Ideal O} {e : ConeIndex} {m T : ℕ}
variable {δ l C : ℝ} {S : Finset ℕ} {q : Cluster m z ε δ l C T n S}

lemma small_sites (m : ℕ) (z : O) :
    ∀ᶠ T : ℕ in atTop, ∀ {ε δ l C : ℝ} {n : ℕ} {S} (q : Cluster m z ε δ l C T n S),
      ∀ j, ht (site z q.b₀ j) ≤ portion*(8*T) := by
  have hu (j : Vertex) : ∀ᶠ T : ℕ in atTop,
      ((frozenLevel m).absNorm:ℝ)+ht (z*position j) ≤ portion*(8*T) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (16*(((frozenLevel m).absNorm:ℝ)+ht (z*position j))))] with T h
    unfold portion
    linarith
  filter_upwards [eventually_all.mpr hu] with T h ε δ l C n S q j
  have hb := q.hb
  rw [coneLevel_norm,q.dempty,prod_empty,one_pow,mul_one] at hb
  exact (ht_add_le _ _).trans ((add_le_add hb le_rfl).trans (h j))

def fitted (m : ℕ) (c : ℤ) (ε : ℝ) (T : ℕ) :=
  ∀ b : O, IsUnit (Ideal.Quotient.mk (frozenLevel m) b) → ht b ≤ (T:ℝ)/8 →
    ∀ e, center K c T ∈ coneCell (gridSide portion T) e →
    ∀ (z : O) (D : Finset ℕ), D = ∅ → ∀ φ : O →+* HalfRing D,
    let n := gridSide portion T
    let M := population (frozenLevel m) T n e b z φ
    (1-ε)*(n:ℝ)^8 ≤ (1+ε)*M ∧ (1-ε)*M ≤ (1+ε)*(n:ℝ)^8

lemma fitted_eventually (m : ℕ) (hc : geoConst K + 2 ≤ |(c:ℝ)|) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, fitted m c ε T := by
  let _ : Subsingleton (HalfRing ∅) :=
    ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  filter_upwards [ideal_count (R:=HalfRing ∅) (frozenLevel_ne m) hc
    (mul_pos (by norm_num : (0:ℝ)<4) portion_pos) he,gridSide_bounds portion_pos]
    with T hu h b hb hh e hy z D hd φ
  subst D
  exact hu b hb hh _ h.2.1 (h.2.2.trans (by unfold portion; linarith)) _ hy z φ

def balanced_mass (q : Cluster m z ε δ l C T n S) :=
  ∀ j, let M := q.price * ∑ x ∈ q.cell, latticeWeight q.lattice (site z q.b₀ j) x
       (1-ε)*(n:ℝ)^8 ≤ (1+ε)*M ∧ (1-ε)*M ≤ (1+ε)*(n:ℝ)^8

end
end Sixteen.Front.Angles

end

section
-- FlatSelect
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}
variable {R : Type*} [CommRing R] [Subsingleton R] {φ : O →+* R}
  {W : Ideal O} {e : ConeIndex} {m T : ℕ}
variable {δ l C : ℝ} {S : Finset ℕ} {q : Cluster m z ε δ l C T n S}

abbrev Flat (m : ℕ) (z : O) (ε : ℝ) (c : ℤ) (T : ℕ) :=
  Cluster m z ε portion portion (flatWidth c) T (gridSide portion T) ∅

def central (q : Flat m z ε c T) :=
  center K c T ∈ q.cell ∧ balanced_mass q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem flat_replace (q : Cluster m z ε δ l C T n ∅)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (he : 0 < ε)
    (hh : 0 < gridSide portion T) (hh' : (gridSide portion T:ℝ) ≤ (T:ℝ)/8)
    (hb : ∀ j, ht (site z q.b₀ j) ≤ portion*(8*T))
    (hf : fitted m c ε T) : ∃ q : Flat m z ε c T, central q := by
  let h := gridSide portion T
  let v := coneIndex h (center K c T)
  have hv : center K c T ∈ coneCell h v := (coneCell_index hh).mpr rfl
  let f := fun j => ∑ x ∈ coneCell h v, latticeWeight q.lattice (site z q.b₀ j) x
  have H (j : Vertex) : (1-ε)*(h:ℝ)^8 ≤ (1+ε)*(q.price*f j) ∧
      (1-ε)*(q.price*f j) ≤ (1+ε)*(h:ℝ)^8 := by
    unfold Cluster.price
    rw [q.dempty]
    exact hf _ (q.hw j) ((hb j).trans (by unfold portion; linarith)) v hv
      z q.D q.dempty (splitTuple q.φ)
  have hu : 256 * (1 - 2 * ε) * h ^ 8 ≤ (1+ε) * q.price * ∑ j, f j := by
    have hl := sum_le_sum (s:=univ) (fun j _ => (H j).1)
    rw [sum_const,nsmul_eq_mul,card_univ,vertices,Nat.cast_ofNat,←mul_sum,←mul_sum] at hl
    linarith only [hl,mul_nonneg he.le (by positivity : 0 ≤ (h:ℝ)^8)]
  rw [Cluster.price,←mul_assoc (1+ε) (dedekindZeta_residue K)] at hu
  let q' : Flat m z ε c T := ⟨q.hS,q.hbudget,q.D,q.hD,q.dempty,q.hcard,q.hd,q.hray,q.φ,
    q.A,q.hA,q.b₀,q.hb,hb,q.hw,q.hcross,v,flat_balance hc hh' hv,hu⟩
  exact ⟨q',hv,H⟩

theorem flat_selection (m : ℕ) (hz : Admissible z) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (he : 0 < ε) (he' : ε ≤ 1/1000) :
    ∀ᶠ T : ℕ in atTop, ∃ q : Flat m z ε c T, central q ∧ Nonempty (Grid q) := by
  obtain ⟨δ,l,C,hδ,hl,hC,ha⟩ := grid_selection m hz he he'
  filter_upwards [ha,small_sites m z,fitted_eventually m hc he,gridSide_bounds portion_pos,
    grid_eventually (mul_pos (by norm_num : (0:ℝ)<4) portion_pos) he] with T hy hb hf hh hg
  obtain ⟨q,_⟩ := hy
  obtain ⟨v,hv⟩ := flat_replace q hc he hh.1
    (hh.2.2.trans (by unfold portion; linarith)) (hb q) hf
  exact ⟨v,hv,hg _ hh.2.1 v⟩

end
end Sixteen.Front.Angles

end

section
-- FlatGoal
open Filter Polynomial CMGold
open scoped Classical
namespace Sixteen.Front.Angles
noncomputable section

def FlatEstimate (z : O) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 → ∃ (m : ℕ) (c : ℤ), geoConst K + 2 ≤ |(c:ℝ)| ∧
    ∃ᶠ t : ℝ in atTop, ∀ (q : Flat m z ε c (scaleT t)), central q →
      ∀ g : Grid q,
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        Success g B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem of_flat_estimate {z : O} (ha : Admissible z) {B : ℝ} (hb : B < 2) (hs : FlatEstimate z B) :
    Represents z := by
  let r := (max B 0+2)/4
  have h₀ : max B 0 < 2 := max_lt hb (by norm_num)
  have h₁ : 0 < r := by unfold r; linarith [le_max_right B (0:ℝ)]
  have h₂ : B < 2*r := by unfold r; linarith [le_max_left B (0:ℝ)]
  obtain ⟨ε,he,he',hm⟩ := full_mass (show 256*r < 256 by unfold r; linarith)
  obtain ⟨m,c,hc,h⟩ := hs ε he he'
  obtain ⟨t,hw,⟨q,hq,⟨g⟩⟩,ht⟩ := (h.and_eventually
    (scaleT_atTop.eventually ((flat_selection m ha hc he he').and (eventually_gt_atTop 0)))).exists
  have hu := hw q hq g
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨I,hI,hI',U,hU,hU'⟩ := hu
  let _ : Fintype I := hI
  let _ : Nonempty I := hI'
  have hp := q.density_pos ht
  have hp' := hm g ht
  rw [mul_assoc 256] at hp'
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := g.heavy hU he (mul_pos h₁ hp) hp' hn
  rw [← mul_assoc 2] at hx'
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₂ hp) hx).not_ge
    (hx'.trans (hU' x hx))

theorem reduce_flat (hs : ∀ z : O, z ≠ 0 → Admissible z → ∃ B : ℝ, B < 2 ∧ FlatEstimate z B) :
    (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    ∀ a : Fin 8 → ℤ,
      Even (∑ k : Fin 8, a k) →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mk16 a) := by
  intro I mk16 a ha
  change Represents (vector16 a)
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv (vector16 a) = 0
  · rw [hz]
    exact represents_zero
  have had := even_admissible a ha
  obtain ⟨B,hB,h⟩ := hs _ hz had
  exact of_flat_estimate had hB h

end
end Sixteen.Front.Angles

end

section
-- GridSlice
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}

def tile (n k : ℕ) (y u v : O) := gridMap n (y-(k:ℤ) • u-v)

lemma tiling_tight (n H k : ℕ) (y : O) :
    tight (gridMap n) (cubeBase H) (cubeBase k) (tile n k y) k := by
  intro u _ v hv v' hv'
  refine ⟨_,_,rfl,rfl,?_⟩
  rw [sub_sub_sub_cancel_left]
  exact coneCell_ht hv' hv

lemma backward (n : ℕ) (y : O) :
    Set.InjOn (fun x => gridMap n (y-x)) (↑(cubeBase n) : Set O) := by
  intro u hu v hv he
  simp only [map_sub,sub_right_inj] at he
  exact strict_inj n hu hv he

lemma back_fill (n : ℕ) [Fintype (Γ n)] (y : O) :
    (cubeBase n).image (fun x => gridMap n (y-x)) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (backward n y),cube_card,torus_card]

lemma tiling_cover (hn : n = H*k) (y : O) (F : Γ n → ℂ) :
    (𝔼 x, F x) = 𝔼 u ∈ cubeBase H, 𝔼 v ∈ cubeBase k, F (tile n k y u v) := by
  have he (g : O → ℂ) : (𝔼 x ∈ cubeBase n, g x) =
      𝔼 u ∈ cubeBase H, 𝔼 v ∈ cubeBase k, g ((k:ℤ) • u + v) := by
    rw [hn,←join_eq,expect_image (join_inj _ _),expect_product]
    rfl
  rw [←back_fill n y,expect_image (backward n y),he]
  simp only [tile,sub_sub]

lemma in_grid (hn : n = H*k) (hu : u ∈ cubeBase H) (hv : v ∈ cubeBase k) :
    (k:ℤ) • u + v ∈ cubeBase n := by
  rw [hn]
  exact join_mem hu hv

lemma from_upper (hx : x ∈ coneCell h e) (hn : h ≤ n) :
    upper h e - x ∈ cubeBase n := by
  refine (cube_mem _ _).mpr fun i => ?_
  rw [coord_sub,coord_upper]
  have he := coneCell_mem.mp hx i
  omega

end
end Sixteen.Front.Fixed

end

section
-- UnitLifts
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}

def lifts (hi : J ≤ I) (t : O ⧸ I) : Finset (O ⧸ J) :=
  univ.filter fun l => IsUnit l ∧ Ideal.Quotient.factor hi l = t

lemma lifts_mem : l ∈ lifts hi t ↔ IsUnit l ∧ Ideal.Quotient.factor hi l = t := by
  simp [lifts]

lemma lifts_pos (hi : J ≤ I) (ht : IsUnit t) : (lifts hi t).Nonempty := by
  obtain ⟨j,hj⟩ := qUnitsMap_surjective_of_finite (Ideal.Quotient.factor hi)
    (Ideal.Quotient.factor_surjective hi) ht.unit
  exact ⟨j.val,lifts_mem.mpr ⟨j.isUnit,congrArg Units.val hj⟩⟩

lemma lift_action (hl : l ∈ lifts hi a₁) (a₂ : O ⧸ I) :
    (lifts hi a₂).image (l*·) = lifts hi (a₁*a₂) := by
  obtain ⟨hu,hf⟩ := lifts_mem.mp hl
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hb'⟩ := lifts_mem.mp hb
    exact lifts_mem.mpr ⟨hu.mul hb,by rw [map_mul,hf,hb']⟩
  intro hx
  obtain ⟨hx,hx'⟩ := lifts_mem.mp hx
  let y := (↑(hu.unit⁻¹) : O ⧸ J)*x
  have hy : l * y = x := hu.unit.mul_inv_cancel_left x
  refine mem_image.mpr ⟨y,lifts_mem.mpr ⟨(hu.unit⁻¹).isUnit.mul hx,?_⟩,hy⟩
  apply (hu.map (Ideal.Quotient.factor hi)).mul_right_inj.mp
  rw [←map_mul,hy,hx',hf]

theorem paired_lifts (hi : J ≤ I) (ha : IsUnit a₁) (a₂ : O ⧸ I) :
    Paired (lifts hi a₁) (lifts hi a₂) (lifts hi (a₁*a₂)) :=
  ⟨fun _ h => lift_action h _,fun _ h => (lifts_mem.mp h).1,lifts_pos hi ha⟩

lemma lifts_same (hi : J ≤ I) (ht : IsUnit t) (ha : IsUnit a₁) :
    (lifts hi t).card = (lifts hi a₁).card := by
  obtain ⟨j,hj⟩ := lifts_pos hi (ht.mul (ha.unit⁻¹).isUnit)
  have hh := lift_action hj a₁
  rw [mul_assoc,show (↑(ha.unit⁻¹) : O ⧸ I)*a₁=1 from ha.unit.inv_val,mul_one] at hh
  rw [←hh,card_image_of_injective _ (fun _ _ he => (lifts_mem.mp hj).1.mul_right_inj.mp he)]

end
end Sixteen.Front.Fixed

end

section
-- LiftCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}

def invertibles (I : Ideal O) [Fintype (O ⧸ I)] := (univ : Finset (O ⧸ I)).filter IsUnit

lemma inv_mem : l ∈ invertibles J ↔ IsUnit l := by simp [invertibles]

lemma card_inv (J : Ideal O) [Fintype (O ⧸ J)] :
    ((invertibles J).card:ℝ) = phi J := by
  have he : invertibles J = univ.image (Units.val (α:=O ⧸ J)) := by
    ext x
    rw [inv_mem,mem_image]
    exact ⟨fun hu => ⟨hu.unit,mem_univ _,rfl⟩,by rintro ⟨j,_,rfl⟩;exact j.isUnit⟩
  rw [he,card_image_of_injective _ Units.val_injective,card_univ,phi,Nat.card_eq_fintype_card]

lemma lift_count [Fintype (O ⧸ I)] (hi : J ≤ I) (ht : IsUnit t) :
    phi I * (lifts hi t).card = phi J := by
  have hm : ∀ x ∈ invertibles J, Ideal.Quotient.factor hi x ∈ invertibles I :=
    fun x hx => inv_mem.mpr ((inv_mem.mp hx).map _)
  have hs (x : O ⧸ I) (hx : x ∈ invertibles I) :
      ((invertibles J).filter fun y => Ideal.Quotient.factor hi y = x).card =
        (lifts hi t).card := by
    rw [← lifts_same hi (inv_mem.mp hx) ht]
    simp only [invertibles,filter_filter,lifts]
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hs,sum_const,smul_eq_mul] at he
  rw [←card_inv,←card_inv,he,Nat.cast_mul]

lemma lift_price {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
    (hi : J ≤ frozenLevel m) (i : Vertex) :
    (lifts hi (Ideal.Quotient.mk (frozenLevel m) (site z q.b₀ i))).card * q.price =
      dedekindZeta_residue K * (phi J * Real.log (shellX T)) := by
  let _ := finite_res (frozenLevel_ne m)
  let _ := Fintype.ofFinite (O ⧸ frozenLevel m)
  rw [← lift_count hi (q.hw i),Cluster.price,q.dempty,coneCost,phi]
  rw [prod_empty,Nat.cast_one,one_pow,mul_one]
  ring

end
end Sixteen.Front.Fixed

end

section
-- PrimeGrid
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement

def mark (q : Cluster m z ε δ a C T h S) (i : Vertex) := site z q.b₀ i
def top (q : Cluster m z ε δ a C T h S) (i : Vertex) := upper h q.n + mark q i
def targetSet (q : Cluster m z ε δ a C T h S) (hj : J ≤ frozenLevel m) (i : Vertex) :=
  lifts hj (Ideal.Quotient.mk (frozenLevel m) (mark q i))

def paint (q : Cluster m z ε δ a C T h S) (n : ℕ) (i : Vertex) (v : Γ n) :=
  q.price * q.F n i (v-gridMap n (mark q i))

lemma painted (hp : paint q n i x₀ ≠ 0) :
    ∃ x ∈ q.cell, x ∈ q.lattice ∧ Prime (x+mark q i) ∧ x₀ = gridMap n (x+mark q i) := by
  have hF := right_ne_zero_of_mul hp
  unfold Cluster.F liftWeights at hF
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hF
  split at h
  · rename_i he
    have hh := latticeWeight_ne_zero.mp
      (by simpa only [mark,Cluster.P,ite_eq_left hx] using h :
        latticeWeight q.lattice (mark q i) x ≠ 0)
    exact ⟨x,hx,hh.1,hh.2,by rw [map_add,he,sub_add_cancel]⟩
  exact (h rfl).elim

lemma paint_at (hn : h ≤ n) (hx : x ∈ cubeBase n)
    (hp : paint q n i (gridMap n (top q i-x)) ≠ 0) :
    Prime (top q i - x) := by
  obtain ⟨y,hy,_,hq,he⟩ := painted hp
  have hh : x = upper h q.n-y := backward n (top q i) hx (from_upper hy hn) (by
    dsimp only
    rw [show top q i-(upper h q.n-y) = y+mark q i by unfold top; abel];exact he)
  rwa [hh,show top q i-(upper h q.n-y) = y+mark q i by unfold top; abel]

lemma paint_indicator (hn : h < n) (q : Cluster m z ε δ a C T h S) (i : Vertex) (x : Γ n) :
    paint q n i x = 0 ∨ paint q n i x = q.price := by
  have hcell : Set.InjOn (gridMap n) (↑q.cell : Set O) :=
    fun u hu v hv he => gridMap_eq_of_ht ((coneCell_ht hu hv).trans_lt
      (Nat.cast_lt.mpr hn)) he
  unfold paint
  rcases q.F_indicator hcell i (x-gridMap n (mark q i)) with h|h <;> simp only [h,mul_zero,
    mul_one,true_or,or_true]

lemma paint_mass (n : ℕ) [Fintype (Γ n)] (q : Cluster m z ε δ a C T h S) (i : Vertex) :
    (∑ v, paint q n i v) = q.price * ∑ x ∈ q.cell, latticeWeight q.lattice (mark q i) x := by
  unfold paint
  rw [← mul_sum]
  congr 1
  rw [Fintype.sum_equiv (Equiv.subRight (gridMap n (mark q i))) (fun v => q.F n i (v-gridMap n (mark q i))) (q.F n i) (fun _ => rfl)]
  unfold Cluster.F liftWeights
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),Cluster.P,ite_eq_left hx]
  rfl

end
end Sixteen.Front.Fixed

end

section
-- GridSupport
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}

lemma prime_residue (hJ : J ≠ 0) (hp : Prime x) (hl : J.absNorm < nrm x) :
    IsUnit (Ideal.Quotient.mk J x) := by
  letI : IsPrincipalIdealRing O := sixteen_pid
  have hd := gen_ne_zero hJ
  rw [←spanI_gen J] at hl ⊢
  rw [absNorm_spanI] at hl
  apply isUnit_qModMk_iff.mpr
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  have hn : 0 < nrm (gen J) := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  exact (not_le.mpr hl) (Nat.le_of_dvd hn (by
    obtain ⟨u,hu⟩ := hdiv
    rw [hu,nrm_mul]
    exact dvd_mul_right _ _))

lemma paint_mem (hc : Chart (gridMap n) π₀) (hj : J ≤ frozenLevel m)
    (hJ : J ≠ 0) (ha : 0 ≤ a) (hC : 0 ≤ C) (hl : J.absNorm < (a*(8*T))^8)
    (hp : paint q n i x₀ ≠ 0) : π₀ x₀ ∈ targetSet q hj i := by
  obtain ⟨x,hx,hw,hx',rfl⟩ := painted hp
  rw [hc.exact',targetSet,lifts_mem,Ideal.Quotient.factor_mk]
  have he := (coneLattice_mem _ _ _ x).mp hw
  refine ⟨prime_residue hJ hx' ?_,by rw [map_add,he.1,zero_add]⟩
  have hb := q.hbal x hx (x+mark q i) (by rw [add_sub_cancel_left];exact q.hpositions i)
  exact Nat.cast_lt (α:=ℝ) |>.mp (hl.trans_le (balanced_norm hb ha hC (by positivity)).1)

lemma paint_mean (hb : Angles.balanced_mass q)
    (hn : (1-w₀)*(n:ℝ)^8*(1+ε) ≤ (1-ε)*(h:ℝ)^8) (he : 0 ≤ ε) (i : Vertex) :
    1-w₀ ≤ 𝔼 x, paint q n i x := by
  rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity),torus_card,Nat.cast_pow,paint_mass]
  apply le_of_mul_le_mul_right _ (show 0 < 1+ε by linarith)
  rw [mul_comm (q.price * _) (1+ε)]
  exact hn.trans (hb i).1

end
end Sixteen.Front.Fixed

end

section
-- WidePrime
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)

def normalPrice (J : Ideal O) (X : ℕ) := (dedekindZeta_residue K) * (phi J * Real.log (shellX X))
def crop (J : Ideal O) (X : ℕ) (l : O ⧸ J) (x : O) : ℝ :=
  if Ideal.Quotient.mk J x = l ∧ Prime x then normalPrice J X else 0

lemma crop_nn (J : Ideal O) (X : ℕ) (l : O ⧸ J) (x : O) : 0 ≤ crop J X l x := by
  unfold crop normalPrice phi
  split
  · exact mul_nonneg (dedekindZeta_residue_pos K).le
      (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  exact le_rfl

lemma log_crop (hy : y ≠ 0)
    (hl : (1-η)*Real.log (shellX X) ≤ Real.log (nrm x))
    (hu : Real.log (nrm x) ≤ (1+η)*Real.log (shellX X)) (b : O) :
    let v := crop (spanI y) X (qModMk y b) x
    (1-η)*v ≤ (dedekindZeta_residue K)*windowWeight K y b pwt x ∧
      (dedekindZeta_residue K)*windowWeight K y b pwt x ≤ (1+η)*v := by
  have hp := (dedekindZeta_residue_pos K).le
  have hb := mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) (qTotient y))
  simp only [crop,normalPrice,phi,class_count hy,windowWeight,pwt]
  change (1-η)*(if qModMk y x = qModMk y b ∧ Prime x then _ else _) ≤ _ ∧ _
  split_ifs <;> first | simp_all only [and_true,true_and,false_and,and_false,not_true_eq_false,
    false_implies,not_false_eq_true,le_refl,mul_zero,mul_one] | skip
  all_goals try tauto
  all_goals constructor <;> linarith only
    [mul_le_mul_of_nonneg_left hl hb,mul_le_mul_of_nonneg_left hu hb]

lemma unlog {m v z : ℝ} (hm : 0 < m) (he : 0 < η) (he' : η ≤ 1/4)
    (hh : |z - (dedekindZeta_residue K)⁻¹ * m| ≤ η*(dedekindZeta_residue K)⁻¹*m)
    (hl : (1-η)*v ≤ (dedekindZeta_residue K)*z) (hu : (dedekindZeta_residue K)*z ≤ (1+η)*v) :
    1-4*η ≤ v/m ∧ v/m ≤ 1+4*η := by
  have hp := dedekindZeta_residue_pos K
  rw [abs_le] at hh
  have hw : (1-η)*m ≤ (dedekindZeta_residue K)*z ∧ (dedekindZeta_residue K)*z ≤ (1+η)*m := by
    constructor <;> field_simp at hh <;> linarith only [hh]
  rw [le_div_iff₀ hm,div_le_iff₀ hm]
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+η)
    refine le_trans ?_ (hw.1.trans hu)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm.le
  · apply le_of_mul_le_mul_left _ (show 0 < 1-η by linarith)
    refine le_trans (hl.trans hw.2) ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm.le

end
end Sixteen.Front.Fixed

end

section
-- PrimeCounts
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)

def counts (J : Ideal O) (c : ℤ) (X : ℕ) (a δ : ℝ) :=
  ∀ n : ℕ, a*X ≤ n → (n:ℝ) ≤ (X:ℝ)/8 →
  ∀ y : O, ht (y-center K c X) ≤ (X:ℝ)/4 →
  ∀ l : O ⧸ J, IsUnit l →
    (1-δ ≤ 𝔼 v ∈ cubeBase n, crop J X l (y-v)) ∧
    (𝔼 v ∈ cubeBase n, crop J X l (y-v)) ≤ 1+δ

theorem prime_counts (hJ : J ≠ 0) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (he : 0 < δ) (he' : δ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, counts J c X a δ := by
  letI : IsPrincipalIdealRing O := sixteen_pid
  have hd := gen_ne_zero hJ
  let d := gen J
  have hh : 0 < δ/4 := by positivity
  have hp := dedekindZeta_residue_pos K
  rw [←spanI_gen J]
  filter_upwards [all_classes hd hc ha (by positivity : 0 < δ/4*(dedekindZeta_residue K)⁻¹), log_region hc hh,
    eventually_gt_atTop 0] with X ha' hl hx n hn hn' y hy l hu
  obtain ⟨b,hb⟩ := qModMk_surjective d l
  subst l
  have hw := ha' b (isUnit_qModMk_iff.mp hu) n hn hn' y hy
  have h (v : O) (hv : v ∈ cubeBase n) := hl (y-v) (mem_box.mpr (by
    rw [sub_right_comm]
    exact (ht_sub_le _ _).trans (by linarith only [cube_ht hv,hn',hy])))
  have hr (v : O) (hv : v ∈ cubeBase n) := log_crop hd (h v hv).1 (h v hv).2 b
  have h₁ := sum_le_sum (s:=cubeBase n) fun v hv => (hr v hv).1
  have h₂ := sum_le_sum (s:=cubeBase n) fun v hv => (hr v hv).2
  simp only [←mul_sum] at h₁ h₂
  have hN : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hl' := unlog (by positivity : 0 < (n:ℝ)^8) hh (by linarith) hw h₁ h₂
  rw [show 4*(δ/4)=δ by ring] at hl'
  simp only [expect_eq_sum_div_card,cube_card,Nat.cast_pow]
  exact hl'

end
end Sixteen.Front.Fixed

end

section
-- TilePrices
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)

lemma tile_price (hc : Chart (gridMap n) π₀) (hj : J ≤ frozenLevel m)
    (hn : h < n) (hx : x ∈ cubeBase n) (i : Vertex) (l : O ⧸ J) :
    color π₀ (targetSet q hj i) (paint q n i) l (gridMap n (top q i-x)) ≤
      crop J T l (top q i-x) := by
  unfold color
  split
  · rename_i he
    rw [hc.exact'] at he
    by_cases hp : paint q n i (gridMap n (top q i-x)) = 0
    · rw [hp,mul_zero]
      exact crop_nn _ _ _ _
    rw [(paint_indicator hn q i _).resolve_left hp,crop,ite_eq_left
      (And.intro he (paint_at hn.le hx hp))]
    exact (lift_price (q:=q) hj i).le
  exact crop_nn _ _ _ _

lemma origin_near (hc : center K c T ∈ q.cell) (hh : 0 < h) (hn : n = H*k)
    (hu : u ∈ cubeBase H) (i : Vertex)
    (hL : (h:ℝ) + δ * (8*T) + n ≤ (T:ℝ)/4) :
    ht (top q i-(k:ℤ) • u-center K c T) ≤ (T:ℝ)/4 := by
  have hw : ht ((k:ℤ) • u) ≤ n := by
    rw [ht_zsmul,Int.cast_natCast,Nat.abs_cast,hn,Nat.cast_mul,mul_comm (H:ℝ)]
    exact mul_le_mul_of_nonneg_left (cube_ht hu) (Nat.cast_nonneg _)
  rw [top,sub_right_comm,add_sub_right_comm]
  exact (ht_sub_le _ _).trans ((add_le_add
    ((ht_add_le _ _).trans (add_le_add (coneCell_ht (upper_mem hh _) hc)
      (q.hpositions i))) hw).trans hL)

lemma tile_cap (hc : Chart (gridMap n) π₀) (hj : J ≤ frozenLevel m)
    (hn : h < n) (hg : n = H*k) (hh : 0 < h) (hy : center K c T ∈ q.cell)
    (hl : (h:ℝ) + δ * (8*T) + n ≤ (T:ℝ)/4)
    (hp : counts J c T r η) (hk : r*T ≤ k) (hk' : (k:ℝ) ≤ (T:ℝ)/8)
    (i : Vertex) (hu : u ∈ cubeBase H) (hl' : l ∈ targetSet q hj i) :
    (𝔼 v ∈ cubeBase k, color π₀ (targetSet q hj i) (paint q n i) l
      (tile n k (top q i) u v)) ≤ 1+η := by
  have h := hp k hk hk' _ (origin_near hy hh hg hu i hl) l (lifts_mem.mp hl').1
  refine le_trans (expect_le_expect fun v hv => ?_) h.2
  rw [tile,sub_sub]
  exact tile_price hc hj hn (in_grid hg hu hv) i l

end
end Sixteen.Front.Fixed

end

section
-- GridPaint
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)

structure Scene (q : Cluster m z ε δ a C T h S) (n H k : ℕ) (J : Ideal O)
    (c : ℤ) (r η : ℝ) : Prop where
  beyond : h < n
  blocks : n = H*k
  size : 0 < h
  time : 0 < T
  center_mem : center K c T ∈ q.cell
  total : Angles.balanced_mass q
  near : (h:ℝ) + δ * (8*T) + n ≤ (T:ℝ)/4
  count : counts J c T r η
  floor : r*T ≤ k
  ceil : (k:ℝ) ≤ (T:ℝ)/8
  weight : (1-η)*(n:ℝ)^8*(1+ε) ≤ (1-ε)*(h:ℝ)^8
  nonneg : 0 ≤ ε
  low : 0 ≤ a
  high : 0 ≤ C
  safe : J.absNorm < (a*(8*T))^8

lemma Scene.canvas (hp : Scene q n H k J c r η) (hc : Chart (gridMap n) π₀)
    (hj : J ≤ frozenLevel m) (hJ : J ≠ 0) (i : Vertex) :
    Canvas π₀ (targetSet q hj i) (paint q n i) (cubeBase H) (cubeBase k)
      (tile n k (top q i)) η := by
  have hn := hp.size.trans hp.beyond
  rw [hp.blocks] at hn
  have hH : 0 < H := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  refine ⟨card_pos.mp (by rw [cube_card]; positivity),card_pos.mp (by rw [cube_card]; positivity),
    lifts_pos hj (q.hw i),?_,fun _ hx => paint_mem hc hj hJ hp.low hp.high hp.safe hx,
    paint_mean hp.total hp.weight hp.nonneg i,tiling_cover hp.blocks _,?_⟩
  · intro v
    rcases paint_indicator hp.beyond q i v with h|h
    · rw [h]
    rw [h]; exact (q.price_pos hp.time).le
  exact fun _ hu _ hl => tile_cap hc hj hp.beyond hp.blocks hp.size hp.center_mem hp.near
    hp.count hp.floor hp.ceil i hu hl

end
end Sixteen.Front.Fixed

end

section
-- SoundCap
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}
open Angles (pulse pulse_le)
variable {ε r : ℝ}
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}

def Cap (π₀ : G →+ (O ⧸ J)) (D : Finset (O ⧸ J)) (c : AddChar G ℂ → ℂ) :=
  J.absNorm * (∑ v, if π₀ v ∈ D then ‖sectionSum univ c v‖^2 else 0)
    ≤ 2005/1000 * D.card * Fintype.card G

lemma Cap.mean (hc : Cap π₀ D c) (hD : D.Nonempty) (hd : FixedData φ J s p Z) (h : Chart φ π₀) :
    (𝔼 l ∈ D, relative π₀ s p c l) ≤ 2005/1000 := by
  simp only [relative,expect_eq_sum_div_card,←sum_div]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hD)),div_le_iff₀ (by positivity)]
  exact (only_lifts hd h c D).trans hc

lemma Stable.price (hb : Stable φ J B ε) : J.absNorm * ε ≤ 1/2000 := by
  have hh : (B:ℝ)^8 ≤ Fintype.card G := by
    have hc := card_le_univ ((cubeBase B).image φ)
    rw [card_image_of_injOn hb.inj,cube_card] at hc
    exact_mod_cast hc
  have hB := hb.pos
  have hle := (one_le_div (by positivity : 0 < (B:ℝ)^8)).mpr hh
  have hh' := mul_le_mul_of_nonneg_left hle (mul_nonneg hb.nn (Nat.cast_nonneg (α:=ℝ) J.absNorm))
  linarith only [hh',hb.error]

structure Passband (φ : O →+ G) (I : Ideal O) (α : AddChar G ℂ → ℝ) : Prop where
  range : ∀ ξ, α ξ ∈ Set.Icc (0:ℝ) 1
  direct : ∃ r : ℝ, 1999/2000 ≤ I.absNorm*r ∧ ∀ ξ, Period I (pull φ 1 ξ) → r ≤ α ξ

lemma Passband.bound (h : Passband φ I α) (ξ : AddChar G ℂ) : |α ξ| ≤ 1 :=
  (abs_of_nonneg (h.range ξ).1).le.trans (h.range ξ).2

lemma Passband.base (hp : Passband φ I α) (h : Chart φ π₀) (hi : J ≤ I) (hJ : J ≠ 0)
    (hc : J.absNorm ≤ Q^8) (hn : Narrow X Q) (hD : D.Nonempty)
    (hj : ∀ l ∈ D, Ideal.Quotient.factor hi l = j) (hb : Stable φ J B ε)
    (ha : accurately φ (short φ J X Q) (tune φ X Q) c D α ε) :
    -(1/1000) ≤ 𝔼 l ∈ D, offset π₀ (short φ J X Q) (tune φ X Q) c l := by
  obtain ⟨r,hr,hh⟩ := hp.direct
  exact base_pass h hi hJ hc hn hD hj hb.nn ha (fun ξ => (hp.range ξ).1) hb.price hh hr

end
end Sixteen.Front.Fixed

end
