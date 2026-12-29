import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Radical
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Actions
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Integral

noncomputable section
namespace Residual
open RankOne QME

variable {K : Type} [Field K]

structure ValidChi (χ : D → K) : Prop where
  one : χ 0 = 1
  add : ∀ x y : D, χ (x+y) = χ x * χ y
  symm : ∀ x, χ (flip x) = χ x

def scale (χ : D → K) : M K →ₗ[K] M K where
  toFun := fun X => (X.1, fun r => χ r.1 * X.2 r)
  map_add' := by intros; simp [mul_add, Pi.add_def]
  map_smul' := by
    intro z X
    refine Prod.ext rfl (funext fun r => ?_)
    change χ r.1 * (z * X.2 r) = z * (χ r.1 * X.2 r)
    ring

def negWord (w : W K) : Prop := ∀ p ∈ w, root p.1 ∧ p.1 ≤ 0
def away (i : Fin 6) (w : W K) : Prop :=
  ∀ p ∈ w, root p.1 ∧ p.1 ≤ 0 ∧ p.1 ≠ -e i ∧ p.1 ≠ -flip (e i)

def weyl (r : D) (z : K) : W K := [(r,z),(-r,z⁻¹),(r,z)]
def simple (i : Fin 6) (K : Type) [Field K] : W K := weyl (e i) (1 : K)
def refl (r s : D) : D := s - b r s • r
def reflect (r s : D) : D := if flip r = r then refl r s else refl (flip r) (refl r s)
def power (r s : D) : ℤ := if flip r = r then b r s else b r s + b (flip r) s

lemma ValidChi.nz {χ : D → K} (h : ValidChi χ) (r : D) : χ r ≠ 0 := by
  intro hz
  have he := h.add r (-r)
  rw [add_neg_cancel,h.one,hz,zero_mul] at he
  exact one_ne_zero he

lemma ValidChi.neg {χ : D → K} (h : ValidChi χ) (r : D) : χ (-r) = (χ r)⁻¹ := by
  apply mul_right_cancel₀ (h.nz r)
  rw [inv_mul_cancel₀ (h.nz r),← h.add,neg_add_cancel,h.one]

lemma scale_H (χ : D → K) (r : D) : scale χ (QME.H r) = QME.H r := by
  refine Prod.ext rfl ?_
  funext s
  exact mul_zero _

lemma scale_E (χ : D → K) (r : D) : scale χ (E r) = χ r • E r := by
  apply Prod.ext
  · simp [scale,E]
  funext s
  change χ s.1 * (if s.1 = r then (1 : K) else 0) = χ r * (if s.1 = r then 1 else 0)
  split
  · rename_i h; rw [h]
  · simp

lemma cf_scale (χ : D → K) (r : D) (x : M K) :
    cf r (scale χ x) = χ r * cf r x := by
  by_cases hr : root r
  · rw [cf_apply _ hr,cf_apply _ hr]; rfl
  · rw [cf_nonroot _ hr,cf_nonroot _ hr,mul_zero]

end Residual
end

namespace Residual
open RankOne QME

lemma wi_flip_pair (r s : D) : b (flip r) (flip s) = b r s := by
  simp [b, QME.C, QME.flip, Fin.sum_univ_six]
  ring

lemma wi_flip_ht (r : D) : ht (flip r) = ht r := by
  simp [ht,QME.flip,Fin.sum_univ_six]
  ring

lemma wi_ht_smul (n : ℤ) (r : D) : ht (n • r) = n * ht r := by
  simp [ht,Pi.smul_apply,Finset.mul_sum]

lemma wi_flip_smul (n : ℤ) (r : D) : flip (n • r) = n • flip r := by
  funext i
  fin_cases i <;> rfl

lemma wi_ortho {r : D} (hr : root r) (hne : flip r ≠ r) : b r (flip r) = 0 := by
  have hf := (pFlipRoot r).mpr hr
  have hi := pFlipOrth r hr
  have h1 := neg_one_le_b hr hf (fun h => hi.1 (neg_eq_iff_eq_neg.mp h.symm))
  have h2 := b_le_one hr hf (Ne.symm hne)
  have h3 := mt (root_add_iff hr hf).mpr hi.2
  have h4 := mt (root_sub_iff hr hf).mpr
    (ht_zero_nonroot (r:=r-flip r) (by rw [ht_sub,wi_flip_ht,sub_self]))
  omega

lemma wi_refl_root {r s : D} (hr : root r) (hs : root s) : root (refl r s) := by
  unfold root refl
  rw [b_sub_self,b_smul_right,b_smul_left,b_smul_right,b_symm s r,
    show b r r = 2 from hr,show b s s = 2 from hs]
  ring

lemma wi_refl_pair {r : D} (hr : root r) (s : D) : b r (refl r s) = -b r s := by
  rw [refl,b_sub_right,b_smul_right,show b r r = 2 from hr]
  ring

lemma wi_refl_inv {r : D} (hr : root r) (s : D) : refl r (refl r s) = s := by
  change refl r s - b r (refl r s) • r = s
  rw [wi_refl_pair hr,refl,neg_smul]
  abel

lemma wi_refl_comm {r t : D} (h : b r t = 0) (s : D) :
    refl r (refl t s) = refl t (refl r s) := by
  unfold refl
  rw [b_sub_right,b_sub_right,b_smul_right,b_smul_right,h,b_symm t r,h,mul_zero,
    mul_zero,sub_zero,sub_zero]
  abel

lemma wi_refl_neg (r s : D) : refl r (-s) = -refl r s := by
  rw [refl,refl,b_neg_right,neg_smul]
  abel

lemma wi_refl_fl (r s : D) : flip (refl r s) = refl (flip r) (flip s) := by
  rw [refl,refl,pFlipSub,wi_flip_smul,wi_flip_pair]

lemma wi_reflect_inv {r : D} (hr : root r) (s : D) :
    reflect r (reflect r s) = s := by
  unfold reflect
  split
  · exact wi_refl_inv hr s
  · rename_i h
    rw [wi_refl_comm (wi_ortho hr h),wi_refl_inv hr,wi_refl_inv ((pFlipRoot _).mpr hr)]

lemma wi_reflect_root {r s : D} (hr : root r) (hs : root s) : root (reflect r s) := by
  unfold reflect; split
  · exact wi_refl_root hr hs
  · exact wi_refl_root ((pFlipRoot _).mpr hr) (wi_refl_root hr hs)

lemma wi_reflect_fl {r : D} (hr : root r) (s : D) :
    flip (reflect r s) = reflect r (flip s) := by
  unfold reflect
  split
  · rename_i h
    rw [wi_refl_fl,h]
  · rename_i h
    rw [wi_refl_fl,wi_refl_fl,pFlipInv,wi_refl_comm (wi_ortho hr h)]

lemma wi_reflect_neg (r s : D) : reflect r (-s) = -reflect r s := by
  unfold reflect; split <;> simp only [wi_refl_neg]

lemma wi_power_neg (r s : D) : power r (-s) = -power r s := by
  unfold power
  split <;> simp only [b_neg_right]; ring

lemma wi_power_add (r s t : D) : power r (s+t) = power r s + power r t := by
  unfold power
  split <;> simp only [b_add_right]; ring

lemma wi_power_flip (r s : D) : power r (flip s) = power r s := by
  unfold power
  split
  · rename_i h
    have := wi_flip_pair r s
    rwa [h] at this
  · rw [wi_flip_pair,show b r (flip s) = b (flip r) s by
      rw [← wi_flip_pair, pFlipInv]]
    exact add_comm _ _

lemma wi_refl_pair_fix {r t : D} (h : b r t = 0) (s : D) : b r (refl t s) = b r s := by
  rw [refl,b_sub_right,b_smul_right,h,mul_zero,sub_zero]

lemma wi_power_refl {r : D} (hr : root r) (s : D) :
    power r (reflect r s) = -power r s := by
  unfold power reflect
  split
  · exact wi_refl_pair hr s
  · rename_i h
    rw [wi_refl_pair ((pFlipRoot _).mpr hr),wi_refl_pair_fix (wi_ortho hr h),
      wi_refl_pair hr,wi_refl_pair_fix (show b (flip r) r = 0 by rw [b_symm,wi_ortho hr h])]
    ring

end Residual

namespace Residual
open RankOne QME

lemma wi_refl_add (r s t : D) : refl r (s+t) = refl r s + refl r t := by
  unfold refl
  rw [b_add_right,add_smul]
  abel

lemma wi_reflect_add (r s t : D) : reflect r (s+t) = reflect r s + reflect r t := by
  unfold reflect
  split <;> simp only [wi_refl_add]

lemma wi_refl_opp (r s : D) : refl (-r) s = refl r s := by
  rw [refl,refl,b_neg_left,neg_smul,smul_neg,neg_neg]

lemma wi_reflect_opp (r s : D) : reflect (-r) s = reflect r s := by
  simp only [reflect,pFlipNeg,neg_inj,wi_refl_opp]

lemma wi_power_opp (r s : D) : power (-r) s = -power r s := by
  simp only [power,pFlipNeg,neg_inj,b_neg_left]
  split
  · rfl
  · ring

lemma wi_refl_self {r : D} (hr : root r) : refl r r = -r := by
  rw [refl,show b r r = 2 from hr,two_zsmul]
  abel

lemma wi_refl_same {r t : D} (h : b r t = 0) : refl r t = t := by
  rw [refl,h,zero_smul,sub_zero]

lemma wi_reflect_self {r : D} (hr : root r) : reflect r r = -r := by
  unfold reflect
  split
  · exact wi_refl_self hr
  · rename_i h
    rw [wi_refl_self hr,wi_refl_neg,wi_refl_same (show b (flip r) r = 0 by
      rw [b_symm,wi_ortho hr h])]

lemma wi_reflect_ht (i : Fin 6) (s : D) :
    ht (reflect (e i) s) = ht s - power (e i) s := by
  unfold reflect power
  split
  · rw [refl,ht_sub,wi_ht_smul,ht_e,mul_one]
  · rename_i h
    have ho : b (flip (e i)) (e i) = 0 := by rw [b_symm,wi_ortho (root_e i) h]
    rw [refl,ht_sub,wi_ht_smul,wi_flip_ht,ht_e,wi_refl_pair_fix ho,
      refl,ht_sub,wi_ht_smul,ht_e]
    ring

lemma wi_can_lower {s : D} (hs : root s) (hp : 0 ≤ s) :
    ∃ i : Fin 6, 0 < power (e i) s := by
  by_contra! hn
  have hv : b s (s+flip s) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hp i)
    rw [← b_e_left,b_add_right,show b (e i) (flip s) = b (flip (e i)) s by
      rw [← wi_flip_pair,pFlipInv]]
    specialize hn i
    unfold power at hn
    split at hn
    · rename_i h
      rw [h]
      exact add_nonpos hn hn
    · exact hn
  rw [b_add_right,show b s s = 2 from hs] at hv
  by_cases h : flip s = s
  · rw [h,show b s s = 2 from hs] at hv
    omega
  · rw [wi_ortho hs h] at hv
    omega

lemma wi_ht_pos {s : D} (hs : root s) (hp : 0 ≤ s) : 0 < ht s := by
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hp i))
    (fun h => ht_zero_nonroot h.symm hs)

lemma wi_ht_neg {s : D} (hs : root s) (hp : s ≤ 0) : ht s < 0 :=
  lt_of_le_of_ne (Finset.sum_nonpos (fun i _ => hp i))
    (fun h => ht_zero_nonroot h hs)

lemma wi_refl_le {s r : D} (hr : root r) (ht : ht r = 1) (hs : root s)
    (hn : s ≤ 0) (h : s ≠ -r) : refl r s ≤ 0 := by
  have hl : -1 ≤ b r s := by rw [b_symm]; exact neg_one_le_b hs hr h
  have hm := wi_ht_neg hs hn
  rcases root_sign (wi_refl_root hr hs) with hneg|hpos
  · exact hneg
  · have hv := wi_ht_pos (wi_refl_root hr hs) hpos
    rw [refl,ht_sub,wi_ht_smul,ht,mul_one] at hv
    omega

lemma wi_reflect_le {s : D} (i : Fin 6) (hs : root s) (hn : s ≤ 0)
    (h : s ≠ -e i) (h' : s ≠ -flip (e i)) : reflect (e i) s ≤ 0 := by
  have hn' := wi_refl_le (root_e i) (ht_e i) hs hn h
  unfold reflect
  split
  · exact hn'
  · rename_i hf
    refine wi_refl_le ((pFlipRoot _).mpr (root_e i)) (by rw [wi_flip_ht,ht_e])
      (wi_refl_root (root_e i) hs) hn' ?_
    intro he
    apply h'
    rw [← wi_refl_inv (root_e i) s,he,wi_refl_neg,wi_refl_same (wi_ortho (root_e i) hf)]

end Residual

noncomputable section
namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {z : K}

def wr (r : D) (z : K) : M K →ₗ[K] M K :=
  (T r z).comp ((T (-r) z⁻¹).comp (T r z))

lemma wi_wr_inv (hr : root r) (z : K) (V : M K) : wr r z (wr r z V) = V := by
  simp only [wr,LinearMap.comp_apply,T_add hr,T_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,T_zero]

omit [CharP K 2] in
lemma wi_opposite (hr : root r) (z : K) :
    T r z (E (-r)) = E (-r) + z • QME.H r + z^2 • E r := by
  have hn := (root_neg_iff _).mpr hr
  rw [T_apply,br_EE _ _ hr hn,ite_eq_left rfl,cf_E _ _ hn,ite_eq_left rfl,mul_one]

lemma wi_turn_H (hr : root r) (z : K) :
    T r z (QME.H r) = QME.H r := by
  rw [T_apply,br_EH _ _ hr,show b r r = 2 from hr,Int.cast_ofNat,
    CharTwo.two_eq_zero,zero_smul,smul_zero,add_zero,cf_H,mul_zero,zero_smul,add_zero]

lemma wi_wr_self (hr : root r) (hz : z ≠ 0) :
    wr r z (E r) = (z⁻¹)^2 • E (-r) := by
  have he : T r z (E r) = E r :=
    turn_stay hr hr (by rw [show b r r = 2 from hr]; decide) z
  have hm := wi_opposite ((root_neg_iff _).mpr hr) z⁻¹
  rw [neg_neg,H_neg] at hm
  have h1 : (z⁻¹)^2*z = z⁻¹ := by field_simp
  have h2 : (z⁻¹)^2*z^2 = 1 := by field_simp
  simp only [wr,LinearMap.comp_apply,he,hm,map_add,map_smul,wi_turn_H hr,
    wi_opposite hr,smul_add,smul_smul,h1,h2,one_smul]
  calc
    _ = (E r + E r) + (z⁻¹ • QME.H r + z⁻¹ • QME.H r) + (z⁻¹)^2 • E (-r) := by abel
    _ = _ := by rw [double0,double0,zero_add,zero_add]

omit [CharP K 2] in
lemma wi_wr_zero (hr : root r) (hs : root s) (hb : b r s = 0) (z : K) :
    wr r z (E s) = E s := by
  simp only [wr,LinearMap.comp_apply,turn_stay hr hs hb.ge,
    turn_stay ((root_neg_iff _).mpr hr) hs (by rw [b_neg_left,hb,neg_zero])]

lemma wi_wr_one (hr : root r) (hs : root s) (hb : b r s = 1) (hz : z ≠ 0) :
    wr r z (E s) = z⁻¹ • E (s-r) := by
  have hsr := (root_sub_iff hs hr).mpr (by rw [b_symm,hb])
  have he := turn_stay hr hs (show 0 ≤ b r s by omega) z
  rw [wr,LinearMap.comp_apply,LinearMap.comp_apply,he,
    turn_shift ((root_neg_iff _).mpr hr) hs (show -r + s = s-r by abel) hsr,
    map_add,map_smul,he,turn_shift hr hsr (show r+(s-r)=s by abel) hs,
    smul_add,smul_smul,inv_mul_cancel₀ hz,one_smul,add_left_comm,double0,add_zero]

lemma wi_wr_nonneg (hr : root r) (hs : root s) (hb : 0 ≤ b r s) (hz : z ≠ 0) :
    wr r z (E s) = z ^ (-b r s) • E (refl r s) := by
  by_cases hh : r = s
  · subst s
    rw [wi_wr_self hr hz,wi_refl_self hr,show b r r = 2 from hr,zpow_neg,
      zpow_ofNat,inv_pow]
  have hl := b_le_one hr hs hh
  rcases show b r s = 0 ∨ b r s = 1 by omega with h|h
  · rw [wi_wr_zero hr hs h,wi_refl_same h,h,neg_zero,zpow_zero,one_smul]
  · rw [wi_wr_one hr hs h hz,refl,h,one_smul,zpow_neg,zpow_one]

lemma wi_wr_E (hr : root r) (hs : root s) (hz : z ≠ 0) :
    wr r z (E s) = z ^ (-b r s) • E (refl r s) := by
  rcases le_total 0 (b r s) with h|h
  · exact wi_wr_nonneg hr hs h hz
  have hm := wi_wr_nonneg hr (wi_refl_root hr hs)
    (by rw [wi_refl_pair hr]; omega) hz
  have ht := congrArg (wr r z) hm
  rw [wi_wr_inv hr,wi_refl_pair hr,neg_neg,wi_refl_inv hr,map_smul] at ht
  rw [ht,smul_smul,zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ hz),one_smul]


lemma wi_orth_turn (hr : root r) (hs : root s) (hb : b r s = 0)
    (x y : K) (V : M K) : T r x (T s y V) = T s y (T r x V) := by
  have hn : s ≠ -r := by
    intro h
    rw [h,b_neg_right,show b r r = 2 from hr] at hb
    omega
  exact T_commute hr hs hn (by rw [root_add_iff hr hs,hb]; decide) x y V

omit [CharP K 2] in
lemma valid_weyl (hr : root r) (z : K) : valid (weyl r z) := by
  simp [valid,weyl,root_neg_iff,hr]

omit [CharP K 2] in
lemma wi_wr_def (r : D) (z : K) (x : M K) : wr r z x = T r z (T (-r) z⁻¹ (T r z x)) := rfl

lemma wi_weyl_E (hr : root r) (hs : root s) (hz : z ≠ 0) :
    act (weyl r z) (E s) = z ^ (-power r s) • E (reflect r s) := by
  simp only [weyl,act_cons,act_nil,folded,pFlipNeg,neg_inj,power,reflect]
  split
  · exact wi_wr_E hr hs hz
  · rename_i h
    have hf := (pFlipRoot _).mpr hr
    have h0 := wi_ortho hr h
    rw [wi_orth_turn hr ((root_neg_iff _).mpr hf) (by rw [b_neg_right,h0,neg_zero]),
      wi_orth_turn ((root_neg_iff _).mpr hr) hf (by rw [b_neg_left,h0,neg_zero]),
      wi_orth_turn hr hf h0]
    rw [← wi_wr_def r,← wi_wr_def (flip r),wi_wr_E hr hs hz,map_smul,wi_wr_E hf (wi_refl_root hr hs) hz,
      wi_refl_pair_fix (show b (flip r) r = 0 by rw [b_symm,h0]),
      smul_smul,← zpow_add₀ hz,neg_add]

lemma wi_n_E (hr : root r) (hs : root s) :
    act (weyl r (1 : K)) (E s) = E (reflect r s) := by
  rw [wi_weyl_E hr hs one_ne_zero,one_zpow,one_smul]

lemma wi_weyl_inv (hr : root r) (z : K) (X : M K) :
    act (weyl r z) (act (weyl r z) X) = X := by
  simp only [weyl,act_cons,act_nil,folded_add hr,folded_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,folded_zero]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

variable {K : Type} [Field K] {χ ψ : D → K} {r s : D} {z : K}

lemma wi_ext {f g : M K →ₗ[K] M K} (hf : Preserves f) (hg : Preserves g)
    (h : ∀ v, root v → f (E v) = g (E v)) (X : M K) : f X = g X := by
  have hh (i : Fin 6) : f (QME.H (e i)) = g (QME.H (e i)) := by
    have h1 := root_e i
    have h2 := (root_neg_iff _).mpr h1
    have h3 : br (E (e i) : M K) (E (-e i)) = QME.H (e i) := by
      rw [br_EE _ _ h1 h2,ite_eq_left rfl]
    rw [← h3,hf,hg,h _ h1,h _ h2]
  rw [expandM X]
  simp only [map_add,map_sum,map_smul,hh,show ∀ v : R, f (E v.1) = g (E v.1) from
    fun v => h v.1 v.2]

lemma ValidChi.preserves (hχ : ValidChi χ) : Preserves (scale χ) := by
  apply testM (fun x => ∀ y, scale χ (br x y) = br (scale χ x) (scale χ y))
  · intro r
    apply testM
    · intro s
      simp only [br_HH,scale_H,map_zero]
    · intro s hs
      rw [br_HE _ _ hs,map_smul,scale_E,scale_H,map_smul,br_HE _ _ hs,smul_comm]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro r hr
    apply testM
    · intro s
      rw [br_EH _ _ hr,map_smul,scale_E,scale_H,map_smul,LinearMap.smul_apply,
        br_EH _ _ hr,smul_comm]
    · intro s hs
      rw [scale_E,scale_E,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm,
        ← hχ.add,br_EE _ _ hr hs]
      split
      · rename_i h
        rw [h,add_neg_cancel,hχ.one,one_smul,scale_H]
      · rw [scale_E]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro x y hx hy z
    simp only [map_add,LinearMap.add_apply,hx,hy]
  · intro c x hx z
    simp only [map_smul,LinearMap.smul_apply,hx]

lemma ValidChi.mul (hχ : ValidChi χ) (hψ : ValidChi ψ) : ValidChi (χ*ψ) := by
  constructor
  · rw [Pi.mul_apply,hχ.one,hψ.one,mul_one]
  · intro r s
    simp only [Pi.mul_apply,hχ.add,hψ.add]
    ring
  · intro r
    simp only [Pi.mul_apply,hχ.symm,hψ.symm]

lemma scale_mul (χ ψ : D → K) (X : M K) :
    scale χ (scale ψ X) = scale (χ*ψ) X := by
  refine Prod.ext rfl (funext fun r => ?_)
  exact (mul_assoc _ _ _).symm

lemma ValidChi.refl (hχ : ValidChi χ) (hr : root r) : ValidChi (χ ∘ reflect r) := by
  constructor
  · have hz : reflect r 0 = 0 := by
      simp [reflect,Residual.refl,b_zero_right]
    rw [Function.comp_apply,hz,hχ.one]
  · intro s t
    simp only [Function.comp_apply,wi_reflect_add,hχ.add]
  · intro s
    simp only [Function.comp_apply,← wi_reflect_fl hr,hχ.symm]

lemma wi_power_chi (r : D) (hz : z ≠ 0) : ValidChi (fun s => z ^ power r s) := by
  constructor
  · simp [power,b_zero_right]
  · intro s t
    rw [wi_power_add,zpow_add₀ hz]
  · intro s
    rw [wi_power_flip]

lemma wi_scale_T (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    scale χ (T r z X) = T r (χ r * z) (scale χ X) := by
  have h1 : (χ r * z)^2 * (χ (-r) * cf (-r) X) = z^2 * cf (-r) X * χ r := by
    rw [hχ.neg]
    field_simp [hχ.nz]
  rw [T_apply,T_apply,map_add,map_add,map_smul,map_smul,hχ.preserves,scale_E,
    cf_scale,h1,map_smul,LinearMap.smul_apply,smul_smul,smul_smul,mul_comm z]

lemma scale_folded (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    scale χ (folded r z X) = folded r (χ r * z) (scale χ X) := by
  unfold folded
  split <;> simp only [wi_scale_T hχ,hχ.symm]

lemma folded_scale (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    folded r z (scale χ X) = scale χ (folded r ((χ r)⁻¹*z) X) := by
  rw [scale_folded hχ,mul_inv_cancel_left₀ (hχ.nz _)]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {χ : D → K} {r s : D} {z : K}

lemma wi_reflect_inj (hr : root r) : Function.Injective (reflect r) :=
  Function.LeftInverse.injective (wi_reflect_inv hr)

lemma wi_n_T (hr : root r) (hs : root s) (z : K) (X : M K) :
    act (weyl r (1 : K)) (T s z X) = T (reflect r s) z (act (weyl r 1) X) := by
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  have ht := wi_reflect_root hr hs
  refine wi_ext (hp.comp (T_preserves hs z)) ((T_preserves ht z).comp hp) ?_ X
  intro t h
  have hv : -reflect r s = reflect r t ↔ -s = t := by
    rw [← wi_reflect_neg,(wi_reflect_inj hr).eq_iff]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,T_apply,T_apply,map_add,map_add,
    map_smul,map_smul,hp,wi_n_E hr hs,wi_n_E hr h,
    cf_E _ _ ((root_neg_iff _).mpr hs),cf_E _ _ ((root_neg_iff _).mpr ht)]
  simp only [hv]

lemma wi_n_folded (hr : root r) (hs : root s) (z : K) (X : M K) :
    act (weyl r (1 : K)) (folded s z X) =
    folded (reflect r s) z (act (weyl r 1) X) := by
  simp only [folded,wi_reflect_fl hr,(wi_reflect_inj hr).eq_iff]
  split
  · exact wi_n_T hr hs z X
  · rw [wi_n_T hr ((pFlipRoot _).mpr hs),wi_n_T hr hs]

lemma wi_n_scale (hr : root r) (hχ : ValidChi χ) (X : M K) :
    act (weyl r (1 : K)) (scale χ X) =
    scale (χ ∘ reflect r) (act (weyl r 1) X) := by
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  refine wi_ext (hp.comp hχ.preserves) ((hχ.refl hr).preserves.comp hp) ?_ X
  intro t ht
  rw [LinearMap.comp_apply,LinearMap.comp_apply,scale_E,map_smul,wi_n_E hr ht,scale_E,
    Function.comp_apply,wi_reflect_inv hr]

lemma wi_weighted (hr : root r) (hz : z ≠ 0) (X : M K) :
    act (weyl (-r) z⁻¹) X =
    scale (fun s => z ^ power r s) (act (weyl r (1 : K)) X) := by
  have hn := (root_neg_iff _).mpr hr
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  refine wi_ext (act_preserves _ (valid_weyl hn z⁻¹))
    ((wi_power_chi r hz).preserves.comp hp) ?_ X
  intro t ht
  rw [LinearMap.comp_apply,wi_weyl_E hn ht (inv_ne_zero hz),wi_n_E hr ht,
    scale_E,wi_power_refl hr,wi_power_opp,wi_reflect_opp,neg_neg,inv_zpow,zpow_neg]

lemma wi_unfold (hr : root r) (z : K) (X : M K) :
    folded r z X = folded (-r) z⁻¹ (act (weyl (-r) z⁻¹) (folded (-r) z⁻¹ X)) := by
  simp only [weyl,act_cons,act_nil,neg_neg,inv_inv,folded_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,folded_zero]

lemma wi_rank (hr : root r) (hz : z ≠ 0) (X : M K) :
    act (weyl r (1 : K)) (folded (-r) z X) =
    folded (-r) z⁻¹ (scale (fun s => z ^ power r s) (folded r z⁻¹ X)) := by
  have hn := (root_neg_iff _).mpr hr
  rw [wi_n_folded hr hn,wi_reflect_neg,wi_reflect_self hr,neg_neg,
    wi_unfold hr z,wi_weighted hr hz,wi_n_folded hr hn,wi_reflect_neg,
    wi_reflect_self hr,neg_neg,wi_weyl_inv hr]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

section
variable {K : Type} [Field K] [CharP K 2]

lemma wi_away (i : Fin 6) (w : W K) (hw : away i w) :
    ∃ u : W K, negWord u ∧ ∀ X, act (weyl (e i) (1 : K)) (act w X) =
      act u (act (weyl (e i) 1) X) := by
  induction w with
  | nil => exact ⟨[],by simp [negWord],fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨⟨hr,hn,h1,h2⟩,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨u,hu,h⟩ := ih hw
    refine ⟨(reflect (e i) p.1,p.2)::u,List.forall_mem_cons.mpr
      ⟨⟨wi_reflect_root (root_e i) hr,wi_reflect_le i hr hn h1 h2⟩,hu⟩,?_⟩
    intro X
    rw [act_cons,wi_n_folded (root_e i) hr,h,act_cons]

end

variable {k : Type} [Field k]
  {f g : M (F k) → M (F k)}

def WI (f : M (F k) → M (F k)) : Prop :=
  ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same f (act u ∘ scale χ)

lemma wi_of_same (h : same f g) (hg : WI g) : WI f := by
  obtain ⟨u,χ,hu,hχ,hg⟩ := hg
  exact ⟨u,χ,hu,hχ,h.trans hg⟩

lemma wi_eq (h : ∀ X, f X = g X) (hg : WI g) : WI f :=
  (funext h : f = g).symm ▸ hg

lemma wi_id : WI (k := k) id := by
  have hχ : ValidChi (fun _ : D => (1 : F k)) := by
    constructor <;> intros <;> simp
  refine ⟨[], _, by simp [negWord], hχ, ?_⟩
  have he : id = (act [] ∘ scale (fun _ => (1 : F k))) := by
    funext X
    simp only [id_eq,Function.comp_apply,act_nil]
    refine Prod.ext rfl (funext fun r => ?_)
    exact (one_mul _).symm
  rw [he]
  exact same.refl _

lemma wi_neg_word {u : W (F k)} (hu : negWord u) (hf : WI f) : WI (act u ∘ f) := by
  obtain ⟨v,χ,hv,hχ,hf⟩ := hf
  refine ⟨u++v,χ,?_,hχ,(hf.left _).trans ?_⟩
  · exact fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)
  · have he : act u ∘ (act v ∘ scale χ) = act (u++v) ∘ scale χ := by
      funext X
      simp only [Function.comp_apply,act_append]
    rw [he]
    exact same.refl _

lemma wi_inv {x : F k} (hx : ¬ pole k 0 x) : pole k 0 x⁻¹ := by
  rcases ValuationRing.isInteger_or_isInteger (O k) x with ⟨p,hp⟩|⟨p,hp⟩
  · exact (hx ⟨p,by rw [pow_zero,one_mul]; exact hp.symm⟩).elim
  · exact ⟨p,by rw [pow_zero,one_mul]; exact hp.symm⟩

lemma wi_integral_single {r : D} (hr : root r) {x : F k} (hx : pole k 0 x) :
    integral [(r,x)] := by
  simp [integral,hr,hx]

variable [CharP k 2]

lemma wi_terminal {u w : W (F k)} {χ : D → F k} (hu : negWord u)
    (hχ : ValidChi χ) (hw : integral w)
    (he : ∀ X, f X = act u (scale χ (act w X))) : WI f := by
  refine ⟨u,χ,hu,hχ,?_⟩
  have h : f = (act u ∘ scale χ) ∘ act w := funext he
  rw [h]
  exact same.act_right _ hw

lemma wi_tail {r : D} (hr : root r) (hn : -r ≤ 0) {χ : D → F k} (hχ : ValidChi χ)
    (v : F k) : WI (scale χ ∘ act (weyl r 1) ∘ folded (-r) v) := by
  have hm := (root_neg_iff _).mpr hr
  by_cases hv : pole k 0 v
  · have hi : integral (weyl r (1 : F k)) := by
      simp [integral,weyl,hr,hm,pole0_one]
    refine wi_terminal (u := []) (by simp [negWord]) hχ
      (integral_append hi (wi_integral_single hm hv)) ?_
    intro X
    simp only [Function.comp_apply,act_nil,act_append,act_cons]
  · have h0 : v ≠ 0 := by rintro rfl; exact hv pole0_zero
    refine wi_terminal (u := [(-r,χ (-r) * v⁻¹)]) (by simp [negWord,hm,hn])
      (hχ.mul (wi_power_chi r h0)) (wi_integral_single hr (wi_inv hv)) ?_
    intro X
    simp only [Function.comp_apply,wi_rank hr h0,scale_folded hχ,scale_mul,act_cons,act_nil]

lemma wi_n_tail {r : D} (hr : root r) (hn : -r ≤ 0) {χ : D → F k}
    (hχ : ValidChi χ) (z : F k) :
    WI (act (weyl r 1) ∘ folded (-r) z ∘ scale χ) := by
  refine wi_eq ?_ (wi_tail hr hn (hχ.refl hr) ((χ (-r))⁻¹*z))
  intro X
  simp only [Function.comp_apply,folded_scale hχ,wi_n_scale hr hχ]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME
variable {k : Type} [Field k] [CharP k 2]
  (reorder : ∀ (i : Fin 6) (w : W (F k)), negWord w →
    ∃ (u : W (F k)) (z : F k), away i u ∧ ∀ X : M (F k), act w X = act u (folded (-e i) z X))
include reorder

lemma wi_simple {f : M (F k) → M (F k)} (i : Fin 6) (hf : WI f) :
    WI (act (weyl (e i) 1) ∘ f) := by
  obtain ⟨w,χ,hw,hχ,hf⟩ := hf
  obtain ⟨u,z,hu,hz⟩ := reorder i w hw
  obtain ⟨v,hv,hv'⟩ := wi_away i u hu
  have hn : -e i ≤ 0 := neg_nonpos.mpr (by
    intro j
    change (0 : ℤ) ≤ e i j
    unfold e
    split <;> norm_num)
  refine wi_of_same (hf.left _) (wi_eq ?_ (wi_neg_word hv (wi_n_tail (root_e i) hn hχ z)))
  intro X
  simp only [Function.comp_apply,hz,hv']

lemma wi_step (r : D) (hr : root r) (z : F k) {f : M (F k) → M (F k)} (hf : WI f) :
    WI (folded r z ∘ f) := by
  induction r using (measure (fun r => (ht r).toNat)).wf.induction generalizing f with
  | h r ih =>
    rcases root_sign hr with hn|hp
    · have hu : negWord [(r,z)] := by simp [negWord,hr,hn]
      refine wi_eq ?_ (wi_neg_word hu hf)
      intro X
      rw [Function.comp_apply,Function.comp_apply,act_cons,act_nil]
    · obtain ⟨i,hi⟩ := wi_can_lower hr hp
      have he := root_e i
      have ht : (ht (reflect (e i) r)).toNat < (ht r).toNat := by
        have hh := wi_ht_pos hr hp
        rw [wi_reflect_ht]
        omega
      refine wi_eq ?_ (wi_simple reorder i
        (ih (reflect (e i) r) ht (wi_reflect_root he hr) (wi_simple reorder i hf)))
      intro X
      simp only [Function.comp_apply,wi_n_folded he (wi_reflect_root he hr),
        wi_reflect_inv he,wi_weyl_inv he]

theorem iwasawa_aux (w : W (F k)) (hw : valid w) :
    ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same (act w) (act u ∘ scale χ) := by
  change WI (act w)
  induction w with
  | nil => exact wi_id
  | cons p w ih =>
    obtain ⟨hr,hw⟩ := List.forall_mem_cons.mp hw
    exact wi_eq (act_cons p w) (wi_step reorder p.1 hr p.2 (ih hw))

end Residual
end

namespace Residual
open RankOne QME

def negRt (r : D) : Prop := root r ∧ r ≤ 0

structure ClosedNeg (P : D → Prop) : Prop where
  neg : ∀ {r}, P r → negRt r
  refl : ∀ {r}, P r → P (flip r)
  more : ∀ {r s}, negRt r → P s → root (r+s) → P (r+s)

variable {r s : D}

lemma flip_add (r s : D) : flip (r+s) = flip r + flip s := by
  funext i
  fin_cases i <;> rfl

lemma negRt.flip {r : D} (h : negRt r) : negRt (QME.flip r) := by
  refine ⟨(pFlipRoot _).mpr h.1, ?_⟩
  intro i
  fin_cases i <;> simp only [QME.flip, Pi.zero_apply] <;> exact h.2 _

lemma negRt.ht_neg' (h : negRt r) : ht r < 0 := by
  apply lt_of_le_of_ne
  · exact Finset.sum_nonpos fun i _ => h.2 i
  · exact fun e => ht_zero_nonroot e h.1

lemma negRt.opp (hr : negRt r) (hs : negRt s) : s ≠ -r := by
  intro he
  have hn := hs.ht_neg'
  have hm := hr.ht_neg'
  rw [he, ht_neg] at hn
  omega

lemma negRt.join (hr : negRt r) (hs : negRt s) (ht : root (r+s)) : negRt (r+s) :=
  ⟨ht, add_nonpos hr.2 hs.2⟩

lemma cross_pair (r s : D) : b (flip r) s = b r (flip s) := by
  rw [← wi_flip_pair r (flip s), pFlipInv]

lemma not_both (hr : negRt r) (hs : negRt s)
    (fr : flip r ≠ r) (fs : flip s ≠ s) (h : root (r+s)) : ¬root (r+flip s) := by
  intro h'
  have h1 := (root_add_iff hr.1 hs.1).mp h
  have h2 := (root_add_iff hr.1 hs.flip.1).mp h'
  have h3 := wi_ortho hr.1 fr
  have h4 := wi_ortho hs.1 fs
  have hh : r + flip r + (s + flip s) ≠ 0 := by
    intro he
    have hht := congrArg ht he
    have := hr.ht_neg'
    have := hs.ht_neg'
    simp only [ht_add, wi_flip_ht, show ht 0 = 0 by simp [ht]] at hht
    omega
  have hp := b_pos hh
  rw [b_add_self, b_add_self, b_add_self, b_add_left, b_add_right, b_add_right,
    wi_flip_pair r s, cross_pair r s] at hp
  have ha : b r r = 2 := hr.1
  have hb : b s s = 2 := hs.1
  have hc : b (flip r) (flip r) = 2 := hr.flip.1
  have hd : b (flip s) (flip s) = 2 := hs.flip.1
  omega

variable {K : Type} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma as_one (fr : flip r = r) (x : K) (X : M K) : folded r x X = T r x X := by
  rw [folded, ite_eq_left fr]

lemma as_two (hr : root r) (fr : flip r ≠ r) (x : K) (X : M K) :
    folded r x X = T r x (T (flip r) x X) := by
  rw [folded, ite_eq_right fr, pFoldComm _ hr]

lemma quiet (hr : negRt r) (hs : negRt s) (h : ¬root (r+s)) (x y : K) (X : M K) :
    T r x (T s y X) = T s y (T r x X) := T_commute hr.1 hs.1 (hr.opp hs) h x y X

lemma quiet_b (hr : negRt r) (hs : negRt s) (h : 0 ≤ b r s) (x y : K) (X : M K) :
    T r x (T s y X) = T s y (T r x X) :=
  quiet hr hs (fun e => by have := (root_add_iff hr.1 hs.1).mp e; omega) x y X

lemma quiet_fold (hr : negRt r) (hs : negRt s)
    (h : ¬root (r+s)) (h' : ¬root (r+flip s)) (x y : K) (X : M K) :
    folded r x (folded s y X) = folded s y (folded r x X) := by
  have g : ¬root (flip r + flip s) := by rw [← flip_add, pFlipRoot]; exact h
  have g' : ¬root (flip r + s) := by
    rw [root_add_iff hr.flip.1 hs.1, cross_pair]
    exact (mt (root_add_iff hr.1 hs.flip.1).mpr h')
  unfold folded
  split_ifs <;> simp only [quiet hr hs h, quiet hr hs.flip h',
    quiet hr.flip hs g', quiet hr.flip hs.flip g]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {P : D → Prop}

def inside (P : D → Prop) (w : W K) : Prop := ∀ p ∈ w, P p.1

omit [Field K] [CharP K 2] in
lemma inside.one (x : K) (hr : P r) : inside P [(r,x)] := by
  intro p hp; rw [List.mem_singleton] at hp; exact hp ▸ hr

omit [Field K] [CharP K 2] in
lemma inside.push {w : W K} (hr : P r) (x : K) (hw : inside P w) :
    inside P ((r,x)::w) := List.forall_mem_cons.mpr ⟨hr,hw⟩

omit [Field K] [CharP K 2] in
lemma inside.append {w v : W K} (hw : inside P w) (hv : inside P v) :
    inside P (w++v) := fun p hp => (List.mem_append.mp hp).elim (hw p) (hv p)

def through (P : D → Prop) (r s : D) (x y : K) : Prop :=
  ∃ w : W K, inside P w ∧ ∀ X, folded r x (folded s y X) = act w (folded r x X)

lemma through_fixed (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r = r) (fs : flip s = s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  refine ⟨[(s,y),(r+s,x*y)], inside.push hs _ (inside.one _ (hP.more hr hs ht)), ?_⟩
  have h : flip (r+s) = r+s := by rw [flip_add,fr,fs]
  intro X
  simp only [act_cons, act_nil, as_one fr, as_one fs, as_one h]
  exact T_pair hr.1 (hP.neg hs).1 ht _ _ _

lemma through_left (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r = r) (fs : flip s ≠ s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hst := hP.more hr hs ht
  have hf : flip (r+s) = r+flip s := by rw [flip_add, fr]
  have ht' : root (r+flip s) := hf ▸ (pFlipRoot _).mpr ht
  have hn : flip (r+s) ≠ r+s := by rw [hf]; exact fun he => fs (add_left_cancel he)
  have hu : root (r+s+flip s) := by
    rw [root_add_iff ht hs'.flip.1, b_add_left, wi_ortho hs'.1 fs, add_zero]
    exact (root_add_iff hr.1 hs'.flip.1).mp ht'
  have huf : flip (r+s+flip s) = r+s+flip s := by
    rw [flip_add, hf, pFlipInv]; abel
  have hp := hP.more (hP.neg hst) (hP.refl hs) hu
  refine ⟨[(s,y), (r+s+flip s,x*y*y), (r+s,x*y)],
    inside.push hs _ (inside.push hp _ (inside.one _ hst)), ?_⟩
  intro X
  simp only [act_cons, act_nil, as_one fr, as_two hs'.1 fs, as_one huf, as_two ht hn, hf]
  rw [T_pair hr.1 hs'.1 ht, T_pair hr.1 hs'.flip.1 ht']
  rw [T_pair ht hs'.flip.1 hu]

lemma through_right (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r ≠ r) (fs : flip s = s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hst := hP.more hr hs ht
  have hf : flip (r+s) = flip r+s := by rw [flip_add, fs]
  have ht' : root (flip r+s) := hf ▸ (pFlipRoot _).mpr ht
  have hn : flip (r+s) ≠ r+s := by rw [hf]; exact fun he => fr (add_right_cancel he)
  have hu : root (r+(flip r+s)) := by
    rw [root_add_iff hr.1 ht', b_add_right, wi_ortho hr.1 fr, zero_add]
    exact (root_add_iff hr.1 hs'.1).mp ht
  have huf : flip (r+(flip r+s)) = r+(flip r+s) := by
    rw [flip_add, flip_add, pFlipInv, fs]; abel
  have hp := hP.more hr (hP.more hr.flip hs ht') hu
  refine ⟨[(s,y), (r+s,x*y), (r+(flip r+s),x*(x*y))],
    inside.push hs _ (inside.push hst _ (inside.one _ hp)), ?_⟩
  intro X
  simp only [act_cons, act_nil, as_two hr.1 fr, as_one fs, as_one huf, as_two ht hn, hf]
  rw [T_pair hr.flip.1 hs'.1 ht', T_pair hr.1 hs'.1 ht, T_pair hr.1 ht' hu]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {P : D → Prop}

lemma through_both (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r ≠ r) (fs : flip s ≠ s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hp := hP.more hr hs ht
  have ht' : root (flip r+flip s) := by rw [← flip_add,pFlipRoot]; exact ht
  have hcr := not_both hr hs' fr fs ht
  have hnn : 0 ≤ b r (flip s) := by
    have h1 := neg_one_le_b hr.1 hs'.flip.1 (hs'.flip.opp hr)
    have h2 := mt (root_add_iff hr.1 hs'.flip.1).mpr hcr
    omega
  have hnn' : 0 ≤ b (flip r) s := by rw [cross_pair]; exact hnn
  have hb1 : 0 ≤ b r (flip r + flip s) := by
    rw [b_add_right,wi_ortho hr.1 fr]
    omega
  have hb2 : 0 ≤ b (r+s) (flip s) := by
    rw [b_add_left,wi_ortho hs'.1 fs]
    omega
  have move (X : M K) :
      folded r x (folded s y X) =
        folded s y (T (r+s) (x*y) (T (flip (r+s)) (x*y) (folded r x X))) := by
    simp only [as_two hr.1 fr, as_two hs'.1 fs, flip_add]
    rw [quiet_b hr.flip hs' hnn', T_pair hr.flip.1 hs'.flip.1 ht', T_pair hr.1 hs'.1 ht,
      quiet hr hs'.flip hcr, quiet_b hr (hr.flip.join hs'.flip ht') hb1,
      quiet_b (hr.join hs' ht) hs'.flip hb2]
  by_cases hf : flip (r+s) = r+s
  · refine ⟨[(s,y)], inside.one _ hs, ?_⟩
    intro X
    rw [move, hf, T_add ht, CharTwo.add_self_eq_zero, T_zero, act_cons, act_nil]
  · refine ⟨[(s,y),(r+s,x*y)], inside.push hs _ (inside.one _ hp), ?_⟩
    intro X
    rw [move, act_cons, act_cons, act_nil, as_two ht hf]

lemma through_hit (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (ht : root (r+s)) (x y : K) : through P r s x y := by
  by_cases fr : flip r = r
  · by_cases fs : flip s = s
    · exact through_fixed hP hr hs fr fs ht x y
    · exact through_left hP hr hs fr fs ht x y
  · by_cases fs : flip s = s
    · exact through_right hP hr hs fr fs ht x y
    · exact through_both hP hr hs fr fs ht x y

lemma through_any (hP : ClosedNeg P) (hr : negRt r) (hs : P s) (x y : K) :
    through P r s x y := by
  by_cases h : root (r+s)
  · exact through_hit hP hr hs h x y
  by_cases h' : root (r+flip s)
  · obtain ⟨w,hw,he⟩ := through_hit hP hr (hP.refl hs) h' x y
    refine ⟨w,hw,?_⟩
    intro X
    simpa only [folded_flip (hP.neg hs).1] using he X
  · refine ⟨[(s,y)], inside.one _ hs, ?_⟩
    intro X
    rw [act_cons,act_nil,quiet_fold hr (hP.neg hs) h h']

lemma push_list (hP : ClosedNeg P) (hr : negRt r) (x : K) {w : W K}
    (hw : inside P w) : ∃ u, inside P u ∧ ∀ X, folded r x (act w X) = act u (folded r x X) := by
  induction w with
  | nil => exact ⟨[],hw,fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨s,y⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    obtain ⟨u,hu,eu⟩ := ih hb
    obtain ⟨v,hv,ev⟩ := through_any hP hr (s:=s) ha x y
    refine ⟨v++u,hv.append hu,?_⟩
    intro X
    rw [act_cons,ev,eu,act_append]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2]

def awayRt (i : Fin 6) (r : D) : Prop :=
  root r ∧ r ≤ 0 ∧ r ≠ -e i ∧ r ≠ -flip (e i)

lemma away_closed (i : Fin 6) : ClosedNeg (awayRt i) := by
  refine ⟨fun {_} h => ⟨h.1,h.2.1⟩, ?_, ?_⟩
  · intro r h
    have hr := negRt.flip (r:=r) ⟨h.1,h.2.1⟩
    refine ⟨hr.1,hr.2,?_,?_⟩
    · intro e'
      apply h.2.2.2
      rw [← pFlipNeg, ← e', pFlipInv]
    · intro e'
      apply h.2.2.1
      rw [← pFlipNeg] at e'
      rw [← pFlipInv r, e', pFlipInv]
  · intro r s hr hs he
    have hs' : negRt s := ⟨hs.1,hs.2.1⟩
    have hn : ht (r+s) < -1 := by
      rw [ht_add]
      have := hr.ht_neg'
      have := hs'.ht_neg'
      omega
    refine ⟨he,add_nonpos hr.2 hs.2.1,?_,?_⟩
    · intro eq
      rw [eq,ht_neg,ht_e] at hn
      omega
    · intro eq
      rw [eq,ht_neg,wi_flip_ht,ht_e] at hn
      omega

theorem reorder (i : Fin 6) (w : W K) (hw : negWord w) :
    ∃ (u : W K) (z : K), away i u ∧ ∀ X : M K, act w X = act u (folded (-e i) z X) := by
  induction w with
  | nil =>
    refine ⟨[],0,by simp [away],?_⟩
    intro X
    rw [folded_zero]
  | cons p w ih =>
    obtain ⟨r,x⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    have hr : negRt r := ha
    obtain ⟨u,z,hu,eu⟩ := ih hb
    by_cases h : r = -e i ∨ r = -flip (e i)
    · obtain ⟨v,hv,ev⟩ := push_list (away_closed i) hr x (w:=u) hu
      have hs := (root_neg_iff _).mpr (root_e i)
      have et (X : M K) : folded r x X = folded (-e i) x X := by
        rcases h with h|h
        · rw [h]
        · rw [h,← pFlipNeg,folded_flip hs]
      refine ⟨v,x+z,hv,?_⟩
      intro X
      rw [act_cons,eu,ev,et,folded_add hs]
    · push Not at h
      refine ⟨(r,x)::u,z,List.forall_mem_cons.mpr ⟨⟨hr.1,hr.2,h⟩,hu⟩,?_⟩
      intro X
      rw [act_cons,eu,act_cons]

end Residual

namespace Residual
open RankOne QME

theorem iwasawa {k : Type} [Field k] [CharP k 2] (w : W (F k)) (hw : valid w) :
    ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same (act w) (act u ∘ scale χ) :=
  iwasawa_aux reorder w hw

end Residual

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

private lemma negFixT {d : D} (hd : root d) (hn : d 1 < 0) (z : K) :
    T d z (E (-θ)) = E (-θ) := by
  have he : d ≠ θ := by
    rintro rfl
    exact (by decide : ¬θ 1 < 0) hn
  have hf : ¬ root (d + -θ) := by
    rw [← sub_eq_add_neg, root_sub_iff hd root_theta,b_theta]
    omega
  rw [T_apply,br_EE _ _ hd root_nTheta,ite_eq_right (mt neg_inj.mp he.symm),
    E_nonroot _ hf,cf_E _ _ ((root_neg_iff _).mpr hd),ite_eq_right (mt neg_inj.mp he)]
  simp

lemma rad_fix {w : W K} (hw : rad w) : act w (E (-θ)) = E (-θ) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨⟨hp,hn⟩,hw⟩ := List.forall_mem_cons.mp hw
    rw [act_cons,ih hw,folded]
    split
    · exact negFixT hp hn _
    · rw [negFixT hp hn,negFixT ((pFlipRoot _).mpr hp) (show flip p.1 1 < 0 from hn)]

lemma rad_normal (r x y u z : K) : rad (P r x y u z) := by
  simp only [P,H,N,List.cons_append,List.nil_append,rad,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private lemma tor_step {p : K} (hp : p ≠ 0) (m : ℕ) (r : D) (z : K) (X : M K) :
    T r z (tor p m X) = tor p m (T r (p ^ (-shift m r)*z) X) := by
  rw [T_apply,T_apply,map_add,map_add,map_smul,map_smul,tor_preserves hp,tor_E,cf_tor,
    shift_neg,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  have ht := zpow_ne_zero (shift m r) hp
  rw [zpow_neg]
  rw [show (p ^ shift m r)⁻¹ * z * p ^ shift m r = z by field_simp,
    show ((p ^ shift m r)⁻¹ * z) ^ 2 * cf (-r) X * p ^ shift m r =
      z^2 * ((p ^ shift m r)⁻¹ * cf (-r) X) by field_simp]

private lemma tor_folded {p : K} (hp : p ≠ 0) (m : ℕ) (r : D) (z : K) (X : M K) :
    folded r z (tor p m X) = tor p m (folded r (p ^ (-shift m r)*z) X) := by
  unfold folded
  split
  · exact tor_step hp _ _ _ _
  · rw [tor_step hp,tor_step hp]
    rfl

def twisted (p : K) (m : ℕ) (w : W K) : W K :=
  w.map fun q => (q.1,p ^ (-shift m q.1)*q.2)

lemma act_tor {p : K} (hp : p ≠ 0) (m : ℕ) (w : W K) (X : M K) :
    act w (tor p m X) = tor p m (act (twisted p m w) X) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [act_cons,ih,tor_folded hp]
    unfold twisted
    rw [List.map_cons,act_cons]

lemma tor_inj {p : K} (hp : p ≠ 0) (m : ℕ) : Function.Injective (tor p m) := by
  intro X Y h
  have hf := congrArg Prod.fst h
  refine M_ext hf ?_
  intro r _
  have hc := congrArg (cf r) h
  rw [cf_tor,cf_tor] at hc
  exact mul_left_cancel₀ (zpow_ne_zero _ hp) hc

variable {k : Type} [Field k] [CharP k 2]

def fixes (m : ℕ) (w : W (F k)) : Prop :=
  same (act w ∘ tor (t k) m) (tor (t k) m)

lemma fixes_of_integral {m : ℕ} {w : W (F k)}
    (h : integral (twisted (t k) m w)) : fixes m w := by
  have he : act w ∘ tor (t k) m = tor (t k) m ∘ act (twisted (t k) m w) :=
    funext fun X => act_tor val_t_ne m w X
  rw [fixes,he]
  exact same.act_right _ h

omit [CharP k 2] in
lemma fixes_test {m : ℕ} {w : W (F k)} (h : fixes m w)
    {X : M (F k)} (hX : X ∈ base k) : act (twisted (t k) m w) X ∈ base k := by
  have he : act w (tor (t k) m X) ∈ tor (t k) m '' base k := by
    unfold fixes same at h
    rw [← h]
    exact ⟨X,hX,rfl⟩
  obtain ⟨Y,hY,hEq⟩ := he
  rw [act_tor val_t_ne] at hEq
  rwa [← tor_inj val_t_ne m hEq]

lemma scaled_mem_rad {w : W (F k)} (hw : rad w) (m j : ℕ) :
    scaled k j ∈ (act w ∘ tor (t k) m) '' base k ↔ j ≤ m := by
  have hv : valid w := fun p hp => (hw p hp).1
  have he : act w (scaled k j) = scaled k j := by
    rw [scaled,map_smul,rad_fix hw]
  constructor
  · rintro ⟨X,hX,h⟩
    rw [Function.comp_apply] at h
    have hy := congrArg (act w.reverse) (h.trans he.symm)
    rw [act_inv hv,act_inv hv] at hy
    have hc := congrArg (cf (-θ)) hy
    rw [cf_tor,shift_neg,shift_theta,scaled,map_smul,cf_E _ _ root_nTheta,ite_eq_left rfl,
      smul_eq_mul,mul_one,zpow_neg,zpow_natCast,zpow_neg,zpow_natCast] at hc
    apply pole_mono_inv (k := k) (m := j) m
    rw [pole_scale_iff,← hc,mul_inv_cancel_left₀ (pow_ne_zero _ val_t_ne)]
    exact hX.2.2 _
  · intro hj
    refine ⟨t k ^ (m-j) • E (-θ),
      base_smul (pole0_pow (pole0_ι _) _) (negTheta_mem_base k),?_⟩
    rw [Function.comp_apply]
    rw [map_smul,tor_E,shift_neg,shift_theta,smul_smul,← zpow_natCast,
      ← zpow_add₀ val_t_ne,show ((m-j : ℕ) : ℤ) + -(m:ℤ) = -(j:ℤ) by omega]
    exact he

lemma scaled_mem (r : F k) (m : ℕ) (x y z : F k) (j : ℕ) :
    scaled k j ∈ G r m x y z '' base k ↔ j ≤ m := by
  rw [G,LinearMap.coe_comp]
  have hw := rad_normal r x y (if m = 1 then r⁻¹ else 0) z
  generalize P r x y (if m = 1 then r⁻¹ else 0) z = w at hw ⊢
  exact scaled_mem_rad hw m j

end Residual
end

noncomputable section
namespace Residual
open QME RankOne
variable {k : Type} [Field k]

def limit (d : ℤ) (x : F k) := pole k 0 (t k ^ d * x)

def criteria (r : F k) (m : ℕ) (f : Fin 14 → F k) : Prop :=
  (∀ i, limit (shift m (a i)) ((if i = 0 then 1 else 0) + L r f i)) ∧ pole k m (Q r f)

def bounded (m : ℕ) (f : Fin 14 → F k) : Prop :=
  ∀ i, limit (shift m (a i)) (f i)

variable {d e : ℤ} {x y r : F k}

lemma limit_zero (d : ℤ) : limit (k := k) d 0 := by
  rw [limit,mul_zero]
  exact pole0_zero

lemma limit_nat (m : ℕ) (x : F k) : limit (m:ℤ) x ↔ pole k m x := by
  rw [limit,zpow_natCast,pole_scale_iff (m := m)]

lemma limit_zero_iff (x : F k) : limit 0 x ↔ pole k 0 x := by
  rw [limit,zpow_zero,one_mul]

lemma limit.add (hx : limit d x) (hy : limit d y) : limit d (x+y) := by
  rw [limit,mul_add]
  exact pole0_add hx hy

lemma limit.mul (hx : limit d x) (hy : limit e y) : limit (d+e) (x*y) := by
  rw [limit,zpow_add₀ val_t_ne,mul_mul_mul_comm]
  exact pole0_mul hx hy

lemma limit.reg_mul (hx : limit d x) (hy : pole k 0 y) : limit d (x*y) := by
  rw [limit,← mul_assoc]
  exact pole0_mul hx hy

lemma limit.mono (hx : limit d x) (he : d ≤ e) : limit e x := by
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr he)
  rw [limit,show e = (n:ℤ) + d by omega,zpow_add₀ val_t_ne,zpow_natCast,mul_assoc]
  exact pole0_mul (pole0_pow (pole0_ι _) n) hx

lemma limit_of_reg (hd : 0 ≤ d) (hx : pole k 0 x) : limit d x :=
  ((limit_zero_iff x).mpr hx).mono hd

lemma limit_t : limit (-1) (t k) := by
  rw [limit,zpow_neg_one,inv_mul_cancel₀ val_t_ne]
  exact pole0_one

lemma limit_r (hr1 : pole k 0 (r/t k)) : limit (-1) r := by
  rwa [limit,zpow_neg_one,mul_comm,← div_eq_mul_inv]

lemma limit_inv (hr2 : pole k 0 (t k/r)) : limit 1 r⁻¹ := by
  rwa [limit,zpow_one,← div_eq_mul_inv]

lemma limit.mul_r (hx : limit d x) (hr1 : pole k 0 (r/t k)) : limit (d-1) (r*x) := by
  rw [show d-1 = -1+d by omega]
  exact (limit_r hr1).mul hx

lemma limit.div_r (hx : limit d x) (hr2 : pole k 0 (t k/r)) : limit (d+1) (x/r) := by
  rw [div_eq_mul_inv]
  exact hx.mul (limit_inv hr2)

lemma limit.cancel_r (hx : limit d (r*x)) (hr : r ≠ 0) (hr2 : pole k 0 (t k/r)) :
    limit (d+1) x := by
  simpa only [mul_div_cancel_left₀ _ hr] using hx.div_r hr2

lemma limit.square (hx : limit d x) : limit (d+d) (x^2) := by rw [sq]; exact hx.mul hx

lemma pole_limit_inv (d : ℤ) : limit (k:=k) d 1 ↔ 0 ≤ d := by
  refine ⟨fun h => ?_,fun h => limit_of_reg h pole0_one⟩
  by_contra! hn
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
  have he : d = -(p:ℤ) := by omega
  rw [limit,he,zpow_neg,zpow_natCast,mul_one] at h
  have hb := pole_mono_inv 0 h
  omega

lemma degree_shift (m : ℕ) (i : Fin 14) :
    shift m (a i) = (m / 2 : ℕ) + (m % 2 : ℕ) * (a i 0 - 1) := by
  rw [shift,grade_a i,mul_one]
  split
  · next h => rw [h]; simp
  · next h => rw [show m % 2 = 1 by omega]; simp

lemma limit_twisted {m : ℕ} {s : D} :
    pole k 0 (t k ^ (-shift m (-s))*x) ↔ limit (shift m s) x := by
  rw [shift_neg,neg_neg]; rfl

lemma twist_nf {m : ℕ} {f : Fin 14 → F k} (hf : bounded m f) :
    integral (twisted (t k) m (nf f)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨root_neg_a _,limit_twisted.mpr (hf _)⟩

lemma twist_P {m : ℕ} {z : F k} (h : bounded m (wt (P r x y 0 z))) (hz : pole k m z) :
    integral (twisted (t k) m (P r x y 0 z)) := by
  rw [wt_P] at h
  simp only [twisted,P,H,N,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    integral,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    root_neg_a,root_nTheta,limit_twisted,true_and]
  exact ⟨h 0,h 9,h 10,h 3,h 4,h 13,limit_zero _,by rwa [shift_theta,limit_nat]⟩

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable (k : Type) [Field k]

def probe (s : D) : M (F k) :=
  (0, fun r => if r.1 = s ∨ flip r.1 = s then 1 else 0)

lemma probe_cf (d s : D) (hd : root d) :
    cf d (probe k s) = if d = s ∨ flip d = s then 1 else 0 := cf_apply d hd _

lemma probe_base (s : D) : probe k s ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun d => ?_⟩,fun i => pole0_zero,fun d => ?_⟩
  · by_cases hd : root d
    · rw [probe_cf _ _ _ ((pFlipRoot _).mpr hd),probe_cf _ _ _ hd,pFlipInv]
      simp only [or_comm]
    · rw [cf_nonroot _ (mt (pFlipRoot _).mp hd),cf_nonroot _ hd]
  · by_cases hd : root d
    · rw [probe_cf _ _ _ hd]
      split
      · exact pole0_one
      · exact pole0_zero
    · rw [cf_nonroot _ hd]
      exact pole0_zero

lemma probe_zero (d s : D) (h : d 1 ≠ s 1) : cf d (probe k s) = 0 := by
  by_cases hd : root d
  · rw [probe_cf _ _ _ hd]
    exact ite_eq_right (fun H => h (H.elim (fun he => congrFun he 1) (fun he => congrFun he 1)))
  · exact cf_nonroot _ hd _

lemma probe_a (i j : Fin 14) : cf (a i) (probe k (a j)) = if i = j then 1 else 0 := by
  have he := pick_a j i
  rw [pick,pFlipNeg,neg_inj,neg_inj] at he
  rw [probe_cf _ _ _ (root_a _)]
  simp only [he]

lemma probe_theta : cf θ (probe k θ) = 1 := by
  rw [probe_cf _ _ _ root_theta,ite_eq_left (Or.inl rfl)]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

def βL : D := ![1,0,1,0,0,0]
def γL : D := ![1,0,1,1,1,0]
def αL : D := ![0,0,1,1,0,0]

variable {K : Type} [Field K]

def crossL (f u d h g i : K) : W K :=
  [(-ρ,i),(-γL,g),(-rb,h),(-rc,d),(-βL,u),(-e 0,f)]

def triL (x y z : K) : W K := [(-αL,z),(-e 2,y),(-e 3,x)]

def testL {k : Type} [Field k] (r : F k) (χ : D → F k) (w : W (F k)) (s : D) : F k :=
  Ψ r (act w (scale χ (probe k s)))

end Residual
end

namespace Residual
open RankOne QME

def leviAt : Fin 9 → D := ![-e 3, -e 2, -αL, -e 0, -βL, -rc, -rb, -γL, -ρ]

def lmark (s : D) (i : Fin 9) := s = leviAt i ∨ flip s = leviAt i

instance (s : D) (i : Fin 9) : Decidable (lmark s i) :=
  inferInstanceAs (Decidable (s = leviAt i ∨ flip s = leviAt i))

lemma lmark_flip (s : D) (i : Fin 9) : lmark (flip s) i ↔ lmark s i := by
  simp only [lmark,pFlipInv,or_comm]

lemma levi_root (i : Fin 9) : root (leviAt i) := by revert i; decide +kernel

set_option maxHeartbeats 2500000 in
lemma levi_class {s : D} (hs : negRt s) (h : s 1 = 0) : ∃ i, lmark s i := by
  by_cases he : ∃ i, -s = e i
  · obtain ⟨i,hi⟩ := he
    have hu : ∀ j, (-e j) 1 = 0 → ∃ l, lmark (-e j) l := by decide +kernel
    rw [neg_eq_iff_eq_neg.mp hi] at h ⊢
    exact hu i h
  push Not at he
  have hl : ∃ i, root (-s - e i) := by
    by_contra! hh
    have hz := neg_inj.mp (root_minimal ((root_neg_iff s).mpr hs.1) hh he)
    have hθ := theta_pos 1
    rw [hz] at h
    omega
  obtain ⟨j,hj⟩ := hl
  have hj' : root (s+e j) := by
    rw [← root_neg_iff,neg_add,← sub_eq_add_neg]
    exact hj
  have hn : negRt (s+e j) := by
    refine ⟨hj',?_⟩
    rcases root_sign hj' with hh|hh
    · exact hh
    · have ht : 0 ≤ ht (s+e j) := Finset.sum_nonneg fun i _ => hh i
      rw [ht_add,ht_e] at ht
      have := hs.ht_neg'
      exact (ht_zero_nonroot (by rw [ht_add,ht_e];omega) hj').elim
  have h' : (s+e j) 1 = 0 := by
    apply le_antisymm (hn.2 1)
    rw [Pi.add_apply,h]
    simp [e]
    split <;> omega
  have back : ∀ i j, root (leviAt i-e j) → (leviAt i-e j) 1 = 0 →
      ∃ l, lmark (leviAt i-e j) l := by decide +kernel
  have back' : ∀ i j, root (flip (leviAt i)-e j) → (flip (leviAt i)-e j) 1 = 0 →
      ∃ l, lmark (flip (leviAt i)-e j) l := by decide +kernel
  obtain ⟨i,hi⟩ := levi_class hn h'
  have h0 : root (s+e j-e j) := by simpa using hs.1
  have h1 : (s+e j-e j) 1 = 0 := by simpa using h
  suffices ∃ l, lmark (s+e j-e j) l by simpa using this
  rcases hi with hi|hi
  · rw [hi] at h0 h1 ⊢
    exact back i j h0 h1
  · have hi' : s+e j = flip (leviAt i) := by rw [← hi,pFlipInv]
    rw [hi'] at h0 h1 ⊢
    exact back' i j h0 h1
termination_by (-ht s).toNat
decreasing_by
  have := hs.ht_neg'
  rw [ht_add,ht_e]
  omega

set_option maxHeartbeats 2500000 in
lemma levi_deeper {r s : D} {i j : Fin 9} (hi : lmark r i) (hj : lmark s j)
    (ht : root (r+s)) : ∃ l, j < l ∧ lmark (r+s) l := by
  have step : ∀ a b, root (leviAt a+leviAt b) →
      ∃ l, b < l ∧ lmark (leviAt a+leviAt b) l := by decide +kernel
  have step' : ∀ a b, root (flip (leviAt a)+leviAt b) →
      ∃ l, b < l ∧ lmark (flip (leviAt a)+leviAt b) l := by decide +kernel
  have go {p q : D} (hp : lmark p i) (hq : q = leviAt j) (h : root (p+q)) :
      ∃ l, j < l ∧ lmark (p+q) l := by
    rw [hq] at h ⊢
    rcases hp with hp|hp
    · rw [hp] at h ⊢
      exact step i j h
    · have hf : p = flip (leviAt i) := by rw [← hp,pFlipInv]
      rw [hf] at h ⊢
      exact step' i j h
  rcases hj with hj|hj
  · exact go hi hj ht
  · have hh := go ((lmark_flip _ _).mpr hi) hj (by rw [← flip_add,pFlipRoot];exact ht)
    simpa only [← flip_add,lmark_flip] using hh

end Residual

namespace Residual
open RankOne QME

def restL (n : ℕ) (s : D) : Prop :=
  negRt s ∧ (s 1 < 0 ∨ ∃ i : Fin 9, n ≤ i.val ∧ lmark s i)

lemma rest_closed (n : ℕ) : ClosedNeg (restL n) := by
  refine ⟨fun {_} h => h.1, ?_, ?_⟩
  · rintro s ⟨hs,h|⟨i,hi,hj⟩⟩
    · exact ⟨hs.flip,Or.inl h⟩
    · exact ⟨hs.flip,Or.inr ⟨i,hi,(lmark_flip _ _).mpr hj⟩⟩
  · intro r s hr hs ht
    refine ⟨hr.join hs.1 ht,?_⟩
    have hr' : r 1 ≤ 0 := hr.2 1
    have hs' : s 1 ≤ 0 := hs.1.2 1
    by_cases h : (r+s) 1 < 0
    · exact Or.inl h
    rw [Pi.add_apply] at h
    obtain ⟨i,hi⟩ := levi_class hr (by omega)
    obtain h'|⟨j,hj,hj'⟩ := hs.2
    · omega
    obtain ⟨l,hl,hm⟩ := levi_deeper hi hj' ht
    exact Or.inr ⟨l,by omega,hm⟩

variable {K : Type} [Field K] [CharP K 2]

lemma levi_collect (i : Fin 9) (w : W K) (hw : inside (restL i.val) w) :
    ∃ (v : W K) (x : K), inside (restL (i.val+1)) v ∧
      ∀ X, act w X = act v (folded (leviAt i) x X) := by
  induction w with
  | nil =>
    refine ⟨[],0,by simp [inside],?_⟩
    intro X
    rw [folded_zero]
  | cons p w ih =>
    obtain ⟨s,y⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    have hs : restL i.val s := ha
    obtain ⟨v,x,hv,ev⟩ := ih hb
    by_cases h : lmark s i
    · obtain ⟨u,hu,eu⟩ := push_list (rest_closed _) hs.1 y hv
      have et (X : M K) : folded s y X = folded (leviAt i) y X := by
        rcases h with h|h
        · rw [h]
        · rw [← h, folded_flip hs.1.1]
      refine ⟨u,y+x,hu,?_⟩
      intro X
      rw [act_cons,ev,eu,et,folded_add (levi_root i)]
    · have hc : restL (i.val+1) s := by
        refine ⟨hs.1,?_⟩
        rcases hs.2 with hn|⟨j,hj,hm⟩
        · exact Or.inl hn
        · have hn : i ≠ j := fun he => h (he.symm ▸ hm)
          exact Or.inr ⟨j,by omega,hm⟩
      refine ⟨(s,y)::v,x,inside.push hc y hv,?_⟩
      intro X
      rw [act_cons,ev,act_cons]

theorem levi_sort (w : W K) (hw : negWord w) :
    ∃ (u : W K) (f b' d h g i x y z : K), rad u ∧ ∀ X,
      act w X = act u (act (crossL f b' d h g i ++ triL x y z) X) := by
  have h0 : inside (restL 0) w := by
    intro p hp
    have hr : negRt p.1 := hw p hp
    refine ⟨hr,?_⟩
    rcases lt_or_eq_of_le (show p.1 1 ≤ 0 from hr.2 1) with h|h
    · exact Or.inl h
    obtain ⟨j,hj⟩ := levi_class hr h
    exact Or.inr ⟨j,Nat.zero_le _,hj⟩
  obtain ⟨v1,x,h1,e1⟩ := levi_collect 0 w h0
  obtain ⟨v2,y,h2,e2⟩ := levi_collect 1 v1 h1
  obtain ⟨v3,z,h3,e3⟩ := levi_collect 2 v2 h2
  obtain ⟨v4,f,h4,e4⟩ := levi_collect 3 v3 h3
  obtain ⟨v5,b',h5,e5⟩ := levi_collect 4 v4 h4
  obtain ⟨v6,d,h6,e6⟩ := levi_collect 5 v5 h5
  obtain ⟨v7,h,h7,e7⟩ := levi_collect 6 v6 h6
  obtain ⟨v8,g,h8,e8⟩ := levi_collect 7 v7 h7
  obtain ⟨u,i,h9,e9⟩ := levi_collect 8 v8 h8
  refine ⟨u,f,b',d,h,g,i,x,y,z,?_,?_⟩
  · intro p hp
    have hs : restL 9 p.1 := h9 p hp
    refine ⟨hs.1.1,?_⟩
    rcases hs.2 with h'|⟨j,hj,_⟩
    · exact h'
    · omega
  · intro X
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9]
    simp only [act_append,crossL,triL,act_cons,act_nil]
    rfl

end Residual
