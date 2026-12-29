import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Cells
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Tests
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Derivation

namespace Loop
open QME RankOne Residual
variable {K : Type} [Field K]

def realizes (r : K) (f : M K → M K) : Prop := ∃ v, (RankOne.G r v : M K → M K) = f

lemma realizes.comp {r : K} {f g : M K → M K} (hf : realizes r f) (hg : realizes r g) :
    realizes r (f ∘ g) := by
  obtain ⟨v,rfl⟩ := hf
  obtain ⟨w,rfl⟩ := hg
  exact ⟨v++w,funext (g_append _ _ _)⟩

lemma realizes.act {r : K} {u v : W K} (hu : realizes r (RankOne.act u))
    (hv : realizes r (RankOne.act v)) : realizes r (RankOne.act (u++v)) := by
  have ha : (RankOne.act (u++v) : M K → M K) = RankOne.act u ∘ RankOne.act v := funext (act_append _ _)
  rw [ha]
  exact hu.comp hv

lemma realizes.congr {r : K} {f g : M K → M K} (hf : realizes r f)
    (he : ∀ X, f X = g X) : realizes r g := (funext he) ▸ hf

lemma lin_zero (X : M K) : act (lin (0:K)) X = X := by
  simp only [RankOne.lin,act_cons,act_nil,folded_zero]

lemma upper_theta (r z : K) : realizes r (folded θ z) := by
  refine ⟨[(false,0,0,z)],?_⟩
  funext X
  simp only [RankOne.G,List.flatMap_cons,List.flatMap_nil,List.append_nil,cell,upper,mul_zero,
    act_cons,act_nil,folded_zero,Bool.false_eq_true,ite_false]

variable [CharP K 2]

lemma lower_theta (r z : K) : realizes r (folded (-θ) z) := by
  refine ⟨[(true,0,0,z)],?_⟩
  funext X
  have he : sw K = weyl θ (1:K) := by simp [sw,weyl]
  simp only [RankOne.G,List.flatMap_cons,List.flatMap_nil,List.append_nil,cell,ite_true,
    act_append,upper,mul_zero,act_cons,act_nil,folded_zero,he,wi_n_folded root_theta root_theta,
    wi_reflect_self root_theta,wi_weyl_inv root_theta]

lemma realizes_weyl (r z : K) : realizes r (act (weyl θ z)) := by
  apply ((upper_theta r z).comp ((lower_theta r z⁻¹).comp (upper_theta r z))).congr
  intro X
  simp only [Function.comp_apply,weyl,act_cons,act_nil]

lemma realizes_scale (r z : K) (hz : z ≠ 0) : realizes r (scale (fun s => z ^ (s 1))) := by
  have hneg : realizes r (act (weyl (-θ) z⁻¹)) := by
    apply ((lower_theta r z⁻¹).comp ((upper_theta r z).comp (lower_theta r z⁻¹))).congr
    intro X
    simp only [Function.comp_apply,weyl,act_cons,act_nil,neg_neg,inv_inv]
  apply (hneg.comp (realizes_weyl r 1)).congr
  intro X
  have hh : (fun s => z ^ power θ s) = (fun s : D => z ^ s 1) := by
    funext s
    rw [power,ite_eq_left (by decide : flip θ = θ),b_symm,b_theta]
  rw [Function.comp_apply,wi_weighted root_theta hz,hh,wi_weyl_inv root_theta]

variable {k : Type} [Field k] {χ : D → F k}
private lemma scale_subset {φ : D → F k} (hχ : ∀ s, χ (flip s) = χ s)
    (hφ : ∀ s, φ (flip s) = φ s) (hn : ∀ s, φ s ≠ 0)
    (hu : ∀ s, pole k 0 (χ s / φ s)) : scale χ '' base k ⊆ scale φ '' base k := by
  rintro _ ⟨V,hV,rfl⟩
  have hsymm (s : D) : (χ/φ) (flip s) = (χ/φ) s := by
    rw [Pi.div_apply,Pi.div_apply,hχ,hφ]
  refine ⟨scale (χ/φ) V,⟨scale_symmetric hsymm hV.1,hV.2.1,fun s => ?_⟩,?_⟩
  · rw [cf_scale,Pi.div_apply]
    exact pole0_mul (hu s) (hV.2.2 _)
  · refine M_ext rfl (fun s _ => ?_)
    rw [cf_scale,cf_scale,cf_scale,Pi.div_apply,←mul_assoc,mul_div_cancel₀ _ (hn s)]


lemma match_scale {r : F k} (hr : r ≠ 0) (hrv : atOrder 1 r) {n ε : ℤ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hv : LOrder χ n ε) :
    same (scale χ) (scale (fun s => (t k ^ (n+ε)) ^ (s 1)) ∘ tor r ε.toNat) := by
  let φ := fun s : D => (t k ^ (n+ε)) ^ (s 1) * r ^ shift ε.toNat s
  have hp (s : D) : atOrder (n*s 1+ε*s 0) (φ s) := by
    have h := (((atOrder_t (k:=k)).zpow (n+ε)).zpow (s 1)).mul (hrv.zpow (shift ε.toNat s))
    have he : 1*(n+ε)*s 1 + 1*shift ε.toNat s = n*s 1+ε*s 0 := by
      interval_cases ε <;> norm_num [shift]
      ring
    rw [he] at h
    exact h
  have hf (s : D) : φ (flip s) = φ s := rfl
  have hn (s : D) : φ s ≠ 0 := mul_ne_zero (zpow_ne_zero _ (zpow_ne_zero _ val_t_ne)) (zpow_ne_zero _ hr)
  have hc := chi_order hv.v n ε hv.v0 hv.v1 hv.v2 hv.v3
  have hφ : scale (fun s => (t k ^ (n+ε)) ^ (s 1)) ∘ tor r ε.toNat = (scale φ : M (F k) → M (F k)) :=
    funext fun X => scale_mul _ (fun s => r ^ shift ε.toNat s) X
  rw [hφ]
  refine Set.Subset.antisymm (scale_subset hv.v.symm hf hn (fun s => ?_))
    (scale_subset hf hv.v.symm hv.v.nz (fun s => ?_))
  · have h := ((hc s).div (hp s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h
  · have h := ((hp s).div (hc s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h

end Loop

noncomputable section
namespace Loop
open QME RankOne Residual

variable {K : Type} [Field K] [CharP K 2]

lemma switch_a (i : Fin 14) (x : K) (X : M K) :
    act (sw K) (folded (a i) x X) = folded (-(a (opp i))) x (act (sw K) X) := by
  have he : sw K = weyl θ (1:K) := by simp [sw,weyl]
  have hf : reflect θ (a i) = a i-θ := by
    rw [reflect,ite_eq_left (by decide : flip θ = θ),Residual.refl,b_symm,b_theta,grade_a,one_smul]
  rw [he,wi_n_folded root_theta (root_a i),hf]
  have hj : ∀ j : Fin 14, -a (opp j) = a j-θ ∨ -a (opp j) = flip (a j-θ) := by
    decide +kernel
  rcases hj i with h|h
  · rw [h]
  · have hr : root (a i-θ) := by rw [←hf]; exact wi_reflect_root root_theta (root_a i)
    rw [h,folded_flip hr]

lemma switch_theta (x : K) (X : M K) :
    act (sw K) (folded θ x (act (sw K) X)) = folded (-θ) x X := by
  have he : sw K = weyl θ (1:K) := by simp [sw,weyl]
  rw [he,wi_n_folded root_theta root_theta,wi_reflect_self root_theta,wi_weyl_inv root_theta]

def down (r x y : K) : W K :=
  [(-a (opp 0),y),(-a (opp 9),r*y),(-a (opp 10),r*y),(-a (opp 3),x),
    (-a (opp 4),x),(-a (opp 13),r*x),(-θ,0)]

omit [CharP K 2] in
lemma down_rad (r x y : K) : rad (down r x y) := by
  simp [down,rad,grade_a,root_neg_iff,root_a,root_theta,show θ 1 = 2 from rfl]

omit [CharP K 2] in
lemma down_weights (r x y : K) : wt (down r x y) = wt (P r x y 0 0) := by
  rw [wt_P]
  funext i
  simp only [down,wt_cons,pick_a,pick_theta,wt_nil,Pi.zero_apply]
  fin_cases i <;> simp [opp]

lemma down_real (r x y : K) : realizes r (act (down r x y)) := by
  refine ⟨[(true,y,x,0)],?_⟩
  funext X
  simp only [RankOne.G,List.flatMap_cons,List.flatMap_nil,List.append_nil,cell,ite_true,
    act_append,upper,down,act_cons,act_nil,switch_a,switch_theta]

lemma p_real (r x y : K) : realizes r (act (P r x y 0 0)) := by
  obtain ⟨z,hz⟩ := rad_equal_left (rad_P r x y 0 0) (down_rad r x y) (down_weights r x y).symm
  rw [hz]
  apply ((lower_theta r z).comp (down_real r x y)).congr
  intro X
  rw [Function.comp_apply,act_cons]

end Loop
end

namespace Loop
open RankOne QME Residual

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {r : F k} {n ε : ℤ}

def attained (r : F k) (g : M (F k) → M (F k)) : Prop :=
  ∃ w, same (RankOne.G r w) g

omit [CharP k 2] in
lemma attained.pre {g f : M (F k) → M (F k)} (hg : attained r g)
    (hf : realizes r f) : attained r (f ∘ g) := by
  obtain ⟨v,hv⟩ := hg
  obtain ⟨u,rfl⟩ := hf
  refine ⟨u++v,?_⟩
  have he : (RankOne.G r (u++v) : M (F k) → M (F k)) = RankOne.G r u ∘ RankOne.G r v :=
    funext (g_append _ _ _)
  rw [he]
  exact hv.left _

omit [CharP k 2] in
lemma attained.transfer {g f : M (F k) → M (F k)} (hg : attained r g) (he : same g f) :
    attained r f := by
  obtain ⟨v,hv⟩ := hg
  exact ⟨v,hv.trans he⟩

lemma diag_attained (s : Split r) (hr : r ≠ 0) (m : ℕ) :
    attained r (tor r m) := by
  obtain ⟨v,hv⟩ := cells_surj s _ (det_diag (pow_ne_zero m hr))
  have hv' : proj r v = diag ((r+0^2)^m) := by simp [hv]
  let w := if m % 2=0 then [] else rev (F k)
  have he : (RankOne.G r v : M (F k) → M (F k)) = tor r m ∘ act w := by
    funext X
    rw [g_diag s 0 m v hv',lin_zero,lin_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    rfl
  have hi : integral w := by
    dsimp only [w]
    split
    · simp [integral]
    · exact integral_rev _
  refine ⟨v,?_⟩
  rw [he]
  exact same.act_right _ hi

lemma scale_attained (s : Split r) (hr : r ≠ 0) (hrv : atOrder 1 r)
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hv : LOrder χ n ε) : attained r (scale χ) := by
  have h := realizes_scale r ((t k)^(n+ε)) (zpow_ne_zero _ val_t_ne)
  exact ((diag_attained s hr ε.toNat).pre h).transfer (match_scale hr hrv he0 he1 hv).symm

lemma strip_nf (hv : LOrder χ n ε) {f : Fin 14 → F k}
    (hb : ∀ i, limit (n+ε*(a i 0)) (f i)) : Strip χ (nf f) := by
  suffices ∀ w : W (F k), (∀ p ∈ w, ∃ i, p = (-(a i),f i)) → Strip χ w by
    apply this
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨i,rfl⟩
  intro w hw
  induction w with
  | nil => exact absorb_nil _
  | cons p w ih =>
    obtain ⟨⟨i,rfl⟩,ht⟩ := List.forall_mem_cons.mp hw
    have h := chi_order hv.v n ε hv.v0 hv.v1 hv.v2 hv.v3 (a i)
    rw [grade_a,mul_one] at h
    exact absorb_one hv.v (ih ht) (root_a i) h (hb i)

lemma realize_rad_reduction {w p v : W (F k)} {z : F k}
    (hscale : attained r (scale χ)) (hp : realizes r (act p)) (hs : Strip χ v)
    (hz : act w = act ((-θ,z)::(p++v))) : attained r (act w ∘ scale χ) := by
  have hu := (hscale.pre hp).pre (lower_theta r z)
  have ha : act w ∘ scale χ = folded (-θ) z ∘ act p ∘ act v ∘ scale χ := by
    funext X
    simp only [Function.comp_apply,hz,act_cons,act_append]
  rw [ha]
  have hj := hs.sameIm
  generalize act p = ap at hu ⊢
  generalize act v = av at hj ⊢
  exact hu.transfer ((hj.left ap).left (folded (-θ) z)).symm

lemma rad_attained (s : Split r) (hr : r ≠ 0) (hrv : atOrder 1 r) (hr2 : pole k 0 (t k/r))
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hv : LOrder χ n ε) {w : W (F k)} (hw : rad w)
    (hok : passes r (act w ∘ scale χ)) : attained r (act w ∘ scale χ) := by
  obtain ⟨x,y,hb⟩ := loop_bounds hr hr2 he0 he1 (limits_of_pass hw hv hok)
  let p := P r x y 0 0
  let v := nf (wt w + wt p)
  have hs : Strip χ v := strip_nf hv hb
  have he : wt w = wt (p ++ v) := by
    rw [wt_append,show wt v = _ from wt_nf _,add_comm (wt w),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  obtain ⟨z,hz⟩ := rad_equal_left hw (rad_append (rad_P r x y 0 0) (rad_nf _)) he
  have hp := p_real r x y
  generalize P r x y 0 0 = a' at hz hp
  exact realize_rad_reduction (p:=a') (scale_attained s hr hrv he0 he1 hv) hp hs hz

end Loop

noncomputable section
namespace RankOne
open PowerSeries

variable {k : Type} [Field k] [CharP k 2]

private theorem even_sq (f : O k) (n : ℕ) :
    coeff (2*n) (f^2) = (coeff n f)^2 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul]
  rfl

private theorem odd_sq (f : O k) (n : ℕ) :
    coeff (2*n+1) (f^2) = 0 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map,
    coeff_expand_of_not_dvd 2 (by decide) f (by omega), map_zero]

private theorem even_X_sq (f : O k) (n : ℕ) :
    coeff (2*n) (X*f^2) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, coeff_succ_X_mul, odd_sq]

private theorem odd_X_sq (f : O k) (n : ℕ) :
    coeff (2*n+1) (X*f^2) = (coeff n f)^2 := by
  rw [coeff_succ_X_mul, even_sq]

private theorem red_sep {x y : O k} (h : x^2 + X*y^2 = 0) : x = 0 ∧ y = 0 := by
  constructor
  · ext n
    have he := congrArg (coeff (2*n)) h
    rw [map_add, even_sq, even_X_sq, add_zero,map_zero] at he
    rw [map_zero,sq_eq_zero_iff.mp he]
  · ext n
    have he := congrArg (coeff (2*n+1)) h
    rw [map_add, odd_sq, odd_X_sq, zero_add,map_zero] at he
    rw [map_zero,sq_eq_zero_iff.mp he]

variable [IsAlgClosed k]

private theorem red_split (v : O k) : ∃ x y : O k, v = x^2 + X*y^2 := by
  choose f hf using fun i => IsAlgClosed.exists_pow_nat_eq (coeff i v) zero_lt_two
  refine ⟨mk (fun n => f (2*n)),mk (fun n => f (2*n+1)),?_⟩
  ext n
  by_cases he : n % 2 = 0
  · obtain ⟨i,rfl⟩ : ∃ i, n = 2*i := ⟨n/2,by omega⟩
    rw [map_add,even_sq,even_X_sq,add_zero,coeff_mk,hf]
  · obtain ⟨i,rfl⟩ : ∃ i, n = 2*i+1 := ⟨n/2,by omega⟩
    rw [map_add,odd_sq,odd_X_sq,zero_add,coeff_mk,hf]

private theorem split_integral (r : O k) (hr : coeff 1 r ≠ 0) :
    (∀ v : O k, ∃ x y : O k, v = x^2 + r*y^2) ∧
    (∀ x y : O k, x^2 + r*y^2 = 0 → x = 0 ∧ y = 0) := by
  obtain ⟨a,b,he⟩ := red_split r
  have hb : IsUnit b := by
    have hc := congrArg (coeff (2*0+1)) he
    rw [map_add,odd_sq,odd_X_sq,zero_add,coeff_zero_eq_constantCoeff] at hc
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro hz
    exact hr (hc.trans (sq_eq_zero_iff.mpr hz))
  have hchange (x y : O k) :
      x^2 + r*y^2 = (x+a*y)^2 + X*(b*y)^2 := by
    rw [he,CharTwo.add_sq]
    ring
  constructor
  · intro v
    obtain ⟨p,q,hpq⟩ := red_split v
    obtain ⟨d,hd⟩ := hb.exists_right_inv
    refine ⟨p - a*(d*q),d*q,?_⟩
    rw [hchange, sub_add_cancel,← mul_assoc b,hd,one_mul]
    exact hpq
  · intro x y h
    rw [hchange] at h
    obtain ⟨h1,h2⟩ := red_sep h
    have hy := (mul_eq_zero.mp h2).resolve_left hb.ne_zero
    rw [hy, mul_zero, add_zero] at h1
    exact ⟨h1,hy⟩

omit [CharP k 2] [IsAlgClosed k] in
private theorem split_field {r : O k} (hs : ∀ v : O k, ∃ x y : O k, v = x^2 + r*y^2)
    (v : F k) : ∃ x y : F k, v = x^2 + ι k r*y^2 := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) v
  have hq' : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr (nonZeroDivisors.ne_zero hq)
  obtain ⟨x,y,hxy⟩ := hs (p*q)
  refine ⟨ι k x / ι k q, ι k y / ι k q, ?_⟩
  calc
    _ = ι k (p*q)/(ι k q)^2 := by rw [map_mul, sq]; field_simp
    _ = _ := by rw [hxy,map_add,map_pow,map_mul,map_pow,div_pow,div_pow,add_div,mul_div_assoc]

omit [CharP k 2] [IsAlgClosed k] in
private theorem sep_field {r : O k} (hs : ∀ x y : O k, x^2 + r*y^2 = 0 → x = 0 ∧ y = 0)
    (x y : F k) (h : x^2 + ι k r*y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
    exact ⟨sq_eq_zero_iff.mp h,hy⟩
  obtain ⟨p,q,hq,hdiv⟩ := IsFractionRing.div_surjective (O k) (x/y)
  have hq' : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr (nonZeroDivisors.ne_zero hq)
  have he : (ι k p / ι k q)^2 + ι k r = 0 := by
    rw [hdiv,div_pow,add_eq_zero_iff_eq_neg,div_eq_iff (pow_ne_zero 2 hy),neg_mul,
      ← add_eq_zero_iff_eq_neg]
    exact h
  rw [div_pow,add_eq_zero_iff_eq_neg,div_eq_iff (pow_ne_zero 2 hq'),neg_mul,
    ← add_eq_zero_iff_eq_neg] at he
  have hp : p^2+r*q^2 = 0 := by
    apply val_inj
    simpa only [map_add,map_pow,map_mul,map_zero] using he
  exact (nonZeroDivisors.ne_zero hq (hs p q hp).2).elim

theorem splitting (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) :
    ∃ s : Split (ι k r₀), ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v) := by
  obtain ⟨hex,hsep⟩ := split_integral r₀ hr
  choose z h he using split_field hex
  let s : Split (ι k r₀) := ⟨z,h,he,sep_field hsep⟩
  refine ⟨s,?_⟩
  intro v
  constructor
  · rintro ⟨p,hp⟩
    rw [pow_zero,one_mul] at hp
    obtain ⟨x,y,hxy⟩ := hex p
    have huv : (z v - ι k x)^2 + ι k r₀ * (h v - ι k y)^2 = 0 := by
      rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.add_sq,
        mul_add, add_add_add_comm, ← he, ← map_pow, ← map_pow, ← map_mul,
        ← map_add, ← hxy, ← hp, CharTwo.add_self_eq_zero]
    obtain ⟨hz,hh⟩ := s.sep _ _ huv
    exact ⟨⟨x, by rw [pow_zero,one_mul]; exact sub_eq_zero.mp hz⟩,
      ⟨y,by rw [pow_zero,one_mul]; exact sub_eq_zero.mp hh⟩⟩
  · rintro ⟨hz,hh⟩
    rw [s.expand v,sq,sq]
    exact pole0_add (pole0_mul hz hz) (pole0_mul (pole0_ι _) (pole0_mul hh hh))

end RankOne
end

namespace Loop
open QME RankOne Residual

variable {k : Type} [Field k] [CharP k 2] {r : F k}

lemma pass_loop (s : Split r) (hr : pole k 0 r) {u : W (F k)} (hu : loop r u) :
    passes r (act u) := by
  obtain ⟨v,he⟩ := to_cells s hu
  intro X hX
  rw [he,psi_cells r v X hX.1]
  exact pole0_add (pole0_add (pole0_add (hX.2.2 _) (hX.2.2 _))
    (hX.2.2 _)) (pole0_mul hr (hX.2.2 _))

theorem pass_balanced (s : Split r) (hr : r ≠ 0) (hrv : atOrder 1 r)
    (hr2 : pole k 0 (t k/r)) (w : W (F k)) (hw : valid w) :
    test r w ↔ ∃ u, loop r u ∧ same (act u) (act w) := by
  constructor
  · intro ho
    obtain ⟨u,χ,n,ε,hu,he0,he1,hv,hs⟩ := test_normal r hr hrv w hw ho
    obtain ⟨v,he⟩ := rad_attained s hr hrv hr2 he0 he1 hv hu (pass_left hs.symm ho)
    exact ⟨_,of_cells r v,he.trans hs.symm⟩
  · rintro ⟨u,hu,hs⟩
    exact pass_left hs.symm (pass_loop s ((hrv.reg_iff hr).mpr (by decide)) hu)

theorem pass_iff [IsAlgClosed k] (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0)
    (s : Split (ι k r₀)) (w : W (F k)) (hw : valid w) :
    test (ι k r₀) w ↔ ∃ u, loop (ι k r₀) u ∧ same (act u) (act w) := by
  obtain ⟨α,hα,hn,hov,_,h2⟩ := shift_order r₀ hr
  exact displace _ s α hα (pass_balanced (s.adjust α) hn hov h2) w hw

end Loop
