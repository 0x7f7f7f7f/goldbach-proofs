import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Decomposition
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Radical

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]
variable {n m : ℤ} {x y : F k}

def atOrder (d : ℤ) (x : F k) : Prop := limit (-d) x ∧ limit d x⁻¹

lemma atOrder.mul (hx : atOrder n x) (hy : atOrder m y) : atOrder (n+m) (x*y) := by
  rw [atOrder,neg_add,mul_inv]
  exact ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩

lemma atOrder.inv (hx : atOrder n x) : atOrder (-n) x⁻¹ := by
  rw [atOrder,neg_neg,inv_inv]
  exact ⟨hx.2,hx.1⟩

lemma atOrder.div (hx : atOrder n x) (hy : atOrder m y) : atOrder (n-m) (x/y) := by
  rw [sub_eq_add_neg,div_eq_mul_inv]
  exact hx.mul hy.inv

lemma atOrder.zpow (hx : atOrder n x) (z : ℤ) : atOrder (n*z) (x^z) := by
  have hi : pole k 0 (t k ^ (-n)*x)⁻¹ := by
    rw [mul_inv,zpow_neg,inv_inv]
    exact hx.2
  have hu : pole k 0 (t k ^ n*x⁻¹)⁻¹ := by
    rw [mul_inv,inv_inv,←zpow_neg]
    exact hx.1
  have h1 := pole0_zpow hx.1 hi z
  have h2 := pole0_zpow hx.2 hu z
  simp only [mul_zpow,←zpow_mul,neg_mul,inv_zpow] at h1 h2
  exact ⟨h1,h2⟩

lemma atOrder.bound (h : atOrder n x) (hx : x ≠ 0) (hxy : pole k 0 (x*y)) :
    limit n y := by
  simpa only [inv_mul_cancel_left₀ hx] using h.2.reg_mul hxy

lemma atOrder.reg_iff (h : atOrder n x) (hx : x ≠ 0) : pole k 0 x ↔ 0 ≤ n := by
  constructor
  · intro hp
    exact (pole_limit_inv _).mp (h.bound hx (by rwa [mul_one]))
  · intro hn
    exact (limit_zero_iff _).mp (h.1.mono (by omega))

lemma atOrder_t : atOrder 1 (t k) := by
  refine ⟨limit_t,?_⟩
  rw [limit,zpow_one,mul_inv_cancel₀ val_t_ne]; exact pole0_one

lemma atOrder_ι {u : O k} (hu : u ≠ 0) : atOrder u.order.toNat (ι k u) := by
  have hreg : IsUnit u.divXPowOrder := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hu))
  have h0 : atOrder 0 (ι k u.divXPowOrder) := by
    rw [atOrder,neg_zero,limit_zero_iff,limit_zero_iff]
    obtain ⟨g,hg⟩ := hreg.exists_right_inv
    refine ⟨pole0_ι _,g,?_⟩
    rw [pow_zero,one_mul]
    apply mul_left_cancel₀ (hreg.map (ι k)).ne_zero
    rw [mul_inv_cancel₀ (hreg.map (ι k)).ne_zero,←map_mul,hg,map_one]
  have h := ((atOrder_t (k:=k)).zpow u.order.toNat).mul h0
  rw [one_mul,add_zero,zpow_natCast,t,←map_pow,←map_mul,PowerSeries.X_pow_order_mul_divXPowOrder] at h
  exact h

lemma atOrder_exists (h : x ≠ 0) : ∃ n, atOrder n x := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) x
  have hp : p ≠ 0 := by intro he; rw [he,map_zero,zero_div] at h; exact h rfl
  exact ⟨_,(atOrder_ι hp).div (atOrder_ι (nonZeroDivisors.ne_zero hq))⟩

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

lemma ValidChi.int_mul {χ : D → K} (hχ : ValidChi χ) (s : D) (z : ℤ) :
    χ (z • s) = χ s ^ z := by
  have ha (n : ℕ) : χ ((n:ℤ) • s) = χ s ^ (n:ℤ) := by
    induction n with
    | zero => simp [hχ.one]
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,hχ.add,ih,zpow_add₀ (hχ.nz _),zpow_one]
  cases z with
  | ofNat n => exact ha n
  | negSucc n => rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg_smul,hχ.neg,ha,zpow_neg]

lemma scale_symmetric {χ : D → K} (hχ : ∀ s, χ (flip s) = χ s)
    {V : M K} (hv : Mirror V V) : Mirror (scale χ V) (scale χ V) := by
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.1,fun s => ?_⟩
  rw [cf_scale,cf_scale,hχ,hv.2.2.2.2.2.2]

variable {k : Type} [Field k] {χ : D → F k}

lemma chi_order (hχ : ValidChi χ) (n ε : ℤ)
    (h0 : atOrder ε (χ (e 0))) (h1 : atOrder n (χ (e 1)))
    (h2 : atOrder 0 (χ (e 2))) (h3 : atOrder 0 (χ (e 3))) (s : D) :
    atOrder (n*s 1+ε*s 0) (χ s) := by
  have h4 : atOrder 0 (χ (e 4)) := by
    rw [←show flip (e 2) = e 4 by decide,hχ.symm]
    exact h2
  have h5 : atOrder 0 (χ (e 5)) := by
    rw [←show flip (e 3) = e 5 by decide,hχ.symm]
    exact h3
  have hd : s = s 1 • e 1 + s 0 • e 0 + s 2 • e 2 + s 3 • e 3 + s 4 • e 4 + s 5 • e 5 := by
    funext i
    fin_cases i <;> simp [e]
  have ha := (((((h1.zpow (s 1)).mul (h0.zpow (s 0))).mul
    (h2.zpow (s 2))).mul (h3.zpow (s 3))).mul (h4.zpow (s 4))).mul (h5.zpow (s 5))
  simp only [zero_mul,add_zero] at ha
  rw [congrArg χ hd]
  simp only [hχ.add,hχ.int_mul]
  exact ha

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

lemma compare_tor (hχ : ValidChi χ) (n ε : ℤ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (h0 : atOrder ε (χ (e 0))) (h1 : atOrder n (χ (e 1)))
    (h2 : atOrder 0 (χ (e 2))) (h3 : atOrder 0 (χ (e 3))) (hb : 0 ≤ n+ε) :
    same (scale χ) (tor (t k) ((2*(n+ε)+ε).toNat)) := by
  let m := (2*(n+ε)+ε).toNat
  have hm : (m:ℤ) = 2*(n+ε)+ε := Int.toNat_of_nonneg (by omega)
  have hu (s : D) : shift m s = n*s 1 + ε*s 0 := by
    rw [shift,show ((m/2:ℕ):ℤ) = n+ε by omega]
    split
    · rw [show ε = 0 by omega]; ring
    · rw [show ε = 1 by omega]; ring
  let φ := fun s => (t k)^shift m s
  have hf (s : D) : φ (flip s) = φ s := rfl
  have hn (s : D) : φ s ≠ 0 := zpow_ne_zero _ val_t_ne
  have hp (s : D) : atOrder (n*s 1+ε*s 0) (φ s) := by
    have h := (atOrder_t (k:=k)).zpow (shift m s)
    rw [one_mul,←show n*s 1+ε*s 0 = shift m s from (hu s).symm] at h
    rwa [show φ s = t k ^ (n*s 1+ε*s 0) from congrArg (fun z : ℤ => t k ^ z) (hu s)]
  have hc := chi_order hχ n ε h0 h1 h2 h3
  change same (scale χ) (scale φ)
  refine Set.Subset.antisymm (scale_subset hχ.symm hf hn (fun s => ?_))
    (scale_subset hf hχ.symm hχ.nz (fun s => ?_))
  · have h := ((hc s).div (hp s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h
  · have h := ((hp s).div (hc s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]

def readOut (r : F k) (f : Fin 14 → F k) (V : M (F k)) : F k :=
  ψ r V + (∑ i, ((if i = 0 then 1 else 0) + L r f i) * cf (a i) V) + Q r f * cf θ V

lemma readOut_eq (r : F k) (f : Fin 14 → F k) (V : M (F k)) :
    readOut r f V = Ψ r V + (∑ i, L r f i * cf (a i) V) + Q r f * cf θ V := by
  simp only [readOut,ψ,Ψ,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,show a 0 = e 1 by decide]
  ring

lemma reg_ψ (r : F k) (hr1 : pole k 0 (r/t k)) (m : ℕ) (V : M (F k)) (hv : V ∈ base k) :
    pole k 0 (ψ r (tor (t k) m V)) := by
  simp only [ψ,cf_tor]
  have he0 : 0 ≤ shift m (e 0) := by simp [shift,e]; split <;> norm_num
  have he2 : shift m (e 2) = 0 := by simp [shift,e]
  have he3 : shift m (e 3) = 0 := by simp [shift,e]
  have hρ : -1 ≤ shift m (-ρ) := by simp [shift,ρ]; split <;> norm_num
  rw [he2,he3,zpow_zero,one_mul,one_mul,← mul_assoc,mul_comm r]
  refine pole0_add (pole0_add (pole0_add ?_ (hv.2.2 _)) (hv.2.2 _)) ?_
  · exact limit_of_reg he0 (hv.2.2 _)
  · exact pole0_mul ((limit_r hr1).mono hρ) (hv.2.2 _)

lemma probe_ψ (r : F k) (m : ℕ) (s : D) (hs : s 1 ≠ 0) :
    ψ r (tor (t k) m (probe k s)) = 0 := by
  simp only [ψ,cf_tor,probe_zero _ (e 0) s (Ne.symm hs),probe_zero _ (e 2) s (Ne.symm hs),
    probe_zero _ (e 3) s (Ne.symm hs),probe_zero _ (-ρ) s (Ne.symm hs),mul_zero,add_zero]

lemma readOut_a (r : F k) (f : Fin 14 → F k) (m : ℕ) (j : Fin 14) :
    readOut r f (tor (t k) m (probe k (a j))) =
    (t k)^shift m (a j) * ((if j = 0 then 1 else 0) + L r f j) := by
  have hj := grade_a j
  have hθ : θ 1 ≠ a j 1 := by rw [hj]; decide
  rw [readOut,probe_ψ _ _ _ (by omega)]
  simp only [cf_tor,probe_a,probe_zero _ _ _ hθ,mul_ite,mul_one,mul_zero,
    zero_add,add_zero,Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  rw [mul_comm]

lemma readOut_theta (r : F k) (f : Fin 14 → F k) (m : ℕ) :
    readOut r f (tor (t k) m (probe k θ)) = (t k)^m * Q r f := by
  have he (i : Fin 14) : cf (a i) (probe k θ) = 0 := by
    apply probe_zero; rw [grade_a]; decide
  rw [readOut,probe_ψ _ _ _ (by decide)]
  simp only [cf_tor,he,probe_theta,shift_theta,zpow_natCast,mul_zero,Finset.sum_const_zero,
    zero_add,mul_one]
  rw [mul_comm]

lemma readOut_criteria (r : F k) (hr1 : pole k 0 (r/t k)) (m : ℕ) (f : Fin 14 → F k) :
    (∀ V ∈ base k, pole k 0 (readOut r f (tor (t k) m V))) ↔ criteria r m f := by
  constructor
  · intro h
    constructor
    · intro i
      have hx := h _ (probe_base k (a i))
      rw [readOut_a] at hx
      exact hx
    · have hx := h _ (probe_base k θ)
      rw [readOut_theta] at hx
      exact pole_scale_iff.mpr hx
  · rintro ⟨h,hq⟩ V hv
    rw [readOut]
    refine pole0_add (pole0_add (reg_ψ r hr1 m V hv) (pole0_sum fun i => ?_)) ?_
    · rw [cf_tor,←mul_assoc,mul_comm _ ((t k)^shift m (a i))]
      exact pole0_mul (h i) (hv.2.2 _)
    · rw [cf_tor,shift_theta,zpow_natCast,←mul_assoc,mul_comm (Q r f)]
      exact pole0_mul (pole_scale_iff.mp hq) (hv.2.2 _)

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]

lemma shiftA (m : ℕ) (i : Fin 14) :
    shift m (a i) =
    let n : ℤ := (m/2:ℕ)
    let ε : ℤ := (m % 2:ℕ)
    ![n-ε,n,n,n,n,n+ε,n,n+ε,n,n+ε,n+ε,n+ε,n+ε,n+2*ε] i := by
  rw [degree_shift]
  fin_cases i <;> norm_num [a] <;> ring

lemma bounded_P_iff (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) :
    bounded m (wt (P r x y 0 z)) ↔ pole k (m/2) x ∧ pole k ((m+1)/2) y := by
  let n : ℤ := (m/2:ℕ)
  let ε : ℤ := (m % 2:ℕ)
  have hB : bounded m (wt (P r x y 0 z)) ↔
      limit (n-ε) (r*x) ∧ limit (n+ε) x ∧ limit n (r*y) ∧ limit (n+2*ε) y := by
    rw [wt_P]
    constructor
    · intro h
      unfold bounded at h
      simp_rw [shiftA] at h
      exact ⟨h 0,h 9,h 3,h 13⟩
    · rintro ⟨h0,h9,h3,h13⟩ i
      rw [shiftA]
      fin_cases i <;> first | exact limit_zero _ | exact h0 | exact h9 | exact h3 | exact h13
  rw [hB,← limit_nat,← limit_nat]
  dsimp [n,ε]
  constructor
  · rintro ⟨h0,h9,h3,h13⟩
    by_cases he : m % 2 = 0
    · exact ⟨h9.mono (by omega),h13.mono (by omega)⟩
    · exact ⟨(h0.cancel_r hr hr2).mono (by omega),(h3.cancel_r hr hr2).mono (by omega)⟩
  · rintro ⟨hx,hy⟩
    exact ⟨(hx.mul_r hr1).mono (by omega),hx.mono (by omega),
      (hy.mul_r hr1).mono (by omega),hy.mono (by omega)⟩

private lemma htheta_mem (k : Type) [Field k] : (QME.H θ : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_int _,fun r => ?_⟩
  · rw [cf_H,cf_H]
  · rw [cf_H]; exact pole0_zero

private lemma he1_mem (k : Type) [Field k] : (QME.H (e 1) : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_int _,fun r => ?_⟩
  · rw [cf_H,cf_H]
  · rw [cf_H]; exact pole0_zero

variable [CharP k 2]

lemma fixes_bounded {m : ℕ} {w : W (F k)} (hw : rad w) (hf : fixes m w) :
    bounded m (wt w) := by
  intro i
  have he := congrArg (cf (-(a i))) (act_tor (val_t_ne (k:=k)) m w (QME.H θ))
  rw [tor_H,←wt_cf hw i,cf_tor, shift_neg] at he
  rw [limit,he,zpow_neg,mul_inv_cancel_left₀ (zpow_ne_zero _ val_t_ne)]
  exact (fixes_test hf (htheta_mem k)).2.2 _

lemma fixes_center {m : ℕ} {z : F k} (hf : fixes m [(-θ,z)]) : pole k m z := by
  have hc := (fixes_test hf (he1_mem k)).2.2 (-θ)
  simp only [twisted,List.map_cons,List.map_nil,shift_neg,neg_neg,shift_theta,zpow_natCast,
    Z_apply,Z,T_apply,br_EH _ _ root_nTheta,b_neg_right,b_theta,
    show e 1 1 = 1 by decide,Int.cast_neg,Int.cast_one,CharTwo.neg_eq,one_smul,cf_H,
    mul_zero,zero_smul,add_zero,map_add,map_smul,cf_E _ _ root_nTheta,ite_true,
    zero_add,smul_eq_mul,mul_one] at hc
  exact pole_scale_iff.mpr hc

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] [CharP k 2]
variable {m : ℕ} {n ε : ℤ} {r x y z : F k}

lemma limit.cancel_left (h : limit n (x+y)) (hx : limit n x) : limit n y := by
  have ha := hx.add h
  rwa [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at ha

lemma limit.cancel_right (h : limit n (x+y)) (hy : limit n y) : limit n x := by
  have ha := h.add hy
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at ha

private lemma limit_x (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (hε : ε = ((m % 2:ℕ):ℤ))
    (hx : limit n (x+r*y)) :
    ∃ u, limit (n-ε) (x+r*u) ∧ limit (n+ε) (y+u) := by
  by_cases he : ε = 0
  · refine ⟨y,hx.mono (by omega),?_⟩
    rw [CharTwo.add_self_eq_zero]; exact limit_zero _
  · refine ⟨x/r,?_,?_⟩
    · rw [mul_div_cancel₀ _ hr, CharTwo.add_self_eq_zero]; exact limit_zero _
    · have h := hx.div_r hr2
      rw [add_div,mul_div_cancel_left₀ _ hr,add_comm (x/r) y] at h
      exact h.mono (by omega)

private lemma limit_y (hr : r ≠ 0) (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r))
    (hn : n = ((m/2:ℕ):ℤ)) (hε : ε = ((m % 2:ℕ):ℤ))
    (h0 : limit (n-ε) (1+r*z)) (hz : limit (n+ε) z)
    (hx : limit (n+ε) (x+r*y)) (ht : limit (m:ℤ) (y+z*(x+r*y))) :
    ∃ u, pole k m u ∧ limit n (x+r*u) ∧ limit (n+2*ε) (y+u) := by
  by_cases he : ε = 0
  · refine ⟨y,(limit_nat _ _).mp (ht.cancel_right ((hz.mul hx).mono (by omega))),
      hx.mono (by omega),?_⟩
    rw [CharTwo.add_self_eq_zero]; exact limit_zero _
  · refine ⟨x/r,?_,?_,?_⟩
    · have ha := (ht.mul_r hr1).add ((h0.mul hx).mono (by omega))
      rw [show r*(y+z*(x+r*y))+(1+r*z)*(x+r*y) = x by
        linear_combination (r*y+r*z*(x+r*y))*(CharTwo.two_eq_zero (R := F k))] at ha
      exact (limit_nat _ _).mp ((ha.div_r hr2).mono (by omega))
    · rw [mul_div_cancel₀ _ hr,CharTwo.add_self_eq_zero]; exact limit_zero _
    · have h := hx.div_r hr2
      rw [add_div,mul_div_cancel_left₀ _ hr,add_comm (x/r) y] at h
      exact h.mono (by omega)

private lemma limit_exception (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (hn : n = ((m/2:ℕ):ℤ)) (hε : ε = ((m % 2:ℕ):ℤ))
    (h0 : limit (n-ε) (1+r*z)) (hz : limit (n+ε) z) :
    limit n (z + if m = 1 then r⁻¹ else 0) := by
  by_cases he : ε = 0
  · rw [ite_eq_right (show m ≠ 1 by omega),add_zero]
    exact hz.mono (by omega)
  · have h := h0.div_r hr2
    rw [add_div,one_div,mul_div_cancel_left₀ _ hr,add_comm r⁻¹ z] at h
    have hz' : limit n (z+r⁻¹) := h.mono (by omega)
    split
    · exact hz'
    · rw [add_zero]; exact hz'.cancel_right ((limit_inv hr2).mono (by omega))

set_option maxHeartbeats 1000000 in
lemma criteria_bounds (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) {f : Fin 14 → F k} (h : criteria r m f) :
    ∃ x y, pole k m y ∧ bounded m (f + wt (P r x y (if m=1 then r⁻¹ else 0) 0)) := by
  let n : ℤ := (m/2:ℕ)
  let ε : ℤ := (m % 2:ℕ)
  have hn : n = ((m/2:ℕ):ℤ) := rfl
  have hε : ε = ((m % 2:ℕ):ℤ) := rfl
  obtain ⟨hl,hq⟩ := h
  simp_rw [shiftA] at hl
  have h0 : limit (n-ε) (1+r*f 8) := hl 0
  have hi (i : Fin 14) (hne : i ≠ 0) :
      limit (![n-ε,n,n,n,n,n+ε,n,n+ε,n,n+ε,n+ε,n+ε,n+ε,n+2*ε] i) (L r f i) := by
    have hi' := hl i
    rw [ite_eq_right hne,zero_add] at hi'
    exact hi'
  have h1 : limit n (f 0+r*f 10) := hi 1 (by decide)
  have h2 : limit n (f 1) := hi 2 (by decide)
  have h3 : limit n (f 2+r*f 12) := hi 3 (by decide)
  have h4 : limit n (f 2) := hi 4 (by decide)
  have h5 : limit (n+ε) (f 3+r*f 13) := hi 5 (by decide)
  have h6 : limit n (f 3+f 4) := hi 6 (by decide)
  have h7 : limit (n+ε) (f 5) := hi 7 (by decide)
  have h8 : limit n (f 6) := hi 8 (by decide)
  have h9 : limit (n+ε) (f 7) := hi 9 (by decide)
  have h10 : limit (n+ε) (f 7+f 8) := hi 10 (by decide)
  have h11 : limit (n+ε) (f 9+f 10) := hi 11 (by decide)
  have h12 : limit (n+ε) (f 11) := hi 12 (by decide)
  have h13 : limit (n+2*ε) (f 12) := hi 13 (by decide)
  have h8' := h10.cancel_left h9
  have h12' : limit (n+ε) (f 12) := by
    by_cases he : ε = 0
    · exact h13.mono (by omega)
    · exact ((h3.cancel_left h4).cancel_r hr hr2).mono (by omega)
  have ht := (limit_nat _ _).mpr hq
  rw [show Q r f = f 13 + f 8*(f 3+r*f 13) +
      (f 6*f 5 + f 6^2 + f 7*(f 3+f 4) + f 2*(f 9+f 10) + f 11*f 1 +
       r*f 11^2 + f 12*(f 0+r*f 10)) by unfold Q; ring] at ht
  have top := ht.cancel_right (by
    refine limit.add (limit.add (limit.add (limit.add (limit.add (limit.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact (h8.mul h7).mono (by omega)
    · exact h8.square.mono (by omega)
    · exact (h9.mul h6).mono (by omega)
    · exact (h4.mul h11).mono (by omega)
    · exact (h12.mul h2).mono (by omega)
    · exact (h12.square.mul_r hr1).mono (by omega)
    · exact (h12'.mul h1).mono (by omega))
  obtain ⟨x,x0,x10⟩ := limit_x hr hr2 hε h1
  obtain ⟨y,hy,y3,y13⟩ := limit_y hr hr1 hr2 hn hε h0 h8' h5 top
  have y4 : limit n (f 4+r*y) := by
    have ht' := h6.add y3
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at ht'
    exact ht'
  have x9 : limit (n+ε) (f 9+x) := by
    have ht' := h11.add x10
    rw [←add_assoc,add_assoc (f 9),CharTwo.add_self_eq_zero,add_zero] at ht'
    exact ht'
  have b8 := limit_exception hr hr2 hn hε h0 h8'
  refine ⟨x,y,hy,?_⟩
  rw [wt_P]
  intro i
  rw [shiftA,Pi.add_apply]
  fin_cases i
  · exact x0
  · exact h2.add (limit_zero _)
  · exact h4.add (limit_zero _)
  · exact y3
  · exact y4
  · exact h7.add (limit_zero _)
  · exact h8.add (limit_zero _)
  · exact h9.add (limit_zero _)
  · exact b8
  · exact x9
  · exact x10
  · exact h12.add (limit_zero _)
  · exact h12'.add (limit_zero _)
  · exact y13

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]

lemma readOut_scale (r : F k) (f : Fin 14 → F k) (χ : D → F k) (j : Fin 14) :
    readOut r f (scale χ (probe k (a j))) =
    χ (a j) * ((if j = 0 then 1 else 0) + L r f j) := by
  have hj := grade_a j
  have hs : a j 1 ≠ 0 := by omega
  have hθ : θ 1 ≠ a j 1 := by rw [hj]; decide
  have hz : ψ r (scale χ (probe k (a j))) = 0 := by
    simp only [ψ,cf_scale,probe_zero _ (e 0) _ (Ne.symm hs),probe_zero _ (e 2) _ (Ne.symm hs),
      probe_zero _ (e 3) _ (Ne.symm hs),probe_zero _ (-ρ) _ (Ne.symm hs),mul_zero,add_zero]
  rw [readOut,hz]
  simp only [cf_scale,probe_a,probe_zero _ _ _ hθ,mul_ite,mul_one,mul_zero,
    zero_add,add_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_comm]

variable [CharP k 2]

lemma signed_bound (r : F k) (hr1 : pole k 0 (r/t k)) {w : W (F k)} (hw : rad w)
    {χ : D → F k} (hχ : ValidChi χ) (n ε : ℤ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (h0 : atOrder ε (χ (e 0))) (h1 : atOrder n (χ (e 1)))
    (h2 : atOrder 0 (χ (e 2))) (h3 : atOrder 0 (χ (e 3)))
    (hok : ok r (act w ∘ scale χ)) : 0 ≤ n+ε := by
  have ha (j : Fin 14) :
      limit (n+ε*(a j 0)) ((if j = 0 then 1 else 0) + L r (wt w) j) := by
    have hv := probe_base k (a j)
    have ht := hok _ hv
    rw [Function.comp_apply,rad_Ψ r hw _ (scale_symmetric hχ.symm hv.1),
      ← readOut_eq,readOut_scale] at ht
    have hb := (chi_order hχ n ε h0 h1 h2 h3 (a j)).bound (hχ.nz _) ht
    rwa [grade_a,mul_one] at hb
  have hb : limit n (1 + r * wt w 8) := by
    have h := ha 0
    rw [show a 0 0 = 0 by decide,mul_zero,add_zero] at h
    exact h
  have h9 : limit (n+ε*2) (wt w 7) := by
    have h := ha 9
    rw [show a 9 0 = 2 by decide,ite_eq_right (by decide),zero_add] at h
    exact h
  have h10 : limit (n+ε*2) (wt w 7 + wt w 8) := by
    have h := ha 10
    rw [show a 10 0 = 2 by decide,ite_eq_right (by decide),zero_add] at h
    exact h
  by_contra! hn
  have h8 : limit 0 (wt w 8) := (h10.cancel_left h9).mono (by omega)
  have hu : limit (-1) (1 : F k) := (hb.mono (by omega)).cancel_right (h8.mul_r hr1)
  have := (pole_limit_inv _).mp hu
  omega

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] [CharP k 2]

private lemma same_left_iff {w : W (F k)} (hw : valid w) (g h : M (F k) → M (F k)) :
    same g h ↔ same (act w ∘ g) (act w ∘ h) := by
  refine ⟨fun H => H.left _,fun H => ?_⟩
  have h' := H.left (act w.reverse)
  rw [show act w.reverse ∘ act w ∘ g = g by funext X; exact act_inv hw _,
    show act w.reverse ∘ act w ∘ h = h by funext X; exact act_inv hw _] at h'
  exact h'

private lemma pp_comp (r x y u z x' y' u' z' : F k) (m : ℕ) :
    act (P r x y u z) ∘ act (P r x' y' u' z') ∘ tor (t k) m =
    act (P r (x+x') (y+y') (u+u') (z+z')) ∘ tor (t k) m := by
  funext X
  simp only [Function.comp_apply,P_add]

private lemma same_diff (r x y u z x' y' z' : F k) (m : ℕ) :
    same (act (P r x y u z) ∘ tor (t k) m) (act (P r x' y' u z') ∘ tor (t k) m) ↔
    fixes m (P r (x+x') (y+y') 0 (z+z')) := by
  rw [same_left_iff (valid_P r x' y' u z'), pp_comp,pp_comp]
  rw [add_comm x' x,add_comm y' y,add_comm z' z]
  simp only [CharTwo.add_self_eq_zero]
  rw [show act (P r 0 0 0 0) ∘ tor (t k) m = tor (t k) m by
    funext X; rw [Function.comp_apply,P_zero]]
  rw [fixes]

omit [CharP k 2] in
private lemma fixes_diff {m : ℕ} {w w' : W (F k)} (h : fixes m w) (h' : fixes m w') :
    same (act w ∘ tor (t k) m) (act w' ∘ tor (t k) m) := same.trans h (same.symm h')

private lemma fixes_P_iff (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) :
    fixes m (P r x y 0 z) ↔
      pole k (m/2) x ∧ pole k ((m+1)/2) y ∧ pole k m z := by
  constructor
  · intro hf
    have hb := fixes_bounded (rad_P _ _ _ _ _) hf
    have hx := (bounded_P_iff _ hr hr1 hr2 m x y z).mp hb
    have hb0 := (bounded_P_iff _ hr hr1 hr2 m x y 0).mpr hx
    have hf0 := fixes_of_integral (twist_P hb0 (by rw [←limit_nat]; exact limit_zero _))
    have h := fixes_diff hf hf0
    rw [same_diff] at h
    simp only [CharTwo.add_self_eq_zero,add_zero] at h
    have hz : act (P r 0 0 0 z) = act [(-θ,z)] := by
      apply LinearMap.ext
      intro X
      simp only [P_apply,mul_zero,U_zero,Z_apply]
    unfold fixes at h
    rw [hz] at h
    exact ⟨hx.1,hx.2,fixes_center (z := z) (m := m) h⟩
  · rintro ⟨hx,hy,hz⟩
    exact fixes_of_integral (twist_P ((bounded_P_iff _ hr hr1 hr2 m x y z).mpr ⟨hx,hy⟩) hz)

lemma same_G (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) (l : ℕ) (x' y' z' : F k) :
    same (G r m x y z) (G r l x' y' z') ↔
      m = l ∧ pole k (m/2) (x-x') ∧ pole k ((m+1)/2) (y-y') ∧ pole k m (z-z') := by
  have hml : same (G r m x y z) (G r l x' y' z') → m = l := by
    intro h
    unfold same at h
    have he (j : ℕ) : j ≤ m ↔ j ≤ l := by
      rw [← scaled_mem r m x y z j,h,scaled_mem]
    exact le_antisymm ((he m).mp le_rfl) ((he l).mpr le_rfl)
  by_cases he : m = l
  · subst l
    simp only [G,LinearMap.coe_comp,same_diff,fixes_P_iff _ hr hr1 hr2,CharTwo.sub_eq_add,
      true_and]
  · exact iff_of_false (mt hml he) (fun h => he h.1)

lemma CG (r u v : F k) (m : ℕ) (x y z : F k) :
    C r u v ∘ G r m x y z = G r m (u+x) y (v+z) := by
  rw [C_eq,G,G,LinearMap.coe_comp,LinearMap.coe_comp,pp_comp,zero_add,zero_add]

lemma quotient_G (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) (l : ℕ) (x' y' z' : F k) :
    (∃ u v : F k, same (C r u v ∘ G r m x y z) (G r l x' y' z')) ↔
      m = l ∧ pole k ((m+1)/2) (y-y') := by
  constructor
  · rintro ⟨u,v,h⟩
    rw [CG,same_G _ hr hr1 hr2] at h
    exact ⟨h.1,h.2.2.1⟩
  · rintro ⟨he,hy⟩
    refine ⟨x'-x,z'-z,?_⟩
    rw [CG,same_G _ hr hr1 hr2,sub_add_cancel,sub_add_cancel,sub_self,sub_self]
    exact ⟨he, (limit_nat _ _).mp (limit_zero _),hy,(limit_nat _ _).mp (limit_zero _)⟩

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] [CharP k 2]

lemma ok_criteria (r : F k) (hr1 : pole k 0 (r/t k)) (m : ℕ) {w : W (F k)} (hw : rad w) :
    ok r (act w ∘ tor (t k) m) ↔ criteria r m (wt w) := by
  rw [← readOut_criteria r hr1 m,ok]
  apply forall_congr'
  intro V
  apply forall_congr'
  intro hv
  rw [Function.comp_apply,rad_Ψ r hw _ (tor_mirror _ _ hv.1),readOut_eq]

lemma ok_tor (r : F k) (hr1 : pole k 0 (r/t k)) (m : ℕ) : ok r (tor (t k) m) ↔ m ≠ 1 := by
  have hw : rad ([] : W (F k)) := by simp [rad]
  have he : act ([] : W (F k)) ∘ tor (t k) m = tor (t k) m := funext fun _ => act_nil _
  rw [←he,ok_criteria _ hr1 _ hw,wt_nil,criteria,L_zero,Q_zero]
  constructor
  · intro h
    have h0 := h.1 0
    simp only [ite_true,Pi.zero_apply,add_zero,shiftA,Matrix.cons_val_zero,pole_limit_inv] at h0
    omega
  · intro hm
    refine ⟨fun i => ?_,(limit_nat _ _).mp (limit_zero _)⟩
    rw [Pi.zero_apply,add_zero]
    split
    · next hi =>
      subst i
      rw [pole_limit_inv,shiftA,Matrix.cons_val_zero]
      omega
    · exact limit_zero _

private lemma L_P (r x y u z : F k) :
    L r (wt (P r x y u z)) = ![r*u,0,0,0,0,0,0,0,0,0,u,0,0,0] := by
  rw [wt_P]
  funext i
  fin_cases i <;> simp [L,CharTwo.add_self_eq_zero]

private lemma Q_P (r x y u z : F k) : Q r (wt (P r x y u z)) = y := by
  rw [wt_P]
  simp [Q,CharTwo.add_self_eq_zero]

lemma ok_G (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) (hy : pole k m y) :
    ok r (G r m x y z) := by
  rw [G,LinearMap.coe_comp,ok_criteria _ hr1 _ (rad_P _ _ _ _ _),criteria,L_P,Q_P]
  refine ⟨fun i => ?_,hy⟩
  let u := if m=1 then r⁻¹ else 0
  have hb : limit (shift m (a 0)) (1 + r*u) := by
    rw [shiftA,Matrix.cons_val_zero]
    dsimp [u]
    split
    · rw [mul_inv_cancel₀ hr,CharTwo.add_self_eq_zero]
      exact limit_zero _
    · rw [mul_zero,add_zero,pole_limit_inv]
      omega
  have hc : limit (shift m (a 10)) u := by
    rw [degree_shift,show a 10 0 = 2 by decide]
    dsimp [u]
    split
    · next hm => subst m; exact (limit_inv hr2).mono (by decide)
    · exact limit_zero _
  by_cases hi : i = 0
  · subst i
    exact hb
  rw [ite_eq_right hi,zero_add]
  fin_cases i
  · exact (hi rfl).elim
  all_goals first | exact limit_zero _ | exact hc

omit [CharP k 2] in
lemma ok_left {r : F k} {g h : M (F k) → M (F k)} (hs : same g h) (ho : ok r h) : ok r g := by
  intro V hV
  have hm : g V ∈ h '' base k := by
    unfold same at hs
    rw [← hs]; exact ⟨V,hV,rfl⟩
  obtain ⟨X,hX,he⟩ := hm
  rw [←he]
  exact ho X hX

private lemma PZ_left (r x y u z : F k) (V : M (F k)) :
    Z z (act (P r x y u 0) V) = act (P r x y u z) V := by
  rw [Z_act (rad_P _ _ _ _ _),P_apply,P_apply,Z_zero]

lemma same_rad {m : ℕ} {w : W (F k)} (hw : rad w) (r x y u : F k)
    (hb : bounded m (wt w + wt (P r x y u 0))) :
    ∃ z, same (act w ∘ tor (t k) m) (act (P r x y u z) ∘ tor (t k) m) := by
  let v := nf (wt w + wt (P r x y u 0))
  have hf : fixes m v := fixes_of_integral (twist_nf hb)
  have hp := rad_P r x y u 0
  have he : wt w = wt (P r x y u 0 ++ v) := by
    rw [wt_append,show wt v = _ from wt_nf _,add_comm (wt w),←add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  have hv : rad v := rad_nf _
  obtain ⟨z,hz⟩ := rad_equal_left hw (rad_append hp hv) he
  have hact : act w ∘ tor (t k) m = act (P r x y u z) ∘ act v ∘ tor (t k) m := by
    funext V
    simp only [Function.comp_apply,hz,act_cons,folded_Z,act_append,PZ_left]
  refine ⟨z,?_⟩
  rw [hact]
  unfold fixes at hf
  generalize P r x y u z = p
  generalize v = vv at hf ⊢
  exact hf.left (act p)

lemma ok_rad (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r))
    (m : ℕ) {w : W (F k)} (hw : rad w) :
    ok r (act w ∘ tor (t k) m) ↔
    ∃ x y z, pole k m y ∧ same (act w ∘ tor (t k) m) (G r m x y z) := by
  constructor
  · intro h
    obtain ⟨x,y,hy,hb⟩ := criteria_bounds _ hr hr1 hr2 m ((ok_criteria _ hr1 _ hw).mp h)
    obtain ⟨z,hz⟩ := same_rad hw r x y (if m = 1 then r⁻¹ else 0) hb
    refine ⟨x,y,z,hy,?_⟩
    simp only [G,LinearMap.coe_comp]
    generalize P r x y (if m = 1 then r⁻¹ else 0) z = p at hz ⊢
    exact hz
  · rintro ⟨x,y,z,hy,hz⟩
    exact ok_left hz (ok_G _ hr hr1 hr2 m x y z hy)

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] {r : F k}

lemma atOrder.limit_iff {x : F k} {n : ℤ} (h : atOrder n x) (hx : x ≠ 0) (m : ℤ) :
    limit m x ↔ 0 ≤ m + n := by
  have ht := ((atOrder_t (k:=k)).zpow m).mul h
  rw [one_mul] at ht
  exact ht.reg_iff (mul_ne_zero (zpow_ne_zero _ val_t_ne) hx)

lemma limit_r_sq {v : F k} (hr : r ≠ 0) (hrv : atOrder 1 r) {ε : ℤ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (h : limit ε (r*v^2)) : limit ε v := by
  by_cases hv : v = 0
  · rw [hv]; exact limit_zero _
  obtain ⟨j,hj⟩ := atOrder_exists hv
  rw [sq] at h
  have hh := ((hrv.mul (hj.mul hj)).limit_iff (mul_ne_zero hr (mul_ne_zero hv hv)) _).mp h
  exact (hj.limit_iff hv _).mpr (by omega)

variable [CharP k 2]

lemma order_one_r_sq {n : ℤ} {d : F k} (hr : r ≠ 0) (hrv : atOrder 1 r)
    (h : limit n (1+r*d^2)) : 0 ≤ n := by
  by_contra! hn
  have hs : limit 0 (r*d^2) := (h.mono hn.le).cancel_left (limit_of_reg le_rfl pole0_one)
  have hd := limit_r_sq hr hrv le_rfl (by decide) hs
  have ha : limit (-1) (1 : F k) := (h.mono (by omega)).cancel_right
    ((hrv.1.mul hd.square).mono (by omega))
  have := (pole_limit_inv _).mp ha
  omega

lemma full_bound (hr : r ≠ 0) (hrv : atOrder 1 r) {χ : D → F k} (hχ : ValidChi χ)
    (d x y z : F k)
    (h3 : pole k 0 (χ (e 3))) (h2 : pole k 0 (χ (e 2)))
    (hα : pole k 0 (χ αL * (x+y))) (hρ : pole k 0 (χ (-ρ) * r))
    (hb : pole k 0 (χ (-rb) * (r*x^2))) (he : pole k 0 (χ (-e 0) * (r*z^2)))
    (h0 : pole k 0 (χ (e 0) * (1+r*d^2))) :
    ∃ ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ atOrder ε (χ (e 0)) ∧ atOrder 0 (χ (e 2)) ∧
      atOrder 0 (χ (e 3)) ∧ pole k 0 x ∧ pole k 0 y ∧ pole k 0 z := by
  obtain ⟨ε,H0⟩ := atOrder_exists (hχ.nz (e 0))
  obtain ⟨u,H2⟩ := atOrder_exists (hχ.nz (e 2))
  obtain ⟨v,H3⟩ := atOrder_exists (hχ.nz (e 3))
  have he0 := order_one_r_sq hr hrv (H0.bound (hχ.nz _) h0)
  have hu := (H2.reg_iff (hχ.nz _)).mp h2
  have hv := (H3.reg_iff (hχ.nz _)).mp h3
  have Hb : atOrder (ε+u+u) (χ rb) := by
    rw [show rb = e 0 + e 2 + flip (e 2) by decide,hχ.add,hχ.add,hχ.symm]
    exact (H0.mul H2).mul H2
  have Hρ : atOrder (-(ε+u+u+v+v)) (χ (-ρ)) := by
    rw [hχ.neg,show ρ = rb + e 3 + flip (e 3) by decide,hχ.add,hχ.add,hχ.symm]
    exact ((Hb.mul H3).mul H3).inv
  have horder := (hrv.limit_iff hr _).mp (Hρ.bound (hχ.nz _) hρ)
  obtain rfl : u = 0 := by omega
  obtain rfl : v = 0 := by omega
  refine ⟨ε,he0,by omega,H0,H2,H3,?_⟩
  have Hα : atOrder 0 (χ αL) := by
    rw [show αL = e 2 + e 3 by decide,hχ.add]
    exact H2.mul H3
  have Hb' : atOrder (-ε) (χ (-rb)) := by
    rw [add_zero,add_zero] at Hb
    rw [hχ.neg]
    exact Hb.inv
  have He : atOrder (-ε) (χ (-e 0)) := by rw [hχ.neg]; exact H0.inv
  have hx := limit_r_sq hr hrv (le_refl 0) (by decide)
    ((Hb'.bound (hχ.nz _) hb).mono (by omega))
  have hz := limit_r_sq hr hrv (le_refl 0) (by decide)
    ((He.bound (hχ.nz _) he).mono (by omega))
  have hy := (Hα.bound (hχ.nz _) hα).cancel_left hx
  exact ⟨(limit_zero_iff _).mp hx,(limit_zero_iff _).mp hy,(limit_zero_iff _).mp hz⟩

end Residual
end
