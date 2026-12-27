import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.FormalParameter
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaussianSelection
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GoodReduction
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Heights
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalPoints

namespace HqqGlobal
noncomputable section

open HqqField HqqExtension HqqShort HqqGaussian WeierstrassCurve Affine
open scoped Classical

abbrev G := (C D).Point
abbrev H := (C D₀).Point

instance sourceElliptic : (C D).IsElliptic := HqqCurve.elliptic
instance largeElliptic : (C D₀).IsElliptic := smooth D₀_ne two_ne_zero

abbrev lift : G →+ H := base D incl
abbrev J : H →+ H := spin D₀ I I_sq
abbrev action := act J

lemma lift_injective : Function.Injective lift :=
  scale_injective incl 1 one_ne_zero (by simp)

lemma lift_infinite {Q : G} (hQ : ¬ IsOfFinAddOrder Q) :
    ¬ IsOfFinAddOrder (lift Q) := by
  apply injective_zsmul_iff_not_isOfFinAddOrder.mp
  intro x y h
  apply injective_zsmul_iff_not_isOfFinAddOrder.mpr hQ
  apply lift_injective
  simpa only [map_zsmul] using h

lemma action_infinite {Q : H} (hQ : ¬ IsOfFinAddOrder Q)
    {z : GaussianInt} (hz : z ≠ 0) : ¬ IsOfFinAddOrder (action z Q) := by
  apply injective_zsmul_iff_not_isOfFinAddOrder.mp
  intro a b he
  have h := congrArg (action (star z)) he
  change act J (star z) (a • act J z Q) = act J (star z) (b • act J z Q) at h
  rw [act_zsmul,act_zsmul,act_conj_mul J (spin_sq _ I_sq), ← mul_smul, ← mul_smul] at h
  exact mul_right_cancel₀ (mt GaussianInt.norm_eq_zero.mp hz)
    (injective_zsmul_iff_not_isOfFinAddOrder.mpr hQ h)

lemma multiply_infinite {Q : H} (hQ : ¬ IsOfFinAddOrder Q) {n : ℤ} (hn : n ≠ 0) :
    ¬ IsOfFinAddOrder (n • Q) := by
  apply injective_zsmul_iff_not_isOfFinAddOrder.mp
  intro a b he
  change a • n • Q = b • n • Q at he
  rw [← mul_smul, ← mul_smul] at he
  exact mul_right_cancel₀ hn (injective_zsmul_iff_not_isOfFinAddOrder.mpr hQ he)

lemma affine_regular {P : H} (hp : ¬ IsOfFinAddOrder P) :
    ∃ (x y : L) (h : (C D₀).Nonsingular x y), P = .some x y h ∧ x ≠ 0 ∧ y ≠ 0 := by
  have ht : P+P ≠ 0 := fun he => hp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨2,by decide, by rwa [two_nsmul]⟩)
  cases P with
  | zero => exact (ht rfl).elim
  | some x y k =>
    have hy : y ≠ 0 := by
      intro h
      exact ht (Point.add_self_of_Y_eq (by rw [ny,h,neg_zero]))
    refine ⟨x,y,k,rfl,?_,hy⟩
    intro hx
    have h := on_curve k
    rw [hx,zero_mul] at h
    exact (pow_ne_zero 2 hy) h

def param : H → L
  | 0 => 0
  | .some x y _ => t x y

def pole (P : H) := (P.xRep 0)⁻¹

def combine (A B : G) : H := lift A + J (lift B)

lemma signed (a b : ℤ) (Q : G) : combine (a • Q) (b • Q) =
    action (⟨a,b⟩ : GaussianInt) (lift Q) := by
  simp only [combine, action, act, map_zsmul]

lemma combined {z : GaussianInt} (Q : G) :
    action z (lift Q) = combine (z.re • Q) (z.im • Q) :=
  (signed z.re z.im Q).symm

lemma complement (n : ℤ) (Q : G) (α : GaussianInt) :
    lift (n • Q) - action α (lift Q) = action ((n : GaussianInt)-α) (lift Q) := by
  rw [action, act_sub, act_intCast, map_zsmul]

def data (q : ℚ) (U₀ U₁ V₀ V₁ : H) : Fin 6 → L :=
  ![pole U₀, pole U₁, sigma (pole V₀), sigma (pole V₁),
    param U₁/param U₀ - q, sigma (param V₁/param V₀ - q)]

end
end HqqGlobal

namespace HqqGlobal
noncomputable section

open HqqField HqqExtension HqqFilter HqqShort HqqLocal HqqGaussian WeierstrassCurve Affine
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma d_le (f : Place p) : ‖f D₀‖ ≤ 1 := by
  by_contra! hh
  have h3 : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 3
  have h : ‖f D₀‖^2 ≤ ‖f D₀‖ := by
    rw [← norm_pow, ← map_pow, D₀_sq, map_add, map_ofNat]
    exact plus (h3.trans hh.le) le_rfl
  nlinarith

lemma d_unit (h25 : 25 < p) (f : Place p) : ‖f D₀‖ = 1 := by
  have he : f D₀ * (f.comp sigma) D₀ = -3 := by
    rw [RingHom.comp_apply, ← map_mul, product_D, map_neg, map_ofNat]
  have hp : p.Prime := Fact.out
  have h3 : ‖(3 : ℚ_[p])‖ = 1 := by
    have hc : Nat.Coprime p 3 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using (Padic.norm_natCast_eq_one_iff (p := p)).mpr hc
  refine le_antisymm (d_le f) ?_
  simpa only [← norm_mul, he, norm_neg, h3] using
    mul_le_of_le_one_right (norm_nonneg (f D₀)) (d_le (f.comp sigma))

lemma i_sq (f : Place p) : (f I)^2 = -1 := by rw [← map_pow,I_sq,map_neg,map_one]

instance localElliptic (f : Place p) : (C (f D₀)).IsElliptic :=
  smooth ((map_ne_zero_iff f f.injective).mpr D₀_ne) two_ne_zero

abbrev atPlace (f : Place p) : H →+ (C (f D₀)).Point := base D₀ f

lemma at_spin (f : Place p) (P : H) : atPlace f (J P) =
    spin (f D₀) (f I) (i_sq f) (atPlace f P) := cast_spin f I_sq (i_sq f) rfl P

lemma at_param (f : Place p) (P : H) : f (param P) = par (atPlace f P) := by
  cases P with
  | zero => exact map_zero f
  | some x y h =>
    obtain ⟨_,he⟩ := base_some f h
    rw [atPlace, he, par_some, param, t, t, map_div₀, map_neg]

lemma regular_pole {P : H} (h : ¬ IsOfFinAddOrder P) : pole P ≠ 0 := by
  obtain ⟨x,y,k,rfl,hx,_⟩ := affine_regular h
  exact inv_ne_zero hx

lemma recover_disk (f : Place p) {P : H} (hp : pole P ≠ 0) (hx : ‖f (pole P)‖ < 1) :
    Disk ‖par (atPlace f P)‖ (atPlace f P) ∧
    0 < ‖par (atPlace f P)‖ ∧ ‖par (atPlace f P)‖ < 1 := by
  cases P with
  | zero =>
    have h : pole 0 = 1 := by simp [pole]
    rw [← Point.zero_def,h,map_one,norm_one] at hx
    exact (lt_irrefl _ hx).elim
  | some x y h =>
    obtain ⟨k,hk⟩ := base_some f h
    have hx₀ : x ≠ 0 := by
      intro hz
      exact hp (show x⁻¹ = 0 by rw [hz, inv_zero])
    have hfx : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hx₀)
    change ‖f (x⁻¹)‖ < 1 at hx
    rw [map_inv₀,norm_inv,inv_lt_one₀ hfx] at hx
    obtain ⟨_,h₁,h₂,h₃⟩ := in_disk (d_le f) k hx
    rw [atPlace,hk,par_some]
    exact ⟨h₃,h₁,h₂⟩

section

variable (f : Place p) [(C (modp (f D₀))).IsElliptic]

abbrev reduce : H →+ (C (modp (f D₀))).Point :=
  (reduction (canon (d_le f))).comp (atPlace f)

lemma pole_of_zero {P : H} (hP : ¬IsOfFinAddOrder P) (he : reduce f P = 0) :
    ‖f (pole P)‖ < 1 := by
  obtain ⟨x,y,k,rfl,hx,_⟩ := affine_regular hP
  obtain ⟨k',he'⟩ := base_some f k
  change red (canon (d_le f)) (base D₀ f (.some x y k)) = 0 at he
  rw [he',red_iff] at he
  change ‖f (x⁻¹)‖ < 1
  rw [map_inv₀,norm_inv]
  exact inv_lt_one_of_one_lt₀ he

lemma i_residue (f : Place p) : Res (f I) (modp (f I)) :=
  canon (spin_norm (i_sq f)).le

lemma i_bar_sq (f : Place p) : (modp (f I))^2 = -1 :=
  ((i_residue f).pow 2).congr Res.one.neg (i_sq f)

lemma reduce_spin (P : H) : reduce f (J P) =
    spin _ _ (i_bar_sq f) (reduce f P) := by
  simp only [reduce,AddMonoidHom.comp_apply,at_spin]
  exact reduction_spin _ _ _ (i_residue f) _

end

end
end HqqGlobal

namespace HqqGlobal
noncomputable section

open HqqExtension HqqFilter HqqShort HqqLocal HqqGaussian HqqContact
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {q : ℚ}

def coefficient (f : Place p) (z : GaussianInt) : ℚ_[p] := (z.re : ℚ_[p]) + z.im*f I

lemma clear_den {s₀ s₁ : ℚ_[p]} (hs : 0 < ‖s₀‖) (hl : ‖s₁/s₀ - q‖ < 1) :
    ‖(q.den : ℚ_[p])*s₁ - (q.num : ℚ_[p])*s₀‖ < ‖s₀‖ := by
  have h : (q.den : ℚ_[p]) * (q : ℚ_[p]) = q.num := by
    rw [mul_comm]
    exact_mod_cast (congrArg (fun x : ℚ => (x : ℚ_[p])) (Rat.mul_den_eq_num q))
  have he : (q.den : ℚ_[p])*s₁ - (q.num : ℚ_[p])*s₀ =
      q.den*((s₁/s₀ - q)*s₀) := by
    rw [← h, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hs)]
    ring
  rw [he]
  exact unit_lt (IsUltrametricDist.norm_natCast_le_one _ _) (small_mul hl le_rfl hs)

lemma side (f : Place p) {U V Q : H} (α β : GaussianInt)
    (hu : U = action α Q) (hv : V = action β Q)
    (hun : pole U ≠ 0) (hvn : pole V ≠ 0)
    (hu' : ‖f (pole U)‖ < 1) (hv' : ‖f (pole V)‖ < 1)
    (hl : ‖f (param V / param U - q)‖ < 1) :
    ‖(q.num : ℚ_[p])*coefficient f α - (q.den : ℚ_[p])*coefficient f β‖ < 1 := by
  have he : action α V = action β U := by rw [hv,hu]; exact act_comm J (spin_sq _ I_sq) _ _ _
  have he' := congrArg (atPlace f) he
  simp only [action,act,map_add,map_zsmul,at_spin] at he'
  obtain ⟨hp,h₀,h₁⟩ := recover_disk f hun hu'
  obtain ⟨hq,h₂,h₃⟩ := recover_disk f hvn hv'
  rw [map_sub,map_div₀,map_ratCast,at_param,at_param] at hl
  exact HqqShort.compare (d_le f) (i_sq f) hp hq h₀ h₂ h₁ h₃ α.re α.im β.re β.im
    q.num q.den he' (clear_den h₀ hl)

lemma coeff_sum (f : Place p) (a b : GaussianInt) (n : ℤ)
    (he : a+b = (n : GaussianInt)) :
    coefficient f a + coefficient (f.comp sigma) b = n := by
  have h₁ := congrArg Zsqrtd.re he
  have h₂ := congrArg Zsqrtd.im he
  simp at h₁ h₂
  have hre : (a.re : ℚ_[p])+b.re = n := by exact_mod_cast h₁
  have him : (a.im : ℚ_[p])+b.im = 0 := by exact_mod_cast h₂
  simp only [coefficient,RingHom.comp_apply,sigma_I]
  linear_combination hre + f I * him

def regular (U₀ U₁ V₀ V₁ : H) : Prop :=
  pole U₀ ≠ 0 ∧ pole U₁ ≠ 0 ∧ pole V₀ ≠ 0 ∧ pole V₁ ≠ 0

theorem both_sides (f : Place p) (n : ℤ) (α β γ η : GaussianInt) {U₀ U₁ V₀ V₁ Q : H}
    (h₀ : α+γ=1) (h₁ : β+η=(n : GaussianInt))
    (hu₀ : U₀ = action α Q) (hu₁ : U₁ = action β Q)
    (hv₀ : V₀ = action γ Q) (hv₁ : V₁ = action η Q)
    (hr : regular U₀ U₁ V₀ V₁)
    (hx : ∀ j, ‖f (data q U₀ U₁ V₀ V₁ j)‖ < 1) :
    (p : ℤ) ∣ delta q n := by
  obtain ⟨hA,hB,hC,hD⟩ := hr
  have left := side (q := q) f α β hu₀ hu₁ hA hB (hx 0) (hx 1) (hx 4)
  have right := side (q := q) (f.comp sigma) γ η hv₀ hv₁ hC hD (hx 2) (hx 3) (hx 5)
  have e₀ := coeff_sum f α γ 1 (by simpa using h₀)
  have e₁ := coeff_sum f β η n h₁
  conv_rhs at e₀ => rw [Int.cast_one]
  apply Padic.norm_intCast_lt_one_iff.mp
  convert smaller left right using 2
  simp only [delta, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination -(q.num : ℚ_[p])*e₀ + (q.den : ℚ_[p])*e₁

lemma close_multiple (f : Place p) (P : H) (hp : pole P ≠ 0) (h : ‖f (pole P)‖ < 1) (n : ℤ) :
    ‖f (param (n • P) / param P - ((n:ℚ):L))‖ < 1 := by
  obtain ⟨he,h₀,h₁⟩ := recover_disk f hp h
  have hs := (linear_int (d_le f) h₀ h₁ he n).2
  rw [map_sub,map_div₀,at_param,at_param,map_zsmul,map_ratCast,Rat.cast_intCast,
    div_sub' (norm_pos_iff.mp h₀), norm_div, div_lt_one h₀, norm_sub_rev, mul_comm]
  exact hs

end
end HqqGlobal

namespace HqqGlobal
noncomputable section

open HqqExtension HqqFilter HqqShort HqqLocal HqqGaussian HqqSplit
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma two_ne (h25 : 25 < p) : (2 : ZMod p) ≠ 0 := by
  have hn := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn

lemma d_bar_ne (f : Place p) (h25 : 25 < p) : modp (f D₀) ≠ 0 :=
  (canon (d_le f)).unit_iff.mpr (d_unit h25 f)

lemma nonsquare_ratio (h25 : 25 < p) (hm : p % 156 = 17) (f : Place p) :
    ¬IsSquare (modp (f D₀) / modp ((f.comp sigma) D₀)) := by
  have hr : Res (p := p) 3 3 := by simpa using Res.nat (p := p) 3
  have he : modp (f D₀) * modp ((f.comp sigma) D₀) = -3 := by
    apply ((canon (d_le f)).mul (canon (d_le (f.comp sigma)))).congr hr.neg
    rw [RingHom.comp_apply, ← map_mul, product_D, map_neg, map_ofNat]
  intro h
  apply neg_three h25 hm
  rw [← he]
  convert h.mul (IsSquare.sq (modp ((f.comp sigma) D₀))) using 1
  have hv := d_bar_ne (f.comp sigma) h25
  field_simp

lemma reduce_action (f : Place p) [(C (modp (f D₀))).IsElliptic] (z : GaussianInt) (P : H) :
    reduce f (action z P) = act (spin _ _ (i_bar_sq f)) z (reduce f P) :=
  map_act J _ _ (reduce_spin f) _ _

/-- A single complementary pair of Gaussian integers works for every
nonzero multiple. Both reductions use the same root of -1. -/
theorem choose_coefficients (h25 : 25 < p) (hm : p % 156 = 17) (f : Place p)
    (Q : H) (hq : ¬IsOfFinAddOrder Q) (hd : ∃ T : H, T+T = Q) :
    ∃ α γ : GaussianInt, α ≠ 0 ∧ γ ≠ 0 ∧ α+γ = 1 ∧
      ∀ n : ℤ, n ≠ 0 →
        ‖f (pole (n • action α Q))‖ < 1 ∧ ‖(f.comp sigma) (pole (n • action γ Q))‖ < 1 := by
  let g : Place p := f.comp sigma
  let _ := smooth (d_bar_ne f h25) (two_ne h25)
  let _ := smooth (d_bar_ne g h25) (two_ne h25)
  obtain ⟨T, hT⟩ := hd
  obtain ⟨α,γ,hα,hγ,hs,hA,hB⟩ := HqqShort.select (two_ne h25) (i_bar_sq f)
    (d_bar_ne f h25) (d_bar_ne g h25) (nonsquare_ratio h25 hm f) (reduce f T) (reduce g T)
  have he : modp (g I) = modp (f I) := by simp only [g, RingHom.comp_apply, sigma_I]
  have hJ : spin (modp (g D₀)) (modp (g I)) (i_bar_sq g) =
      spin (modp (g D₀)) (modp (f I)) (i_bar_sq f) := by congr 1
  have h₁ : reduce f (action α Q) = 0 := by
    rwa [reduce_action, ← hT, map_add]
  have h₂ : reduce g (action γ Q) = 0 := by
    rwa [reduce_action, hJ, ← hT, map_add]
  refine ⟨α,γ,hα,hγ,hs,fun n hn => ?_⟩
  constructor
  · exact pole_of_zero f (multiply_infinite (action_infinite hq hα) hn)
      (by rw [map_zsmul,h₁]; exact zsmul_zero n)
  · exact pole_of_zero g (multiply_infinite (action_infinite hq hγ) hn)
      (by rw [map_zsmul,h₂]; exact zsmul_zero n)

end
end HqqGlobal

namespace HqqGlobal
noncomputable section

open HqqField HqqExtension HqqFilter HqqShort HqqGaussian HqqGate HqqContact
open scoped Classical

/-- A local test for a factor of the sextic, written entirely in field
operations and fixed group operations. The four auxiliary points need only
be multiplied by the single fixed integer m. -/
def Stage (τ : Test) (m : ℤ) (Q P : G) (q r : ℚ) : Prop :=
  ∃ A B C D : G,
    let U₀ := combine (m • A) (m • B)
    let U₁ := combine (m • C) (m • D)
    let V₀ := lift Q - U₀
    let V₁ := lift P - U₁
    regular U₀ U₁ V₀ V₁ ∧ accepts τ r (data q U₀ U₁ V₀ V₁)

def Generated (m : ℤ) (Q : G) : Prop :=
  ∀ P : G, (∃ U : G, m • U = P) ↔ ∃ n : ℤ, n • Q = P

variable {m n : ℤ} {Q P : G} {q r : ℚ} {p : ℕ}

lemma from_image (hg : Generated m Q) (A B : G) :
    ∃ α : GaussianInt, combine (m • A) (m • B) = action α (lift Q) := by
  obtain ⟨a,ha⟩ := (hg _).mp ⟨A,rfl⟩
  obtain ⟨b,hb⟩ := (hg _).mp ⟨B,rfl⟩
  exact ⟨⟨a,b⟩,by rw [← ha, ← hb, signed]⟩

lemma to_image (hg : Generated m Q) (z : GaussianInt) :
    ∃ A B : G, combine (m • A) (m • B) = action z (lift Q) := by
  obtain ⟨A,ha⟩ := (hg _).mpr ⟨z.re,rfl⟩
  obtain ⟨B,hb⟩ := (hg _).mpr ⟨z.im,rfl⟩
  exact ⟨A,B,by rw [ha,hb,combined]⟩

variable {τ : Test}

theorem sound (hsafe : Safe τ) (hg : Generated m Q) (h : Stage τ m Q (n • Q) q r)
    (hp : p.Prime) (h25 : 25 < p) (ho : Odd (padicValRat p r)) :
    (p:ℤ) ∣ delta q n := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,C,D,hr,ht⟩ := h
  obtain ⟨α,hα⟩ := from_image hg A B
  obtain ⟨β,hβ⟩ := from_image hg C D
  obtain ⟨f,hf⟩ := detect hsafe h25 ht ho
  refine both_sides f n α β (1-α) (n-β) (Q := lift Q) (q := q) (by abel) (by abel)
    hα hβ ?_ ?_ hr hf
  · rw [hα, action, act_sub, act_one]
  · rw [hβ, complement]

lemma choose_data (hg : Generated m Q) (α γ : GaussianInt) (he : α+γ = 1)
    (n : ℤ) (q r : ℚ) :
    let U := action α (lift Q)
    let V := action γ (lift Q)
    regular U (n • U) V (n • V) →
      accepts τ r (data q U (n • U) V (n • V)) → Stage τ m Q (n • Q) q r := by
  intro U V hr ha
  obtain ⟨A,B,h₀⟩ := to_image hg α
  have hs : U + V = lift Q := by
    dsimp only [U,V,action]
    rw [← act_add, he, act_one]
  have h₁ : combine (m • (n • A)) (m • (n • B)) = n • U := by
    rw [smul_comm m n A, smul_comm m n B]
    change _ = n • action α (lift Q)
    rw [← h₀]
    simp only [combine, map_zsmul, zsmul_add]
  have hv : lift Q - U = V := by rw [← hs,add_sub_cancel_left]
  have hv' : lift (n • Q) - n • U = n • V := by rw [map_zsmul, ← zsmul_sub, hv]
  refine ⟨A,B,n • A,n • B,?_⟩
  change combine _ _ = U at h₀
  dsimp only
  rwa [h₀,h₁,hv,hv',and_iff_right hr]

theorem complete {c : ℕ} (Hpt : Sufficient τ c) (hg : Generated m Q)
    (hq : ¬ IsOfFinAddOrder Q) (hd : ∃ T : G, T+T = Q)
    (hn : n ≠ 0) (hp : p.Prime) (h25 : 25 < p) (hbase : p % 156 = 17) (hm : p % 312 = c) :
    Stage τ m Q (n • Q) n (p : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ho : Odd (padicValRat p (p:ℚ)) := by
    rw [padicValRat.self hp.one_lt]
    exact odd_one
  obtain ⟨f⟩ := exists_place h25 (HqqSplit.split_prime hp h25 hbase) ho
  obtain ⟨T,hT⟩ := hd
  have hd' : ∃ T : H, T+T = lift Q := ⟨lift T,by rw [← map_add,hT]⟩
  obtain ⟨α,γ,hα,hγ,he,hall⟩ := choose_coefficients h25 hbase f _ (lift_infinite hq) hd'
  have hu := action_infinite (lift_infinite hq) hα
  have hv := action_infinite (lift_infinite hq) hγ
  have hu₀ := regular_pole hu
  have hv₀ := regular_pole hv
  obtain ⟨hu₁,hv₁⟩ := hall n hn
  have hall₀ := hall 1 one_ne_zero
  rw [one_smul, one_smul] at hall₀
  apply choose_data hg α γ he
  · exact ⟨hu₀, regular_pole (multiply_infinite hu hn), hv₀, regular_pole (multiply_infinite hv hn)⟩
  apply accept_prime Hpt h25 hbase hm f
  intro j
  fin_cases j
  · exact hall₀.1
  · exact hu₁
  · exact hall₀.2
  · exact hv₁
  · exact close_multiple f _ hu₀ hall₀.1 n
  · exact close_multiple (f.comp sigma) _ hv₀ hall₀.2 n

end
end HqqGlobal
