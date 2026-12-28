import Mathlib

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}

open Real

lemma root_step (i : ℕ) :
    1/√((i:ℝ)+1) ≤ 2*(√((i:ℝ)+1)-√i) := by
  have h1 := sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
  have h2 := sq_sqrt (Nat.cast_nonneg (α:=ℝ) i)
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (√((i:ℝ)+1)-√i)]

lemma root_sum (n : ℕ) :
    (∑ j ∈ range n, 1/√((j:ℝ)+1)) ≤ 2*√n := by
  apply le_trans (sum_le_sum fun i _ => root_step i)
  rw [←mul_sum]
  have h := sum_range_sub (fun j => √(j:ℝ)) n
  push_cast at h;rw [h];simp

def R (n : ℕ) := √((n:ℝ)+1)
lemma rp (i : ℕ) : 0 < R i := by unfold R;positivity
lemma rs (i : ℕ) : R i ^2 = i+1 := sq_sqrt (by positivity)

lemma inv_step (i : ℕ) :
    1/(R i)^3 ≤ 4*(1/R i - 1/R (i+1)) := by
  have h1 := rp i
  have h2 := rp (i+1)
  have h3 := rs (i+1)
  push_cast at h3
  have h4 := rs i
  have he : (R (i+1) - R i)*(R (i+1) + R i)=1 := by linarith
  have hh : R (i+1)*(R (i+1)+R i) ≤ 4*(R i)^2 := by
    linarith [sq_nonneg (R (i+1)-R i),Nat.cast_nonneg (α:=ℝ) i]
  have hd : 0 ≤ R (i+1)-R i := sub_nonneg.mpr (by unfold R;gcongr;omega)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh hd,congrArg (fun z => R (i+1)*z) he]

lemma inv_sum (h : i ≤ n) :
    (∑ j ∈ Ico i n, 1/(R j)^3) ≤ 4/R i := by
  apply le_trans (sum_le_sum fun j _ => inv_step j)
  rw [←mul_sum,sum_Ico_eq_sub _ h]
  have he : ∀ l, (∑ j ∈ range l, (1/R j - 1/R (j+1))) = -1/R l - -1/R 0 := by
    intro l
    rw [←sum_range_sub (fun j => -1/R j)]
    apply sum_congr rfl;intro j _;ring
  rw [he,he]
  have hp := rp n
  simp only [div_eq_mul_inv];linarith [inv_pos.mpr hp]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}

def B (i j : ℕ) := (1/R j)/((i:ℝ)+j+1)
lemma row (h : i < n) : (∑ j ∈ range n, B i j) ≤ 6/R i := by
  rw [←sum_range_add_sum_Ico _ h.le]
  have hp := rp i
  have h1 : (∑ j ∈ range i, B i j) ≤ 2/R i := by
    calc
      _ ≤ ∑ j ∈ range i, (1/R j)/(R i)^2 := by
        apply sum_le_sum;intro j _
        have hj := rp j
        rw [B,rs];gcongr;linarith [Nat.cast_nonneg (α:=ℝ) j]
      _ ≤ 2*R i/(R i)^2 := by
        rw [←sum_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine (root_sum i).trans ?_
        unfold R;gcongr;linarith
      _ = _ := by field_simp
  have h2 : (∑ j ∈ Ico i n, B i j) ≤ 4/R i := by
    apply le_trans _ (inv_sum h.le)
    apply sum_le_sum;intro j _
    rw [B,pow_succ',div_mul_eq_div_div,rs]
    have hj := rp j
    gcongr;linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact (add_le_add h1 h2).trans_eq (by ring)

def penalty (i j : ℕ) (a : ℝ) := a^2*R i*B i j/2
lemma pen_sum (h : i < n) (a : ℝ) :
    (∑ j ∈ range n, penalty i j a) ≤ 3*a^2 := by
  have hp := rp i
  unfold penalty;rw [←sum_div,←mul_sum]
  calc
    _ ≤ a^2*R i*(6/R i)/2 := by gcongr;exact row h
    _ = _ := by field_simp;ring

lemma hilbert (n : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i*g j/((i:ℝ)+j+1)) ≤
      3*(∑ i ∈ range n, f i ^2)+3*(∑ j ∈ range n, g j ^2) := by
  apply le_trans (b:=∑ i ∈ range n, ∑ j ∈ range n,
    (penalty i j (f i) + penalty j i (g j)))
  · apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    have hi := rp i
    have hj := rp j
    unfold penalty B
    rw [add_comm (j:ℝ) (i:ℝ)]
    field_simp
    linarith [sq_nonneg (f i*R i - g j*R j)]
  simp only [sum_add_distrib,mul_sum]
  apply add_le_add
  · exact sum_le_sum fun i hi => pen_sum (mem_range.mp hi) _
  rw [sum_comm]
  exact sum_le_sum fun i hi => pen_sum (mem_range.mp hi) _
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

def cv (f g : ZMod M → ℂ) (x : ZMod M) := ∑ i, f (x-i)*g i
def one (M : ℕ) [NeZero M] (x : ZMod M) : ℂ := if x=0 then 1 else 0
def sn (f : ZMod M → ℂ) := ∑ x, ‖f x‖^2
def den (α : ℂ) (f : ZMod M → ℂ) (x : ZMod M) := f x - conj α*f (x-1)
def num (α : ℂ) (f : ZMod M → ℂ) (x : ZMod M) := f (x-1) - α*f x
def rev (f : ZMod M → ℂ) (x : ZMod M) := f (-x)
def iso (f : ZMod M → ℂ) := ∀ g, sn (cv f g) = sn g

lemma cv_comm (f g : ZMod M → ℂ) : cv f g = cv g f := by
  ext x : 1
  apply sum_bij' (fun i _ => x-i) (fun i _ => x-i)
  · simp
  · simp
  · simp
  · simp
  intro i _;rw [sub_sub_cancel,mul_comm]

lemma cv_one (f : ZMod M → ℂ) : cv (one M) f = f := by
  rw [cv_comm]
  funext x
  simp [cv,one]

lemma cv_assoc (f g F : ZMod M → ℂ) : cv (cv f g) F = cv f (cv g F) := by
  funext x
  simp only [cv,sum_mul,mul_sum]
  conv => rhs;rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_bij' (fun j _ => j+i) (fun j _ => j-i)
  · simp
  · simp
  · simp
  · simp
  intro j _
  rw [add_sub_cancel_right,sub_sub,add_comm i j,mul_assoc]

lemma cv_den (α : ℂ) (f g : ZMod M → ℂ) : cv (den α f) g = den α (cv f g) := by
  funext x
  simp only [den,cv,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  congr 1;apply sum_congr rfl;intro i _;rw [sub_right_comm]

lemma cv_num (α : ℂ) (f g : ZMod M → ℂ) : cv (num α f) g = num α (cv f g) := by
  funext x
  simp only [num,cv,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  congr 1;apply sum_congr rfl;intro i _;rw [sub_right_comm]

lemma cv_rev (f g : ZMod M → ℂ) : cv (rev f) (rev g) = rev (cv f g) := by
  funext x
  apply sum_bij' (fun i _ => -i) (fun i _ => -i)
  all_goals simp [rev,sub_eq_add_neg,add_comm]

lemma sn_rev (f : ZMod M → ℂ) : sn (rev f) = sn f :=
  Equiv.sum_comp (Equiv.neg (ZMod M)) (fun i => ‖f i‖^2)

lemma iso_rev (hf : iso f) : iso (rev f) := by
  intro g
  have hg : rev (rev g)=g := by ext; simp [rev]
  rw [←sn_rev g,←hf (rev g),←sn_rev (cv f (rev g)),←cv_rev,hg]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

def invD (M : ℕ) [NeZero M] (α : ℂ) (x : ZMod M) :=
  (conj α)^x.val/(1-(conj α)^M)
def T (M : ℕ) [NeZero M] (α : ℂ) := num α (invD M α)

lemma den_ne (M : ℕ) [NeZero M] (ha : ‖α‖ < 1) : 1-(conj α)^M ≠ 0 := by
  intro h
  have ht := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_pow,Complex.norm_conj] at ht
  exact (pow_lt_one₀ (norm_nonneg _) ha (NeZero.ne M)).ne ht.symm

lemma val_step {x : ZMod M} (hx : x ≠ 0) : (x-1).val+1=x.val := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (ZMod.val_injective _ (by rw [h,ZMod.val_zero])))
  have he : (↑(x.val-1):ZMod M) = x-1 := by rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_zmod_val]
  rw [←he,ZMod.val_natCast_of_lt (by have h := x.val_lt;omega)]
  omega

lemma invD_den (M : ℕ) [NeZero M] (ha : ‖α‖ < 1) : den α (invD M α) = one M := by
  funext x;unfold den invD one
  split_ifs with hx
  · subst x
    have hp := NeZero.pos M
    have he : ((M-1:ℕ):ZMod M) = 0-1 := by rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_self]
    rw [ZMod.val_zero,←he,ZMod.val_natCast_of_lt (by omega),←mul_div_assoc,←pow_succ',
      Nat.sub_add_cancel hp,←sub_div,pow_zero,div_self (den_ne M ha)]
  rw [←mul_div_assoc,←pow_succ',val_step hx,sub_self]

lemma sn_den (α : ℂ) (f : ZMod M → ℂ) : sn (num α f) = sn (den α f) := by
  have h1 : ∀ x y : ℂ, ‖y-α*x‖^2 - ‖x-conj α*y‖^2 =
      (1-‖α‖^2)*(‖y‖^2-‖x‖^2) := by
    intro x y
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  apply sub_eq_zero.mp
  unfold sn num den
  rw [←sum_sub_distrib]
  simp_rw [h1]
  have he : (∑ x, ‖f (x-1)‖^2) = ∑ x, ‖f x‖^2 :=
    Equiv.sum_comp (Equiv.subRight 1) (fun x => ‖f x‖^2)
  rw [←mul_sum,sum_sub_distrib,he,sub_self,mul_zero]

lemma denK (ha : ‖α‖ < 1) (f : ZMod M → ℂ) : cv (invD M α) (den α f) = f := by
  rw [cv_comm,cv_den,cv_comm f,←cv_den,invD_den M ha,cv_one]

lemma T_iso (M : ℕ) [NeZero M] (ha : ‖α‖ < 1) : iso (T M α) := by
  intro f
  rw [T,cv_num,sn_den,←cv_den,invD_den M ha,cv_one]

lemma T_eq (ha : ‖α‖ < 1) (h : den α g = num α f) : cv (T M α) f = g := by
  rw [T,cv_num,cv_comm,←cv_num,←h,cv_comm,denK ha]

lemma rev_eq (ha : ‖α‖ < 1) (h : num α g = den α f) :
    cv (rev (T M (conj α))) f = g := by
  have hr : den (conj α) (rev g) = num (conj α) (rev f) := by
    funext x
    have he := congrFun h (1-x)
    unfold den num rev
    unfold den num at he
    rw [starRingEnd_self_apply,neg_sub,←show 1-x-1 = -x by abel]
    exact he
  have he := congrArg rev (T_eq (α:=conj α) (by rwa [Complex.norm_conj]) hr)
  rw [←cv_rev] at he
  simpa [show ∀ F : ZMod M → ℂ, rev (rev F) = F by intro F;funext i;simp [rev]] using he
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

inductive Low (M : ℕ) [NeZero M] : ℕ → (ZMod M → ZMod M → ℂ) → Prop where
  | zero : Low M 0 (fun _ _ => 0)
  | basic (f g : ZMod M → ℂ) (hf : sn f ≤ 1) (hg : sn g ≤ 1) :
      Low M 1 (fun i j => f i * g j)
  | plus {k l : ℕ} {A B : ZMod M → ZMod M → ℂ} (ha : Low M k A) (hb : Low M l B) :
      Low M (k+l) (fun i j => A i j + B i j)

variable {D : ZMod M → ZMod M → ℂ}
lemma Low.left (hd : Low M k D) (hf : iso f) :
    Low M k (fun i j => ∑ z, f (i-z)*D z j) := by
  induction hd with
  | zero => simp only [mul_zero,sum_const_zero];exact Low.zero
  | basic g G hg hG =>
    simpa only [cv,sum_mul,mul_assoc] using Low.basic (cv f g) G (by rw [hf];exact hg) hG
  | plus _ _ ha hb => simp only [mul_add,sum_add_distrib];exact ha.plus hb

lemma Low.right (hd : Low M k D) (hf : iso f) :
    Low M k (fun i j => ∑ z, f (j-z)*D i z) := by
  induction hd with
  | zero => simp only [mul_zero,sum_const_zero];exact Low.zero
  | basic g G hg hG =>
    simpa only [cv,mul_sum,mul_left_comm (g _)] using Low.basic g (cv f G) hg (by rw [hf];exact hG)
  | plus _ _ ha hb => simp only [mul_add,sum_add_distrib];exact ha.plus hb

lemma sn_equiv (f : ZMod M → ℂ) (e : Equiv.Perm (ZMod M)) :
    sn (fun x => f (e x)) = sn f := Equiv.sum_comp e (fun x => ‖f x‖^2)

lemma sn_sign (f : ZMod M → ℂ) : sn (fun x => -f x) = sn f := by simp [sn]

lemma Low.twist (hd : Low M k D) (e : Equiv.Perm (ZMod M)) :
    Low M k (fun i j => -D (e i) (e j)) := by
  induction hd with
  | zero => simp only [neg_zero];exact Low.zero
  | basic g G hg hG =>
    simp_rw [←neg_mul]
    exact Low.basic (fun i => -g (e i)) (fun j => G (e j))
      ((sn_sign (fun i => g (e i))).trans (sn_equiv g e) |>.le.trans hg)
      ((sn_equiv G e).le.trans hG)
  | plus _ _ ha hb => simp only [neg_add];exact ha.plus hb

def opp (M : ℕ) [NeZero M] : Equiv.Perm (ZMod M) :=
  ⟨fun i => -1-i,fun i => -1-i,fun i => by simp,fun i => by simp⟩

def χ (h : ℕ) (i : ZMod M) : ℂ := if i.val < h then 1 else 0
def Hk (h : ℕ) (f : ZMod M → ℂ) (i j : ZMod M) :=
  (χ h i+χ h j-1)*f (i+j+1)

lemma val_opp (i : ZMod M) : (opp M i).val = M-1-i.val := by
  have hi := i.val_lt
  change (-1-i).val = _
  have he : ((M-1-i.val:ℕ):ZMod M) = -1-i := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,
      ZMod.natCast_zmod_val,zero_sub]
  rw [←he,ZMod.val_natCast_of_lt (by omega)]

lemma opp_χ (hh : M=2*h) (i : ZMod M) : χ h (opp M i)=1-χ h i := by
  have hi := i.val_lt
  unfold χ;rw [val_opp]
  split_ifs <;> first | omega | ring
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

lemma low_rev (hh : M=2*h) (hf : Low M k (Hk h f)) : Low M k (Hk h (rev f)) := by
  have he : Hk h (rev f) = fun i j => -Hk h f (opp M i) (opp M j) := by
    funext i j
    rw [Hk,Hk,opp_χ hh,opp_χ hh,rev]
    rw [show opp M i+opp M j+1 = -(i+j+1) by change -1-i+(-1-j)+1= _;abel]
    ring
  rw [he];exact hf.twist _

lemma low_one (hh : M=2*h) : Low M 0 (Hk h (one M)) := by
  have he : Hk h (one M) = fun _ _ => 0 := by
    funext i j;unfold Hk one;split_ifs with hi
    · have h1 : j = opp M i := by
        change j = -1-i
        apply eq_sub_iff_add_eq.mpr
        rw [add_comm];exact eq_neg_of_add_eq_zero_left hi
      rw [h1,opp_χ hh];ring
    ring
  rw [he];exact Low.zero

lemma low_cv (hh : M=2*h) (hf : iso f) (hg : iso g)
    (h1 : Low M k (Hk h f)) (h2 : Low M l (Hk h g)) :
    Low M (k+l) (Hk h (cv f g)) := by
  have he : Hk h (cv f g) = fun i j =>
      (∑ z, g (j-z)*Hk h f i z) + (∑ z, f (i-z)*Hk h g z j) := by
    funext i j
    have ht : (∑ z, g (j-z)*Hk h f i z) = ∑ z, g (j-opp M z)*Hk h f i (opp M z) :=
      (Equiv.sum_comp (opp M) (fun z => g (j-z)*Hk h f i z)).symm
    rw [ht,←sum_add_distrib,Hk,cv,mul_sum]
    symm
    apply sum_bij' (fun z _ => z+j+1) (fun z _ => z-1-j)
    all_goals simp only [mem_univ,forall_const,add_sub_cancel_right,sub_add_cancel]
    intro z
    rw [Hk,Hk,opp_χ hh,
      show j-opp M z=z+j+1 by change j-(-1-z)=_;abel,
      show i+opp M z+1=i-z by change i+(-1-z)+1=_;abel,
      show i+j+1-(z+j+1)=i-z by abel]
    ring
  rw [he]
  exact (h1.right hg).plus (h2.left hf)

lemma iso_cv (hf : iso f) (hg : iso g) : iso (cv f g) := by
  intro F
  rw [cv_assoc,hf,hg]

lemma iso_one (M : ℕ) [NeZero M] : iso (one M) := by
  intro F
  rw [cv_one]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

lemma cyc_sum {U : Type} [AddCommMonoid U] (f : ZMod M → U) :
    (∑ i, f i) = ∑ j ∈ range M, f j := by
  apply sum_bij' (fun (x : ZMod M) _ => (x.val:ℕ)) (fun (i : ℕ) _ => (i:ZMod M))
  · intro x _;exact mem_range.mpr x.val_lt
  · simp
  · simp
  · intro i hi;exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  intro i _;simp

def leg (h : ℕ) (α β : ℂ) (i : ZMod M) :=
  if i.val < h then β*(conj α)^i.val else 0
def gain (M : ℕ) (α : ℂ) := (1-α*conj α)/(1-(conj α)^M)

lemma leg_bound (hh : M=2*h) (ha : ‖α‖ < 1) (hb : β^2=gain M α) :
    sn (leg (M:=M) h α β) ≤ 1 := by
  have he : sn (leg (M:=M) h α β) = ‖β‖^2 * ∑ i ∈ range h, (‖α‖^2)^i := by
    rw [sn,cyc_sum,←sum_range_add_sum_Ico _ (by omega : h ≤ M)]
    have hh' : (∑ i ∈ Ico h M, ‖leg h α β (i:ZMod M)‖^2) = 0 := by
      apply sum_eq_zero;intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      simp [leg,ZMod.val_natCast_of_lt h2,not_lt.mpr h1]
    rw [hh',add_zero,mul_sum]
    apply sum_congr rfl;intro i hi
    rw [mem_range] at hi
    rw [leg,ZMod.val_natCast_of_lt (by omega),ite_eq_left hi,norm_mul,norm_pow,
      Complex.norm_conj,mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
  rw [he,←norm_pow,hb,gain,norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr (den_ne M ha)),
    one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [norm_nonneg α] : 0 ≤ 1-‖α‖^2),
    mul_comm,geom_sum_mul_neg,←pow_mul,←hh]
  simpa only [Complex.ofReal_one,norm_one,norm_pow,Complex.norm_conj] using norm_sub_norm_le (1:ℂ) ((conj α)^M)

lemma T_coeff {x : ZMod M} (hx : x ≠ 0) :
    T M α x = gain M α*(conj α)^(x.val-1) := by
  unfold T num gain invD
  rw [←val_step hx,pow_succ, Nat.add_sub_cancel];ring

lemma low_block (hh : M=2*h) (hb : β^2=gain M α) (i j : ZMod M) (hi : i.val<h) (hj : j.val<h) :
    Hk h (T M α) i j = leg h α β i * leg h α β j := by
  have hv : (i+j+1).val=i.val+j.val+1 := by
    have he : (↑(i.val+j.val+1):ZMod M)=i+j+1 := by push_cast;simp
    rw [←he,ZMod.val_natCast_of_lt (by omega)]
  have hn : i+j+1 ≠ 0 := by intro h0;rw [h0,ZMod.val_zero] at hv;omega
  unfold Hk χ leg
  simp only [ite_eq_left hi,ite_eq_left hj,T_coeff hn,hv,Nat.add_sub_cancel,pow_add,←hb]
  ring
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

lemma shift_val (hh : M=2*h) (i : ZMod M) :
    (i+h).val < h ↔ ¬i.val<h := by
  have hi := i.val_lt
  by_cases h1 : i.val < h
  · have he : i+h=↑(i.val+h) := by push_cast;rw [ZMod.natCast_zmod_val]
    rw [he,ZMod.val_natCast_of_lt (by omega)]
    omega
  have he : i+h = ↑(i.val-h) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val]
    have hz : (h:ZMod M)+h = 0 := by rw [←Nat.cast_add,show h+h=M by omega,ZMod.natCast_self]
    linear_combination hz
  rw [he,ZMod.val_natCast_of_lt (by omega)]
  omega

lemma high_block (hh : M=2*h) (f : ZMod M → ℂ) (i j : ZMod M) :
    Hk h f (i+h) (j+h) = -Hk h f i j := by
  have hz : (h:ZMod M)+h = 0 := by rw [←Nat.cast_add,show h+h=M by omega,ZMod.natCast_self]
  unfold Hk
  rw [show i+h+(j+h)+1=i+j+1 by linear_combination hz]
  simp only [χ,shift_val hh]
  split_ifs <;> ring

lemma low_T (hh : M=2*h) (ha : ‖α‖ < 1) : Low M 2 (Hk h (T M α)) := by
  obtain ⟨β,hb⟩ := IsAlgClosed.exists_pow_nat_eq (gain M α) (by decide : 0 < 2)
  let f := leg (M:=M) h α β
  let g := fun i : ZMod M => f (i+h)
  have hf : sn f ≤ 1 := leg_bound hh ha hb
  have hg : sn g ≤ 1 := (sn_equiv f (Equiv.addRight h)).le.trans hf
  have he : Hk h (T M α) = fun i j => f i*f j + -(g i)*(g j) := by
    funext i j
    have hf' : ∀ i : ZMod M, ¬i.val<h → f i=0 := fun i hi => ite_eq_right hi
    have hg' : ∀ i : ZMod M, i.val<h → g i=0 :=
      fun i hi => hf' _ (fun hx => (shift_val hh i).mp hx hi)
    by_cases hi : i.val<h
    · rw [hg' i hi,neg_zero,zero_mul,add_zero]
      by_cases hj : j.val<h
      · exact low_block hh hb i j hi hj
      simp [Hk,χ,hi,hj,hf' j hj]
    rw [hf' i hi,zero_mul,zero_add]
    by_cases hj : j.val<h
    · simp [Hk,χ,hi,hj,hg' j hj]
    rw [←neg_neg (Hk _ _ _ _),←high_block hh,
      low_block hh hb _ _ ((shift_val hh i).mpr hi) ((shift_val hh j).mpr hj),neg_mul]
  rw [he]
  exact (Low.basic f f hf hf).plus (Low.basic (fun i => -g i) g ((sn_sign g).le.trans hg) hg)
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

lemma half_sn (hh : M=2*h) (f : ZMod M → ℂ) :
    (∑ i ∈ range h, ‖f i‖^2) ≤ sn f := by
  rw [sn,cyc_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)

lemma low_bound (hh : M=2*h) {D : ZMod M → ZMod M → ℂ} (hd : Low M k D) :
    (∑ i ∈ range h, ∑ j ∈ range h, ‖D i j‖/((i:ℝ)+j+1)) ≤ 6*k := by
  induction hd with
  | zero => simp
  | basic f g hf hg =>
    simp only [norm_mul]
    have hl := hilbert h (fun i => ‖f i‖) (fun j => ‖g j‖)
    push_cast;linarith [half_sn hh f,half_sn hh g]
  | plus _ _ h1 h2 =>
    push_cast
    apply le_trans _ ((add_le_add h1 h2).trans_eq (by ring))
    rw [←sum_add_distrib]
    apply sum_le_sum;intro i _
    rw [←sum_add_distrib]
    apply sum_le_sum;intro j _
    rw [←add_div];exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

def cost (f : ZMod M → ℂ) (i : ℕ) := ‖f (i+1)‖/((i:ℝ)+1)
omit [NeZero M] in
lemma bill (h : ℕ) (f : ZMod M → ℂ) :
    (∑ i ∈ range h, ‖f (i+1)‖) = ∑ i ∈ range h, ∑ j ∈ Ico i h, cost f j := by
  have he : ∀ i, i<h → (∑ j ∈ Ico i h, cost f j) =
      ∑ j ∈ range h, if i ≤ j then cost f j else 0 := by
    intro i _
    rw [←sum_filter]
    congr 1
    ext; simp only [mem_filter,mem_Ico,mem_range];omega
  rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi)),sum_comm]
  apply sum_congr rfl;intro i hi
  have hs : (range h).filter (fun j => j ≤ i) = range (i+1) := by
    rw [mem_range] at hi
    ext;simp only [mem_filter,mem_range];omega
  rw [←sum_filter,hs,sum_const,card_range,nsmul_eq_mul,cost]
  push_cast;field_simp

lemma low_mass (hh : M=2*h) (hf : Low M k (Hk h f)) :
    (∑ i ∈ range h, ‖f (i+1)‖) ≤ 6*k := by
  rw [bill]
  apply le_trans _ (low_bound hh hf)
  apply sum_le_sum;intro i hi
  rw [sum_Ico_eq_sum_range]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le h i)) (fun _ _ _ => by positivity))
  apply sum_le_sum;intro j hj
  rw [mem_range] at hi hj
  simp only [cost,Nat.cast_add,Hk,χ,ZMod.val_natCast_of_lt (show i<M by omega),
    ZMod.val_natCast_of_lt (show j<M by omega),ite_eq_left hi,ite_eq_left (show j<h by omega),
    show (1:ℂ)+1-1=1 by norm_num,one_mul,le_refl]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}

lemma mass (hh : M=2*h) (hf : iso f) (ha : Low M k (Hk h f)) :
    (∑ i, ‖f i‖) ≤ 1+12*k := by
  have hs : sn f = 1 := by
    have h1 := hf (one M)
    rw [cv_comm,cv_one] at h1
    rw [h1,sn,sum_eq_single (0:ZMod M)] <;> simp [one]
  have h0 : ‖f 0‖ ≤ 1 := by
    have hu : ‖f 0‖^2 ≤ sn f :=
      single_le_sum (f:=fun i => ‖f i‖^2) (fun _ _ => by positivity) (mem_univ _)
    nlinarith
  have h1 : (∑ i ∈ range h, ‖f i‖) ≤ 1+6*k := by
    have ht := sum_range_succ' (fun i : ℕ => ‖f i‖) h
    rw [sum_range_succ] at ht
    push_cast at ht
    linarith [low_mass hh ha,norm_nonneg (f h)]
  have h2 : (∑ i ∈ range h, ‖f ((h+i:ℕ):ZMod M)‖) ≤ 6*k := by
    rw [←sum_range_reflect]
    apply le_trans _ (low_mass hh (low_rev hh ha))
    apply sum_le_sum;intro i hi
    rw [mem_range] at hi
    have he : (((h+(h-1-i):ℕ):ZMod M)) = -((i:ZMod M)+1) := by
      rw [eq_neg_iff_add_eq_zero,←Nat.cast_one (R:=ZMod M),←Nat.cast_add,←Nat.cast_add,
        show h+(h-1-i)+(i+1)=M by omega,ZMod.natCast_self]
    rw [he,rev]
  rw [cyc_sum,show range M=range (h+h) by rw [hh,two_mul]]
  rw [sum_range_add]
  linarith

lemma cv_bound (hh : M=2*h) (hf : iso f) (ha : Low M k (Hk h f))
    (hg : ∀ i, ‖g i‖ ≤ a) (x : ZMod M) :
    ‖cv f g x‖ ≤ (1+12*k)*a := by
  rw [cv_comm,cv]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i, a*‖f i‖ := sum_le_sum fun i _ => by
      rw [norm_mul];exact mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_right (mass hh hf ha) ((norm_nonneg _).trans (hg 0))
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}
open Polynomial

def tri (N t : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ Icc 1 N, a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def peak (N : ℕ) (a : ℕ → ℝ) :=
  (range (2*N+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (fun t => |tri N t a|)
def gen (N : ℕ) (a : ℕ → ℝ) (z : ℂ) := ∑ i ∈ Icc 1 N, (a i:ℂ)*z^i
def step (f g : ℂ → ℂ) := ∃ α : ℂ, ‖α‖ < 1 ∧
  ∀ z : ℂ, (z-α)*g z=(1-star α*z)*f z
def reach (k N : ℕ) (a b : ℕ → ℝ) :=
  1 ≤ N ∧ (∑ i ∈ Icc 1 N, a i)=0 ∧ (∑ i ∈ Icc 1 N, b i)=0 ∧ 0 < peak N a ∧
  ∃ l : ℕ, l ≤ k ∧ ∃ f : ℕ → ℂ → ℂ, ∃ w : ℂ, ‖w‖=1 ∧
  f 0=gen N a ∧ (∀ z, f l z=w*gen N b z) ∧
  (∀ j ≤ l, ∃ v : ℕ → ℂ, ∀ z : ℂ, f j z=∑ i ∈ Icc 1 N, v i*z^i) ∧
  (∀ j < l, step (f j) (f (j+1)) ∨ step (f (j+1)) (f j))

variable {K : Type} [CommRing K] {P Q : Polynomial K}
def poly (N : ℕ) (v : ℕ → K) := ∑ i ∈ Icc 1 N, C (v i) * X^i
def acc (P : Polynomial K) (n : ℕ) := ∑ i ∈ range (n+1), P.coeff i

lemma poly_eval (N : ℕ) (v : ℕ → K) (z : K) : (poly N v).eval z =
    ∑ i ∈ Icc 1 N, v i*z^i := by simp [poly,eval_finsetSum]

lemma acc_end (hp : P.natDegree ≤ n) : acc P n = P.eval 1 := by
  rw [acc,eval_eq_sum_range]
  simp only [one_pow,mul_one]
  symm;apply sum_subset (range_mono (by omega))
  intro i hi hi'
  rw [mem_range] at hi'
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma acc_X (P : Polynomial K) (n : ℕ) : acc (X*P) (n+1) = acc P n := by
  rw [acc,sum_range_succ']
  simp [coeff_X_mul,acc]
lemma acc_shift (P : Polynomial K) (i n : ℕ) :
    acc (X^i*P) n = if i ≤ n then acc P (n-i) else 0 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    cases n with
    | zero => simp [acc]
    | succ n => rw [acc_X,ih];simp

lemma acc_scale (P : Polynomial K) (a : K) (n : ℕ) :
    acc (C a*P) n = a*acc P n := by simp [acc,mul_sum,coeff_C_mul]
lemma acc_sub (P Q : Polynomial K) (n : ℕ) :
    acc (P-Q) n = acc P n - acc Q n := by simp [acc,sum_sub_distrib]
lemma acc_sum {ι : Type} (T : Finset ι) (f : ι → Polynomial K) (n : ℕ) :
    acc (∑ i ∈ T, f i) n = ∑ i ∈ T, acc (f i) n := by
  unfold acc;simp only [finsetSum_coeff];rw [sum_comm]

lemma acc_poly (N : ℕ) (v : ℕ → K) (n : ℕ) :
    acc (poly N v) n = ∑ i ∈ Icc 1 (min N n), v i := by
  have he : Icc 1 (min N n) = (Icc 1 N).filter (fun i => i ≤ n) := by
    ext;simp only [mem_Icc,mem_filter];omega
  rw [poly,acc_sum,he,sum_filter]
  apply sum_congr rfl;intro i _
  rw [←mul_one (X^i),acc_scale,acc_shift]
  rw [acc_end (by simp)];split_ifs <;> simp

lemma acc_square (N : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    acc ((poly N v)^2) n = tri N n v := by
  rw [sq]
  nth_rw 1 [poly]
  rw [sum_mul,acc_sum,tri]
  apply sum_congr rfl;intro i _
  rw [mul_assoc,acc_scale,acc_shift,acc_poly]
  split_ifs with hi
  · rfl
  rw [Nat.sub_eq_zero_of_le (by omega)]
  simp
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}
open Polynomial
variable {P Q : Polynomial ℂ}

lemma deg_poly {K : Type} [CommRing K] [Nontrivial K] (N : ℕ) (v : ℕ → K) :
    (poly N v).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le;intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow i).le.trans (mem_Icc.mp hi).2)
def liftP (P : Polynomial ℝ) := P.map (algebraMap ℝ ℂ)
lemma lift_square (P : Polynomial ℝ) (n : ℕ) :
    acc ((liftP P)^2) n = Complex.ofReal (acc (P^2) n) := by
  rw [liftP,←Polynomial.map_pow,acc,acc]
  simp only [coeff_map,Complex.ofReal_sum];rfl
lemma lift_poly (N : ℕ) (v : ℕ → ℝ) :
    liftP (poly N v) = poly N (fun i => (v i:ℂ)) := by
  apply Polynomial.funext;intro z
  simp [liftP,poly,Polynomial.map_sum,eval_finsetSum]

lemma tri_le (h : n ≤ 2*N) (a : ℕ → ℝ) : |tri N n a| ≤ peak N a :=
  le_sup' (fun t => |tri N t a|) (mem_range.mpr (by omega : n < 2*N+1))

lemma tri_le_all (N n : ℕ) (a : ℕ → ℝ) : |tri N n a| ≤ peak N a := by
  rcases le_total n (2*N) with h|h
  · exact tri_le h a
  have hh : tri N n a = tri N (2*N) a := by
    have hd := deg_poly N a
    have hl := natDegree_mul_le (p:=poly N a) (q:=poly N a)
    rw [←acc_square,←acc_square,sq,acc_end (by omega),acc_end (by omega)]
  rw [hh];exact tri_le le_rfl _

def deck (M : ℕ) [NeZero M] (P : Polynomial ℂ) (i : ZMod M) := acc P i.val
lemma deck_X (hp : P.natDegree < M) (h0 : P.eval 1=0) (i : ZMod M) :
    deck M (X*P) i = deck M P (i-1) := by
  unfold deck
  by_cases hi : i = 0
  · subst i
    have hv := val_opp (0:ZMod M)
    change (-1-0:ZMod M).val = _ at hv
    simp only [sub_zero,ZMod.val_zero] at hv
    rw [zero_sub,hv,acc_end (P:=P) (by omega),h0]
    simp [acc]
  rw [←val_step hi,acc_X]

def L (α : ℂ) := (X:Polynomial ℂ)-C α
def Dn (α : ℂ) := (1:Polynomial ℂ)-C (conj α)*X
lemma deck_L (hp : P.natDegree < M) (h0 : P.eval 1=0) :
    deck M (L α*P) = num α (deck M P) := by
  funext i;rw [L,sub_mul,deck,acc_sub,acc_scale,num,←deck_X hp h0];rfl
lemma deck_D (hp : P.natDegree < M) (h0 : P.eval 1=0) :
    deck M (Dn α*P) = den α (deck M P) := by
  funext i;rw [Dn,sub_mul,one_mul,mul_assoc,deck,acc_sub,acc_scale,den,←deck_X hp h0];rfl
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}
open Polynomial
variable {P Q : Polynomial ℂ}

def Link (P Q : Polynomial ℂ) := ∃ α : ℂ, ‖α‖ < 1 ∧ L α*Q = Dn α*P

lemma link_of_step {F G : ℂ → ℂ} (hp : ∀ z, P.eval z=F z) (hq : ∀ z, Q.eval z=G z)
    (h : step F G) : Link P Q := by
  obtain ⟨α,ha,h⟩ := h
  refine ⟨α,ha,Polynomial.funext (fun z => ?_)⟩
  simp only [L,Dn,eval_mul,eval_sub,eval_C,eval_X,eval_one,hp,hq]
  exact h z

lemma link_zero (h : Link P Q) : P.eval 1=0 ↔ Q.eval 1=0 := by
  obtain ⟨α,ha,h⟩ := h
  have he := congrArg (Polynomial.eval 1) h
  have hn : 1-α ≠ 0 := by
    intro h;rw [←sub_eq_zero.mp h,norm_one] at ha;exact lt_irrefl _ ha
  have hn' : 1-conj α ≠ 0 := by
    simpa using den_ne 1 ha
  simp only [L,Dn,eval_mul,eval_sub,eval_C,eval_X,eval_one,mul_one] at he
  exact ⟨fun hp => (mul_eq_zero.mp (he.trans (by rw [hp,mul_zero]))).resolve_left hn,
    fun hq => (mul_eq_zero.mp (he.symm.trans (by rw [hq,mul_zero]))).resolve_left hn'⟩

lemma deck_cross (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N) (hm : 2*N < M)
    (p0 : P.eval 1=0) (q0 : Q.eval 1=0) (he : L α*Q=Dn α*P)
    (U : Polynomial ℂ) (hu : U.natDegree ≤ N) :
    num α (deck M (Q*U)) = den α (deck M (P*U)) := by
  rw [←deck_L ((natDegree_mul_le).trans_lt (by omega)) (by rw [eval_mul,q0,zero_mul]),
    ←deck_D ((natDegree_mul_le).trans_lt (by omega)) (by rw [eval_mul,p0,zero_mul]),
    ←mul_assoc,he,mul_assoc]

lemma link_transfer (hh : M=2*h) (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N)
    (hm : 2*N < M) (p0 : P.eval 1=0) (he : Link P Q ∨ Link Q P) :
    Q.eval 1=0 ∧ ∃ f : ZMod M → ℂ, iso f ∧ Low M 4 (Hk h f) ∧
      deck M (Q^2) = cv f (deck M (P^2)) := by
  have q0 := he.elim (fun h => (link_zero h).mp p0) (fun h => (link_zero h).mpr p0)
  refine ⟨q0,?_⟩
  rcases he with ⟨α,ha,he⟩|⟨α,ha,he⟩
  · have ha' : ‖conj α‖ < 1 := by rwa [Complex.norm_conj]
    have hi := iso_rev (T_iso M ha')
    have hl := low_rev hh (low_T hh ha')
    refine ⟨_,iso_cv hi hi,low_cv hh hi hi hl hl,?_⟩
    have h1 := rev_eq ha (deck_cross hp hq hm p0 q0 he P hp)
    have h2 := rev_eq ha (deck_cross hp hq hm p0 q0 he Q hq)
    rw [sq,sq,cv_assoc,h1,mul_comm Q P,h2]
  · have hi := T_iso M ha
    have hl := low_T hh ha
    refine ⟨_,iso_cv hi hi,low_cv hh hi hi hl hl,?_⟩
    have h1 := T_eq ha (deck_cross hq hp hm q0 p0 he P hp).symm
    have h2 := T_eq ha (deck_cross hq hp hm q0 p0 he Q hq).symm
    rw [sq,sq,cv_assoc,h1,mul_comm Q P,h2]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
variable {M : ℕ} [NeZero M] {f g F G : ZMod M → ℂ} {α β : ℂ} {u' v' : ZMod M}
open Polynomial
variable {P Q : Polynomial ℂ}

lemma path_bound (hh : M=2*h) (hm : 2*N < M)
    (hp : P.natDegree ≤ N) (p0 : P.eval 1=0)
    (F : ℕ → ℂ → ℂ) (h0 : ∀ z, P.eval z=F 0 z)
    (hF : ∀ j ≤ l, ∃ v : ℕ → ℂ, ∀ z : ℂ, F j z=∑ i ∈ Icc 1 N, v i*z^i)
    (he : ∀ j < l, step (F j) (F (j+1)) ∨ step (F (j+1)) (F j))
    (j : ℕ) (hj : j ≤ l) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ N ∧ Q.eval 1=0 ∧ (∀ z, Q.eval z=F j z) ∧
      ∃ f : ZMod M → ℂ, iso f ∧ Low M (j*4) (Hk h f) ∧
        deck M (Q^2) = cv f (deck M (P^2)) := by
  induction j with
  | zero =>
    exact ⟨P,hp,p0,h0,one M,iso_one M,by rw [zero_mul];exact low_one hh,(cv_one _).symm⟩
  | succ j ih =>
    obtain ⟨Q,hq,q0,hQ,f,hf,hl,hmul⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := hF _ hj
    have hr : ∀ z, (poly N v).eval z = F (j+1) z := fun z => (poly_eval N v z).trans (hv z).symm
    have he' := (he j hj).imp (link_of_step hQ hr) (link_of_step hr hQ)
    obtain ⟨hr0,g,hg,hl',hmul'⟩ := link_transfer hh hq (deg_poly N v) hm q0 he'
    refine ⟨_,deg_poly N v,hr0,hr,cv f g,iso_cv hf hg,?_,?_⟩
    · rw [Nat.succ_mul];exact low_cv hh hf hg hl hl'
    rw [hmul',hmul,cv_comm f g,cv_assoc]

lemma end_val (N n : ℕ) (b : ℕ → ℝ) (α : ℂ) (ha : ‖α‖ = 1) :
    ‖acc ((C α*liftP (poly N b))^2) n‖ = |tri N n b| := by
  rw [mul_pow,←C_pow,acc_scale,lift_square,acc_square,norm_mul,norm_pow,
    ha,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma upper (hk : 1 ≤ k) (a b : ℕ → ℝ) (hr : reach k N a b) :
    peak N b ≤ 49*k*peak N a := by
  obtain ⟨-,ha,-,hp,l,hl,F,w,hw,hF,hG,hv,he⟩ := hr
  let M := 2*(N+1)
  have hm : 2*N < M := by unfold M;omega
  let : NeZero M := ⟨by omega⟩
  have h0 : ∀ z, (liftP (poly N a)).eval z=F 0 z := by
    intro z;rw [hF,gen,lift_poly,poly_eval]
  have hp' : (liftP (poly N a)).natDegree ≤ N := by rw [lift_poly];exact deg_poly _ _
  have hz : (liftP (poly N a)).eval 1=0 := by
    rw [lift_poly,poly_eval];simp [←Complex.ofReal_sum,ha]
  obtain ⟨Q,-,-,hQ,f,hf,hl',hu⟩ := path_bound (M:=M) (h:=N+1) rfl hm hp' hz F h0 hv he l le_rfl
  have hq : Q=C w*liftP (poly N b) := by
    apply Polynomial.funext;intro z
    rw [hQ,hG,eval_mul,eval_C,lift_poly,poly_eval];rfl
  have hg : ∀ i, ‖deck M ((liftP (poly N a))^2) i‖ ≤ peak N a := by
    intro i
    rw [deck,lift_square,acc_square,Complex.norm_real,Real.norm_eq_abs]
    exact tri_le_all _ _ _
  apply sup'_le;intro n hn
  rw [mem_range] at hn
  have ht := cv_bound rfl hf hl' hg (n:ZMod M)
  rw [←hu,hq,deck,ZMod.val_natCast_of_lt (by omega),end_val N n b w hw] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  push_cast
  linarith [show (1:ℝ) ≤ k by exact_mod_cast hk,show (l:ℝ) ≤ k by exact_mod_cast hl]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def short (a : ℝ) (m : ℕ) := 1-(C a*X)^m
def tailG (a : ℝ) (m : ℕ) := ∑ i ∈ range m, (C a*X)^i
def long (a : ℝ) (m : ℕ) := (X-C a)*tailG a m
def kern (a : ℝ) (j : ℕ) :=
  1-(1-a^2)*(((j:ℝ)+1)*a^j+j*(a^j/a))

lemma acc_add (P Q : Polynomial ℝ) (n : ℕ) : acc (P+Q) n=acc P n+acc Q n := by
  simp [acc,sum_add_distrib]

lemma acc_one (n : ℕ) : acc (1:Polynomial ℝ) n = 1 := by
  rw [acc_end (by simp),eval_one]

lemma cross (a : ℝ) (m : ℕ) : (1-C a*X)*long a m=(X-C a)*short a m := by
  rw [long,short,mul_left_comm,tailG,mul_comm (1-C a*X),geom_sum_mul_neg]

lemma short_sq (P : Polynomial ℝ) (a : ℝ) (m : ℕ) :
    short a m ^2 *P=P - C (2*a^m)*(X^m*P)+C ((a^m)^2)*(X^(2*m)*P) := by
  rw [short,mul_pow,map_mul,map_ofNat,pow_mul']
  simp only [map_pow]
  ring

lemma long_sq (a : ℝ) (m : ℕ) :
    long a m ^2 = short a m ^2 - C (1-a^2)*((1-X)*((1+X)*tailG a m ^2)) := by
  have h : short a m = (1-C a*X)*tailG a m := by rw [tailG,mul_comm (1-C a*X),geom_sum_mul_neg,short]
  rw [h,long,map_sub,map_one,map_pow];ring

lemma tail_coeff (a : ℝ) (h : n < m) : (tailG a m).coeff n = a^n := by
  simp only [tailG,finsetSum_coeff,mul_pow,←C_pow,coeff_C_mul_X_pow,sum_ite_eq,
    mem_range,ite_eq_left h]

lemma tail_pair (a : ℝ) (h : n < m) : (tailG a m ^2).coeff n = ((n:ℝ)+1)*a^n := by
  rw [sq,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (tailG a m).coeff i*(tailG a m).coeff j)]
  calc
    _ = ∑ _i ∈ range n.succ, a^n := by
      apply sum_congr rfl;intro i hi
      rw [mem_range] at hi
      rw [tail_coeff a (by omega),tail_coeff a (by omega),←pow_add,Nat.add_sub_of_le (by omega)]
    _ = _ := by simp

lemma acc_diff (P : Polynomial ℝ) (n : ℕ) : acc ((1-X)*P) n=P.coeff n := by
  rw [sub_mul,one_mul,acc_sub]
  cases n with
  | zero => simp [acc]
  | succ n => rw [acc_X,acc,acc,sum_range_succ];ring

lemma kernel_eval (ha : 0<a) (h : n < m) : acc (long a m ^2) n = kern a n := by
  have he : acc (short a m ^2) n = 1 := by
    rw [←mul_one (short a m ^2),short_sq,acc_add,acc_sub,acc_scale,acc_scale,
      acc_shift,acc_shift,ite_eq_right (by omega : ¬m ≤ n),ite_eq_right (by omega : ¬2*m ≤ n),acc_one]
    ring
  rw [long_sq,acc_sub,he,acc_scale,acc_diff,add_mul,one_mul,coeff_add,tail_pair a h,kern]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul,tail_pair a (by omega),pow_succ a n,mul_div_cancel_right₀ _ ha.ne']
    push_cast;ring
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def aa (d : ℕ) := exp (-log 2/d)
def limitK (k : ℕ) := 1-4*log 2*k*(1/2)^k

lemma aa_pos (d : ℕ) : 0 < aa d := exp_pos _
lemma aa_lt (h : 0<d) : aa d < 1 := by
  rw [aa,exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith [log_two_gt_d9]) (by positivity)

lemma aa_pow (h : 0<d) : aa d ^d = 1/2 := by
  rw [aa,←exp_nat_mul,show (d:ℝ)*(-log 2/d) = -log 2 by field_simp,exp_neg,
    exp_log (by norm_num : (0:ℝ) < 2),one_div]

lemma aa_lim : Tendsto aa atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => -log 2/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold aa;simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h

lemma aa_rate : Tendsto (fun d : ℕ => (d:ℝ)*(1-aa d)) atTop (𝓝 (log 2)) := by
  have hh : Tendsto (fun d => aa d * log 2) atTop (𝓝 (log 2)) := by
    simpa using aa_lim.mul_const (log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (log 2/d)) (aa_pos d).le
    rw [aa,←exp_add,neg_div,add_neg_cancel,exp_zero] at ht
    rw [aa,neg_div]
    have hp : (0:ℝ)<d := by positivity
    field_simp at ht
    linarith
  filter_upwards [eventually_gt_atTop 0] with d hd
  have ht := add_one_le_exp (-log 2/d)
  have hp : (0:ℝ)<d := by positivity
  field_simp at ht
  unfold aa;rw [neg_div];linarith

lemma pow_idx (hk : 0 < k) (i : ℕ) :
    Tendsto (fun d : ℕ => aa d^(k*d-i)) atTop (𝓝 ((1/2:ℝ)^k)) := by
  have h := (tendsto_const_nhds (x:=((1/2:ℝ)^k)) (f:=atTop)).div (aa_lim.pow i)
    (by simp)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop i] with d hd
  have hi : i ≤ k*d := hd.le.trans (Nat.le_mul_of_pos_left d hk)
  have hp := aa_pos d
  rw [Pi.div_apply,div_eq_iff (by positivity : aa d ^ i ≠ 0),←pow_add,Nat.sub_add_cancel hi,pow_mul',aa_pow (by omega)]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

lemma kern_fixed (i : ℕ) : Tendsto (fun d => kern (aa d) i) atTop (𝓝 1) := by
  have h : ContinuousAt (fun a => kern a i) 1 := by unfold kern;fun_prop (disch:=norm_num)
  simpa [Function.comp_def,show kern 1 i=1 by simp [kern]] using h.tendsto.comp aa_lim

lemma kern_scaled (hk : 0 < k) (i : ℕ) :
    Tendsto (fun d => kern (aa d) (k*d-i)) atTop (𝓝 (limitK k)) := by
  have h1 : Tendsto (fun d => 1-aa d^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (aa_lim.pow 2)
  have h2 : Tendsto (fun d => (1-aa d^2)*((k*d-i:ℕ):ℝ)) atTop
      (𝓝 (2*log 2*k)) := by
    have h := ((aa_rate.mul (aa_lim.const_add 1)).mul_const (k:ℝ)).sub (h1.mul_const (i:ℝ))
    rw [show log 2*(1+1)*(k:ℝ)-0*i=2*log 2*k by ring] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop i] with d hd
    rw [Nat.cast_sub (hd.trans (Nat.le_mul_of_pos_left d hk)),Nat.cast_mul];ring
  have h3 := pow_idx hk i
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (((h2.add h1).mul h3).add (h2.mul (h3.div aa_lim (by norm_num))))
  convert he using 1
  · funext d;unfold kern;simp only [Pi.div_apply];ring
  unfold limitK;ring

def response (P : Polynomial ℝ) (a : ℝ) (n : ℕ) := ∑ i ∈ range (P.natDegree+1),
  if i ≤ n then P.coeff i * kern a (n-i) else 0

lemma long_acc (P : Polynomial ℝ) (ha : 0 < a) (hn : n < m) :
    acc (P*long a m ^2) n = response P a n := by
  nth_rw 1 [P.as_sum_range_C_mul_X_pow]
  rw [sum_mul,acc_sum,response]
  apply sum_congr rfl;intro i _
  rw [mul_assoc,acc_scale,acc_shift,kernel_eval ha (by omega)]
  split_ifs <;> simp

lemma response_fixed (P : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun d => response P (aa d) n) atTop (𝓝 (acc P n)) := by
  have he : acc P n = ∑ i ∈ range (P.natDegree+1), if i ≤ n then P.coeff i else 0 := by
    nth_rw 1 [P.as_sum_range_C_mul_X_pow]
    rw [acc_sum]
    apply sum_congr rfl;intro i _
    rw [←mul_one (X^i),acc_scale,acc_shift,acc_one];split_ifs <;> simp
  rw [he]
  apply tendsto_finsetSum;intro i _
  by_cases hi : i ≤ n
  · simp only [ite_eq_left hi];simpa using (kern_fixed (n-i)).const_mul (P.coeff i)
  simp only [ite_eq_right hi];exact tendsto_const_nhds

lemma response_scaled (P : Polynomial ℝ) (hk : 0 < k) :
    Tendsto (fun d => response P (aa d) (k*d)) atTop (𝓝 (P.eval 1*limitK k)) := by
  rw [eval_eq_sum_range,sum_mul]
  apply tendsto_finsetSum;intro i _
  rw [one_pow,mul_one]
  apply ((kern_scaled hk i).const_mul (P.coeff i)).congr'
  filter_upwards [eventually_ge_atTop i] with d hd
  rw [ite_eq_left (hd.trans (Nat.le_mul_of_pos_left d hk))]
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def wave (d : ℕ) := (1:Polynomial ℝ)-X^d
def spike (V : Polynomial ℝ) (d : ℕ) :=
  response (V^2) (aa d) (3*d) - 2*response (V^2) (aa d) (2*d) + response (V^2) (aa d) d

lemma spike_lim (V : Polynomial ℝ) :
    Tendsto (spike V) atTop (𝓝 ((V.eval 1)^2*(log 2/2))) := by
  have h := ((response_scaled (V^2) (by decide : 0<3)).sub
    ((response_scaled (V^2) (by decide : 0<2)).const_mul 2)).add (response_scaled (V^2) (by decide : 0<1))
  simp only [one_mul,eval_pow] at h
  have he : (V.eval 1)^2*limitK 3-2*((V.eval 1)^2*limitK 2)+(V.eval 1)^2*limitK 1 =
      (V.eval 1)^2*(log 2/2) := by unfold limitK;ring
  rw [he] at h
  exact h

lemma wave_sq (d : ℕ) (P : Polynomial ℝ) :
    wave d ^2 * P = P-C 2*(X^d*P)+X^(2*d)*P := by
  rw [wave,map_ofNat,pow_mul'];ring

lemma wave_acc (d : ℕ) (P : Polynomial ℝ) :
    acc (P*wave d ^2) (3*d) =
      acc P (3*d)-2*acc P (2*d)+acc P d := by
  rw [mul_comm,wave_sq,acc_add,acc_sub,acc_scale,acc_shift,acc_shift,
    ite_eq_left (by omega : d ≤ 3*d),ite_eq_left (by omega : 2*d ≤ 3*d),
    show 3*d-d=2*d by omega,show 3*d-2*d=d by omega]

lemma choose_scale (hv : 1/2 < V.eval 1) (h : c < acc (V^2*Q^2) n) :
    ∃ d > n, ∀ m > 3*d,
      c < acc ((V*long (aa d) m)^2*Q^2) n ∧
      1/32 < acc ((V*long (aa d) m)^2*wave d ^2) (3*d) := by
  have he : 1/32 < (V.eval 1)^2*(log 2/2) := by
    have h1 : (1/4:ℝ) < (V.eval 1)^2 := by nlinarith
    nlinarith [log_two_gt_d9]
  obtain ⟨d,hd,h1,h2⟩ := ((eventually_gt_atTop n).and
    (((response_fixed _ n).eventually (lt_mem_nhds h)).and
      ((spike_lim V).eventually (lt_mem_nhds he)))).exists
  refine ⟨d,hd,fun m hm => ?_⟩
  rw [mul_pow,mul_right_comm, long_acc _ (aa_pos d) (by omega),wave_acc,
    long_acc _ (aa_pos d) hm,long_acc _ (aa_pos d) (by omega),long_acc _ (aa_pos d) (by omega)]
  exact ⟨h1,h2⟩

lemma long_one (ha : a < 1) (m : ℕ) : (long a m).eval 1 = 1-a^m := by
  have h := congrArg (Polynomial.eval 1) (cross a m)
  simp only [short,eval_mul,eval_sub,eval_one,eval_C,eval_pow,eval_X,mul_one] at h
  exact mul_left_cancel₀ (sub_pos.mpr ha).ne' h

lemma pick_m (ha : 0<a) (ha' : a < 1) (hc : c < 16) (hv : 1/2 < V.eval 1) (d : ℕ) :
    ∃ m > 3*d, c*(1+a^m)^2 < 16 ∧ 1/2 < (V*long a m).eval 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
  have h1 : Tendsto (fun m : ℕ => c*(1+a^m)^2) atTop (𝓝 c) := by
    simpa using ((h.const_add 1).pow 2).const_mul c
  have h2 : Tendsto (fun m : ℕ => V.eval 1*(1-a^m)) atTop (𝓝 (V.eval 1)) := by
    simpa using (h.const_sub 1).const_mul (V.eval 1)
  obtain ⟨m,hm,h1',h2'⟩ := ((eventually_gt_atTop (3*d)).and
    ((h1.eventually (gt_mem_nhds hc)).and (h2.eventually (lt_mem_nhds hv)))).exists
  exact ⟨m,hm,h1',by rw [eval_mul,long_one ha'];exact h2'⟩
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def Tight (P : Polynomial ℝ) (c : ℝ) := ∀ i, |acc P i| ≤ c
def Safe (A : Polynomial ℝ) (c : ℝ) := ∀ P : Polynomial ℝ, Tight P 4 → Tight (A^2*P) c
def put (P : Polynomial ℝ) (s : ℕ) (Q : Polynomial ℝ) := P+X^s*Q
lemma Tight.weaken (hp : Tight P c) (h : c ≤ a) : Tight P a := fun i => (hp i).trans h
lemma Tight.pos (hp : Tight P c) : 0 ≤ c := (abs_nonneg _).trans (hp 0)
lemma Tight.shift (hp : Tight P c) (s : ℕ) : Tight (X^s*P) c := by
  intro i;rw [acc_shift];split
  · exact hp _
  rw [abs_zero];exact hp.pos
lemma Tight.scale (hp : Tight P c) (a : ℝ) : Tight (C a*P) (|a| *c) := by
  intro i;rw [acc_scale,abs_mul]
  exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
lemma Tight.sub (hp : Tight P c) (hq : Tight Q a) : Tight (P-Q) (c+a) := by
  intro i;rw [acc_sub];exact (abs_sub _ _).trans (add_le_add (hp i) (hq i))
lemma Tight.add (hp : Tight P c) (hq : Tight Q a) : Tight (P+Q) (c+a) := by
  intro i;rw [acc_add];exact (abs_add_le _ _).trans (add_le_add (hp i) (hq i))

lemma tight_put (hp : Tight P c) (hq : Tight Q c) (hz : P.eval 1=0)
    (hs : P.natDegree ≤ s) : Tight (put P s Q) c := by
  intro i;rw [put,acc_add,acc_shift];split
  · rename_i h;rw [acc_end (hs.trans h),hz,zero_add];exact hq _
  rw [add_zero];exact hp i

lemma safe_short (ha : 0<a) (hc : Safe A c) (m : ℕ) :
    Safe (A*short a m) (c*(1+a^m)^2) := by
  intro P hp
  rw [mul_pow,mul_right_comm, mul_comm _ (short a m ^2),short_sq]
  have hu := hc P hp
  apply ((hu.sub ((hu.shift m).scale (2*a^m))).add ((hu.shift (2*m)).scale ((a^m)^2))).weaken
  rw [abs_of_pos (by positivity : 0<2*a^m),abs_of_pos (by positivity : 0<(a^m)^2)]
  exact le_of_eq (by ring)

lemma tight_wave (d : ℕ) : Tight (wave d) 1 := by
  intro i
  rw [wave,acc_sub,acc_one,←mul_one (X^d),acc_shift,acc_one];split <;> norm_num

lemma tight_wave2 (d : ℕ) : Tight (wave d ^2) 1 := by
  intro i
  rw [←mul_one (wave d ^2),wave_sq,acc_add,acc_sub,acc_scale,acc_shift,acc_shift,acc_one,acc_one,acc_one]
  split_ifs <;> first | omega | norm_num

lemma wave_one (d : ℕ) : (wave d).eval 1=0 := by simp [wave]
lemma wave_deg (d : ℕ) : (wave d).natDegree ≤ d := by
  unfold wave
  exact (natDegree_sub_le _ _).trans (by simp)
lemma wave_deg2 (d : ℕ) : (wave d ^2).natDegree ≤ 2*d := by
  rw [sq];apply natDegree_mul_le.trans;have h := wave_deg d;omega
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def packet (d s r : ℕ) (Q : Polynomial ℝ) :=
  put (wave d) s (put Q r (wave d))
def twice (P : Polynomial ℝ) := C 2 * P
def mix (d : ℕ) (Q : Polynomial ℝ) := twice (wave d*Q)
lemma packet_sq (d r l : ℕ) (Q : Polynomial ℝ) :
    packet d (l+r) r Q ^2 =
      put (wave d ^2) (l+r)
        (put (mix d Q) r
          (put (twice (wave d ^2)) l
            (put (Q^2) r (put (mix d Q) r (wave d ^2))))) := by
  unfold packet put mix twice
  rw [map_ofNat,pow_add];ring

lemma twice_tight (hp : Tight P a) : Tight (twice P) (2*a) := by
  simpa only [twice,abs_of_pos (by norm_num : (0:ℝ)<2)] using hp.scale 2

lemma mix_tight (hp : Tight Q 1) (d : ℕ) : Tight (mix d Q) 4 := by
  unfold mix wave;rw [sub_mul,one_mul]
  exact (twice_tight (hp.sub (hp.shift d))).weaken (by norm_num)

lemma twice_deg (P : Polynomial ℝ) : (twice P).natDegree ≤ P.natDegree := natDegree_C_mul_le _ _
lemma mix_one (d : ℕ) (Q : Polynomial ℝ) : (mix d Q).eval 1=0 := by
  simp [mix,twice,eval_mul,wave_one]

structure Ready (Q : Polynomial ℝ) : Prop where
  e0 : Q.eval 0=1
  e1 : Q.eval 1=0
  small : Tight Q 1
  small2 : Tight (Q^2) 4

lemma packet_ready (hq : Ready Q) (hd : 0 < d) (hl : 2*d ≤ l)
    (hr : Q.natDegree ≤ r) (hr' : (Q^2).natDegree ≤ r) (hr'' : (mix d Q).natDegree ≤ r) :
    Ready (packet d (l+r) r Q) := by
  have h0 : 0 < l+r := by omega
  have hw := tight_wave d
  have hw' := (tight_wave2 d).weaken (by norm_num : (1:ℝ) ≤ 4)
  have hm := mix_tight hq.small d
  have he : (wave d ^2).eval 1=0 := by simp [eval_pow,wave_one]
  refine ⟨?_,?_,?_,?_⟩
  · simp [packet,put,wave,eval_pow,zero_pow hd.ne',zero_pow h0.ne']
  · simp [packet,put,hq.e1,wave_one]
  · exact tight_put hw (tight_put hq.small hw hq.e1 hr) (wave_one d) ((wave_deg d).trans (by omega))
  rw [packet_sq]
  apply tight_put hw' _ he ((wave_deg2 d).trans (by omega))
  apply tight_put hm _ (mix_one d Q) hr''
  apply tight_put ((twice_tight (tight_wave2 d)).weaken (by norm_num)) _
    (by simp [twice,he]) ((twice_deg _).trans ((wave_deg2 d).trans hl))
  apply tight_put hq.small2 _ (by simp [hq.e1]) hr'
  exact tight_put hm hw' (mix_one d Q) hr''
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

lemma put_mul (J P Q : Polynomial ℝ) (s n : ℕ) :
    acc (J*put P s Q) (s+n) = acc (J*P) (s+n) + acc (J*Q) n := by
  rw [put,mul_add,mul_left_comm J (X^s),acc_add,acc_shift,
    ite_eq_left (by omega : s ≤ s+n),Nat.add_sub_cancel_left]

lemma put_end (Q : Polynomial ℝ) (s n : ℕ) (h : P.eval 1=0) (hs : (J*P).natDegree ≤ s) :
    acc (J*put P s Q) (s+n) = acc (J*Q) n := by
  rw [put_mul,acc_end (hs.trans (by omega)),eval_mul,h,mul_zero,zero_add]

lemma packet_val (hd : l+n=3*d) (hr : n < r) (hu : (J * wave d ^2).natDegree ≤ r)
    (hv : (J*mix d Q).natDegree ≤ r) :
    acc (J * packet d (l+r) r Q ^2) ((l+r)+(r+(l+n))) =
      2*acc (J*wave d ^2) (3*d)+acc (J*Q^2) n := by
  rw [packet_sq,put_end _ _ _ (by simp [eval_pow,wave_one]) (hu.trans (by omega)),
    put_end _ _ _ (mix_one d Q) hv,put_mul,hd,twice,mul_left_comm J (C 2),acc_scale]
  congr 1
  rw [put,mul_add,mul_left_comm J (X^r),acc_add,acc_shift,ite_eq_right (not_le.mpr hr),add_zero]

lemma upgrade (hq : Ready Q) (hv : 1/2 < V.eval 1) (h : (k:ℝ)/32 < acc (V^2*Q^2) n)
    (hc : c < 16) :
    ∃ a : ℝ, 0<a ∧ a<1 ∧ ∃ m : ℕ, 0 < m ∧ c*(1+a^m)^2 < 16 ∧
      1/2 < (V*long a m).eval 1 ∧ ∃ U, Ready U ∧
      ∃ j, ((k+1:ℕ):ℝ)/32 < acc ((V*long a m)^2*U^2) j := by
  obtain ⟨d,hd,hd'⟩ := choose_scale hv h
  have h0 : 0 < d := by omega
  obtain ⟨m,hm,h1,h2⟩ := pick_m (aa_pos d) (aa_lt h0) hc hv d
  let J := (V*long (aa d) m)^2
  let l := 3*d-n
  let r := n+1+Q.natDegree+(Q^2).natDegree+(mix d Q).natDegree+
    (J*wave d ^2).natDegree+(J*mix d Q).natDegree
  have hr : n < r := by unfold r;omega
  have hl : 2*d ≤ l := by unfold l;omega
  have hh : l+n = 3*d := by unfold l;omega
  refine ⟨_,aa_pos d,aa_lt h0,m,by omega,h1,h2,packet d (l+r) r Q,
    packet_ready hq h0 hl (by unfold r;omega) (by unfold r;omega) (by unfold r;omega),
    (l+r)+(r+(l+n)),?_⟩
  rw [packet_val (J:=J) hh hr (by unfold r;omega) (by unfold r;omega)]
  obtain ⟨ht,hu⟩ := hd' m hm
  unfold J;push_cast;linarith
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

def Chain (k : ℕ) (A V : Polynomial ℝ) :=
  ∃ f : ℕ → Polynomial ℝ, f 0=A ∧ f k=V ∧
    ∀ i < k, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (1-C a*X)*f (i+1)=(X-C a)*f i

lemma chain_more (h : Chain k A V) (ha : 0 < a) (ha' : a < 1) (m : ℕ) :
    Chain (k+1) (A*short a m) (V*long a m) := by
  obtain ⟨f,h1,h2,h3⟩ := h
  let g := fun i => if i ≤ k then f i*short a m else V*long a m
  refine ⟨g,by simp [g,h1],by simp [g],?_⟩
  intro i hi
  rcases lt_or_eq_of_le (show i≤k by omega) with hh|rfl
  · obtain ⟨b,hb,hb',he⟩ := h3 i hh
    refine ⟨b,hb,hb',?_⟩
    simp only [g,ite_eq_left (show i+1 ≤ k by omega),ite_eq_left hh.le]
    rw [←mul_assoc,he,mul_assoc]
  refine ⟨a,ha,ha',?_⟩
  simp only [g,ite_eq_right (show ¬i+1 ≤ i by omega),ite_eq_left (le_refl i),h2]
  rw [mul_left_comm (1-C a*X),cross,mul_left_comm]

lemma build (k : ℕ) :
    ∃ A V Q : Polynomial ℝ, Chain k A V ∧ A.eval 0=1 ∧ 1/2 < V.eval 1 ∧
      Ready Q ∧ (∃ c < 16, Safe A c) ∧ ∃ n, (k:ℝ)/32 < acc (V^2*Q^2) n := by
  induction k with
  | zero =>
    refine ⟨1,1,wave 1,⟨fun _ => 1,rfl,rfl,fun i hi => by omega⟩,by simp,by norm_num,
      ⟨by simp [wave],wave_one 1,tight_wave 1,(tight_wave2 1).weaken (by norm_num)⟩,
      ⟨4,by norm_num,fun P h => by simpa using h⟩,0,?_⟩
    norm_num [acc,wave,sq]
  | succ k ih =>
    obtain ⟨A,V,Q,h1,h2,h3,h4,⟨c,hc,hc'⟩,n,hn⟩ := ih
    obtain ⟨a,ha,ha',m,hm,hs,hv,U,hu,j,hj⟩ := upgrade h4 h3 hn hc
    exact ⟨_,_,U,chain_more h1 ha ha' m,by simp [short,h2,zero_pow hm.ne'],hv,
      hu,⟨_,hs,safe_short ha hc' m⟩,j,hj⟩
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

lemma recover (h0 : P.eval 0=0) (hN : P.natDegree ≤ N) :
    poly N P.coeff = P := by
  ext i
  rw [poly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq]
  split_ifs with hi
  · rfl
  rw [mem_Icc] at hi
  by_cases h : i=0
  · rw [h,coeff_zero_eq_eval_zero,h0]
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def out (Q P : Polynomial ℝ) := X*(P*Q)
def fn (P : Polynomial ℝ) (z : ℂ) := (liftP P).eval z

lemma fn_eq (hN : (out Q P).natDegree ≤ N) :
    fn (out Q P) = gen N (out Q P).coeff := by
  have h := recover (P:=out Q P) (by simp [out]) hN
  funext z
  rw [fn,←h,lift_poly,poly_eval,h];rfl

lemma transfer_sum (hq : Ready Q) (hN : (out Q P).natDegree ≤ N) :
    (∑ i ∈ Icc 1 N, (out Q P).coeff i)=0 := by
  have h := congrArg (Polynomial.eval 1) (recover (P:=out Q P) (by simp [out]) hN)
  rw [poly_eval] at h
  simpa [out,hq.e1] using h

lemma tri_out (hN : (out Q P).natDegree ≤ N) (n : ℕ) :
    tri N n (out Q P).coeff = if 2 ≤ n then acc (P^2*Q^2) (n-2) else 0 := by
  rw [←acc_square,recover (P:=out Q P) (by simp [out]) hN,out,mul_pow,mul_pow,acc_shift]

lemma peak_out (h0 : A.eval 0=1) (hq : Ready Q) (hs : Safe A c)
    (hN : (out Q A).natDegree ≤ N) :
    0 < peak N (out Q A).coeff ∧ peak N (out Q A).coeff ≤ c := by
  have H := hs _ hq.small2
  constructor
  · apply lt_of_lt_of_le _ (tri_le_all N 2 _)
    rw [tri_out hN]
    norm_num [acc,coeff_zero_eq_eval_zero,h0,hq.e0]
  apply sup'_le;intro i _
  rw [tri_out hN]
  split_ifs
  · exact H _
  rw [abs_zero];exact H.pos

lemma fn_step (ha : 0 < a) (ha' : a < 1) (h : (1-C a*X)*V=(X-C a)*A)
    (Q : Polynomial ℝ) : step (fn (out Q V)) (fn (out Q A)) := by
  refine ⟨(a:ℂ),by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha],?_⟩
  intro z
  have he := congrArg (fun p => fn p z) h
  simp [fn,out,liftP] at he ⊢
  linear_combination -(z * (aeval z) Q) * he
end Flip
end

noncomputable section
namespace Flip
open Finset
open scoped ComplexConjugate MeasureTheory Filter
open scoped Topology
open scoped Classical
variable {i j k l m n r s d N h z q p : ℕ} {a b c t u v x y ε δ w : ℝ}
open Polynomial Filter Real
open scoped Topology
variable {P Q A J U V Y : Polynomial ℝ}

lemma lower (k : ℕ) : ∃ N a b, reach k N a b ∧
    (1/512:ℝ)*k*peak N a ≤ peak N b := by
  obtain ⟨A,V,Q,⟨f,hf,hv,he⟩,ha,-,hq,⟨c,hc,hs⟩,n,hn⟩ := build k
  let N := (range (k+1)).sup (fun i => (out Q (f i)).natDegree) + 1
  have hd : ∀ i ≤ k, (out Q (f i)).natDegree ≤ N := by
    intro i hi
    exact (Finset.le_sup (f:=fun j => (out Q (f j)).natDegree) (mem_range.mpr (by omega : i<k+1))).trans
      (Nat.le_succ _)
  have hA : (out Q A).natDegree ≤ N := hf ▸ hd 0 (by omega)
  have hV : (out Q V).natDegree ≤ N := hv ▸ hd k le_rfl
  have hp := peak_out ha hq hs hA
  refine ⟨N,(out Q A).coeff,(out Q V).coeff,
    ⟨by unfold N;omega,transfer_sum hq hA,transfer_sum hq hV,hp.1,k,le_rfl,
    fun i => fn (out Q (f i)),1,norm_one,?_,?_,?_,?_⟩,?_⟩
  · simp only [hf];exact fn_eq hA
  · intro z;simp only [hv,one_mul];exact congrFun (fn_eq hV) z
  · intro i hi
    exact ⟨fun j => ((out Q (f i)).coeff j:ℂ),fun z => congrFun (fn_eq (hd i hi)) z⟩
  · intro i hi
    obtain ⟨a,h1,h2,h3⟩ := he i hi
    exact .inr (fn_step h1 h2 h3 Q)
  have hu := tri_le_all N (n+2) (out Q V).coeff
  rw [tri_out hV,ite_eq_left (by omega : 2 ≤ n+2),Nat.add_sub_cancel] at hu
  linarith [le_abs_self (acc (V^2*Q^2) n),
    mul_le_mul_of_nonneg_left (hp.2.trans hc.le) (Nat.cast_nonneg (α:=ℝ) k)]
end Flip
end


theorem Conjectures.TriangleLogSaving.Gs04 : (open scoped Classical in
let S := fun (N t : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (Finset.range (2*N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun t => |S N t a|)
let F := fun (N : ℕ) (a : ℕ → ℝ) (z : ℂ) => ∑ i ∈ Finset.Icc 1 N, (a i:ℂ)*z^i
let step := fun f g : ℂ → ℂ => ∃ α : ℂ, ‖α‖ < 1 ∧
 ∀ z : ℂ, (z-α)*g z=(1-star α*z)*f z
let reach := fun (k N : ℕ) (a b : ℕ → ℝ) =>
 1 ≤ N ∧ (∑ i ∈ Finset.Icc 1 N, a i)=0 ∧ (∑ i ∈ Finset.Icc 1 N, b i)=0 ∧ 0 < P N a ∧
 ∃ l : ℕ, l ≤ k ∧ ∃ f : ℕ → ℂ → ℂ, ∃ w : ℂ, ‖w‖=1 ∧
 f 0=F N a ∧ (∀ z, f l z=w*F N b z) ∧
 (∀ j ≤ l, ∃ v : ℕ → ℂ, ∀ z : ℂ, f j z=∑ i ∈ Finset.Icc 1 N, v i*z^i) ∧
 (∀ j < l, step (f j) (f (j+1)) ∨ step (f (j+1)) (f j))
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
 (∀ N a b, reach k N a b → P N b ≤ C*k*P N a) ∧
 (∃ N a b, reach k N a b ∧ c*k*P N a ≤ P N b)) := by
  intro _ _ _ _ _
  exact ⟨1/512,49,by norm_num,by norm_num,fun k hk =>
    ⟨fun _ a b => Flip.upper hk a b,Flip.lower k⟩⟩

