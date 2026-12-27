import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup038EdgeScore
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup037Ranges

section zSteinbergMoment

/-! An explicit correction supported on two first columns. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h : K} {f : Arr K → ℂ}

def Ground (h : K) (f : Arr K → ℂ) := Supported h f ∧ (∑ M, f M)=0

def columnSign (a c : K) : ℂ :=
  (if a=1 ∧ c=0 then 1 else 0) - (if a=1 ∧ c=1 then 1 else 0)

def correction (h : K) (M : Arr K) :=
  if M.det=h then columnSign M.a M.c else 0

lemma line_sum (f : Arr K → ℂ) (h c : K) :
    (∑ M : Arr K, if M.det=h ∧ M.a=1 ∧ M.c=c then f M else 0) =
    ∑ b, f (line h c b) := by
  rw [← sum_filter]
  symm
  refine sum_nbij' (line h c) Arr.b ?_ (fun _ _ => mem_univ _)
    (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro b _
    exact mem_filter.mpr ⟨mem_univ _,by simp [line,Arr.det],rfl,rfl⟩
  intro M hM
  obtain ⟨-,hd,ha,hc⟩ := mem_filter.mp hM
  rw [Arr.det,ha,hc,one_mul] at hd
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [line,← ha,← hc,← hd]

lemma correction_sum (f : Arr K → ℂ) (h : K) :
    (∑ M, correction h M * f M) =
    (∑ b, f (line h 0 b)) - ∑ b, f (line h 1 b) := by
  rw [← line_sum,← line_sum,← sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  by_cases hd : M.det=h
  · simp [correction,hd,columnSign,sub_mul]
  simp [correction,hd]

lemma correction_ground (h : K) : Ground h (correction h) := by
  refine ⟨fun M he => by simp [correction,he],?_⟩
  simpa using correction_sum (fun _ : Arr K => 1) h

lemma correction_moment (ho : Odd (Fintype.card K)) (hh : h ≠ 0) :
    (∑ M, correction h M * st h M) = (Fintype.card K:ℂ) + 1 := by
  rw [correction_sum,st_first ho,st_other ho hh,sub_neg_eq_add]

def portion (h : K) (f : Arr K → ℂ) :=
  (∑ M, f M * st h M)/((Fintype.card K:ℂ) + 1)

def rest (h : K) (f : Arr K → ℂ) (M : Arr K) :=
  f M - portion h f * correction h M

lemma Ground.balanced (ho : Odd (Fintype.card K)) (hh : h ≠ 0) (hf : Ground h f) :
    Balanced h (rest h f) := by
  refine ⟨fun M he => by simp [rest,hf.1 M he,(correction_ground h).1 M he],?_,?_⟩
  · simp only [rest,sum_sub_distrib,← mul_sum,hf.2,(correction_ground h).2,mul_zero,sub_zero]
  simp only [rest,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,correction_moment ho hh]
  rw [portion,div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero (Fintype.card K))),sub_self]

end DSWBlock.Transfer

end

end zSteinbergMoment

section zMomentSize

/-! Bounds for the size of the correction and of the balanced part. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K]

lemma st_norm (h : K) (M : Arr K) :
    ‖st h M‖ ≤ (Fintype.card K:ℝ) + 1 := by
  rw [st,add_comm (Fintype.card K:ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases he : (half M)^2-h=0
    · simp [he]
    exact (sign_norm he).le
  split
  · rw [Complex.norm_natCast]
  simp

lemma portion_le (h : K) (f : Arr K → ℂ) : ‖portion h f‖ ≤ size f := by
  rw [portion,norm_div,← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one,
    div_le_iff₀ (by positivity : (0:ℝ)<Fintype.card K+1),size,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun M _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (st_norm _ _) (norm_nonneg _)

omit [Fintype K] in
lemma sign_col (a c : K) : ‖columnSign a c‖ ≤ 1 := by
  unfold columnSign
  split <;> split <;> simp

omit [Fintype K] in
lemma correction_le (h : K) (M : Arr K) : ‖correction h M‖ ≤ 1 := by
  rw [correction]
  split
  · exact sign_col _ _
  simp

omit [Field K] in
lemma size_le (f : Arr K → ℂ) {B : ℝ} (h : ∀ M, ‖f M‖ ≤ B) :
    size f ≤ (Fintype.card (Arr K):ℝ)*B := by
  simpa only [size,sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun M _ => h M)

lemma rest_le (h : K) (f : Arr K → ℂ) :
    size (rest h f) ≤ (Fintype.card (Arr K):ℝ)*(2*size f) := by
  apply size_le
  intro M
  rw [rest,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (at_size _ _) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (correction_le _ _)).trans (portion_le _ _)

lemma col_zero (K : Type) [Field K] [Fintype K] :
    (∑ a : K, ∑ c : K, columnSign a c)=0 := by
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [columnSign]
  exact fun a _ ha => by simp [columnSign,ha]

end DSWBlock.Transfer

end

end zMomentSize

section zPin

/-! Polynomial slots with a prescribed coefficient at infinity. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s t : ℕ} {a b c : K} {p r g : K[X]}

def Pin (u s : ℕ) (a : K) (p : K[X]) := Slot u s p ∧ rim u s p=a

lemma Pin.add (hp : Pin u s a p) (hr : Pin u s b r) : Pin u s (a+b) (p+r) :=
  ⟨hp.1.add hr.1,by rw [rim_add,hp.2,hr.2]⟩

lemma Pin.sub (hp : Pin u s a p) (hr : Pin u s b r) : Pin u s (a-b) (p-r) :=
  ⟨hp.1.sub hr.1,by rw [rim_sub,hp.2,hr.2]⟩

lemma Pin.neg (hp : Pin u s a p) : Pin u s (-a) (-p) :=
  ⟨hp.1.neg,by rw [rim_neg,hp.2]⟩

lemma Pin.mul (hp : Pin u s a p) (hr : Pin s t b r) : Pin u t (a*b) (p*r) :=
  ⟨hp.1.mul hr.1,by rw [rim_mul hp.1 hr.1,hp.2,hr.2]⟩

lemma Pin.times (hp : Pin u s a p) (hr : Pin v t b r) :
    Pin (u+v) (s+t) (a*b) (p*r) :=
  ⟨hp.1.times hr.1,by rw [rim_times hp.1 hr.1,hp.2,hr.2]⟩

lemma Pin.nonzero (hp : Pin u s a p) (ha : a ≠ 0) : p ≠ 0 ∧ p.natDegree+s=u :=
  hp.1.top (hp.2 ▸ ha)

lemma Pin.cancel_slot (hp : Pin u s a p) (ha : a ≠ 0)
    (hr : Slot (u+v) (s+t) (p*r)) : Slot v t r := by
  by_cases he : r=0
  · exact .inl he
  obtain ⟨hn,hd⟩ := hp.nonzero ha
  have hv := hr.resolve_left (mul_ne_zero hn he)
  rw [natDegree_mul hn he] at hv
  exact .inr (by omega)

lemma Pin.cancel (hp : Pin u s a p) (ha : a ≠ 0)
    (hr : Pin (u+v) (s+t) (a*b) (p*r)) : Pin v t b r := by
  have hs := hp.cancel_slot ha hr.1
  refine ⟨hs,mul_left_cancel₀ ha ?_⟩
  rw [← hp.2,← rim_times hp.1 hs,hr.2,hp.2]

lemma Pin.unmul (hp : Pin u s a p) (ha : a ≠ 0)
    (hr : Pin u t (a*b) (p*r)) : Pin s t b r := by
  apply hp.cancel ha
  exact ⟨hr.1.mono (by omega),(rim_shift _ (by omega : u+s+t = u+(s+t))).trans hr.2⟩

lemma pin_monic (hg : g.Monic) (s : ℕ) : Pin (s+g.natDegree) s 1 g :=
  ⟨.inr (by omega),by rw [rim_eq (by omega : g.natDegree+s=s+g.natDegree)]; exact hg⟩

lemma pin_div (hg : g.Monic) : Pin u s a (g*p) ↔ Pin u (s+g.natDegree) a p := by
  rw [mul_comm]
  constructor
  · intro hp
    have hs : Slot u (s+g.natDegree) p := by
      by_cases h : p=0
      · exact .inl h
      have ht := hp.1.resolve_left (mul_ne_zero h hg.ne_zero)
      rw [natDegree_mul h hg.ne_zero] at ht
      exact .inr (by omega)
    have ht := hp.2
    rw [rim_mul hs (pin_monic hg s).1,(pin_monic hg s).2,mul_one] at ht
    exact ⟨hs,ht⟩
  intro hp
  simpa only [mul_one] using hp.mul (pin_monic hg s)

variable [Fintype K]

lemma pin_short : Pin u 0 0 p ↔ p ∈ V K u := by
  rw [mem_iff]
  refine ⟨fun hp => by simpa using hp.1.low hp.2,?_⟩
  rintro (h|h)
  · simp [Pin,h]
  exact ⟨.inr (by omega),rim_lt (by omega)⟩

end DSWBlock.Transfer

end

end zPin

section zCompleteColumn

/-! Completing a primitive first column at fixed determinant and fixed
leading matrix. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {a b c d : K} {p q r t H : K[X]}

lemma Pin.recover (hp : Pin u s a p) (ha : a ≠ 0)
    (hr : Pin v s c r) (hq : Pin u 0 b q)
    (hH : Pin (u+v) s (a*d-b*c) H) (he : p*t-q*r=H) :
    Pin v 0 d t := by
  apply hp.cancel ha
  have hv : Pin (u+v) s (b*c) (q*r) := by simpa only [zero_add] using hq.times hr
  rw [Nat.add_zero,sub_eq_iff_eq_add.mp he]
  simpa only [sub_add_cancel] using hH.add hv

lemma Pin.adjust [Fintype K] (hp : Pin u s a p) (ha : a ≠ 0) (b : K) (q : K[X]) :
    ∃ z : K[X], Pin u 0 b (q+p*z) := by
  let z := C (b/a) * X^s
  have hz : Pin s 0 (b/a) z := slot_monomial (Nat.zero_le s) (b/a)
  have hn := hp.nonzero ha
  have hm : Pin u 0 0 (q % p) := by
    rw [pin_short,mem_iff]
    exact (mem_iff.mp (mod_mem hn.1 q)).imp_right fun _ => by omega
  refine ⟨z-q/p,?_⟩
  rw [show q+p*(z-q/p)=q % p+p*z by linear_combination -(EuclideanDomain.div_add_mod q p)]
  simpa only [zero_add,mul_div_cancel₀ b ha] using hm.add (hp.mul hz)

lemma complete_left [Fintype K] (hp : Pin u s a p) (ha : a ≠ 0)
    (hr : Pin v s c r) (hH : Pin (u+v) s (a*d-b*c) H) (hc : IsCoprime p r) :
    ∃ q t, Pin u 0 b q ∧ Pin v 0 d t ∧ p*t-q*r=H := by
  obtain ⟨x,y,h⟩ := hc
  obtain ⟨z,hz⟩ := hp.adjust ha b (-y*H)
  have e : p*(x*H+r*z)-(-y*H+p*z)*r=H := by linear_combination H*h
  exact ⟨_,_,hz,hp.recover ha hr hz hH e,e⟩

lemma complete_column [Fintype K] (hp : Pin u s a p) (hr : Pin v s c r)
    (hne : a ≠ 0 ∨ c ≠ 0) (hH : Pin (u+v) s (a*d-b*c) H) (hc : IsCoprime p r) :
    ∃ q t, Pin u 0 b q ∧ Pin v 0 d t ∧ p*t-q*r=H := by
  rcases hne with ha|ha
  · exact complete_left hp ha hr hH hc
  have he : Pin (v+u) s (c*b-d*a) (-H) := by
    rw [Nat.add_comm v,show c*b-d*a=-(a*d-b*c) by ring]
    exact hH.neg
  obtain ⟨t,q,ht,hq,hh⟩ := complete_left hr ha hp he hc.symm
  exact ⟨q,t,hq,ht,by linear_combination -hh⟩

end DSWBlock.Transfer

end

end zCompleteColumn

section zChoices

/-! The space of second columns is an affine space of the predicted
dimension. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {a b c d : K} {p q r t q' t' H : K[X]}

lemma Pin.change (hp : Pin u s a p) (hq : Pin u 0 b q)
    {z : K[X]} (hz : Pin s 0 0 z) : Pin u 0 b (q+p*z) := by
  simpa only [mul_zero,add_zero] using hq.add (hp.mul hz)

lemma Pin.quot (hp : Pin u s a p) (ha : a ≠ 0) (hq : Pin u 0 b q)
    (hq' : Pin u 0 b q') {z : K[X]} (he : q'-q=p*z) : Pin s 0 0 z := by
  apply hp.unmul ha
  rw [← he]
  simpa only [sub_self,mul_zero] using hq'.sub hq

lemma all_choices (hp : Pin u s a p) (hr : Pin v s c r) (hne : a ≠ 0 ∨ c ≠ 0)
    (hc : IsCoprime p r) (hq : Pin u 0 b q) (ht : Pin v 0 d t)
    (hq' : Pin u 0 b q') (ht' : Pin v 0 d t') (he : p*t'-q'*r=p*t-q*r) :
    ∃ z, Pin s 0 0 z ∧ q+p*z=q' ∧ t+r*z=t' := by
  obtain ⟨x,y,hxy⟩ := hc
  let z := x*(q'-q)+y*(t'-t)
  have e₁ : q'-q=p*z := by
    dsimp [z]
    linear_combination -(q'-q)*hxy-y*he
  have e₂ : t'-t=r*z := by
    dsimp [z]
    linear_combination -(t'-t)*hxy+x*he
  refine ⟨z,?_,by rw [← e₁]; ring,by rw [← e₂]; ring⟩
  exact hne.elim (fun ha => hp.quot ha hq hq' e₁) (fun ha => hr.quot ha ht ht' e₂)

variable [Fintype K]

def choices (u v : ℕ) (b d : K) (p r H : K[X]) :=
  ((V K (u+1)) ×ˢ V K (v+1)).filter fun z =>
    Pin u 0 b z.1 ∧ Pin v 0 d z.2 ∧ p*z.2-z.1*r=H

lemma mem_choices {z : K[X] × K[X]} : z ∈ choices u v b d p r H ↔
    Pin u 0 b z.1 ∧ Pin v 0 d z.2 ∧ p*z.2-z.1*r=H := by
  rw [choices,mem_filter]
  exact and_iff_right_of_imp fun h => mem_product.mpr ⟨h.1.1.mem,h.2.1.1.mem⟩

lemma choice_card (hp : Pin u s a p) (hr : Pin v s c r)
    (hne : a ≠ 0 ∨ c ≠ 0) (hH : Pin (u+v) s (a*d-b*c) H) (hc : IsCoprime p r) :
    (choices u v b d p r H).card = Fintype.card K ^ s := by
  obtain ⟨q,t,hq,ht,he⟩ := complete_column hp hr hne hH hc
  rw [← CuspWindow.count]
  symm
  refine card_bij (fun z _ => (q+p*z,t+r*z)) ?_ ?_ ?_
  · intro z hz
    have h := pin_short.mpr hz
    exact mem_choices.mpr ⟨hp.change hq h,hr.change ht h,by dsimp; linear_combination he⟩
  · intro z _ w _ e
    rcases hne with ha|ha
    · exact mul_left_cancel₀ (hp.nonzero ha).1 (add_left_cancel (congrArg Prod.fst e))
    exact mul_left_cancel₀ (hr.nonzero ha).1 (add_left_cancel (congrArg Prod.snd e))
  intro z hz
  obtain ⟨hq',ht',he'⟩ := mem_choices.mp hz
  obtain ⟨w,hw,h₁,h₂⟩ := all_choices hp hr hne hc hq ht hq' ht' (he'.trans he.symm)
  exact ⟨w,pin_short.mp hw,Prod.ext h₁ h₂⟩

end DSWBlock.Transfer

end

end zChoices

section zFirstContent

/-! Dividing out a monic gcd from the first column increases the source
height by the degree of that gcd. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {g p r H : K[X]}
  {D : Arr K} {A : Arr K[X]}

lemma common_scale (hg : g.Monic) :
    common (g*p) (g*r) = g ↔ IsCoprime p r := by
  constructor
  · intro he
    have hd : g*common p r ∣ common (g*p) (g*r) :=
      dvd_common (mul_dvd_mul_left g (common_dvd_left _ _))
        (mul_dvd_mul_left g (common_dvd_right _ _))
    rw [he] at hd
    have hu := (mul_dvd_mul_iff_left hg.ne_zero).mp
      (show g*common p r ∣ g*1 by rwa [mul_one])
    rw [← common_one_iff,common,normalize_eq_one]
    exact isUnit_of_dvd_one (normalize_dvd_iff.mp hu)
  rintro ⟨x,y,he⟩
  have hd : common (g*p) (g*r) ∣ g := by
    have hh := dvd_add (dvd_mul_of_dvd_right (common_dvd_left (g*p) (g*r)) x)
      (dvd_mul_of_dvd_right (common_dvd_right (g*p) (g*r)) y)
    rw [show x*(g*p)+y*(g*r)=g by linear_combination g*he] at hh
    exact hh
  have hn : common (g*p) (g*r) ≠ 0 := ne_zero_of_dvd_ne_zero hg.ne_zero hd
  have hm : (common (g*p) (g*r)).Monic :=
    monic_normalize (fun he => hn (by rw [common,he,normalize_zero]))
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le hm hg hd
    (natDegree_le_of_dvd (dvd_common (dvd_mul_right _ _) (dvd_mul_right _ _)) hn)

def scaleFirst (g : K[X]) (A : Arr K[X]) := (⟨g*A.a,A.b,g*A.c,A.d⟩ : Arr K[X])

lemma scale_det (g : K[X]) (A : Arr K[X]) : (scaleFirst g A).det = g*A.det := by
  simp only [scaleFirst,Arr.det]
  ring

lemma scale_inj (hg : g.Monic) : Function.Injective (scaleFirst g) := by
  intro A B h
  exact Arr.ext (mul_left_cancel₀ hg.ne_zero (congrArg Arr.a h)) (by have he := congrArg Arr.b h; exact he)
    (mul_left_cancel₀ hg.ne_zero (congrArg Arr.c h)) (by have he := congrArg Arr.d h; exact he)

variable [Fintype K]

lemma framed_iff : A ∈ framed u v s 0 H D ↔
    A.det=H ∧ D.det ≠ 0 ∧ Pin u s D.a A.a ∧ Pin u 0 D.b A.b ∧
      Pin v s D.c A.c ∧ Pin v 0 D.d A.d := by
  rw [framed,mem_filter,mem_bases]
  constructor
  · rintro ⟨⟨h,ht⟩,rfl⟩
    exact ⟨h,ht.full,⟨ht.a,rfl⟩,⟨ht.b,rfl⟩,⟨ht.c,rfl⟩,⟨ht.d,rfl⟩⟩
  rintro ⟨hd,hn,ha,hb,hc,he⟩
  have hv : edge u v s 0 A=D := Arr.ext ha.2 hb.2 hc.2 he.2
  exact ⟨⟨hd,⟨⟨ha.1,hb.1,hc.1,he.1⟩,by rwa [hv]⟩⟩,hv⟩

lemma scale_mem (hg : g.Monic) (hd : g ∣ H) :
    scaleFirst g A ∈ framed u v s 0 H D ↔
      A ∈ framed u v (s+g.natDegree) 0 (H/g) D := by
  rw [framed_iff,framed_iff,scale_det]
  have he : g*A.det=H ↔ A.det=H/g := by
    conv_lhs => rhs; rw [← EuclideanDomain.mul_div_cancel' hg.ne_zero hd]
    exact mul_right_inj' hg.ne_zero
  simp only [he,scaleFirst,pin_div hg]

end DSWBlock.Transfer

end

end zFirstContent

section zScaleSum

/-! Decomposing framed matrices by their first-column content. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {g H : K[X]} {D : Arr K}

structure Valid (u v s : ℕ) (H : K[X]) (D : Arr K) : Prop where
  full : D.det ≠ 0
  bound : Pin (u+v) s D.det H

lemma Valid.left (hv : Valid u v s H D) : D.a ≠ 0 ∨ D.c ≠ 0 := by
  by_contra! he
  exact hv.full (by simp [Arr.det,he.1,he.2])

lemma Valid.ne (hv : Valid u v s H D) : H ≠ 0 := (hv.bound.nonzero hv.full).1

lemma Valid.reduce (hv : Valid u v s H D) (hg : g.Monic) (hd : g ∣ H) :
    Valid u v (s+g.natDegree) (H/g) D :=
  ⟨hv.full,(pin_div hg).mp (by rw [EuclideanDomain.mul_div_cancel' hg.ne_zero hd]; exact hv.bound)⟩

variable [Fintype K]

def primFrame (u v s : ℕ) (H : K[X]) (D : Arr K) :=
  (framed u v s 0 H D).filter fun A => IsCoprime A.a A.c

lemma frame_valid {A : Arr K[X]} (h : A ∈ framed u v s 0 H D) : Valid u v s H D := by
  obtain ⟨⟨rfl,ht⟩,rfl⟩ := (show (A.det=H ∧ Tight u v s 0 A) ∧ edge u v s 0 A=D by
    simpa only [framed,mem_filter,mem_bases] using h)
  exact ⟨ht.full,ht.toShape.det,(edge_det ht.toShape).symm⟩

lemma scale_sum (hg : g.Monic) (hd : g ∣ H) (u v s : ℕ) (D : Arr K)
    (f : Arr K[X] → ℂ) :
    (∑ M ∈ framed u v s 0 H D with content M=g, f M) =
      ∑ A ∈ primFrame u v (s+g.natDegree) (H/g) D, f (scaleFirst g A) := by
  symm
  refine sum_bij (fun A _ => scaleFirst g A) ?_
    (fun _ _ _ _ he => scale_inj hg he) ?_ (fun _ _ => rfl)
  · intro A hA
    obtain ⟨hf,hc⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨(scale_mem hg hd).mpr hf,(common_scale hg).mpr hc⟩
  intro M hM
  obtain ⟨hf,hc⟩ := mem_filter.mp hM
  have ha : g ∣ M.a := hc ▸ common_dvd_left M.a M.c
  have hb : g ∣ M.c := hc ▸ common_dvd_right M.a M.c
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := hb
  let A : Arr K[X] := ⟨p,M.b,r,M.d⟩
  have he : scaleFirst g A=M := Arr.ext hp.symm rfl hr.symm rfl
  rw [← he] at hf hc
  exact ⟨A,mem_filter.mpr ⟨(scale_mem hg hd).mp hf,(common_scale hg).mp hc⟩,he⟩

lemma sum_content (hv : Valid u v s H D) (f : Arr K[X] → ℂ) :
    (∑ M ∈ framed u v s 0 H D, f M) =
      ∑ g ∈ divs H, ∑ A ∈ primFrame u v (s+g.natDegree) (H/g) D, f (scaleFirst g A) := by
  have h (M) (hM : M ∈ framed u v s 0 H D) : content M ∈ divs H := by
    rw [← (framed_iff.mp hM).1]
    have hn : M.det ≠ 0 := by rw [(framed_iff.mp hM).1]; exact hv.ne
    exact (divs_mem hn).mpr ⟨content_monic hn,content_dvd M⟩
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun g hg => ?_
  have he := (divs_mem hv.ne).mp hg
  exact scale_sum he.1 he.2 _ _ _ _ _

end DSWBlock.Transfer

end

end zScaleSum

section zPrimitiveColumns

/-! Disintegrating the framed sum over the primitive first column. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {p r g H : K[X]}
  {D : Arr K} {a : K}

def strip (u s : ℕ) (a : K) := (V K (u+1)).filter (Pin u s a)

lemma mem_strip : p ∈ strip u s a ↔ Pin u s a p := by
  rw [strip,mem_filter]
  exact and_iff_right_of_imp fun h => h.1.mem

def cols (u v s : ℕ) (D : Arr K) := strip u s D.a ×ˢ strip v s D.c

def primCols (u v s : ℕ) (D : Arr K) :=
  (cols u v s D).filter fun z => IsCoprime z.1 z.2

lemma mem_primCols {z : K[X] × K[X]} :
    z ∈ primCols u v s D ↔ Pin u s D.a z.1 ∧ Pin v s D.c z.2 ∧ IsCoprime z.1 z.2 := by
  rw [primCols,mem_filter,cols,mem_product,mem_strip,mem_strip,and_assoc]

def col {T : Type} (M : Arr T) := (M.a,M.c)

lemma prim_card (hv : Valid u v s H D) {z : K[X] × K[X]} (hz : z ∈ primCols u v s D) :
    ((primFrame u v s H D).filter fun A => col A=z).card = Fintype.card K ^ s := by
  obtain ⟨hp,hr,hc⟩ := mem_primCols.mp hz
  rw [← choice_card hp hr hv.left (b := D.b) (d := D.d) hv.bound hc]
  symm
  refine card_bij (fun w _ => (⟨z.1,w.1,z.2,w.2⟩ : Arr K[X])) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hq,ht,he⟩ := mem_choices.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨framed_iff.mpr
      ⟨he,hv.full,hp,hq,hr,ht⟩,hc⟩,rfl⟩
  · intro y _ w _ h
    have hb := congrArg Arr.b h
    have hd := congrArg Arr.d h
    exact Prod.ext hb hd
  intro M hM
  obtain ⟨hm,rfl⟩ := mem_filter.mp hM
  obtain ⟨he,_,_,hq,_,ht⟩ := framed_iff.mp (mem_filter.mp hm).1
  exact ⟨(M.b,M.d),mem_choices.mpr ⟨hq,ht,he⟩,rfl⟩

lemma prim_sum (hv : Valid u v s H D) (f : K[X] → K[X] → ℂ) :
    (∑ A ∈ primFrame u v s H D, f A.a A.c) =
      (Fintype.card K:ℂ)^s * (∑ z ∈ primCols u v s D, f z.1 z.2) := by
  have he (M) (hM : M ∈ primFrame u v s H D) : col M ∈ primCols u v s D := by
    obtain ⟨hm,hc⟩ := mem_filter.mp hM
    obtain ⟨_,_,hp,_,hr,_⟩ := framed_iff.mp hm
    exact mem_primCols.mpr ⟨hp,hr,hc⟩
  rw [← sum_fiberwise_of_maps_to he,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← Nat.cast_pow,← prim_card hv hz,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun A hA => ?_
  rw [← (mem_filter.mp hA).2]
  rfl

lemma column_formula (hv : Valid u v s H D) (f : K[X] → K[X] → ℂ) :
    (∑ M ∈ framed u v s 0 H D, f M.a M.c) =
      ∑ g ∈ divs H, (Fintype.card K:ℂ)^(s+g.natDegree) *
        ∑ z ∈ primCols u v (s+g.natDegree) D, f (g*z.1) (g*z.2) := by
  rw [sum_content hv]
  refine sum_congr rfl fun g hg => ?_
  have he := (divs_mem hv.ne).mp hg
  exact prim_sum (hv.reduce he.1 he.2) (fun p r => f (g*p) (g*r))

end DSWBlock.Transfer

end

end zPrimitiveColumns

section zColumnMoebius

/-! Inclusion-exclusion for the two entries of a nonzero first column. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open UniqueFactorizationMonoid (moebius)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {u v s : ℕ} {p r g H : K[X]} {D : Arr K}

lemma col_common (hvu : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0)
    (hp : Pin u s D.a p) (hr : Pin v s D.c r) :
    (common p r).Monic ∧ (common p r).natDegree+s ≤ u := by
  have he : common p r ≠ 0 := by
    intro hz
    rcases hn with h|h
    · exact (hp.nonzero h).1 (zero_dvd_iff.mp (hz ▸ common_dvd_left p r))
    exact (hr.nonzero h).1 (zero_dvd_iff.mp (hz ▸ common_dvd_right p r))
  refine ⟨monic_normalize (fun h => he (by rw [common,h,normalize_zero])),?_⟩
  rcases hn with h|h
  · obtain ⟨h₁,h₂⟩ := hp.nonzero h
    have := natDegree_le_of_dvd (common_dvd_left p r) h₁
    omega
  obtain ⟨h₁,h₂⟩ := hr.nonzero h
  have := natDegree_le_of_dvd (common_dvd_right p r) h₁
  omega

variable [Fintype K]

lemma divisors_by_degree (hg : g ≠ 0) (k : ℕ) :
    (divs g).filter (fun b => b.natDegree=k) =
      (M K k).filter (fun b => b ∣ g) := by
  ext b
  rw [mem_filter,mem_filter,divs_mem hg,mem_M]
  tauto

lemma col_mu (hvu : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0)
    (hp : Pin u s D.a p) (hr : Pin v s D.c r) :
    (∑ k ∈ range (u-s+1), ∑ b ∈ M K k, if b ∣ p ∧ b ∣ r then (moebius b:ℂ) else 0) =
      if IsCoprime p r then (1:ℂ) else 0 := by
  obtain ⟨hg,hd⟩ := col_common hvu hn hp hr
  have he (b) (hb : b ∈ divs (common p r)) : b.natDegree ∈ range (u-s+1) := by
    have := natDegree_le_of_dvd ((divs_mem hg.ne_zero).mp hb).2 hg.ne_zero
    exact mem_range.mpr (by omega)
  have hv : (∑ b ∈ divs (common p r), (moebius b:ℂ)) =
      if IsCoprime p r then (1:ℂ) else 0 := by
    rw [← Int.cast_sum,OddEulerRemoval.sum_moebius_divs hg]
    by_cases h : IsCoprime p r <;> simp [common_one_iff,h]
  rw [← hv,← sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun k _ => ?_
  rw [divisors_by_degree hg.ne_zero,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  have ht : b ∣ common p r ↔ b ∣ p ∧ b ∣ r :=
    ⟨fun h => ⟨h.trans (common_dvd_left _ _),h.trans (common_dvd_right _ _)⟩,
      fun h => dvd_common h.1 h.2⟩
  simp only [ht]

end DSWBlock.Transfer

end

end zColumnMoebius

section zColumnSieve

/-! The primitive column sum in terms of independent interval sums. -/
noncomputable section
open Polynomial Finset CuspWindow
open UniqueFactorizationMonoid (moebius)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {g : K[X]} {D : Arr K}

lemma strip_scale (hg : g.Monic) (u v s : ℕ) (D : Arr K) (f : K[X] → K[X] → ℂ) :
    (∑ z ∈ cols u v s D with g ∣ z.1 ∧ g ∣ z.2, f z.1 z.2) =
      ∑ z ∈ cols u v (s+g.natDegree) D, f (g*z.1) (g*z.2) := by
  symm
  refine sum_bij (fun z _ => (g*z.1,g*z.2)) ?_
    (fun _ _ _ _ he => Prod.ext (mul_left_cancel₀ hg.ne_zero (congrArg Prod.fst he))
      (mul_left_cancel₀ hg.ne_zero (congrArg Prod.snd he))) ?_ (fun _ _ => rfl)
  · intro z hz
    simp only [cols,mem_filter,mem_product,mem_strip,pin_div hg] at *
    exact ⟨hz,dvd_mul_right _ _,dvd_mul_right _ _⟩
  rintro ⟨p,r⟩ hz
  simp only [cols,mem_filter,mem_product,mem_strip] at hz
  obtain ⟨hp,⟨x,rfl⟩,⟨y,rfl⟩⟩ := hz
  exact ⟨(x,y),mem_product.mpr ⟨mem_strip.mpr ((pin_div hg).mp hp.1),
    mem_strip.mpr ((pin_div hg).mp hp.2)⟩,rfl⟩

lemma primitive_expand (hvu : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ)
    (f : K[X] → K[X] → ℂ) :
    (∑ z ∈ primCols u v s D, f z.1 z.2) =
    ∑ k ∈ range (u-s+1), ∑ b ∈ M K k, (moebius b:ℂ) *
      ∑ z ∈ cols u v (s+k) D, f (b*z.1) (b*z.2) := by
  rw [primCols,sum_filter]
  calc
    _ = ∑ z ∈ cols u v s D, ∑ k ∈ range (u-s+1), ∑ b ∈ M K k,
        if b ∣ z.1 ∧ b ∣ z.2 then (moebius b:ℂ) * f z.1 z.2 else 0 := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hp,hr⟩ := mem_product.mp hz
      have he := congrArg (· * f z.1 z.2)
        (col_mu hvu hn (mem_strip.mp hp) (mem_strip.mp hr))
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using he.symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨hm,hd⟩ := mem_M.mp hb
      rw [← sum_filter,← mul_sum,strip_scale hm,hd]

end DSWBlock.Transfer

end

end zColumnSieve
