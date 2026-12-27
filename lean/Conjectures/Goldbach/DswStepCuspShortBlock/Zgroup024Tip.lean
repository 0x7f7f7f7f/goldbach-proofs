import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup023LocalOrigin
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup022NormCircle

section zTip

/-! The last coefficient of a residue class and the last translation window. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] {Q p : K[X]} (hQ : Q.Monic)

def tip : AdjoinRoot Q →ₗ[K] K :=
  (lcoeff K (Q.natDegree-1)).comp (AdjoinRoot.modByMonicHom hQ)

lemma tip_mk (p : K[X]) :
    tip hQ (mk Q p) = (p % Q).coeff (Q.natDegree-1) := by
  rw [tip,LinearMap.comp_apply,modByMonicHom_mk,modByMonic_eq_mod p hQ,lcoeff_apply]

lemma tip_scale (c : K) (t : AdjoinRoot Q) :
    tip hQ (of Q c*t) = c*tip hQ t := by
  rw [← AdjoinRoot.algebraMap_eq,← Algebra.smul_def,map_smul,smul_eq_mul]

variable [Fintype K] {r : ℕ}

lemma tip_low (hp : p ∈ V K Q.natDegree) :
    tip hQ (mk Q p) = p.coeff (Q.natDegree-1) := by rw [tip_mk,CuspFiber.lower hQ.ne_zero hp]

lemma tip_short (hr : Q.natDegree = r+1) (hp : p ∈ V K r) : tip hQ (mk Q p) = 0 := by
  rw [tip_low hQ (V_subset (by omega) hp),hr,Nat.add_sub_cancel]
  exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp (CuspWindow.mem.mp hp)) _ le_rfl

lemma tip_base (hr : Q.natDegree = r+1) : tip hQ (mk Q (X^r)) = 1 := by
  have hv : (X^r : K[X]) ∈ V K Q.natDegree := mem_iff.mpr (.inr (by rw [natDegree_X_pow]; omega))
  rw [tip_low hQ hv,hr,Nat.add_sub_cancel,coeff_X_pow,ite_eq_left rfl]

lemma tip_zero (hr : Q.natDegree = r+1) {t : AdjoinRoot Q} :
    tip hQ t = 0 ↔ ∃ p ∈ V K r, mk Q p = t := by
  refine ⟨fun ht => ?_,?_⟩
  · obtain ⟨p,rfl⟩ := mk_surjective t
    refine ⟨p % Q,?_,?_⟩
    · rw [tip_mk,hr,Nat.add_sub_cancel] at ht
      rw [CuspWindow.mem,mem_degreeLT,degree_lt_iff_coeff_zero]
      intro m hm
      rcases hm.eq_or_lt with h|h
      · rwa [← h]
      exact (degree_lt_iff_coeff_zero _ _).mp
        (mem_degreeLT.mp (CuspWindow.mem.mp (mod_mem hQ.ne_zero p))) _ (by omega)
    symm
    rw [mk_eq_mk,← eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod p Q)]
    exact dvd_mul_right _ _
  rintro ⟨p,hp,rfl⟩
  exact tip_short hQ hr hp

lemma tip_perfect {t : AdjoinRoot Q} (ht : t ≠ 0) : ∃ b, tip hQ (t*b) = 1 := by
  let p := AdjoinRoot.modByMonicHom hQ t
  have he : mk Q p = t := mk_leftInverse hQ t
  have hp : p ≠ 0 := fun h => ht (by rw [← he,h,map_zero])
  have hv : p ∈ V K Q.natDegree := by
    unfold p
    obtain ⟨s,rfl⟩ := mk_surjective t
    rw [modByMonicHom_mk,modByMonic_eq_mod s hQ]
    exact mod_mem hQ.ne_zero _
  have hh := (mem_iff.mp hv).resolve_left hp
  let i := Q.natDegree-1-p.natDegree
  have hdeg : (p*X^i).natDegree = Q.natDegree-1 := by
    rw [natDegree_mul hp (by exact pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    unfold i
    omega
  have ha : p*X^i ∈ V K Q.natDegree := mem_iff.mpr (.inr (by omega))
  refine ⟨of Q (p.leadingCoeff)⁻¹ * mk Q (X^i),?_⟩
  rw [mul_left_comm,tip_scale,← he,← map_mul,tip_low hQ ha,← hdeg,← leadingCoeff,
    leadingCoeff_mul,leadingCoeff_X_pow,mul_one,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]

end DSWBlock.Plane

end

end zTip

section zTipLayer

/-! The final difference of projections is supported on the affine chart. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic) {r : ℕ}
variable {G : Vec (AdjoinRoot Q)}

lemma tip_T (hr : Q.natDegree = r+1) (hp : P (mk Q) r G = G)
    {a : AdjoinRoot Q} (ha : tip hQ a = 0) (x y : AdjoinRoot Q) :
    G (x+a*y,y) = G (x,y) := by
  obtain ⟨p,hp',rfl⟩ := (tip_zero hQ hr).mp ha
  rw [← T_eval,← hp,TP_fix (mk Q) hp']

lemma tip_point (hr : Q.natDegree = r+1) (hp : P (mk Q) r G = G)
    {s t : AdjoinRoot Q} (h : tip hQ s = tip hQ t) : G (s,1) = G (t,1) := by
  simpa using tip_T hQ hr hp (a := s-t) (by rw [map_sub,h,sub_self]) t 1

variable [Fintype (AdjoinRoot Q)]

lemma annihilate {R : Type} [CommRing R] [Fintype R] {y : R} (hy : ¬IsUnit y) :
    ∃ b : R, b ≠ 0 ∧ b*y = 0 := by
  by_contra! h
  have hi : Function.Injective (fun x : R => x*y) := by
    intro a b he
    by_contra hn
    exact h _ (sub_ne_zero.mpr hn) (by rw [sub_mul]; exact sub_eq_zero.mpr he)
  obtain ⟨b,hb⟩ := hi.bijective_of_finite.2 1
  exact hy (isUnit_iff_exists_inv.mpr ⟨b,(mul_comm _ _).trans hb⟩)

include hQ in
lemma last_vanish (hr : Q.natDegree = r+1) (hp : P (mk Q) r G = G) (ha : A G = 0)
    (x y : AdjoinRoot Q) (hy : ¬IsUnit y) : G (x,y) = 0 := by
  obtain ⟨b,hb,he⟩ := annihilate hy
  obtain ⟨c,hc⟩ := tip_perfect hQ hb
  have hv (a : AdjoinRoot Q) : G (x+a*y,y) = G (x,y) := by
    have h := tip_T hQ hr hp (a := a-of Q (tip hQ a)*(b*c))
      (by rw [map_sub,tip_scale,hc,mul_one,sub_self]) x y
    rwa [sub_mul,mul_assoc (of Q _),mul_right_comm b c y,he,zero_mul,mul_zero,sub_zero] at h
  have hh := congrArg (fun F : Vec (AdjoinRoot Q) => F (x,y)) ha
  change A G (x,y) = 0 at hh
  rw [A_eval,sum_congr rfl (fun a _ => hv a),sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_ne _)] at hh
  exact hh

lemma tip_sum {E : Type} [AddCommMonoid E]
    (hr : Q.natDegree = r+1) (f : K → E) :
    (Fintype.card K) • ∑ t, f (tip hQ t) = Fintype.card (AdjoinRoot Q) • ∑ a, f a := by
  let z := mk Q (X^r)
  have hz : tip hQ z = 1 := tip_base hQ hr
  calc
    _ = ∑ a : K, ∑ t, f (tip hQ t + a) := by
      rw [← card_univ,← sum_const]
      apply sum_congr rfl
      intro a _
      symm
      apply Fintype.sum_equiv (Equiv.addRight (of Q a*z))
      intro t
      simp only [Equiv.coe_addRight,map_add,tip_scale,hz,mul_one]
    _ = _ := by
      rw [sum_comm,← card_univ,← sum_const]
      exact sum_congr rfl fun t _ => Equiv.sum_comp (Equiv.addLeft (tip hQ t)) f

def tipLift (g : K → ℂ) := aff (fun t => g (tip hQ t))

omit [Fintype K] [Fintype (AdjoinRoot Q)] in
@[simp] lemma tipLift_one (g : K → ℂ) (t : AdjoinRoot Q) :
    tipLift hQ g (t,1) = g (tip hQ t) := aff_one _ _

omit [Fintype K] [Fintype (AdjoinRoot Q)] in
lemma tipLift_reg (g : K → ℂ) : Regular (tipLift hQ g) := aff_reg _

lemma last_is_tipLift (hr : Q.natDegree = r+1) (hp : P (mk Q) r G = G) (ha : A G = 0)
    (hg : hom G) : ∃ g : K → ℂ, (∑ a, g a) = 0 ∧ G = tipLift hQ g := by
  let g : K → ℂ := fun a => G (of Q a * mk Q (X^r),1)
  have he (t : AdjoinRoot Q) : G (t,1) = g (tip hQ t) :=
    tip_point hQ hr hp (by rw [tip_scale,tip_base hQ hr,mul_one])
  refine ⟨g,?_,hg.eq_aff _ he (last_vanish hQ hr hp ha)⟩
  have hh : A G (0,1) = 0 := by rw [ha,PiLp.zero_apply]
  rw [A_eval] at hh
  simp only [mul_one,zero_add,he] at hh
  have ht := tip_sum hQ hr g
  rw [nsmul_eq_mul,nsmul_eq_mul,(mul_eq_zero.mp hh).resolve_left (inv_ne_zero (card_ne _)),
    mul_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (card_ne _)

end DSWBlock.Plane

end

end zTipLayer

section zTipChar

/-! The nontrivial additive modes of the final translation layer are primitive
at the full polynomial modulus. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)
variable {ψ : K → ℂ} (hψ : Good ψ)

def baseChar : AddChar K ℂ := ⟨ψ,zero_char ψ hψ.add hψ.norm,hψ.add⟩

def frequency (a : K) : AddChar (AdjoinRoot Q) ℂ :=
  ((baseChar hψ).mulShift a).compAddMonoidHom (tip hQ).toAddMonoidHom

omit [Fintype K] in
lemma frequency_apply (a : K) (t : AdjoinRoot Q) :
    frequency hQ hψ a t = ψ (a*tip hQ t) := rfl

omit [Fintype K] in
lemma frequency_div (a b : K) :
    frequency hQ hψ b / frequency hQ hψ a = frequency hQ hψ (b-a) := by
  ext t
  rw [AddChar.div_apply,frequency_apply,frequency_apply,frequency_apply,
    map_neg,mul_neg,← hψ.add,sub_mul,sub_eq_add_neg]

lemma frequency_prim {a : K} (ha : a ≠ 0) : (frequency hQ hψ a).IsPrimitive := by
  intro t ht he
  obtain ⟨b,hb⟩ := tip_perfect hQ ht
  obtain ⟨x,hx⟩ := hψ.nontrivial
  let z := of Q (a⁻¹*x)*b
  have hh : ψ (a*tip hQ (t*z)) = 1 :=
    congrArg (fun c : AddChar (AdjoinRoot Q) ℂ => c z) he
  rw [show t*z = of Q (a⁻¹*x)*(t*b) by unfold z; ring,tip_scale,hb,mul_one,
    mul_inv_cancel_left₀ ha] at hh
  exact hx hh

def tipFamily := fun a : Kˣ => frequency hQ hψ a

lemma freq_family : Family (tipFamily hQ hψ) where
  prim a := frequency_prim hQ hψ a.ne_zero
  sep a b hab := by
    unfold tipFamily
    rw [frequency_div]
    exact frequency_prim hQ hψ (sub_ne_zero.mpr (mt Units.ext hab.symm))

lemma units_sum_field {E : Type} [AddCommMonoid E] (f : K → E) :
    (∑ a : Kˣ, f a) + f 0 = ∑ a, f a := by
  rw [← sum_erase_add _ _ (mem_univ (0:K))]
  congr 1
  refine sum_bij (fun a _ => (a:K)) (fun a _ => mem_erase.mpr ⟨a.ne_zero,mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) (fun a h => ?_) (fun _ _ => rfl)
  exact ⟨Units.mk0 a (mem_erase.mp h).1,mem_univ _,rfl⟩

omit [Fintype K] in
lemma prim_base : (baseChar hψ).IsPrimitive := by
  intro a ha he
  obtain ⟨b,hb⟩ := hψ.nontrivial
  have h : ψ (a*(a⁻¹*b)) = 1 := congrArg (fun c : AddChar K ℂ => c (a⁻¹*b)) he
  exact hb (by rwa [mul_inv_cancel_left₀ ha] at h)

include hψ in
lemma field_expansion (g : K → ℂ) (hg : ∑ a, g a = 0) :
    ∃ c : Kˣ → ℂ, ∀ t : K, g t = ∑ a, c a * ψ (a*t) := by
  let f := fun a : K => (Fintype.card K:ℂ)⁻¹ * ∑ x, g x * ψ (-(a*x))
  have hf : f 0 = 0 := by simp [f,zero_char ψ hψ.add hψ.norm,hg]
  refine ⟨fun a => f a,fun t => ?_⟩
  have he := units_sum_field (fun a : K => f a * ψ (a*t))
  rw [hf,zero_mul,add_zero] at he
  rw [he]
  simp only [f,mul_assoc,sum_mul,← mul_sum,← hψ.add,neg_add_eq_sub,← mul_sub]
  rw [sum_comm]
  have ho (x : K) : (∑ a : K, ψ (a*(t-x))) =
      (if t = x then (Fintype.card K:ℂ) else 0) := by
    have hs := AddChar.sum_mulShift (t-x) (prim_base hψ)
    rw [sub_eq_zero] at hs
    simpa [Nat.cast_ite,baseChar] using hs
  simp_rw [← mul_sum,ho]
  simp [mul_ite, mul_comm (g t)]

end DSWBlock.Plane

end

end zTipChar

section zTipBand

/-! Norms and additive decomposition of the final layer. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} (hQ : Q.Monic)
variable {ψ : K → ℂ} (hψ : Good ψ) {r : ℕ} {g : K → ℂ}

lemma tip_band (hg : (∑ a, g a) = 0) : ∃ c, tipLift hQ g = band (tipFamily hQ hψ) c := by
  obtain ⟨c,hc⟩ := field_expansion hψ g hg
  refine ⟨c,PiLp.ext fun ⟨x,y⟩ => ?_⟩
  rw [band,eval_sum,tipLift,aff_def]
  by_cases hy : IsUnit y
  · simp only [PiLp.smul_apply,smul_eq_mul,aff_def,ite_eq_left hy]
    exact hc _
  simp [PiLp.smul_apply,aff_def,hy]

omit [Fintype K] in
lemma D_tipLift (u : Kˣ) (g : K → ℂ) :
    D (mk Q) u (tipLift hQ g) = tipLift hQ (fun a => g (u*a)) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [D_eval,tipLift,tipLift,aff_def,aff_def,mul_assoc,kc,mk_C,tip_scale]

omit [Fintype K] in
lemma tipLift_lin (g f j : K → ℂ) (a b : ℂ) (h : ∀ t, g t = a*f t + b*j t) :
    tipLift hQ g = a • tipLift hQ f + b • tipLift hQ j := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp only [tipLift,PiLp.add_apply,PiLp.smul_apply,aff_def,smul_eq_mul]
  split <;> simp [h]

variable [Fintype (AdjoinRoot Q)]

lemma residue_card (hQ : Q ≠ 0) : Fintype.card (AdjoinRoot Q) = Fintype.card K ^ Q.natDegree := by
  rw [← Fintype.card_congr (residueEquiv hQ),Fintype.card_coe,CuspWindow.count]

lemma tip_sum_real (hr : Q.natDegree = r+1) (f : K → ℝ) :
    (∑ t, f (tip hQ t)) = (Fintype.card K:ℝ)^r * ∑ a, f a := by
  have h := tip_sum hQ hr f
  rw [residue_card hQ.ne_zero,hr,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,pow_succ,
    mul_comm _ (Fintype.card K:ℝ),mul_assoc] at h
  exact mul_left_cancel₀ (by positivity : (Fintype.card K:ℝ) ≠ 0) h

lemma tipLift_norm (hr : Q.natDegree = r+1) (g : K → ℂ) :
    ‖tipLift hQ g‖^2 = copies (AdjoinRoot Q)*((Fintype.card K:ℝ)^r * ∑ a, ‖g a‖^2) := by
  rw [tipLift,aff_norm,tip_sum_real hQ hr (fun a => ‖g a‖^2)]

end DSWBlock.Plane

end

end zTipBand

section zSquareClass

/-! Two functions spanning the mean-zero functions on the finite field
that are constant on square classes. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane

def radial (K : Type) [Field K] [Fintype K] (t : K) : ℂ :=
  (if t = 0 then (Fintype.card K:ℂ) else 0) - 1

def qSign (K : Type) [Field K] [Fintype K] (t : K) : ℂ := quadraticChar K t

variable {K : Type} [Field K] [Fintype K] {g : K → ℂ} {u : Kˣ}

lemma char_ne_two (ho : Odd (Fintype.card K)) : ringChar K ≠ 2 :=
  fun he => by have h := FiniteField.even_card_of_char_two he; obtain ⟨k,hk⟩ := ho; omega

lemma q_three (ho : Odd (Fintype.card K)) : (3:ℝ) ≤ Fintype.card K := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨k,hk⟩ := ho
  exact_mod_cast (show 3 ≤ Fintype.card K by omega)

lemma radial_sum (K : Type) [Field K] [Fintype K] : (∑ t, radial K t) = 0 := by
  simp [radial,sum_sub_distrib]

lemma qSign_sum (ho : Odd (Fintype.card K)) : (∑ t, qSign K t) = 0 := by
  rw [show (∑ t, qSign K t) = ((∑ t, quadraticChar K t : ℤ):ℂ) by simp only [qSign,Int.cast_sum],
    quadraticChar_sum_zero (char_ne_two ho),Int.cast_zero]

@[simp] lemma qSign_zero (K : Type) [Field K] [Fintype K] : qSign K 0 = 0 := by
  rw [qSign,quadraticChar_zero,Int.cast_zero]

@[simp] lemma qSign_one (K : Type) [Field K] [Fintype K] : qSign K 1 = 1 := by
  rw [qSign,map_one,Int.cast_one]

lemma qSign_mul (x y : K) : qSign K (x*y) = qSign K x * qSign K y := by
  rw [qSign,qSign,qSign,map_mul,Int.cast_mul]

lemma qSign_sq {x : K} (hx : x ≠ 0) : qSign K x ^ 2 = 1 := by
  rw [qSign,← Int.cast_pow,quadraticChar_sq_one hx,Int.cast_one]

lemma qSign_inv (x : K) : qSign K x⁻¹ = qSign K x := by
  by_cases hx : x = 0
  · simp [hx]
  calc
    _ = qSign K x⁻¹ * qSign K x ^ 2 := by rw [qSign_sq hx,mul_one]
    _ = _ := by rw [sq,← mul_assoc,← qSign_mul,inv_mul_cancel₀ hx,qSign_one,one_mul]

lemma same_class (hs : ∀ (v : Kˣ) t, g (↑v*↑v*t) = g t)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (he : qSign K x = qSign K y) : g x = g y := by
  have hh : quadraticChar K (x*y⁻¹) = 1 := by
    have h : qSign K (x*y⁻¹) = 1 := by
      rw [qSign_mul,qSign_inv,he,← sq,qSign_sq hy]
    unfold qSign at h
    exact_mod_cast h
  obtain ⟨a,ha⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hx (inv_ne_zero hy))).mp hh
  have hn : a ≠ 0 := by
    intro hm
    exact mul_ne_zero hx (inv_ne_zero hy) (by rw [ha,hm,zero_mul])
  have h := hs (Units.mk0 a hn) y
  change g (a*a*y) = _ at h
  rwa [← ha,mul_assoc,inv_mul_cancel₀ hy,mul_one] at h

lemma class_pair (ho : Odd (Fintype.card K)) (hu : quadraticChar K u = -1)
    (hg : (∑ a, g a) = 0) (hs : ∀ (v : Kˣ) t, g (↑v*↑v*t) = g t) :
    ∃ a b : ℂ, ∀ t, g t = a*radial K t + b*qSign K t := by
  let a := -(g 1 + g u)/2
  let b := (g 1 - g u)/2
  let f := fun t => a*radial K t + b*qSign K t
  have he (t : K) (ht : t ≠ 0) : g t = f t := by
    have hr : radial K t = -1 := by rw [radial,ite_eq_right ht,zero_sub]
    have hv : qSign K u = -1 := by rw [qSign,hu,Int.cast_neg,Int.cast_one]
    rcases quadraticChar_dichotomy ht with h|h
    · have hh : qSign K t = 1 := by rw [qSign,h,Int.cast_one]
      rw [same_class hs ht one_ne_zero (hh.trans (qSign_one K).symm)]
      unfold f
      rw [hr,hh]
      unfold a b
      ring
    have hh : qSign K t = -1 := by rw [qSign,h,Int.cast_neg,Int.cast_one]
    rw [same_class hs ht u.ne_zero (hh.trans hv.symm)]
    unfold f
    rw [hr,hh]
    unfold a b
    ring
  refine ⟨a,b,fun t => ?_⟩
  change g t = f t
  by_cases ht : t = 0
  · subst t
    have hf : ∑ x, f x = 0 := by
      simp only [f,sum_add_distrib,← mul_sum,radial_sum,qSign_sum ho,mul_zero,add_zero]
    have ht := hg.trans hf.symm
    rw [← sum_erase_add _ g (mem_univ (0:K)),← sum_erase_add _ f (mem_univ (0:K)),
      sum_congr rfl (fun t h => he t (mem_erase.mp h).1)] at ht
    exact add_left_cancel ht
  exact he t ht

end DSWBlock.Plane

end

end zSquareClass

section zBinaryChar

/-! Two elementary identities for the split and nonsplit binary quadratic
forms, over an arbitrary finite field of odd order. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {D c : K}

lemma two_ne (ho : Odd (Fintype.card K)) : (2:K) ≠ 0 := by
  intro h
  exact char_ne_two ho (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h))

lemma roots_weight (ho : Odd (Fintype.card K)) (x : K) :
    ((univ.filter fun a : K => a^2=x).card:ℂ) = 1+qSign K x := by
  have h := quadraticChar_card_sqrts (char_ne_two ho) x
  rw [Set.toFinset_ofPred] at h
  rw [add_comm,qSign]
  exact_mod_cast h

lemma roots_sum (ho : Odd (Fintype.card K)) (f : K → ℂ) :
    (∑ a, f (a^2)) = ∑ x, (1+qSign K x)*f x := by
  rw [← sum_fiberwise univ (fun a : K => a^2)]
  refine sum_congr rfl fun x _ => ?_
  rw [← roots_weight ho,← nsmul_eq_mul]
  exact (sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2).trans (sum_const _)

lemma square_sum (ho : Odd (Fintype.card K)) (hd : D ≠ 0) (f : K → ℂ) :
    (∑ a, f (D*a^2)) = ∑ x, (1+qSign K D*qSign K x)*f x := by
  have h := roots_sum ho (fun x => f (D*x))
  rw [h]
  refine sum_nbij' (D * ·) (D⁻¹ * ·) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => inv_mul_cancel_left₀ hd _) (fun _ _ => mul_inv_cancel_left₀ hd _) ?_
  intro x _
  rw [qSign_mul,← mul_assoc,← sq,qSign_sq hd,one_mul]

lemma sum_linear (hψ : Good ψ) (b : K) :
    (∑ x, ψ (x*b)) = if b=0 then (Fintype.card K:ℂ) else 0 := by
  have he := AddChar.sum_mulShift b (prim_base hψ)
  rw [Nat.cast_ite,Nat.cast_zero] at he
  exact he

lemma gaussian_scale (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hd : D ≠ 0) (hc : c ≠ 0) :
    (∑ y, ψ (c*(D*y^2))) = qSign K D * ∑ y, ψ (c*y^2) := by
  have hz : (∑ y, ψ (c*y)) = 0 := by
    simp_rw [mul_comm c]
    rw [sum_linear hψ,ite_eq_right hc]
  rw [square_sum ho hd (fun t => ψ (c*t)),roots_sum ho (fun t => ψ (c*t))]
  simp only [add_mul,one_mul,sum_add_distrib,hz,zero_add,mul_sum,mul_assoc]

end DSWBlock.Transfer

end

end zBinaryChar

section zQuadraticCount

/-! Counts for quadratic equations, including linear and constant degeneracies. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer
variable {K : Type} [Field K] [Fintype K]

def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] lemma ind_of {P : Prop} (h : P) : ind P=1 := ite_eq_left h
@[simp] lemma ind_not {P : Prop} (h : ¬P) : ind P=0 := ite_eq_right h

lemma ind_sum {I : Type} [Fintype I] (x : I) : ∑ y, ind (y=x)=1 := by simp [ind]

lemma square_ind (ho : Odd (Fintype.card K)) (x : K) :
    ∑ y : K, ind (y^2=x)=1+qSign K x := by
  rw [← roots_weight ho]
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma sign_square {x : K} (hx : x ≠ 0) : qSign K (x^2)=1 := by
  rw [sq,qSign_mul,← sq,qSign_sq hx]

lemma affine_sum (f : K → ℂ) (a b : K) (ha : a ≠ 0) : ∑ x, f (a*x+b)=∑ x, f x :=
  Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) f

lemma ind_quad (ho : Odd (Fintype.card K)) (a b c : K) :
    (∑ x, ind (a*x^2+b*x+c=0)) =
      1 + qSign K (b^2-4*a*c) - ind (a=0) +
        Fintype.card K * ind (a=0 ∧ b=0 ∧ c=0) := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      by_cases hc : c=0 <;> simp [ind,hc]
    have he := affine_sum (fun z : K => ind (z=0)) b c hb
    rw [ind_sum] at he
    rw [ind_not (show ¬((0:K)=0 ∧ b=0 ∧ c=0) from fun h => hb h.2.1),ind_of rfl]
    simp only [zero_mul,zero_add,mul_zero,sub_zero,sign_square hb,he]
    ring
  have h₀ := two_ne ho
  have he (x : K) : a*x^2+b*x+c=0 ↔ (2*a*x+b)^2=b^2-4*a*c := by
    constructor
    · intro h
      linear_combination 4*a*h
    intro h
    apply mul_left_cancel₀ (show 4*a ≠ 0 by
      rw [show (4:K)=2^2 by ring]; exact mul_ne_zero (pow_ne_zero _ h₀) ha)
    rw [mul_zero]
    linear_combination h
  simp only [he,ind_not ha,ind_not (show ¬(a=0 ∧ b=0 ∧ c=0) from fun h => ha h.1),
    sub_zero,mul_zero,add_zero]
  rw [affine_sum (fun y : K => ind (y^2=b^2-4*a*c)) _ b (mul_ne_zero h₀ ha),square_ind ho]

end DSWBlock.Mixed

end

end zQuadraticCount

section zSignCount

/-! Elementary quadratic character sums by counting proportional values. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Mixed
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {a b : K}

lemma sign_ratio (ho : Odd (Fintype.card K)) (x y : K) :
    qSign K (x*y)=∑ v, qSign K v * ind (x=v*y) := by
  by_cases hy : y=0
  · subst y
    simp only [mul_zero,← sum_mul,qSign_sum ho,zero_mul,qSign_zero]
  simp only [show ∀ v, x=v*y ↔ v=x/y from fun _ => eq_comm.trans (eq_div_iff hy).symm]
  simp only [ind,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [div_eq_mul_inv,qSign_mul x y⁻¹,qSign_inv,qSign_mul]

lemma sum_ratio (ho : Odd (Fintype.card K)) (f g : K → K) :
    (∑ x, qSign K (f x * g x)) = ∑ v, qSign K v*∑ x, ind (f x=v*g x) := by
  simp only [sign_ratio ho,mul_sum]
  rw [sum_comm]

lemma sign_product (ho : Odd (Fintype.card K)) (a : K) (hb : b ≠ 0) :
    ∑ x, qSign K ((a*x+b)*x) = -qSign K a := by
  have he (v : K) : ∑ x, ind (a*x+b=v*x)=1-ind (v=a) := by
    by_cases h : v=a
    · simp [ind,h,hb]
    have hz := sub_ne_zero.mpr h
    have hx (x : K) : a*x+b=v*x ↔ x=b/(v-a) := by
      rw [eq_div_iff hz]
      constructor <;> intro h₁
      · linear_combination -h₁
      linear_combination -h₁
    simp only [hx,ind_sum,ind_not h,sub_zero]
  rw [sum_ratio ho (fun x => a*x+b) (fun x => x)]
  simp only [he,mul_sub,mul_one,sum_sub_distrib,qSign_sum ho,zero_sub]
  simp [ind]

lemma sign_shift_sq (ho : Odd (Fintype.card K)) (a b : K) :
    (∑ x, qSign K ((x-a)^2-b)) = -1 + Fintype.card K * ind (b=0) := by
  refine (Equiv.sum_comp (Equiv.subRight a) (fun x => qSign K (x^2-b))).trans ?_
  by_cases hb : b=0
  · subst b
    rw [Lin.units_sum]
    simp [sign_square,ind,Lin.units_cast]
    ring
  have he : ∑ y, qSign K (y-b)=0 :=
    (Equiv.sum_comp (Equiv.subRight b) (qSign K)).trans (qSign_sum ho)
  have hx := sign_product ho 1 (neg_ne_zero.mpr hb)
  simp only [one_mul,← sub_eq_add_neg,qSign_mul,qSign_one] at hx
  rw [roots_sum ho (fun t => qSign K (t-b)),ind_not hb,mul_zero,add_zero]
  simp only [add_mul,one_mul,sum_add_distrib,he,zero_add]
  simpa only [mul_comm] using hx

end DSWBlock.Mixed

end

end zSignCount
