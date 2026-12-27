import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup022NormCircle

section zLocalOrigin

/-! Primitive character sums over the units of a finite local ring. -/

noncomputable section
open Finset IsLocalRing
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] [IsLocalRing R]
variable {χ φ : AddChar R ℂ}

lemma unit_sum_zero (hχ : χ.IsPrimitive) {t : R} (ht : t ≠ 0) (hn : ¬IsUnit t) :
    (∑ a : R with IsUnit a, χ a) = 0 := by
  obtain ⟨b,hb⟩ := prim_witness hχ ht
  have hs : ∀ a : R, IsUnit (a+t*b) ↔ IsUnit a := by
    intro a
    rw [← residue_ne_zero_iff_isUnit,← residue_ne_zero_iff_isUnit,map_add,map_mul,
      not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp hn),zero_mul,add_zero]
  have he := Equiv.sum_comp (Equiv.addRight (t*b)) (fun a => if IsUnit a then χ a else 0)
  simp only [Equiv.coe_addRight,hs,AddChar.map_add_eq_mul,← sum_filter,← sum_mul] at he
  exact (mul_eq_zero.mp (show (∑ a : R with IsUnit a, χ a) * (χ (t*b)-1) = 0 by
    rw [mul_sub,mul_one,he,sub_self])).resolve_right (sub_ne_zero.mpr hb)

lemma local_origin (hχ : χ.IsPrimitive) (hf : ∀ t : R, t ≠ 0 → IsUnit t) :
    response χ (0,1) = -(Fintype.card R:ℂ)⁻¹ := by
  have he : (univ.filter IsUnit : Finset R) = univ.erase 0 := by
    ext x
    simpa using (show IsUnit x ↔ x ≠ 0 from ⟨IsUnit.ne_zero, hf x⟩)
  have hz := AddChar.sum_eq_zero_of_ne_one (prim_nontriv hχ)
  rw [← sum_erase_add _ _ (mem_univ (0:R)),AddChar.map_zero_eq_one] at hz
  rw [response_at,he,eq_neg_of_add_eq_zero_left hz,mul_neg_one]

lemma local_origin_eigen (hχ : χ.IsPrimitive) :
    N (response χ) = response χ (0,1) • response χ := by
  have hr := response_reg χ
  have ha := A_response χ
  have hval := local_value hr ha (response_total hχ)
  have hunit : A (W (response χ)) (0,1) = response χ (0,1) * response χ (0,1) := by
    apply mul_left_cancel₀ (card_ne R)
    rw [hval,← mul_assoc]
    by_cases h : ∀ t : R, t ≠ 0 → IsUnit t
    · have hu : (univ.filter (fun t : R => ¬IsUnit t)) = {0} := by
        ext t
        have he : IsUnit t ↔ t ≠ 0 := ⟨IsUnit.ne_zero,h t⟩
        simp [he]
      rw [local_origin hχ h,mul_neg (Fintype.card R:ℂ),mul_inv_cancel₀ (card_ne R),bad,hu,card_singleton,
        Nat.cast_one]
    push Not at h
    obtain ⟨t,ht,hn⟩ := h
    rw [response_at,unit_sum_zero hχ ht hn,mul_zero,mul_zero,mul_zero]
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [N_def,PiLp.smul_apply,smul_eq_mul]
  by_cases hy : IsUnit y
  · rw [affine_value hr.W.A.scale (AA _) x hy,affine_value hr.scale ha x hy,hunit]
  by_cases hx : IsUnit x
  · rw [boundary hr ha hx hy]
    by_cases h : y = 0
    · subst y
      have he : response χ (x,0) = 1 := by
        rw [response,N_def,A_eval]
        simp only [mul_zero,add_zero,W_eval,aff_def,ite_eq_left hx,neg_zero,zero_mul,
          AddChar.map_zero_eq_one,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ (card_ne R)]
      rw [he,mul_one]
    rw [response_at,unit_sum_zero hχ h hy,mul_zero,zero_mul]
  have hn : ¬ IsCoprime x y := fun he => hx (local_prim he hy)
  rw [hr.W.A.vanish _ _ hn,hr.vanish _ _ hn,mul_zero]

end DSWBlock.Plane

end

end zLocalOrigin

section zSmallRing

/-! In a K-algebra of dimension ≤ 3 each nonzero square-zero element
generates a one-dimensional ideal. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (ι : K →+* R) {t : R}

omit [Fintype K] [Fintype R] in
lemma const_inj (ht : t ≠ 0) : Function.Injective (fun a => ι a * t) := by
  intro x y he
  change ι x*t = ι y*t at he
  by_contra hn
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map ι
  apply ht
  apply hu.mul_left_cancel
  rw [mul_zero,map_sub,sub_mul,he,sub_self]

omit [Fintype K] [Fintype R] in
lemma pair_inj (ht : t ≠ 0) {b : R} (hb : ∀ a, ι a*t ≠ b*t) :
    Function.Injective (fun x : K × K => (ι x.1 + ι x.2*b)*t) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ he
  change (ι x + ι y*b)*t = (ι z + ι w*b)*t at he
  by_cases hh : y = w
  · subst w
    rw [add_mul,add_mul] at he
    exact Prod.ext (const_inj ι ht (add_right_cancel he)) rfl
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hh)).map ι
  exfalso
  apply hb ((y-w)⁻¹ * (z-x))
  apply hu.mul_left_cancel
  rw [← mul_assoc,← map_mul,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hh),one_mul,
    map_sub,map_sub]
  linear_combination -he

lemma square_scalar (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (ht : t ≠ 0) (hs : t^2 = 0) (b : R) : ∃ a, ι a*t = b*t := by
  by_contra! hn
  let f := fun x : K × K => ι x.1 + ι x.2*b
  have h : Function.Injective (fun x : (K × K) × (K × K) => f x.1 + f x.2*t) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    change f x + f y*t = f z + f w*t at he
    have hx : x = z := by
      apply pair_inj ι ht hn
      change f x * t = f z * t
      have he' := congrArg (· * t) he
      simpa only [add_mul,mul_assoc,← sq,hs,mul_zero,add_zero] using he'
    subst z
    exact Prod.ext rfl (pair_inj ι ht hn (add_left_cancel he))
  have hc := (Fintype.card_le_of_injective _ h).trans hR
  simp only [Fintype.card_prod,show ∀ n : ℕ, n*n*(n*n) = n^3*n by intro n; ring] at hc
  exact (not_lt.mpr hc) ((lt_mul_iff_one_lt_right (by positivity)).mpr Fintype.one_lt_card)

include ι in
lemma square_card (ht : t ≠ 0) (hs : t^2 = 0) : Fintype.card K ^ 2 ≤ Fintype.card R := by
  have hi : Function.Injective (fun p : K × K => ι p.1 + ι p.2*t) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change ι a + ι b*t = ι c + ι d*t at he
    have ha : a = c := by
      apply const_inj ι ht
      have hh := congrArg (· * t) he
      simpa only [add_mul,mul_assoc,← sq,hs,mul_zero,add_zero] using hh
    subst c
    exact Prod.ext rfl (const_inj ι ht (add_left_cancel he))
  simpa only [Fintype.card_prod,sq] using Fintype.card_le_of_injective _ hi

end DSWBlock.Plane

end

end zSmallRing

section zSquareLine

/-! In a small local ring admitting a primitive character, all square-zero
elements lie on a single line over the ground field. -/

noncomputable section
open Finset IsLocalRing
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R] [IsLocalRing R]
variable (ι : K →+* R) {t : R} {χ : AddChar R ℂ}

def nils (R : Type) [CommRing R] [Fintype R] := univ.filter (fun t : R => t^2 = 0)

omit [Fintype K] [Fintype R] in
lemma residue_scalar {a : K} {b : R} (ht : t ≠ 0) (he : ι a*t = b*t) :
    residue R (ι a) = residue R b := by
  rw [← sub_eq_zero,← map_sub]
  by_contra hn
  apply ht
  apply ((residue_ne_zero_iff_isUnit _).mp hn).mul_left_cancel
  rw [mul_zero,sub_mul,he,sub_self]

lemma common_scalar (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (ht : t ≠ 0) (hs : t^2 = 0) (b : R) :
    ∃ a, ∀ x : R, x^2 = 0 → ι a*x = b*x := by
  obtain ⟨a,ha⟩ := square_scalar ι hR ht hs b
  refine ⟨a,fun x hx => ?_⟩
  by_cases h : x = 0
  · rw [h,mul_zero,mul_zero]
  obtain ⟨c,hc⟩ := square_scalar ι hR h hx b
  have he : a = c := ((residue R).comp ι).injective
    ((residue_scalar ι ht ha).trans (residue_scalar ι h hc).symm)
  rwa [he]

lemma nil_line (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (ht : t ≠ 0) (hs : t^2 = 0) (hχ : χ.IsPrimitive) :
    nils R = univ.image (fun a : K => ι a*t) := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul_pow,hs,mul_zero]⟩
  rw [card_image_of_injective _ (const_inj ι ht),card_univ]
  have h := AddChar.card_addChar_le K ℂ
  rw [← card_univ] at h
  apply le_trans _ h
  apply card_le_card_of_injOn (fun x : R => (χ.mulShift x).compAddMonoidHom ι.toAddMonoidHom)
    (fun _ _ => mem_univ _)
  intro x hx y hy he
  apply AddChar.to_mulShift_inj_of_isPrimitive hχ
  ext b
  obtain ⟨a,ha⟩ := common_scalar ι hR ht hs b
  have hxy : χ (x*ι a) = χ (y*ι a) := congrArg (fun c : AddChar K ℂ => c a) he
  rw [AddChar.mulShift_apply,AddChar.mulShift_apply,mul_comm x,mul_comm y,
    ← ha x (mem_filter.mp hx).2,← ha y (mem_filter.mp hy).2,mul_comm _ x,mul_comm _ y]
  exact hxy

include ι in
lemma nil_sum (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (ht : t ≠ 0) (hs : t^2 = 0) (hχ : χ.IsPrimitive) :
    ∑ x ∈ nils R, χ x = 0 := by
  rw [nil_line ι hR ht hs hχ,sum_image (const_inj ι ht).injOn]
  let φ := (χ.mulShift t).compAddMonoidHom ι.toAddMonoidHom
  have hn : φ ≠ 1 := by
    obtain ⟨b,hb⟩ := prim_witness hχ ht
    obtain ⟨a,ha⟩ := square_scalar ι hR ht hs b
    intro he
    apply hb
    rw [mul_comm,← ha,mul_comm]
    exact congrArg (fun c : AddChar K ℂ => c a) he
  simp_rw [mul_comm _ t]
  exact AddChar.sum_eq_zero_of_ne_one hn

end DSWBlock.Plane

end

end zSquareLine

section zLocalCov

/-! Covariance of the affine primitive modes over local rings. -/

noncomputable section
open Finset IsLocalRing
open scoped Classical ComplexConjugate
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R] [IsLocalRing R]
variable {χ φ : AddChar R ℂ}

omit [Fintype R] [IsLocalRing R] in
lemma square_zero_of_nonred (hr : ¬IsReduced R) :
    ∃ t : R, t ≠ 0 ∧ t^2 = 0 := by
  rw [isReduced_iff_pow_one_lt 2 (by decide)] at hr
  push Not at hr
  obtain ⟨t,hs,ht⟩ := hr
  exact ⟨t,ht,hs⟩

omit [Fintype R] in
lemma square_nonunit {t : R} (hs : t^2 = 0) : ¬IsUnit t :=
  fun h => (h.pow 2).ne_zero hs

lemma reduced_field (hr : IsReduced R) (t : R) (ht : t ≠ 0) : IsUnit t :=
  isUnit_iff_exists_inv.mpr
    ((IsArtinianRing.isField_of_isReduced_of_isLocalRing R).mul_inv_cancel ht)

lemma cov_field (hr : IsReduced R) (hχ : χ.IsPrimitive) (hφ : φ.IsPrimitive) :
    covariance χ φ = 1 + (Fintype.card R:ℂ)⁻¹ := by
  have hi : ∑ t ∈ univ.erase (0 : R), conj (χ t) = -1 := by
    have hz := congrArg (starRingEnd ℂ) (AddChar.sum_eq_zero_of_ne_one (prim_nontriv hχ))
    rw [map_sum,map_zero,← sum_erase_add _ _ (mem_univ (0:R)),AddChar.map_zero_eq_one,map_one] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have he : ∑ t ∈ univ.erase (0:R), conj (χ t) * response φ (-1,t) =
      ∑ t ∈ univ.erase (0:R), conj (χ t) * (-(Fintype.card R:ℂ)⁻¹) := by
    apply sum_congr rfl
    intro t ht
    rw [affine_value (response_reg φ).scale (A_response φ) _
      (reduced_field hr t (mem_erase.mp ht).1),local_origin hφ (reduced_field hr)]
  rw [covariance,← sum_erase_add _ _ (mem_univ (0:R)),he,← sum_mul,hi,neg_mul_neg,one_mul,
    response_nonunit hφ (not_isUnit_zero),AddChar.map_zero_eq_one,map_one]
  simp [add_comm]

lemma cov_nonsimple (hr : ¬IsReduced R) (hφ : φ.IsPrimitive) :
    covariance χ φ = ∑ t ∈ nils R, (φ / χ) t := by
  obtain ⟨a,ha,hs⟩ := square_zero_of_nonred hr
  rw [covariance,nils,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : IsUnit t
  · rw [affine_value (response_reg φ).scale (A_response φ) _ ht,response_at,
      unit_sum_zero hφ ha (square_nonunit hs),mul_zero,mul_zero,
      ite_eq_right (fun h => square_nonunit h ht)]
  rw [response_nonunit hφ ht,AddChar.div_apply,AddChar.map_neg_eq_conj,mul_ite,mul_zero,
    mul_comm (conj _)]

lemma cov_nil_diag (ι : K →+* R) (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (hr : ¬IsReduced R) (hχ : χ.IsPrimitive) : covariance χ χ = Fintype.card K := by
  obtain ⟨t,ht,hs⟩ := square_zero_of_nonred hr
  rw [cov_nonsimple hr hχ,div_self',nil_line ι hR ht hs hχ]
  simp only [one_apply,sum_const,card_image_of_injective _ (const_inj ι ht),card_univ,
    nsmul_eq_mul,mul_one]

include K in
lemma cov_nil_off (ι : K →+* R) (hR : Fintype.card R ≤ Fintype.card K ^ 3)
    (hr : ¬IsReduced R) (hφ : φ.IsPrimitive) (h : (φ/χ).IsPrimitive) :
    covariance χ φ = 0 := by
  obtain ⟨t,ht,hs⟩ := square_zero_of_nonred hr
  rw [cov_nonsimple hr hφ,nil_sum ι hR ht hs h]

end DSWBlock.Plane

end

end zLocalCov

section zModeData

/-! A set of bounds stable under products and equivalences of small rings. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane

structure ModeData (R : Type) [CommRing R] [Fintype R] (q : ℝ) (n : ℕ) (μ β : ℝ) : Prop where
  nonneg : 0 ≤ β
  eigen : ∀ χ : AddChar R ℂ, χ.IsPrimitive → N (response χ) = (μ:ℂ) • response χ
  diag : ∀ χ : AddChar R ℂ, χ.IsPrimitive → covariance χ χ = β
  fieldPart : IsReduced R → |μ| = (q^n)⁻¹ ∧ β ≤ (1 + q⁻¹)^n ∧
    ∀ χ φ : AddChar R ℂ, χ.IsPrimitive → φ.IsPrimitive → covariance χ φ = β
  nilPart : ¬ IsReduced R → 2 ≤ n ∧ μ = 0 ∧ β ≤ q*(1 + q⁻¹)^(n-2) ∧
    ∀ χ φ : AddChar R ℂ, χ.IsPrimitive → φ.IsPrimitive → (φ/χ).IsPrimitive → covariance χ φ = 0

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R] {n : ℕ}
variable (ι : K →+* R)

include ι in
lemma local_modes [IsLocalRing R] (he : Fintype.card R = Fintype.card K ^ n)
    (hn : n ≤ 3) : ∃ μ β, ModeData R (Fintype.card K) n μ β := by
  have hR : Fintype.card R ≤ Fintype.card K ^ 3 :=
    he.le.trans ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mpr hn)
  have hpos : 0 < (Fintype.card K:ℝ) := by positivity
  have hr : 1 ≤ n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at he
    exact Fintype.one_lt_card.ne he.symm
  have hk : (Fintype.card K:ℝ) ≤ Fintype.card R := by
    exact_mod_cast Fintype.card_le_of_injective _ ι.injective
  by_cases h : IsReduced R
  · refine ⟨-(Fintype.card R:ℝ)⁻¹,1+(Fintype.card R:ℝ)⁻¹,by positivity,?_,?_,?_,
      fun hh => (hh h).elim⟩
    · intro χ hχ
      rw [local_origin_eigen hχ,local_origin hχ (reduced_field h)]
      push_cast
      rfl
    · intro χ hχ
      push_cast
      exact cov_field h hχ hχ
    · intro _
      refine ⟨?_,?_,?_⟩
      · rw [abs_neg,abs_of_pos (by positivity),he,Nat.cast_pow]
      · apply le_trans _ (le_self_pow₀ (by linarith [inv_pos.mpr hpos] :
          (1:ℝ) ≤ 1 + (Fintype.card K:ℝ)⁻¹) (by omega : n ≠ 0))
        exact add_le_add_right (one_div_le_one_div_of_le hpos hk |>.trans_eq (one_div _)
          |>.trans' (one_div _).ge) _
      · intro χ φ hχ hφ
        push_cast
        exact cov_field h hχ hφ
  obtain ⟨t,ht,hs⟩ := square_zero_of_nonred h
  refine ⟨0,Fintype.card K,by positivity,?_,?_,fun hh => (h hh).elim,?_⟩
  · intro χ hχ
    rw [local_origin_eigen hχ,response_at,unit_sum_zero hχ ht (square_nonunit hs),
      mul_zero,Complex.ofReal_zero]
  · intro χ hχ
    push_cast
    exact cov_nil_diag ι hR h hχ
  · intro _
    refine ⟨(Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp
      ((square_card ι ht hs).trans he.le),rfl,?_,?_⟩
    · exact le_mul_of_one_le_right hpos.le (one_le_pow₀ (by linarith [inv_pos.mpr hpos]))
    exact fun _ _ _ hφ hd => cov_nil_off ι hR h hφ hd

end DSWBlock.Plane

end

end zModeData

section zModeProd

/-! Factorization of primitive modes over a product of rings. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] {χ φ : AddChar (R × S) ℂ}

def onL (χ : AddChar (R × S) ℂ) := χ.compAddMonoidHom (AddMonoidHom.inl R S)
def onR (χ : AddChar (R × S) ℂ) := χ.compAddMonoidHom (AddMonoidHom.inr R S)

lemma primL (h : χ.IsPrimitive) : (onL χ).IsPrimitive := by
  intro a ha he
  refine h (show (a,(0:S)) ≠ 0 from fun hx => ha (congrArg Prod.fst hx)) ?_
  ext ⟨x,y⟩
  have hh : χ (a*x,0) = 1 := congrArg (fun c : AddChar R ℂ => c x) he
  simpa [AddChar.mulShift_apply] using hh

lemma primR (h : χ.IsPrimitive) : (onR χ).IsPrimitive := by
  intro a ha he
  refine h (show ((0:R),a) ≠ 0 from fun hx => ha (congrArg Prod.snd hx)) ?_
  ext ⟨x,y⟩
  have hh : χ (0,a*y) = 1 := congrArg (fun c : AddChar S ℂ => c y) he
  simpa [AddChar.mulShift_apply] using hh

lemma onL_div : onL (φ/χ) = onL φ / onL χ := by
  ext x
  simp [onL,AddChar.div_apply]

lemma onR_div : onR (φ/χ) = onR φ / onR χ := by
  ext x
  simp [onR,AddChar.div_apply]

lemma char_prod (χ : AddChar (R × S) ℂ) (x : R) (u : S) :
    χ (x,u) = onL χ x * onR χ u := by
  change χ (x,u) = χ (x,0) * χ (0,u)
  rw [← AddChar.map_add_eq_mul]
  simp

lemma inv_map_unit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : R} (h : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  apply (h.map f).mul_left_cancel
  rw [← map_mul,Ring.mul_inverse_cancel _ h,map_one,Ring.mul_inverse_cancel _ (h.map f)]

lemma aff_prod (χ : AddChar (R × S) ℂ) (a : R × R) (b : S × S) :
    aff χ (xy a b) = aff (onL χ) a * aff (onR χ) b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  rw [xy,aff_def,aff_def,aff_def]
  by_cases hy : IsUnit y
  · by_cases hv : IsUnit v
    · have h : IsUnit (y,v) := Prod.isUnit_iff.mpr ⟨hy,hv⟩
      have he : Ring.inverse (y,v) = (Ring.inverse y,Ring.inverse v) :=
        Prod.ext (inv_map_unit (RingHom.fst _ _) h) (inv_map_unit (RingHom.snd _ _) h)
      rw [ite_eq_left h,ite_eq_left hy,ite_eq_left hv,he,Prod.mk_mul_mk,char_prod]
    simp [Prod.isUnit_iff,hv]
  simp [Prod.isUnit_iff,hy]

variable [Fintype R] [Fintype S]

lemma N_prod {F : Vec (R × S)} {G : Vec R} {H : Vec S}
    (he : ∀ a b, F (xy a b) = G a * H b) (a : R × R) (b : S × S) :
    N F (xy a b) = N G a * N H b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  rw [xy,N_eval,N_eval,N_eval,Fintype.card_prod,Nat.cast_mul,mul_inv,Fintype.sum_prod_type,
    mul_mul_mul_comm (Fintype.card R:ℂ)⁻¹ _ (Fintype.card S:ℂ)⁻¹, sum_mul]
  apply congrArg
  simp_rw [mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => he (-y,x+r*y) (-v,u+s*v)

lemma response_prod (χ : AddChar (R × S) ℂ) (a : R × R) (b : S × S) :
    response χ (xy a b) = response (onL χ) a * response (onR χ) b := N_prod (aff_prod χ) a b

lemma cov_prod (χ φ : AddChar (R × S) ℂ) :
    covariance χ φ = covariance (onL χ) (onL φ) * covariance (onR χ) (onR φ) := by
  rw [covariance,covariance,covariance,Fintype.sum_prod_type,sum_mul]
  simp_rw [mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  change conj (χ (r,s)) * response φ (xy (-1,r) (-1,s)) = _
  rw [char_prod,map_mul,response_prod,mul_mul_mul_comm]

end DSWBlock.Plane

end

end zModeProd

section zDataProd

/-! Propagation of the quantitative bounds through products. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
variable {m n : ℕ} {q a b u v : ℝ}

omit [Fintype R] [Fintype S] in
lemma red_prod : IsReduced (R × S) ↔ IsReduced R ∧ IsReduced S := by
  simp only [isReduced_iff_pow_one_lt 2 (by decide)]
  constructor
  · intro h
    exact ⟨fun r hr => congrArg Prod.fst (h (r,0) (Prod.ext hr (by simp))),
      fun s hs => congrArg Prod.snd (h (0,s) (Prod.ext (by simp) hs))⟩
  rintro ⟨h,k⟩ ⟨r,s⟩ he
  exact Prod.ext (h r (congrArg Prod.fst he)) (k s (congrArg Prod.snd he))

lemma ModeData.prod (hr : ModeData R q m a u) (hs : ModeData S q n b v)
    (hp : 0 < q) (hmn : m+n ≤ 3) : ModeData (R × S) q (m+n) (a*b) (u*v) where
  nonneg := mul_nonneg hr.nonneg hs.nonneg
  eigen χ h := by
    rw [Complex.ofReal_mul]
    refine slices_ext fun x y => ?_
    rw [N_prod (response_prod χ),hr.eigen _ (primL h),hs.eigen _ (primR h),
      PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      response_prod,mul_mul_mul_comm]
  diag χ h := by rw [cov_prod,hr.diag _ (primL h),hs.diag _ (primR h),Complex.ofReal_mul]
  fieldPart h := by
    obtain ⟨hx,hy⟩ := red_prod.mp h
    obtain ⟨ha,hu,he⟩ := hr.fieldPart hx
    obtain ⟨hb,hv,hf⟩ := hs.fieldPart hy
    refine ⟨by rw [abs_mul,ha,hb,pow_add,mul_inv],?_,?_⟩
    · rw [pow_add]
      exact mul_le_mul hu hv hs.nonneg (by positivity)
    intro χ φ hχ hφ
    rw [cov_prod,he _ _ (primL hχ) (primL hφ),hf _ _ (primR hχ) (primR hφ),Complex.ofReal_mul]
  nilPart h := by
    by_cases hx : IsReduced R
    · have hy : ¬IsReduced S := fun hy => h (red_prod.mpr ⟨hx,hy⟩)
      obtain ⟨hn,hb,hv,hf⟩ := hs.nilPart hy
      have hu := (hr.fieldPart hx).2.1
      refine ⟨by omega,by rw [hb,mul_zero],?_,?_⟩
      · apply (mul_le_mul hu hv hs.nonneg (by positivity)).trans_eq
        rw [show m+n-2 = m+(n-2) by omega,pow_add]
        ring
      intro χ φ hχ hφ hd
      have k := primR hd
      rw [onR_div] at k
      rw [cov_prod,hf _ _ (primR hχ) (primR hφ) k,mul_zero]
    obtain ⟨hm,ha,hu,he⟩ := hr.nilPart hx
    have hy : IsReduced S := by
      by_contra hn
      have hh := (hs.nilPart hn).1
      omega
    have hv := (hs.fieldPart hy).2.1
    refine ⟨by omega,by rw [ha,zero_mul],?_,?_⟩
    · apply (mul_le_mul hu hv hs.nonneg (by positivity)).trans_eq
      rw [show m+n-2 = (m-2)+n by omega,pow_add,mul_assoc]
    intro χ φ hχ hφ hd
    have k := primL hd
    rw [onL_div] at k
    rw [cov_prod,he _ _ (primL hχ) (primL hφ) k,zero_mul]

end DSWBlock.Plane

end

end zDataProd

section zDataEquiv

/-! Transport the estimates along ring isomorphisms. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] (e : S ≃+* R)
variable {χ φ : AddChar R ℂ}

def onEquiv (χ : AddChar R ℂ) := χ.compAddMonoidHom e.toRingHom.toAddMonoidHom

lemma onEquiv_div : onEquiv e (φ/χ) = onEquiv e φ / onEquiv e χ := by
  ext x
  simp [onEquiv,AddChar.div_apply]

lemma primEquiv (h : χ.IsPrimitive) : (onEquiv e χ).IsPrimitive := by
  intro a ha he
  apply h (show e a ≠ 0 by simpa using ha)
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  have hh : χ (e (a*x)) = 1 := congrArg (fun c : AddChar S ℂ => c x) he
  simpa [AddChar.mulShift_apply] using hh

lemma aff_equiv (χ : AddChar R ℂ) :
    aff (onEquiv e χ) = changeRing e (aff χ) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [aff_def,changeRing_eval,aff_def]
  by_cases hy : IsUnit y
  · rw [ite_eq_left hy,ite_eq_left (hy.map e)]
    change χ (e.toRingHom (x*Ring.inverse y)) = _
    rw [map_mul,inv_map_unit e.toRingHom hy]
    rfl
  have hn : ¬IsUnit (e y) := fun h => hy (by simpa using h.map e.symm)
  rw [ite_eq_right hy,ite_eq_right hn]

variable [Fintype R] [Fintype S]

lemma N_equiv (F : Vec R) : N (changeRing e F) = changeRing e (N F) := by
  rw [N_def,W_changeRing,A_changeRing,N_def]

lemma response_equiv (χ : AddChar R ℂ) :
    response (onEquiv e χ) = changeRing e (response χ) := by
  rw [response,aff_equiv,N_equiv,response]

lemma cov_equiv (χ φ : AddChar R ℂ) :
    covariance (onEquiv e χ) (onEquiv e φ) = covariance χ φ := by
  rw [covariance,covariance,response_equiv]
  exact Fintype.sum_equiv e.toEquiv _ _ fun t => by simp [onEquiv]

include e in
lemma ModeData.equiv {n : ℕ} {q μ β : ℝ} (hs : ModeData S q n μ β) : ModeData R q n μ β where
  nonneg := hs.nonneg
  eigen χ hχ := by
    have h := hs.eigen _ (primEquiv e hχ)
    rw [response_equiv,N_equiv] at h
    refine PiLp.ext fun ⟨x,y⟩ => ?_
    obtain ⟨r,rfl⟩ := e.surjective x
    obtain ⟨s,rfl⟩ := e.surjective y
    exact congrArg (fun F : Vec S => F (r,s)) h
  diag χ hχ := by rw [← cov_equiv e,hs.diag _ (primEquiv e hχ)]
  fieldPart hr := by
    obtain ⟨ha,hb,hc⟩ := hs.fieldPart (isReduced_of_injective e e.injective)
    refine ⟨ha,hb,?_⟩
    intro χ φ hχ hφ
    rw [← cov_equiv e,hc _ _ (primEquiv e hχ) (primEquiv e hφ)]
  nilPart hr := by
    obtain ⟨hn,ha,hb,hc⟩ := hs.nilPart (fun _ => hr (isReduced_of_injective e.symm e.symm.injective))
    refine ⟨hn,ha,hb,?_⟩
    intro χ φ hχ hφ hd
    have hh := primEquiv e hd
    rw [onEquiv_div] at hh
    rw [← cov_equiv e,hc _ _ (primEquiv e hχ) (primEquiv e hφ) hh]

end DSWBlock.Plane

end

end zDataEquiv

section zDataFinite

/-! Uniform control of all affine primitive modes in degrees one to three. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] [Nontrivial R]
variable {K : Type} [Field K] [Fintype K]

lemma card_power (ι : K →+* R) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card R = Fintype.card K ^ m := by
  let := ι.toAlgebra
  let : Module.Finite K R := Module.Finite.of_finite
  exact ⟨Module.finrank K R,Module.finrank_pos,Module.card_eq_pow_finrank⟩

theorem small_modes (ι : K →+* R) {n : ℕ}
    (he : Fintype.card R = Fintype.card K ^ n) (hn : n ≤ 3) :
    ∃ μ β, ModeData R (Fintype.card K) n μ β := by
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hl : IsLocalRing R
    · exact local_modes ι he hn
    obtain ⟨x,y,hx,hy,hp,hc⟩ := split_nonlocal hl
    let R₁ := R ⧸ Ideal.span {x}
    let R₂ := R ⧸ Ideal.span {y}
    have h₁ : Nontrivial R₁ := Ideal.Quotient.nontrivial_iff.mpr
      (mt Ideal.span_singleton_eq_top.mp hx)
    have h₂ : Nontrivial R₂ := Ideal.Quotient.nontrivial_iff.mpr
      (mt Ideal.span_singleton_eq_top.mp hy)
    let := Fintype.ofSurjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    let := Fintype.ofSurjective (Ideal.Quotient.mk (Ideal.span {y})) Ideal.Quotient.mk_surjective
    let e := splitRing hp hc
    let ι₁ : K →+* R₁ := (Ideal.Quotient.mk _).comp ι
    let ι₂ : K →+* R₂ := (Ideal.Quotient.mk _).comp ι
    obtain ⟨i,hi,hei⟩ := card_power ι₁
    obtain ⟨j,hj,hej⟩ := card_power ι₂
    have hm : n = i+j := by
      apply Nat.pow_right_injective (a := Fintype.card K) Fintype.one_lt_card
      change Fintype.card K ^ n = Fintype.card K ^ (i+j)
      rw [← he,pow_add,← hei,← hej,← Fintype.card_prod]
      exact Fintype.card_congr e.toEquiv
    obtain ⟨a,u,hu⟩ := ih i (by omega) ι₁ hei (by omega)
    obtain ⟨b,v,hv⟩ := ih j (by omega) ι₂ hej (by omega)
    rw [hm]
    exact ⟨a*b,u*v,(hu.prod hv (by positivity) (by omega)).equiv e.symm⟩

end DSWBlock.Plane

end

end zDataFinite

section zBand

/-! The affine span of a family of separated primitive additive characters. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {χ : Kˣ → AddChar R ℂ} {G : Vec R} {μ β q : ℝ} {n : ℕ}

structure Family (χ : Kˣ → AddChar R ℂ) : Prop where
  prim : ∀ a, (χ a).IsPrimitive
  sep : ∀ a b, a ≠ b → (χ b / χ a).IsPrimitive

def band (χ : Kˣ → AddChar R ℂ) (c : Kˣ → ℂ) :=
  ∑ a : Kˣ, c a • aff (χ a)

omit [Fintype R] in
lemma band_at (χ : Kˣ → AddChar R ℂ) (c : Kˣ → ℂ) :
    band χ c (0,1) = ∑ a, c a := by
  rw [band,eval_sum]
  simp [PiLp.smul_apply,AddChar.map_zero_eq_one]

lemma N_band (χ : Kˣ → AddChar R ℂ) (c : Kˣ → ℂ) :
    N (band χ c) = ∑ a, c a • response (χ a) := by
  simp only [band,map_sum,map_smul,response]

lemma ModeData.band_eigen (hd : ModeData R q n μ β) (hf : Family χ) (c : Kˣ → ℂ) :
    N (N (band χ c)) = (μ:ℂ) • N (band χ c) := by
  rw [N_band,map_sum,smul_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul,hd.eigen _ (hf.prim a),smul_comm]

lemma ModeData.resp_norm (hd : ModeData R q n μ β) {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) :
    ‖response ψ‖^2 = copies R * β := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),response_inner,hd.diag ψ hp]
  simp

lemma ModeData.resp_eq (hd : ModeData R q n μ β) (hr : IsReduced R)
    {ψ φ : AddChar R ℂ} (hp : ψ.IsPrimitive) (hh : φ.IsPrimitive) :
    response ψ = response φ := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hc := (hd.fieldPart hr).2.2
  rw [inner_sub_left,inner_sub_right,inner_sub_right,response_inner,response_inner,
    response_inner,response_inner,hc ψ ψ hp hp,hc ψ φ hp hh,hc φ ψ hh hp,hc φ φ hh hh,
    sub_self]

lemma ModeData.red_norm (hd : ModeData R q n μ β) (hr : IsReduced R)
    (hf : Family χ) (c : Kˣ → ℂ) :
    ‖N (band χ c)‖^2 = ‖band χ c (0,1)‖^2 * (copies R * β) := by
  rw [N_band,band_at]
  have he : (∑ a, c a • response (χ a)) = (∑ a, c a) • response (χ 1) := by
    rw [sum_smul]
    exact sum_congr rfl fun a _ => by rw [hd.resp_eq hr (hf.prim a) (hf.prim 1)]
  rw [he,norm_smul,mul_pow,hd.resp_norm (hf.prim 1)]

lemma ModeData.nil_norm (hd : ModeData R q n μ β) (hr : ¬IsReduced R)
    (hf : Family χ) (c : Kˣ → ℂ) :
    ‖N (band χ c)‖^2 = (∑ a, ‖c a‖^2) * (copies R * β) := by
  rw [N_band,squares,sum_mul]
  · exact sum_congr rfl fun a _ => by rw [norm_smul,mul_pow,hd.resp_norm (hf.prim a)]
  intro a _ b _ hn
  rw [inner_smul_left,inner_smul_right,response_inner,
    (hd.nilPart hr).2.2.2 _ _ (hf.prim a) (hf.prim b) (hf.sep a b hn)]
  simp

lemma band_norm [Nontrivial R] (hf : Family χ) (c : Kˣ → ℂ) :
    ‖band χ c‖^2 = (∑ a, ‖c a‖^2) * (copies R * Fintype.card R) := by
  rw [band,squares,sum_mul]
  · exact sum_congr rfl fun a _ => by rw [norm_smul,mul_pow,mode_norm]
  intro a _ b _ hn
  have hh : χ b / χ a ≠ 1 := by
    simpa only [AddChar.mulShift_one] using (hf.sep a b hn) (one_ne_zero : (1:R) ≠ 0)
  rw [inner_smul_left,inner_smul_right,mode_inner,AddChar.sum_eq_zero_of_ne_one hh]
  simp

end DSWBlock.Plane

end

end zBand

section zModeRatio

/-! The contribution from the complete translation average in degree three. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] {K : Type} [Field K] [Fintype K]
variable {μ β q : ℝ} {χ : Kˣ → AddChar R ℂ}

lemma cubic_pos (hq : 3 ≤ q) (h : μ ≤ (q^3)⁻¹) : 0 < 1-q*μ := by
  have hp : 0 < q := by linarith
  have hi : q*μ ≤ q*(q^3)⁻¹ := mul_le_mul_of_nonneg_left h hp.le
  have hl : q*(q^3)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact lt_self_pow₀ (by linarith) (by decide)
  exact sub_pos.mpr (hi.trans_lt hl)

lemma cubic_ratio (hq : 3 ≤ q) (h : μ ≤ (q^3)⁻¹) (hb : β ≤ (1+q⁻¹)^3) :
    (q-1)*β ≤ 2*(1-q*μ)*q := by
  have hp : 0 < q := by linarith
  have hs : (1+q⁻¹)^2 ≤ (2:ℝ) := by
    have hi : q⁻¹ ≤ (3:ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).mpr hq
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1+q⁻¹) (add_le_add_right hi 1) 2).trans
    norm_num
  calc
    _ ≤ (q-1)*(1+q⁻¹)^3 := mul_le_mul_of_nonneg_left hb (by linarith)
    _ = (1+q⁻¹)^2*(1-q*(q^3)⁻¹)*q := by field_simp; ring
    _ ≤ _ := by
      have ht := cubic_pos hq (le_refl (q^3)⁻¹)
      gcongr

lemma ModeData.pos (hd : ModeData R q 3 μ β) (hq : 3 ≤ q) : 0 < 1-q*μ := by
  by_cases h : IsReduced R
  · exact cubic_pos hq ((le_abs_self _).trans_eq (hd.fieldPart h).1)
  rw [(hd.nilPart h).2.1,mul_zero,sub_zero]
  exact one_pos

omit [Fintype R] in
lemma band_value (χ : Kˣ → AddChar R ℂ) (c : Kˣ → ℂ) :
    ‖band χ c (0,1)‖^2 ≤ ((Fintype.card K:ℝ)-1) * ∑ a, ‖c a‖^2 := by
  rw [band_at]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Kˣ => (1:ℝ)) (fun u => ‖c u‖)
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_units,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one] using h

lemma ModeData.estimate [Nontrivial R] (hd : ModeData R (Fintype.card K) 3 μ β)
    (he : Fintype.card R = Fintype.card K ^ 3) (hq : (3:ℝ) ≤ Fintype.card K)
    (hf : Family χ) (c : Kˣ → ℂ) :
    (Fintype.card K:ℝ)^2*‖N (band χ c)‖^2 ≤
      2*(1-(Fintype.card K:ℝ)*μ)*‖band χ c‖^2 := by
  have hv := copies_pos R
  have hp : 0 < (Fintype.card K:ℝ) := by positivity
  rw [band_norm hf,he,Nat.cast_pow]
  by_cases hr : IsReduced R
  · obtain ⟨ha,hb,_⟩ := hd.fieldPart hr
    have hc := cubic_ratio hq ((le_abs_self _).trans_eq ha) hb
    rw [hd.red_norm hr hf]
    have hh := mul_le_mul_of_nonneg_right (band_value χ c) (mul_nonneg hv.le hd.nonneg)
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (Fintype.card K:ℝ))).trans
    convert mul_le_mul_of_nonneg_right hc (show 0 ≤ (Fintype.card K:ℝ)^2 * copies R *
        ∑ a, ‖c a‖^2 by positivity) using 1 <;> ring
  obtain ⟨_,ha,hb,_⟩ := hd.nilPart hr
  have hh : β ≤ 2*(Fintype.card K:ℝ) := by
    norm_num at hb
    rw [mul_add,mul_one,mul_inv_cancel₀ hp.ne'] at hb
    linarith
  rw [hd.nil_norm hr hf,ha,mul_zero,sub_zero]
  convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (Fintype.card K:ℝ)^2 * copies R *
      ∑ a, ‖c a‖^2 by positivity) using 1 <;> ring

end DSWBlock.Plane

end

end zModeRatio

section zModeCompress

/-! Compression tests separated by the two characters of the square-class group. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {μ β q : ℝ} {χ : Kˣ → AddChar R ℂ} {F G : Vec R}

lemma compress_basic [Nontrivial R] (hd : ModeData R (Fintype.card K) 3 μ β)
    (he : Fintype.card R = Fintype.card K ^ 3) (hq : (3:ℝ) ≤ Fintype.card K)
    (hf : Family χ) (hc : ∃ c, G = band χ c)
    (hw : (Fintype.card K:ℝ)*⟪W G,G⟫_ℝ ≤ ‖G‖^2) :
    Compressed (Fintype.card K) μ G := by
  obtain ⟨c,rfl⟩ := hc
  refine ⟨hd.band_eigen hf c,hd.pos hq,?_⟩
  linarith only [hd.estimate he hq hf c,mul_le_mul_of_nonneg_left hw (hd.pos hq).le]

lemma compress_sign [Nontrivial R] (hd : ModeData R (Fintype.card K) 3 μ β)
    (he : Fintype.card R = Fintype.card K ^ 3) (hq : (3:ℝ) ≤ Fintype.card K)
    (hf : Family χ) (hc : ∃ c, G = band χ c) (h0 : G (0,1) = 0)
    (hw : (Fintype.card K:ℝ)*⟪W G,G⟫_ℝ ≤ 3*‖G‖^2)
    (hs : ¬IsReduced R → (Fintype.card K:ℝ)*⟪W G,G⟫_ℝ ≤ ‖G‖^2) :
    Compressed (Fintype.card K) μ G := by
  by_cases hr : IsReduced R
  · obtain ⟨c,rfl⟩ := hc
    refine ⟨hd.band_eigen hf c,hd.pos hq,?_⟩
    rw [hd.red_norm hr hf,h0,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hw (hd.pos hq).le]
  exact compress_basic hd he hq hf hc (hs hr)

omit [CommRing R] in
lemma complex_smul_real_inner (z : ℂ) (F G : Vec R) :
    ⟪z • F,z • G⟫_ℝ = ‖z‖^2 * ⟪F,G⟫_ℝ := by
  have h := norm_add_sq_real (z • F) (z • G)
  rw [← smul_add,norm_smul,norm_smul,norm_smul,mul_pow,norm_add_sq_real] at h
  linarith only [h]

lemma Compressed.smul (h : Compressed q μ G) (z : ℂ) : Compressed q μ (z • G) where
  eigen := by rw [map_smul,map_smul,h.eigen,smul_comm]
  pos := h.pos
  bound := by
    rw [map_smul,complex_smul_real_inner,map_smul,norm_smul,norm_smul]
    linarith only [mul_le_mul_of_nonneg_left h.bound (sq_nonneg ‖z‖)]

lemma Compressed.add (h : Compressed q μ F) (k : Compressed q μ G)
    (hg : hom G) (h1 : ⟪F,G⟫_ℝ = 0) (h2 : ⟪W F,G⟫_ℝ = 0)
    (h3 : ⟪N F,N G⟫_ℝ = 0) : Compressed q μ (F+G) where
  eigen := by rw [map_add,map_add,h.eigen,k.eigen,smul_add]
  pos := h.pos
  bound := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,
      ← W_symm F hg,h2,map_add,norm_add_sq_real,norm_add_sq_real,h1,h3]
    linarith only [h.bound,k.bound]

end DSWBlock.Plane

end

end zModeCompress

section zTwoModes

/-! Orthogonality of the two square-class components under the compressed form. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F G : Vec R} {q μ : ℝ} {u : Kˣ}

omit [Fintype K] in
lemma D_orth (hf : D π u F = F) (hg : D π u G = -G) : ⟪F,G⟫_ℝ = 0 := by
  have h := D_norm π u (F+G)
  rw [map_add,hf,hg,← sub_eq_add_neg] at h
  have hs := congrArg (· ^ 2) h
  rw [norm_sub_sq_real,norm_add_sq_real] at hs
  linarith only [hs]

omit [Fintype K] [Fintype R] in
lemma D_neg_inv (hg : D π u G = -G) : D π u⁻¹ G = -G := by
  have h := congrArg (D π u⁻¹) hg
  rw [DD,inv_mul_cancel,D_one,map_neg] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

lemma Compressed.sum_modes (hp : ∀ X, P π 3 X = A X) (hf : Compressed q μ F)
    (hg : Compressed q μ G) (hF : hom F) (hG : hom G)
    (df : D π u F = F) (dg : D π u G = -G) (a b : ℂ) :
    Compressed q μ (a • F + b • G) := by
  have e : D π u (a • F) = a • F := by rw [map_smul,df]
  have f : D π u (b • G) = -(b • G) := by rw [map_smul,dg,smul_neg]
  have h1 : D π u⁻¹ (W (a • F)) = W (a • F) := by rw [← WD π u (hF.smul _),e]
  have h2 : D π u⁻¹ (W (b • G)) = -W (b • G) := by rw [← WD π u (hG.smul _),f,map_neg]
  refine (hf.smul a).add (hg.smul b) (hG.smul b) (D_orth π e f)
    (D_orth π h1 (D_neg_inv π f)) ?_
  apply D_orth π (u := u⁻¹)
  · rw [N_def,← hp,← PD,h1]
  rw [N_def,← hp,← PD,h2,map_neg]

end DSWBlock.Plane

end

end zTwoModes
