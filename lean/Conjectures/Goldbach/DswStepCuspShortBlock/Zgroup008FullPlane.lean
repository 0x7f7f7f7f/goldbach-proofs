import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup007Bruhat

section zFullPlane

/-! Averaging all translations on primitive homogeneous functions. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] {F G : Vec R}

structure Regular (F : Vec R) : Prop where
  scale : hom F
  vanish : ∀ x y, ¬IsCoprime x y → F (x,y) = 0

lemma regular_unit {x y : R} (hy : IsUnit y) : IsCoprime x y := by
  obtain ⟨u,rfl⟩ := hy
  exact ⟨0,↑u⁻¹,by simp⟩

lemma Regular.W (h : Regular F) : Regular (W F) where
  scale := h.scale.W
  vanish := by
    intro x y hn
    exact h.vanish _ _ (fun h' => hn (by simpa using h'.symm.neg_right))

lemma Regular.T (h : Regular F) (a : R) : Regular (T a F) where
  scale := h.scale.T _
  vanish := fun _ _ hn => h.vanish _ _ (fun h' => hn h'.of_add_mul_right_left)

lemma Regular.sub (h : Regular F) (g : Regular G) : Regular (F-G) where
  scale := by intro u x y; simp only [PiLp.sub_apply,h.scale u,g.scale u]
  vanish := by intro x y hn; simp [h.vanish _ _ hn,g.vanish _ _ hn]

lemma Regular.smul (h : Regular F) (a : ℂ) : Regular (a • F) where
  scale := h.scale.smul _
  vanish := by intro x y hn; simp [h.vanish _ _ hn]

lemma Regular.sum {α : Type} {s : Finset α} {f : α → Vec R}
    (h : ∀ a ∈ s, Regular (f a)) : Regular (∑ a ∈ s, f a) where
  scale := hom.sum fun i hi => (h i hi).scale
  vanish := by
    intro x y hn
    rw [eval_sum]
    exact sum_eq_zero fun i hi => (h i hi).vanish _ _ hn

variable [Fintype R]

def total : Vec R →ₗ[ℂ] ℂ where
  toFun H := ∑ z, H z
  map_add' := by intros; simp only [PiLp.add_apply,sum_add_distrib]
  map_smul' := by intros; simp only [PiLp.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]

omit [CommRing R] in
lemma total_def (H : Vec R) : total H = ∑ z, H z := rfl
omit [CommRing R] in
lemma total_pull (e : R × R ≃ R × R) (H : Vec R) : total (pull e H) = total H :=
  e.sum_comp H.ofLp

@[simp] lemma total_T (a : R) (H : Vec R) : total (T a H) = total H := total_pull _ _
@[simp] lemma total_W (H : Vec R) : total (W H) = total H := total_pull _ _

def A : Op R := (Fintype.card R:ℂ)⁻¹ • ∑ a : R, T a

lemma A_def (F : Vec R) : A F = (Fintype.card R:ℂ)⁻¹ • ∑ a : R, T a F := by
  simp only [A,LinearMap.smul_apply,LinearMap.sum_apply]

lemma A_eval (F : Vec R) (x y : R) :
    A F (x,y) = (Fintype.card R:ℂ)⁻¹ * ∑ a : R, F (x+a*y,y) := by
  simp only [A_def,PiLp.smul_apply,smul_eq_mul,eval_sum,T_eval]

lemma card_ne (R : Type) [Fintype R] [Nonempty R] : (Fintype.card R:ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma TA (a : R) (F : Vec R) : T a (A F) = A F := by
  rw [A_def,map_smul,map_sum]
  simp only [TT]
  rw [show (∑ b : R, T (a+b) F) = ∑ b : R, T b F from
    Equiv.sum_comp (Equiv.addLeft a) (fun b => T b F)]

lemma AT (a : R) (F : Vec R) : A (T a F) = A F := by
  rw [← TA a F,A_def,A_def,map_smul,map_sum]
  simp only [TT,add_comm a]

lemma A_fix (h : ∀ a : R, T a F = F) : A F = F := by
  rw [A_def,sum_congr rfl (fun a _ => h a),sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (card_ne R)]

@[simp] lemma AA (F : Vec R) : A (A F) = A F := A_fix fun _ => TA _ F

lemma A_inner (F G : Vec R) : ⟪A F,G⟫_ℂ = ⟪F,A G⟫_ℂ := by
  rw [A_def,A_def,inner_smul_left,inner_smul_right,sum_inner,inner_sum]
  simp only [map_inv₀,map_natCast,T_inner]
  rw [show (∑ u : R, ⟪F,T (-u) G⟫_ℂ) = ∑ u : R, ⟪F,T u G⟫_ℂ from
    Equiv.sum_comp (Equiv.neg R) (fun u => ⟪F,T u G⟫_ℂ)]

lemma A_norm (F : Vec R) : ‖A F‖ ≤ ‖F‖ := by
  have hh : ‖A F‖^2 ≤ ‖F‖ * ‖A F‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),A_inner,AA]
    exact re_inner_le_norm _ _
  nlinarith [norm_nonneg F,norm_nonneg (A F)]

@[simp] lemma total_A (F : Vec R) : total (A F) = total F := by
  simp only [A_def,map_smul,map_sum,total_T,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (card_ne R)]

lemma Regular.A (h : Regular F) : Regular (A F) := by
  rw [A_def]
  exact (Regular.sum fun _ _ => h.T _).smul _

def Mix (R : Type) [CommRing R] [Fintype R] (q : ℕ) : Prop :=
  ∀ H : Vec R, Regular H → total H = 0 → A H = H → (q:ℝ) * ‖A (W H)‖ ≤ ‖H‖

end DSWBlock.Plane

end

end zFullPlane

section zLocalPlane

/-! The full translation operator on the projective line over a finite local ring. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] {F : Vec R}

lemma affine_value (hF : hom F) (hA : A F = F) (x : R) {y : R} (hy : IsUnit y) :
    F (x,y) = F (0,1) := by
  obtain ⟨u,rfl⟩ := hy
  have h : T (x * ↑u⁻¹) F = F := by rw [← hA,TA]
  have he : F (0+x*↑u⁻¹*(u:R),u) = F (0,u) := by
    change T (x * ↑u⁻¹) F (0,u) = _
    rw [h]
  simpa only [zero_add,mul_assoc,Units.inv_mul,mul_one] using
    he.trans (by simpa using hF u 0 1)

def bad (R : Type) [CommRing R] [Fintype R] := ((univ : Finset R).filter fun y => ¬IsUnit y).card

variable [IsLocalRing R]

lemma local_prim {x y : R} (h : IsCoprime x y) (hy : ¬IsUnit y) : IsUnit x := by
  obtain ⟨a,b,h⟩ := h
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one h).resolve_right
    (fun hu => hy (isUnit_of_mul_isUnit_right hu)))

lemma boundary (h : Regular F) (hA : A F = F)
    {x y : R} (hx : IsUnit x) (hy : ¬IsUnit y) : A (W F) (x,y) = F (0,1) := by
  rw [A_eval]
  have ht : ∀ a ∈ (univ : Finset R), W F (x+a*y,y) = F (0,1) := by
    intro a _
    have hc := (regular_unit (x := y) hx).symm.add_mul_right_left a
    exact affine_value h.scale hA (-y) (local_prim hc hy)
  rw [sum_congr rfl ht,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (card_ne R)]

lemma local_total (h : Regular F) (hA : A F = F) {c : ℂ}
    (hb : ∀ x y, IsUnit x → ¬IsUnit y → F (x,y) = c) :
    total F = (copies R:ℂ) *
      ((Fintype.card R:ℂ) * F (0,1) + (bad R:ℂ) * c) := by
  rw [total_def,Fintype.sum_prod_type,sum_comm]
  have col : ∀ y ∈ (univ : Finset R), (∑ x, F (x,y)) =
      if IsUnit y then (Fintype.card R:ℂ) * F (0,1) else (copies R:ℂ) * c := by
    intro y _
    by_cases hy : IsUnit y
    · rw [ite_eq_left hy,sum_congr rfl (fun x _ => affine_value h.scale hA x hy),
        sum_const,card_univ,nsmul_eq_mul]
    rw [ite_eq_right hy,copies,Complex.ofReal_natCast,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : IsUnit x
    · rw [ite_eq_left hx,hb x y hx hy]
    rw [ite_eq_right hx,h.vanish _ _ (fun hxy => hx (local_prim hxy hy))]
  rw [sum_congr rfl col,sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold copies bad
  push_cast
  ring

lemma local_value (h : Regular F) (hA : A F = F) (ht : total F = 0) :
    (Fintype.card R:ℂ) * A (W F) (0,1) = -(bad R:ℂ) * F (0,1) := by
  have he := local_total h.W.A (AA _) (fun _ _ hx hy => boundary h hA hx hy)
  rw [total_A,total_W,ht,eq_comm,mul_eq_zero] at he
  have hh := he.resolve_left (by exact_mod_cast (copies_pos R).ne')
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hh

lemma local_square (h : Regular F) (hA : A F = F) (ht : total F = 0) :
    (Fintype.card R:ℂ) • A (W (A (W F))) = -(bad R:ℂ) • A (W F) := by
  have h' := h.W.A
  have ht' : total (A (W F)) = 0 := by rw [total_A,total_W,ht]
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp only [PiLp.smul_apply,smul_eq_mul]
  by_cases hy : IsUnit y
  · rw [affine_value h'.W.A.scale (AA _) x hy,affine_value h'.scale (AA _) x hy]
    exact local_value h' (AA _) ht'
  by_cases hx : IsUnit x
  · rw [boundary h' (AA _) hx hy,boundary h hA hx hy]
    exact local_value h hA ht
  have hxy : ¬ IsCoprime x y := fun he => hx (local_prim he hy)
  rw [h'.W.A.vanish x y hxy,h'.vanish x y hxy,mul_zero,mul_zero]

end DSWBlock.Plane

end

end zLocalPlane

section zLocalMix

/-! The proportion of nonunits controls the contraction at a local factor. -/

noncomputable section
open Polynomial Finset CuspWindow IsLocalRing
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] [IsLocalRing R]
variable {K : Type} [Field K] [Fintype K] {F : Vec R}

lemma bad_mul_le (ι : K →+* R) : bad R * Fintype.card K ≤ Fintype.card R := by
  let S := {y : R // ¬IsUnit y}
  let f : S × K → R := fun z => z.1.val + ι z.2
  have hf : Function.Injective f := by
    intro x y h
    have res (a : S) : residue R a.val = 0 := not_ne_iff.mp
      (mt (residue_ne_zero_iff_isUnit _).mp a.property)
    have he := congrArg (residue R) h
    simp only [f,map_add,res,zero_add] at he
    have hc : x.2 = y.2 := ((residue R).comp ι).injective he
    unfold f at h
    rw [hc] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) hc
  have h := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_prod,show Fintype.card S = bad R from Fintype.card_subtype _] at h

omit [IsLocalRing R] in
lemma AW_inner (hA : A F = F) {G : Vec R} (hG : Regular G) (ha : A G = G) :
    ⟪F,A (W G)⟫_ℂ = ⟪A (W F),G⟫_ℂ := by
  rw [← A_inner,hA,A_inner,ha,W_inner _ hG.scale]

lemma local_norm (h : Regular F) (hA : A F = F) (ht : total F = 0) :
    (Fintype.card R:ℝ) * ‖A (W F)‖ ≤ bad R * ‖F‖ := by
  let G := A (W F)
  have he : (Fintype.card R:ℂ) * (‖G‖:ℂ)^2 = ⟪F,-(bad R:ℂ) • G⟫_ℂ := by
    change _ = ⟪F,-(bad R:ℂ) • A (W F)⟫_ℂ
    rw [← local_square h hA ht,inner_smul_right,AW_inner hA h.W.A (AA _),
      inner_self_eq_norm_sq_to_K]
    rfl
  have hl := norm_inner_le_norm (𝕜 := ℂ) F (-(bad R:ℂ) • G)
  rw [← he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Complex.norm_natCast,norm_smul,norm_neg,Complex.norm_natCast] at hl
  change _ * ‖G‖ ≤ _
  by_cases hg : G = 0
  · rw [hg,norm_zero,mul_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hg)
  calc
    _ = (Fintype.card R:ℝ) * ‖G‖^2 := by ring
    _ ≤ _ := hl
    _ = _ := by ring

theorem mix_local (ι : K →+* R) : Mix R (Fintype.card K) := by
  intro F h ht hA
  have hc : (bad R:ℝ) * Fintype.card K ≤ Fintype.card R := by exact_mod_cast bad_mul_le ι
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card R:ℝ) by positivity)
  calc
    _ = (Fintype.card R * ‖A (W F)‖) * Fintype.card K := by ring
    _ ≤ (bad R * ‖F‖) * Fintype.card K :=
      mul_le_mul_of_nonneg_right (local_norm h hA ht) (by positivity)
    _ = (bad R:ℝ) * Fintype.card K * ‖F‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end DSWBlock.Plane

end

end zLocalMix

section zSlices

/-! Slicing a finite product of planes in each direction. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R S : Type} {F : Vec (R × S)}

def xy (a : R × R) (b : S × S) : (R × S) × (R × S) := ((a.1,b.1),(a.2,b.2))

def left (F : Vec (R × S)) (b : S × S) : Vec R :=
  WithLp.toLp 2 fun a => F (xy a b)

def right (F : Vec (R × S)) (a : R × R) : Vec S :=
  WithLp.toLp 2 fun b => F (xy a b)

lemma slices_ext {G : Vec (R × S)} (h : ∀ a b, F (xy a b) = G (xy a b)) : F = G :=
  PiLp.ext fun ⟨⟨x,u⟩,⟨y,v⟩⟩ => h (x,y) (u,v)

lemma sum_xy [Fintype R] [Fintype S] {E : Type} [AddCommMonoid E]
    (f : (R × S) × (R × S) → E) : ∑ z, f z = ∑ a, ∑ b, f (xy a b) := by
  rw [← Fintype.sum_prod_type' (f := fun a b => f (xy a b))]
  exact Equiv.sum_comp (Equiv.prodProdProdComm R R S S) f |>.symm

lemma norm_right [Fintype R] [Fintype S] (F : Vec (R × S)) :
    ‖F‖^2 = ∑ a, ‖right F a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_xy]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma norm_left [Fintype R] [Fintype S] (F : Vec (R × S)) :
    ‖F‖^2 = ∑ b, ‖left F b‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_xy,sum_comm]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rfl

variable [CommRing R] [CommRing S]

lemma Regular.left (h : Regular F) (b : S × S) : Regular (left F b) where
  scale := by
    intro u x y
    let v : (R × S)ˣ := ⟨(↑u,1),(↑u⁻¹,1), by simp, by simp⟩
    simpa [v,Plane.left,xy] using h.scale v (x,b.1) (y,b.2)
  vanish := fun _ _ hn => h.vanish _ _ (fun hh => hn (hh.map (RingHom.fst R S)))

lemma Regular.right (h : Regular F) (a : R × R) : Regular (right F a) where
  scale := by
    intro u x y
    let v : (R × S)ˣ := ⟨(1,↑u),(1,↑u⁻¹), by simp, by simp⟩
    simpa [v,Plane.right,xy] using h.scale v (a.1,x) (a.2,y)
  vanish := fun _ _ hn => h.vanish _ _ (fun hh => hn (hh.map (RingHom.snd R S)))

variable [Fintype R] [Fintype S]

lemma A_left (h : A F = F) (b : S × S) : A (left F b) = left F b := by
  apply A_fix
  intro u
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  have he : T (u,0) F = F := by rw [← h,TA]
  simpa [left,xy] using congrArg (fun H : Vec (R × S) => H (xy (x,y) b)) he

lemma A_right (h : A F = F) (a : R × R) : A (right F a) = right F a := by
  apply A_fix
  intro u
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  have he : T (0,u) F = F := by rw [← h,TA]
  simpa [right,xy] using congrArg (fun H : Vec (R × S) => H (xy a (x,y))) he

def N {R : Type} [CommRing R] [Fintype R] : Op R := A ∘ₗ W

lemma N_def {R : Type} [CommRing R] [Fintype R] (F : Vec R) : N F = A (W F) := rfl

lemma N_eval {R : Type} [CommRing R] [Fintype R] (F : Vec R) (x y : R) :
    N F (x,y) = (Fintype.card R:ℂ)⁻¹ * ∑ a : R, F (-y,x+a*y) := by
  rw [N_def,A_eval]
  rfl

def Nleft (F : Vec (R × S)) : Vec (R × S) :=
  WithLp.toLp 2 fun z => N (left F (z.1.2,z.2.2)) (z.1.1,z.2.1)

omit [CommRing S] [Fintype S] in
lemma left_Nleft (F : Vec (R × S)) (b : S × S) :
    left (Nleft F) b = N (left F b) := rfl

lemma right_N (F : Vec (R × S)) (a : R × R) :
    right (N F) a = N (right (Nleft F) a) := by
  obtain ⟨x,y⟩ := a
  refine PiLp.ext fun ⟨u,v⟩ => ?_
  change N F ((x,u),(y,v)) = N (right (Nleft F) (x,y)) (u,v)
  rw [N_eval,N_eval,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,mul_inv,sum_comm]
  simp only [right,Nleft,xy,WithLp.ofLp_toLp,N_eval,left,← mul_sum,Prod.mk_mul_mk,
    Prod.mk_add_mk,show -(y,v) = (-y,-v) from rfl]
  ring

end DSWBlock.Plane

end

end zSlices

section zCollapse

/-! Conditional sums on one factor intertwine the two operators. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R S : Type} [Fintype R]

def collapse : Vec (R × S) →ₗ[ℂ] Vec S where
  toFun F := ∑ a, right F a
  map_add' F G := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => rfl
  map_smul' u F := by
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => rfl

variable {F G : Vec (R × S)}

lemma collapse_def (F : Vec (R × S)) : collapse F = ∑ a, right F a := rfl

lemma collapse_at (F : Vec (R × S)) (b : S × S) :
    collapse F b = total (left F b) := by rw [collapse_def,eval_sum]; rfl

lemma total_collapse [Fintype S] (F : Vec (R × S)) : total (collapse F) = total F := by
  rw [total_def,total_def,sum_xy,collapse_def]
  simp_rw [eval_sum]
  rw [sum_comm]
  rfl

variable [CommRing R] [CommRing S] [Fintype S]

omit [Fintype S] in
lemma Regular.collapse (h : Regular F) : Regular (collapse F) :=
  Regular.sum fun a _ => h.right a

lemma A_collapse (h : A F = F) : A (collapse F) = collapse F := by
  rw [collapse_def,map_sum]
  exact sum_congr rfl fun _ _ => A_right h _

lemma collapse_N (F : Vec (R × S)) : collapse (N F) = N (collapse F) := by
  have ht : collapse (Nleft F) = collapse F := by
    refine PiLp.ext fun b => ?_
    rw [collapse_at,collapse_at,left_Nleft,N_def,total_A,total_W]
  calc
    _ = N (collapse (Nleft F)) := by
      rw [collapse_def,collapse_def,map_sum]
      exact sum_congr rfl fun _ _ => right_N _ _
    _ = _ := by rw [ht]

lemma Nleft_bound {q : ℕ} (hm : Mix R q) (h : Regular F) (hA : A F = F)
    (ht : collapse F = 0) : (q:ℝ)^2 * ‖Nleft F‖^2 ≤ ‖F‖^2 := by
  rw [norm_left,norm_left,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [left_Nleft,← mul_pow]
  have hh : total (left F b) = 0 := by rw [← collapse_at,ht,PiLp.zero_apply]
  exact pow_le_pow_left₀ (by positivity) (hm _ (h.left b) hh (A_left hA b)) 2

lemma Nleft_le (F : Vec (R × S)) : ‖N F‖^2 ≤ ‖Nleft F‖^2 := by
  rw [norm_right,norm_right]
  refine sum_le_sum fun a _ => ?_
  rw [right_N,N_def]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A_norm _).trans_eq (W_norm _)) 2

lemma kernel_bound {q : ℕ} (hm : Mix R q) (h : Regular F) (hA : A F = F)
    (ht : collapse F = 0) : (q:ℝ)^2 * ‖N F‖^2 ≤ ‖F‖^2 :=
  (mul_le_mul_of_nonneg_left (Nleft_le F) (sq_nonneg _)).trans (Nleft_bound hm h hA ht)

end DSWBlock.Plane

end

end zCollapse
