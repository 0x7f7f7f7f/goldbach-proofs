import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup073MeanSpace
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zSurfaceFrame

/-! Normalized Lang solutions form a torsor under the normalized ground group. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

omit [Fintype S] [Fintype R] in
lemma Honors.send_eq {φ : S →+* R} (hp : Honors φ σ ρ) (x : SL S) :
    send φ (send σ x)=send ρ (send φ x) := mat_ext (hp.arr _)

omit [Fintype E] in
lemma based_solution (hp : Honors p σ θ) (hj : Honors j θ σ) (hu : ∀ x, p (j x)=x)
    (hb : send p g=1) (he : send σ h=g*h) : (framedAt p σ g).Nonempty := by
  have hf : send θ (send p h)=send p h := by
    rw [← hp.send_eq,he,send_mul,hb,one_mul]
  refine ⟨h*(send j (send p h))⁻¹,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
  · rw [send_mul,send_inv,section_send hu,mul_inv_cancel]
  rw [send_mul,he,send_inv,← hj.send_eq,hf,mul_assoc]

omit [Fintype K] [Fintype E] in
lemma frame_count (hf : FixedBy π σ) (hi : Function.Injective π)
    (hv : ∀ x, p (π x)=κ (r x)) (hh : h ∈ framedAt p σ g) :
    #(framedAt p σ g)=#(based r) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
  have h₀ := (mem_filter.mp h₁).2
  have he (x : SL R) : send p (h*send π x)=send κ (send r x) := by
    rw [send_mul,h₀,one_mul]
    apply mat_ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact hv _
  symm
  apply card_bij (fun x _ => h*send π x)
  · intro x hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [he,(mem_filter.mp hx).2,send_one]
    rw [send_mul,h₂,(hf.sl hi _).mpr ⟨x,rfl⟩,mul_assoc]
  · exact fun _ _ _ _ e => send_inj hi (mul_left_cancel e)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨x,hx⟩ := (hf.sl hi _).mp (frame_ratio h₂ hy')
  have hm : h*send π x=y := by rw [hx,mul_inv_cancel_left]
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,send_inj κ.injective ?_⟩,hm⟩
  rw [← he,hm,send_one]
  exact (mem_filter.mp hy).2

end DSWBlock.Cover

end

end zSurfaceFrame

section zSurfaceSign

/-! For odd extension degree the norm itself is the unique central twist which permits a frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

def signs (r : R →+* K) := (centralSet R).filter fun z => send r z=1

lemma sign_count (hc : ∀ x, r (ι x)=x) :
    (#(signs r):ℝ)*centers K ≤ centers R := by
  have he : signs r=trivialAt (RingHom.id R) r := by
    have hf (x : SL R) : send (RingHom.id R) x=x := by apply mat_ext; (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
    simp only [signs,trivialAt,hf]
  rw [he]
  exact trivial_count (π:=RingHom.id R) (κ:=RingHom.id K) (ι:=ι) hc

omit [Fintype S] in
lemma trivial_norm (θ : S →+* S) (d : ℕ) : frobProduct θ d 1=1 := by
  induction d with
  | zero => apply mat_ext;rw [mat_product,orbit,mat_one]
  | succ d ih => rw [product_step,ih,send_one,one_mul]

omit [Fintype S] in
lemma fixed_norm (hf : send σ h=h) (d : ℕ) : frobProduct σ d h=h^d := by
  induction d with
  | zero => apply mat_ext;rw [mat_product,orbit,pow_zero,mat_one]
  | succ d ih =>
    rw [product_step,ih,pow_succ]
    congr 1
    clear ih
    induction d with
    | zero => rw [pow_zero,send_one]
    | succ d ih => rw [pow_succ,send_mul,hf,ih]

omit [Fintype S] in
lemma sign_norm (hd : Odd d) (hf : send σ h=h) (hz : Central h) :
    frobProduct σ d (h*g)=1 ↔ frobProduct σ d g=h := by
  obtain ⟨k,rfl⟩ := hd
  rw [product_times_central hz,fixed_norm hf,pow_succ,pow_mul,sq,central_square hz,
    one_pow,one_mul]
  constructor
  · intro he
    exact mul_left_cancel (he.trans (central_square hz).symm)
  intro he
  rw [he,central_square hz]

end DSWBlock.Cover

end

end zSurfaceSign

section zSurfaceDatum

/-! A compatible residue extension with its two evaluation maps. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

structure FrameData (r : R →+* K) (p : S →+* E) (π : R →+* S) (σ : S →+* S)
    (κ : K →+* E) (θ : E →+* E) (j : E →+* S) (d : ℕ) : Prop where
  fixed : FixedBy π σ
  inj : Function.Injective π
  comm : ∀ x, p (π x)=κ (r x)
  hz : Honors p σ θ
  hc : Honors j θ σ
  unit : ∀ x, p (j x)=x
  period : σ^d=1
  odd : Odd d
  lift : ∀ g : SL S, frobProduct σ d g=1 → ∃ y, send σ y=g*y

namespace FrameData
variable (D : FrameData r p π σ κ θ j d)
include D
omit [Fintype K] [Fintype E] [Fintype S] [Fintype R] in
lemma eval (x : SL R) : send p (send π x)=send κ (send r x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact D.comm _

omit [Fintype K] [Fintype E] [Fintype S] [Fintype R] in
lemma splits (hg : send p g=1) (ht : Central (frobProduct σ d g)) :
    ∃ t : SL R, Central t ∧ send r t=1 ∧ send π t=frobProduct σ d g := by
  obtain ⟨t,he⟩ := (D.fixed.sl D.inj _).mp (product_fixed D.period ht)
  refine ⟨t,central_descend D.inj (by rw [he];exact ht),send_inj κ.injective ?_,he⟩
  rw [← D.eval,he,D.hz.product,hg,trivial_norm,send_one]

omit [Fintype K] [Fintype E] in
lemma size (hg : send p g=1) {t : SL R} (ht : t ∈ signs r) :
    #(framedAt p σ (send π t*g)) =
      if frobProduct σ d g=send π t then #(based r) else 0 := by
  obtain ⟨ht,hr⟩ := mem_filter.mp ht
  have hc := central_send π (mem_filter.mp ht).2
  have hf := (D.fixed.sl D.inj _).mpr ⟨t,rfl⟩
  rw [← sign_norm D.odd hf hc]
  split
  · rename_i he
    have hv : send p (send π t*g)=1 := by rw [send_mul,D.eval,hr,send_one,hg,one_mul]
    obtain ⟨x,hx⟩ := D.lift _ he
    obtain ⟨y,hy⟩ := based_solution D.hz D.hc D.unit hv hx
    exact frame_count D.fixed D.inj D.comm hy
  rename_i he
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have hf' := solution_product (mem_filter.mp hx).2 d
  rw [D.period] at hf'
  have hh : send (1:S →+* S) x=x := by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
  exact he (mul_right_cancel (hf'.symm.trans (hh.trans (one_mul x).symm)))

end FrameData

end DSWBlock.Cover

end

end zSurfaceDatum

section zSurfaceTotals

/-! The normalized fiber count over all central signs. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

namespace FrameData
variable (D : FrameData r p π σ κ θ j d)
include D

omit [Fintype K] [Fintype E] in
lemma count (hg : send p g=1) :
    ∑ t ∈ signs r, #(framedAt p σ (send π t*g)) =
      if Central (frobProduct σ d g) then #(based r) else 0 := by
  split
  · rename_i hn
    obtain ⟨t,hc,ht,he⟩ := D.splits hg hn
    have hs : t ∈ signs r := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,ht⟩
    rw [sum_eq_single_of_mem t hs,D.size hg hs,ite_eq_left he.symm]
    intro u hu hne
    rw [D.size hg hu,ite_eq_right]
    exact fun h => hne (send_inj D.inj (h.symm.trans he.symm))
  rename_i hn
  apply sum_eq_zero
  intro t ht
  rw [D.size hg ht,ite_eq_right]
  intro he
  apply hn
  rw [he]
  exact central_send π (mem_filter.mp (mem_filter.mp ht).1).2

end FrameData

end DSWBlock.Cover

end

end zSurfaceTotals

section zSurfaceStraight

/-! At a point of the nilpotent cone the linear polynomial matrix is based of determinant one. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

lemma straight_det {N : Arr K} (hn : N ∈ cone K) : (straight N).det=1 := by
  obtain ⟨ht,hd⟩ := (mem_filter.mp hn).2
  have h₁ := congrArg (C:K →+* K[X]) ht
  have h₂ := congrArg (C:K →+* K[X]) hd
  simp only [tr,det,map_add,dswRoot_map_mul,dswRoot_map_sub,dswRoot_map_zero] at h₁ h₂
  simp [straight,det,Arr.map,scalar]
  linear_combination X * h₁ + X^2 * h₂

lemma straight_base (hx : X ∣ V) {N : Arr K} (hn : N ∈ cone K) :
    send (atZero hx) (groupValue (res V) (straight N))=1 := by
  apply mat_ext
  rw [mat_send,mat_value _ (straight_det hn),mat_one]
  have h : atZero hx (AdjoinRoot.root V)=0 := (atZero_res hx X).trans eval_X
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,straight,scalar,h]

omit [Fintype K] in
lemma scalar_orbit {σ : AdjoinRoot V →+* AdjoinRoot V} (hp : Honors (res V) (frob θ) σ)
    (hm : M.det=1) (d : ℕ) :
    Central (frobProduct σ d (groupValue (res V) M)) ↔ ScalarAt V (orbit (frob θ) M d) := by
  rw [ScalarAt,hp.orbit_map,Central,
    ← central_units (by rw [mat_det];exact isUnit_one),mat_product,mat_value _ hm]

end DSWBlock.Cover

end

end zSurfaceStraight

section zSurfaceSystem

/-! Lift the fixed coefficient Frobenius to each residue algebra and descend it at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]

omit [Fintype (AdjoinRoot V)] in
lemma frame_data (hm : V.Monic) (hx : X ∣ V) (hd : Odd d)
    (he : Fintype.card E=Fintype.card K^d) :
    FrameData (atZero hx) (atZero (zero_map κ hx)) (extend κ V)
      (residuePower κ V) κ (powerHom κ) ((res (V.map κ)).comp C) d := by
  have hf := finite_fixed κ (powerHom_apply κ)
  let := quotient_artinian (hm.map κ)
  refine ⟨hf.quotient hm (residuePower_honors κ V),extend_inj κ V,?_,
    atZero_honors hx κ,?_,?_,residue_period he κ V,hd,?_⟩
  · intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    change atZero _ (extend κ V (res V P))=κ (atZero _ (res V P))
    rw [extend_apply,atZero_res,atZero_res,
      ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_map]
  · intro a
    rw [powerHom_apply]
    exact (power_constant κ V a).symm
  · intro a
    rw [RingHom.comp_apply,atZero_res,eval_C]
  intro g hn
  obtain ⟨x,hx⟩ := hilbert_frame (power_constant κ V) Fintype.one_lt_card he hd.pos (mat_det g)
    ((mat_product ..).symm.trans ((congrArg mat hn).trans mat_one))
  exact ⟨x,mat_ext hx⟩

end DSWBlock.Cover

end

end zSurfaceSystem

section zSurfaceSlice

/-! A fixed system on the nilpotent cone with a based frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

def sliceAt (κ : K →+* E) (hx : X ∣ V) [Fintype (AdjoinRoot (V.map κ))]
    (t : SL (AdjoinRoot V)) (N : Arr E) :=
  (based (atZero (zero_map κ hx))).filter fun x =>
    (mat x).map (residuePower κ V) =
      (mat t).map (extend κ V) * (straight N).map (res (V.map κ)) * mat x

def affineCount (κ : K →+* E) (hx : X ∣ V) [Fintype (AdjoinRoot (V.map κ))]
    (t : SL (AdjoinRoot V)) := ∑ N ∈ cone E, #(sliceAt κ hx t N)

variable [Fintype (AdjoinRoot (V.map κ))] {N : Arr E}

lemma slice_eq (hx : X ∣ V) (hn : N ∈ cone E) (t : SL (AdjoinRoot V)) :
    sliceAt κ hx t N = framedAt (atZero (zero_map κ hx)) (residuePower κ V)
      (send (extend κ V) t * groupValue (res (V.map κ)) (straight N)) := by
  unfold sliceAt framedAt
  apply filter_congr
  intro x _
  rw [← (show ∀ g h : SL (AdjoinRoot (V.map κ)), mat g=mat h ↔ g=h from
    fun _ _ => ⟨mat_ext,congrArg _⟩),mat_send,mat_mul,mat_mul,mat_send,
    mat_value _ (straight_det hn)]

variable [Fintype (AdjoinRoot V)]
lemma slices (hm : V.Monic) (hx : X ∣ V) (hd : Odd d)
    (he : Fintype.card E=Fintype.card K^d) :
    ∑ t ∈ signs (atZero hx), affineCount κ hx t =
      #(scalarCone (powerHom κ) (V.map κ) d) * #(based (atZero hx)) := by
  have D := frame_data (κ:=κ) hm hx hd he
  rw [show (∑ t ∈ signs (atZero hx), affineCount κ hx t) =
    ∑ N ∈ cone E, ∑ t ∈ signs (atZero hx), #(sliceAt κ hx t N) from sum_comm,
    scalarCone,card_eq_sum_ones,sum_filter,sum_mul]
  apply sum_congr rfl
  intro N hn
  simp only [slice_eq hx hn,D.count (straight_base (zero_map κ hx) hn),
    scalar_orbit (residuePower_honors κ V) (straight_det hn),ite_mul,one_mul,zero_mul]

end DSWBlock.Cover

end

end zSurfaceSlice

section zSurfaceCost

/-! An upper count for the normalized frames implies the scalar excess estimate. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

lemma sign_estimate (hc : ∀ x, r (ι x)=x) {A : ℝ} {n : ℕ}
    (ha : 0 ≤ A) (hn : (↑n:ℝ)*#(based r) ≤ (#(signs r):ℝ)*A) :
    factor K R * n ≤ A := by
  have hs := sign_count hc
  have hb := based_card hc
  have hp := centers_pos K
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by positivity) (centers_pos R)),
    ← hb,Nat.cast_mul]
  linear_combination (Fintype.card (SL K):ℝ)*centers K*hn +
    (Fintype.card (SL K):ℝ)*A*hs

lemma sign_weight (hc : ∀ x, r (ι x)=x) {A : ℝ} {n : ℕ} {f : SL R → ℕ}
    (ha : 0 ≤ A) (he : ∑ t ∈ signs r, f t=n*#(based r))
    (hu : ∀ t ∈ signs r, (f t:ℝ) ≤ A) : factor K R * n ≤ A := by
  refine sign_estimate hc ha ?_
  rw [← Nat.cast_mul,← he,Nat.cast_sum]
  exact (sum_le_sum hu).trans (by rw [sum_const,nsmul_eq_mul])

end DSWBlock.Cover

end

end zSurfaceCost

section zSurfaceOdd

/-! For odd extension degrees an upper count on the affine systems is sufficient. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]

omit [Fintype (AdjoinRoot V)] [Fintype K] in
lemma zero_section (hx : X ∣ V) (x : K) : atZero hx (((res V).comp C) x)=x := by
  rw [RingHom.comp_apply,atZero_res,eval_C]

lemma affine_estimate (hm : V.Monic) (hx : X ∣ V) (hd : Odd d)
    (he : Fintype.card E=Fintype.card K^d) {A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ t ∈ signs (atZero hx), (affineCount κ hx t:ℝ) ≤ A) :
    factor K (AdjoinRoot V)*((scalarCone (powerHom κ) (V.map κ) d).card:ℝ) ≤ A :=
  sign_weight (zero_section hx) ha (slices hm hx hd he) hu

def AffineOdd (V : K[X]) (hx : X ∣ V) [Fintype (AdjoinRoot V)] : Prop :=
  ∀ B : ℝ, (Fintype.card K:ℝ) < B → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ d ≥ k, Odd d ∧
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
      Fintype.card E=Fintype.card K^d ∧ ∀ [Fintype (AdjoinRoot (V.map κ))],
        ∀ t ∈ signs (atZero hx), (affineCount κ hx t:ℝ) ≤ (Fintype.card E:ℝ)^2+C*B^d

lemma AffineOdd.sparse (hm : V.Monic) {hx : X ∣ V} (h : AffineOdd V hx) : SparseCone V := by
  intro B hb
  have hp := (Nat.cast_nonneg (α:=ℝ) _).trans_lt hb
  obtain ⟨C,hc,h⟩ := h B hb
  refine ⟨C,hc,fun k => ?_⟩
  obtain ⟨d,hk,hd,E,_,_,ι,he,hu⟩ := h k
  let := Plane.fin (hm.map ι).ne_zero
  exact ⟨d,hk,E,_,_,ι,he,affine_estimate hm hx hd he (by positivity) hu⟩

end DSWBlock.Cover

end

end zSurfaceOdd

section zSurfacePeriod

/-! Count solutions subject to a prescribed period, including even degrees. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

def periodicFrames (p : S →+* E) (σ : S →+* S) (g z : SL S) (d : ℕ) :=
  (framedAt p σ g).filter fun h => send (σ^d) h=z*h

omit [Fintype E] in
lemma periodic_eq (z : SL S) (d : ℕ) :
    periodicFrames p σ g z d =
      if frobProduct σ d g=z then framedAt p σ g else ∅ := by
  ext x
  rw [periodicFrames,mem_filter]
  by_cases hx : x ∈ framedAt p σ g
  · rw [solution_product (mem_filter.mp hx).2 d,mul_left_inj]
    split <;> simp_all
  split <;> simp [hx]

omit [Fintype K] [Fintype E] in
lemma periodic_count (hf : FixedBy π σ) (hi : Function.Injective π)
    (hv : ∀ x, p (π x)=κ (r x)) {z : SL S}
    (hh : frobProduct σ d g=z → (framedAt p σ g).Nonempty) :
    #(periodicFrames p σ g z d)=if frobProduct σ d g=z then #(based r) else 0 := by
  rw [periodic_eq]
  split
  · rename_i he
    obtain ⟨x,hx⟩ := hh he
    exact frame_count hf hi hv hx
  rfl

end DSWBlock.Cover

end

end zSurfacePeriod

section zSurfaceProduct

/-! A periodic element with central norm has a unique based sign and vanishing doubled obstruction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

omit [Fintype S] in
lemma norm_fixed (hp : send (σ^d) g=g) (hc : Central (frobProduct σ d g)) :
    send σ (frobProduct σ d g)=frobProduct σ d g := by
  apply mul_right_cancel (b:=g)
  rw [← product_step,central_comm hc g]
  apply mat_ext
  rw [mat_product,orbit_succ,turnBy,mat_mul,mat_product,← mat_send,hp]

omit [Fintype S] in
lemma norm_double (hp : send (σ^d) g=g) (hc : Central (frobProduct σ d g)) :
    frobProduct σ (d+d) g=1 := by
  have hh := norm_fixed hp hc
  have hu (n : ℕ) : send (σ^n) (frobProduct σ d g)=frobProduct σ d g := by
    induction n with
    | zero => rw [pow_zero];apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
    | succ n ih =>
      refine Eq.trans ?_ ((congrArg (send σ) ih).trans hh)
      apply mat_ext
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,pow_succ']
  rw [product_shift,hu,central_square hc]

omit [Fintype K] [Fintype E] [Fintype S] in
lemma based_sign (hf : FixedBy π σ) (hi : Function.Injective π)
    (hv : ∀ x, p (π x)=κ (r x)) (hz : Honors p σ θ) (hp : send (σ^d) g=g)
    (hg : send p g=1) (hc : Central (frobProduct σ d g)) :
    ∃ t ∈ signs r, send π t=frobProduct σ d g := by
  obtain ⟨t,he⟩ := (hf.sl hi _).mp (norm_fixed hp hc)
  refine ⟨t,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,central_descend hi (by rw [he];exact hc)⟩,send_inj κ.injective ?_⟩,he⟩
  have h₀ : send p (send π t)=send κ (send r t) := by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact hv _
  rw [← h₀,he,hz.product,hg,trivial_norm,send_one]

end DSWBlock.Cover

end

end zSurfaceProduct

section zSurfaceDouble

/-! Over twice the degree, impose the sign at the extension Frobenius itself. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]
variable {r : R →+* K} {j : E →+* S} {g h : SL S}

omit [Fintype K] [Fintype E] in
lemma add_periods (hf : FixedBy π σ) (hi : Function.Injective π)
    (hv : ∀ x, p (π x)=κ (r x)) (hz : Honors p σ θ) (hp : send (σ^d) g=g)
    (hg : send p g=1) (hl : frobProduct σ (d+d) g=1 → (framedAt p σ g).Nonempty) :
    ∑ t ∈ signs r, #(periodicFrames p σ g (send π t) d) =
      if Central (frobProduct σ d g) then #(based r) else 0 := by
  have hu (t : SL R) (ht : t ∈ signs r) :
      #(periodicFrames p σ g (send π t) d) =
        if frobProduct σ d g=send π t then #(based r) else 0 := by
    refine periodic_count hf hi hv (fun he => hl (norm_double hp ?_))
    rw [he]
    exact central_send π (mem_filter.mp (mem_filter.mp ht).1).2
  split
  · rename_i hn
    obtain ⟨t,hs,he⟩ := based_sign hf hi hv hz hp hg hn
    rw [sum_eq_single_of_mem t hs,hu t hs,ite_eq_left he.symm]
    intro u hv' hne
    rw [hu u hv',ite_eq_right]
    exact fun h => hne (send_inj hi (h.symm.trans he.symm))
  rename_i hn
  apply sum_eq_zero
  intro t ht
  rw [hu t ht,ite_eq_right]
  intro he
  apply hn
  rw [he]
  exact central_send π (mem_filter.mp (mem_filter.mp ht).1).2

end DSWBlock.Cover

end

end zSurfaceDouble

section zSurfaceExtend

/-! The linear nilpotent matrix and its central norm commute with extension of scalars. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

variable {j : E →+* F} {N : Arr E}

lemma cone_lift (j : E →+* F) (hn : N ∈ cone E) : N.map j ∈ cone F := by
  obtain ⟨ht,hd⟩ := (mem_filter.mp hn).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · simpa [tr,Arr.map] using congrArg j ht
  rw [det_map,hd,dswRoot_map_zero]

def motion (V : E[X]) (N : Arr E) := groupValue (res V) (straight N)

lemma motion_lift {U : E[X]} {W : F[X]} {π : AdjoinRoot U →+* AdjoinRoot W}
    (hc : ∀ P, π (res U P)=res W (P.map j)) (hn : N ∈ cone E) :
    send π (motion U N)=motion W (N.map j) := by
  apply mat_ext
  rw [motion,motion,mat_send,mat_value _ (straight_det hn),
    mat_value _ (straight_det (cone_lift j hn))]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [Arr.map] <;> rw [hc] <;> simp [straight,Arr.map,scalar]

lemma motion_period (hm : V.Monic) (he : Fintype.card E=Fintype.card K^d)
    (j : E →+* F) (hn : N ∈ cone E) :
    let g := motion (V.map (j.comp κ)) (N.map j)
    let σ := residuePower (j.comp κ) V
    send (σ^d) g=g ∧
      (Central (frobProduct σ d g) ↔ ScalarAt (V.map κ) (orbit (frob (powerHom κ)) (straight N) d)) := by
  obtain ⟨e,hi⟩ := upper_side κ j hm he
  have hh := e.commute
  rw [hi] at hh
  dsimp only
  rw [← motion_lift hh hn,← e.quot.product]
  refine ⟨(e.periodic.sl e.inj _).mpr ⟨_,rfl⟩,?_⟩
  exact (show Central (send e.rem _) ↔ Central _ from
    ⟨central_descend e.inj,central_send _⟩).trans
      (scalar_orbit (residuePower_honors κ V) (straight_det hn) d)

end DSWBlock.Cover

end

end zSurfaceExtend

section zSurfaceGeometric

/-! The geometric fixed points are the Lang frames whose extension Frobenius is a central translate. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
variable {j : E →+* F} {N : Arr E}

def fixedFrames (κ : K →+* E) (j : E →+* F) (hx : X ∣ V)
    [Fintype (AdjoinRoot (V.map (j.comp κ)))] (d : ℕ) (N : Arr E) (t : SL (AdjoinRoot V)) :=
  periodicFrames (atZero (zero_map (j.comp κ) hx)) (residuePower (j.comp κ) V)
    (motion (V.map (j.comp κ)) (N.map j)) (send (extend (j.comp κ) V) t) d

variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map (j.comp κ)))]

lemma geometric_count (hm : V.Monic) (hx : X ∣ V) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) (hf : Fintype.card F=Fintype.card E^2)
    (hn : N ∈ cone E) :
    ∑ t ∈ signs (atZero hx), #(fixedFrames κ j hx d N t) =
      if ScalarAt (V.map κ) (orbit (frob (powerHom κ)) (straight N) d)
      then #(based (atZero hx)) else 0 := by
  obtain ⟨hp,hc⟩ := motion_period (κ:=κ) hm he j hn
  have ht := finite_fixed (j.comp κ) (powerHom_apply (j.comp κ))
  let := quotient_artinian (hm.map (j.comp κ))
  rw [← hc]
  refine add_periods (ht.quotient hm (residuePower_honors (j.comp κ) V)) (extend_inj _ _)
    (κ:=j.comp κ) ?_ (atZero_honors hx _) hp
    (straight_base (zero_map (j.comp κ) hx) (cone_lift j hn)) ?_
  · intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    change atZero _ (extend _ V (res V P))= (j.comp κ) (atZero _ (res V P))
    rw [extend_apply,atZero_res,atZero_res,
      ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_map]
  intro h
  rw [he,sq,← pow_add] at hf
  obtain ⟨x,hx'⟩ := hilbert_frame (power_constant (j.comp κ) V) Fintype.one_lt_card hf
    (by omega) (mat_det (motion (V.map (j.comp κ)) (N.map j))) ((mat_product ..).symm.trans ((congrArg mat h).trans mat_one))
  refine based_solution (j:=((res _).comp C)) (atZero_honors hx (j.comp κ)) ?_
    (zero_section _) (straight_base _ (cone_lift j hn)) (mat_ext hx')
  intro a
  rw [powerHom_apply]
  exact (power_constant (j.comp κ) V a).symm

end DSWBlock.Cover

end

end zSurfaceGeometric

section zSurfacePoints

/-! Sum over all central translates to count geometric fixed points above the full cone. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
variable {j : E →+* F} {N : Arr E}

def geometric (κ : K →+* E) (j : E →+* F) (hx : X ∣ V)
    [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map (j.comp κ)))] (d : ℕ) :=
  ∑ N ∈ cone E, ∑ t ∈ signs (atZero hx), #(fixedFrames κ j hx d N t)

variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map (j.comp κ)))]

lemma geometric_total (hm : V.Monic) (hx : X ∣ V) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) (hf : Fintype.card F=Fintype.card E^2) :
    geometric κ j hx d = #(scalarCone (powerHom κ) (V.map κ) d) * #(based (atZero hx)) := by
  rw [geometric,scalarCone,card_eq_sum_ones,sum_filter,sum_mul]
  apply sum_congr rfl
  intro N hn
  rw [geometric_count hm hx hd he hf hn,ite_mul,one_mul,zero_mul]

lemma geometric_estimate (hm : V.Monic) (hx : X ∣ V) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) (hf : Fintype.card F=Fintype.card E^2)
    {A : ℝ} (ha : 0 ≤ A) (hu : (geometric κ j hx d:ℝ) ≤ (#(signs (atZero hx)):ℝ)*A) :
    factor K (AdjoinRoot V)*((scalarCone (powerHom κ) (V.map κ) d).card:ℝ) ≤ A := by
  refine sign_estimate (zero_section hx) ha ?_
  rwa [← Nat.cast_mul,← geometric_total (j:=j) hm hx hd he hf]

end DSWBlock.Cover

end

end zSurfacePoints

section zSurfaceCriterion

/-! A one-sided estimate at arbitrarily large extensions for fixed affine equations suffices. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

def GeometricRate (V : K[X]) (hx : X ∣ V) [Fintype (AdjoinRoot V)] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, ∃ d ≥ k,
    ∃ (E F : Type) (_ : Field E) (_ : Fintype E) (_ : Field F) (_ : Fintype F)
      (κ : K →+* E) (j : E →+* F),
      Fintype.card E=Fintype.card K^d ∧ Fintype.card F=Fintype.card E^2 ∧
      ∀ [Fintype (AdjoinRoot (V.map (j.comp κ)))],
      (geometric κ j hx d:ℝ) ≤ (#(signs (atZero hx)):ℝ)*
        ((Fintype.card E:ℝ)^2+C*Fintype.card E)

lemma GeometricRate.sparse [Fintype (AdjoinRoot V)] (hm : V.Monic) {hx : X ∣ V}
    (h : GeometricRate V hx) : SparseCone V := by
  obtain ⟨C,hc,h⟩ := h
  intro B hb
  refine ⟨C,hc,fun k => ?_⟩
  obtain ⟨d,hk,E,F,_,_,_,_,ι,j,he,hf,hu⟩ := h (k+1)
  let := Plane.fin (hm.map (j.comp ι)).ne_zero
  refine ⟨d,by omega,E,_,_,ι,he,(geometric_estimate hm hx (by omega) he hf
    (A:= (Fintype.card E:ℝ)^2+C*Fintype.card E) (by positivity) hu).trans ?_⟩
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [he,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hb.le _

def SplitGeometric : Prop :=
  ∀ r : ℕ, ∃ t : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    t ≤ Fintype.card K → Odd (Fintype.card K) → ∀ V : K[X], V.Monic → ∀ hx : X ∣ V,
    V.natDegree=r → V.Splits → ∀ [Fintype (AdjoinRoot V)], GeometricRate V hx

theorem SplitGeometric.infinite (h : SplitGeometric) : AllInfinite := by
  apply SplitCones.infinite
  intro r
  obtain ⟨t,ht⟩ := h r
  refine ⟨t,?_⟩
  intro K _ _ hk ho V hm hx hd hs _
  exact (ht K hk ho V hm hx hd hs).sparse hm

end DSWBlock.Cover

end

end zSurfaceCriterion
