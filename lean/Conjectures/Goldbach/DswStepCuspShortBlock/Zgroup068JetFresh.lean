import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup058CoverEquivariance
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup059CoverTrack
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup060CoverNormPrime
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup061OrbitCycles
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup067OrbitHeights
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup063HeightOrdinary
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup054MarkInner

section zJetFresh

/-! No zero of the reversed change-of-basis determinant lies over the constant field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable [IsAlgClosed K] [IsAlgClosed F]

omit [IsAlgClosed K] [IsAlgClosed F] in
lemma fresh_at (a : K) : (weight p).eval (algebraMap K F a)≠0 := by
  have h : X-C (algebraMap K F a) ∈ lifts (algebraMap K F) :=
    (mem_lifts _).mpr ⟨X-C a,by simp⟩
  have hn := X_sub_C_ne_zero (algebraMap K F a)
  have hh := (p.away_h _ h hn).symm.of_mul_right_left
  have hj := (p.away_j _ h hn).symm.of_mul_right_left
  exact Lang.no_both (hj.mul_right hh) (by simp)

lemma fresh_reversed (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0) :
    IsCoprime Q (reflect (weight p).natDegree (weight p)) := by
  apply Lang.no_common
  intro z hz
  obtain ⟨a,rfl⟩ := Lang.over_root hq hn hz
  by_cases ha : a=0
  · rw [ha,dswRoot_map_zero,← coeff_zero_eq_eval_zero,coeff_reflect]
    simpa only [revAt_le (Nat.zero_le _),tsub_zero,leadingCoeff] using leadingCoeff_ne_zero.mpr (weight_monic p).ne_zero
  let y := algebraMap K F (a⁻¹)
  have hy : y≠0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr (inv_ne_zero ha)
  let := invertibleOfNonzero hy
  have h := eval₂_reflect_eq_zero_iff (RingHom.id F) y _ (weight p) le_rfl
  have he : ⅟y=algebraMap K F a := by rw [invOf_eq_inv];simp [y]
  rw [he,eval₂_id,eval₂_id] at h
  exact mt h.mp (fresh_at p a⁻¹)

end DSWBlock.Cover

end

end zJetFresh

section zJetRelated

/-! A scalar congruence survives the Lang transfer even when the affine chart is ramified at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E L F : Type} [Field K] [Field E] [Field L] [Field F] [Algebra L F]
  {Q H : K[X]} {R J : E[X]} {U : F[X]} {s t r k l u d n q : ℕ}
  {σ : F →+* F} {θ : E →+* E} {ρ : AdjoinRoot R →+* AdjoinRoot R}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1)
  (e : Side R U θ σ ρ τ d)

variable [IsAlgClosed L] [IsAlgClosed F] {z : Entry Q} {w : Entry R}
  {V : K[X]} {Y : E[X]}

lemma related_seal
    (hv : V.map b.inc ∈ lifts (algebraMap L F)) (hn : V≠0) (hy : V.map b.inc=Y.map e.inc)
    (hb : Bound s s (u*d) z.mat)
    (hr : Related L σ q d n u l (H.map b.inc) (J.map e.inc)
      s t (embed b z) (embed e w)) (hs : Seal V s (u*d) z.mat) :
    Seal Y t (u*d) (orbit (frob θ) w.mat d) := by
  obtain ⟨β,lab,⟨a⟩⟩ := hr
  have he : a.T*(embed b z).mat = orbit (frob σ) (embed e w).mat d * a.T := by
    rw [a.old,a.norm,pencil_move a.move.step.inter]
  have hu : IsUnit (res (V.map b.inc) (jet s t a.r a.T).det) := by
    rw [jet_det a.move.arc,a.move.step.det]
    exact unit_mk (fresh_reversed _ hv (by intro h;exact hn (Polynomial.map_injective b.inc b.inc.injective (by rw [h,Polynomial.map_zero]))))
  have hh := (seal_rotate a.move.arc.toShape ((bound_map b.inc).mpr hb)
    (bound_orbit a.move.bound σ d) hu he).mp ((seal_map b.inc V _ _ _).mpr hs)
  rw [← seal_map e.inc]
  rw [hy] at hh
  have hi := (honors_poly e.coeffs).orbit_map w.mat d
  exact (show Seal (Y.map e.inc) t (u*d) ((orbit (frob θ) w.mat d).map (extPoly e.inc)) from
    hi.symm ▸ hh)

end DSWBlock.Cover

end

end zJetRelated

section zJetCompare

/-! Weighted comparison with scalar congruence conditions in the opposite chart. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E L F : Type} [Field K] [Field E] [Field L] [Field F] [Algebra L F]
  {Q H : K[X]} {R J : E[X]} {U : F[X]} {s t r k l u d n q : ℕ}
  {σ : F →+* F} {θ : E →+* E} {ρ : AdjoinRoot R →+* AdjoinRoot R}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1)
  (e : Side R U θ σ ρ τ d)

variable [Fintype K] [Fintype E] [Fintype (AdjoinRoot Q)] [Fintype (AdjoinRoot R)]
  [IsAlgClosed L] [IsAlgClosed F] {x : Fin (2*l) → F} {V : K[X]} {Y : E[X]}

theorem seal_transfer
    (hs : ∀ x, σ x=x^Fintype.card K) (he : 2≤d) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hj : ∃ j : E →+* L, (algebraMap L F).comp j=e.inc)
    (hl : 1+(d-1)<l) (hx : IsTranscendenceBasis L x)
    (hU : U.Monic) (hR : R.Monic)
    (hq : U ∈ lifts (algebraMap L F)) (hc : IsCoprime U (X:F[X]))
    (ht : Honors (res U) (frob σ) τ) (hρ : Honors (res R) (frob θ) ρ)
    (hn : V≠0) (hy : V.map b.inc=Y.map e.inc) (k : ℕ) :
    count ((cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) X d k).filter
      fun z => Seal V z.1 d z.2.mat) ≤
    count ((cycles θ ρ X 1 2).filter
      fun z => Seal Y z.1 d (orbit (frob θ) z.2.mat d)) := by
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  have hp : Irreducible (X:K[X]) := irreducible_X
  have hh : X.map b.inc=X.map e.inc := by simp
  have ha : (X^(2*1)).map b.inc=(X^(2*1)).map e.inc := by simp
  apply le_trans (weighted_transfer_cut b e L (Fintype.card K) (d-1) l _
    (X^(2*d)) (X^(2*1)) 1 2 (by decide) ho' hU hR (map_lift hj _) hq
    (by rw [Polynomial.map_pow,map_X];exact hc.pow_right) ht hρ _ _
    (fun z => ¬Tail (frob θ) X z.2.mat ∧ Seal Y z.1 d (orbit (frob θ) z.2.mat d)) _)
  · apply le_of_eq
    congr 1
    ext z
    simp only [cycles,mem_filter,and_assoc]
  · intro z hz
    rw [one_mul]
    exact (mem_pack.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  · intro z hz
    have hz' := (mem_filter.mp hz).1
    rw [← ha]
    have hv := repeat_lift b (s:=z.1) (z:=z.2) hs natDegree_X monic_X he (by rw [one_mul];omega)
      ho hi (u:=1) (by rwa [one_mul]) hx
    simp only [one_mul] at hv
    exact hv (mem_pack.mp (mem_filter.mp hz').1).2 (cycle_tr hp (by omega) hz')
  intro z hz w hw
  obtain ⟨hz',hv⟩ := mem_filter.mp hz
  refine ⟨related_no_tail b e hh he (hp.coprime_iff_not_dvd.mp
    (cycle_tr hp (by omega) hz')) hw,?_⟩
  have ha' := related_seal b e (map_lift hi V) hn hy (u:=1)
    (by rw [one_mul];exact (mem_pack.mp (mem_filter.mp hz').1).2.bound) hw
  simp only [one_mul] at ha'
  exact ha' hv

end DSWBlock.Cover

end

end zJetCompare

section zJetAcross

/-! The scalar cut compares to a length-two twisted count, uniformly at all heights. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {E : Type} [Field E] [Fintype E] {V : K[X]} {d : ℕ}

theorem seal_extension [Fintype (AdjoinRoot Q)] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q X) (hn : V≠0)
    (he : Fintype.card E=Fintype.card K^d) (hd : 2≤d) (ho : (2:K)≠0) (k : ℕ) :
    count ((cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) X d k).filter
      fun z => Seal V z.1 d z.2.mat) ≤
    count ((cycles (powerHom κ) (residuePower κ Q) X 1 2).filter
      fun z => Seal (V.map κ) z.1 d (orbit (frob (powerHom κ)) z.2.mat d)) := by
  let L := AlgebraicClosure E
  let l := 1+(d-1)+1
  let F := Lang.Ambient L (2*l)
  let j : E →+* F := (algebraMap L F).comp (algebraMap E L)
  obtain ⟨b,hb⟩ := ground_side (j.comp κ) hq
  obtain ⟨e,hj⟩ := upper_side κ j hq he
  have hi : ∃ i : K →+* L, (algebraMap L F).comp i=b.inc :=
    ⟨(algebraMap E L).comp κ,hb.symm⟩
  refine seal_transfer b e (powerHom_apply _) hd ho hi ⟨algebraMap E L,hj.symm⟩
    (Nat.lt_succ_self _) (Lang.generic_basis L (2*l)) (hq.map _) (hq.map _)
    (map_lift (show ∃ i : K →+* L, (algebraMap L F).comp i=j.comp κ from
      ⟨(algebraMap E L).comp κ,rfl⟩) _) ?_
    (residuePower_honors _ _) (residuePower_honors _ _) hn ?_ k
  · simpa only [Polynomial.map_X] using (isCoprime_map (j.comp κ)).mpr hc
  rw [hj,hb,Polynomial.map_map]

end DSWBlock.Cover

end

end zJetAcross

section zJetFold

/-! An unconditional upper bound by the scalar locus on the two-dimensional nilpotent cone. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {E : Type} [Field E] [Fintype E] {V : K[X]} {d : ℕ}

lemma power_period (κ : K →+* E) (he : Fintype.card E=Fintype.card K^d) :
    (powerHom κ)^d=1 := by
  ext a
  rw [pow_iter (powerHom_apply κ),← he,FiniteField.pow_card]
  rfl

theorem cone_transfer (κ : K →+* E)
    (hn : V≠0) (he : Fintype.card E=Fintype.card K^d) (hd : 2≤d) (ho : (2:K)≠0) (k : ℕ) :
    loopMass (RingHom.id K) X (jetMark (RingHom.id K) V 1) k d ≤
      2 * ((scalarCone (powerHom κ) (V.map κ) d).card:ℝ) := by
  let Q := (1:K[X])
  have hq : Q.Monic := monic_one
  have hc : IsCoprime Q X := isCoprime_one_left
  let := Plane.fin hq.ne_zero
  let := Plane.fin (hq.map κ).ne_zero
  have h := seal_extension κ hq hc hn he hd ho k
  have e₁ := counted (show Q=1 from rfl) (RingHom.id K) (RingHom.id _) V 1 d k
  have e₂ := counted (show Q.map κ=1 by simp [Q]) (powerHom κ) (residuePower κ Q) (V.map κ) d 1 2
  simp only [token_id] at e₁
  simp only [Token,one_mul] at e₂
  rw [e₁,e₂,tokens_identity (power_period κ he)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scalar_count ..) (by norm_num))

end DSWBlock.Cover

end

end zJetFold

section zJetMoment

/-! A centered test for scalar returns at each height of the determinant-one packets. -/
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

def balanceAt (π : K[X] →+* R) (s n : ℕ) : ℝ :=
  volume K s * ∑ M ∈ box (s+n) n s 0 1, excess (M.map π)

omit [CommRing R] in
lemma pin_pair (F : HeckeFamily K R) (s : ℕ) (f : Vec R) :
    pairN (s+1) F (pin s 1 f) = volume K s * ⟪F s 1,f⟫_ℝ := by
  rw [pairN,sum_eq_single_of_mem s (mem_range.mpr (Nat.lt_succ_self s))]
  · rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [pin]
    intro D _ hn
    simp [pin,hn]
  intro i _ hi
  simp [pin,hi]

lemma balance_pair (π : K[X] →+* R) (s n : ℕ) :
    pairN (s+1) (travel (triple π) (2*n) (pin s 1 (mark 1))) (pin s 1 (mark 1)) =
      volume K s * (Congruence.weight R * balanceAt π s n) := by
  rw [pin_pair,travel_origin,far_self,real_inner_smul_left,sum_inner,balanceAt,
    mul_left_comm (Congruence.weight R)]
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun M hm => ?_
  let g : SL R := ⟨M.map π,by rw [det_map,(mem_box.mp hm).1,dswRoot_map_one]⟩
  have e : M.map π=scalar ((↑(1:Rˣ)):R)*mat g := by rw [Units.val_one,scalar_one,one_mul];rfl
  rw [mark_inner e,inv_one,one_mul,mul_one]
  exact congrArg (Congruence.weight R * ·) (excess_mat g).symm

end DSWBlock.Cover

end

end zJetMoment

section zJetFloor

/-! Positivity bounds the negative contribution at any other height to within the allowed error. -/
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

variable {F : HeckeFamily K R} {W : ℕ → FamilyEnd K R} {a : ℝ}

lemma raw_floor (h : GramLaw k a W) (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    -(2*m*a^(2*m)) * normN n F^2 ≤ pairN n (W (2*m) F) F := by
  induction m with
  | zero => simpa using h.base_pos hf hs
  | succ m ih =>
    have hh := h.lower hf hs m
    have hz := mul_le_mul_of_nonpos_left (h.base_le hf hs)
      (show -(2*a^(2*(m+1))) ≤ 0 by rw [pow_mul];exact neg_nonpos.mpr (mul_nonneg (by norm_num) (pow_nonneg (sq_nonneg _) _)))
    have he := hz.trans hh
    rw [show 2*(m+1)=2*m+2 by omega,pow_add] at he ⊢
    push_cast
    linear_combination he + a^2 * ih

def otherCost (R : Type) [CommRing R] [Fintype R] : ℝ :=
    ‖mark (1:SL R)‖^2 / Congruence.weight R

lemma other_nonneg (R : Type) [CommRing R] [Fintype R] : 0 ≤ otherCost R :=
  div_nonneg (sq_nonneg _) (Congruence.weight_pos R).le

lemma balance_floor (π : K[X] →+* R) (s n : ℕ) :
    -(2*n*(Fintype.card K:ℝ)^n) * otherCost R ≤ balanceAt π s n := by
  have hh := raw_floor (gram_travel (triple π)) (pin_clean (mark_regular 1) (mark_total 1) s 1)
    (pin_stops s 1 _) n
  rw [pin_norm (Nat.lt_succ_self s),pow_mul,Real.sq_sqrt (by positivity),
    balance_pair] at hh
  rw [otherCost,← mul_div_assoc,div_le_iff₀ (Congruence.weight_pos R),mul_comm (balanceAt π s n)]
  apply le_of_mul_le_mul_left _ (volume_pos K s)
  simpa only [mul_left_comm (volume K s)] using hh

end DSWBlock.Cover

end

end zJetFloor

section zJetBox

/-! Reversing the entries is a bijection between a skew determinant-one box and all X-power links. -/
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

omit [Fintype K] in
lemma drift_X (s n : ℕ) : drift s s ((X:K[X])^(2*n))=n := by
  rw [drift,natDegree_X_pow];omega

lemma jet_tight (h : M ∈ links s s (X^(2*n))) : Arc s s n M := by
  have hh := link_tight h
  rw [drift_X] at hh
  exact ⟨hh⟩

lemma box_to_link (h : M ∈ box (s+n) n s 0 1) :
    jet s s n M ∈ links s s (X^(2*n)) := by
  obtain ⟨hd,hb⟩ := mem_box.mp h
  have he := jet_one hb hd
  exact (Tight.of_deg (jet_bound hb) (by rw [he];exact pow_ne_zero _ X_ne_zero)
    (by rw [he,natDegree_X_pow];omega)).link he

lemma link_to_box (h : M ∈ links s s (X^(2*n))) :
    jet s s n M ∈ box (s+n) n s 0 1 :=
  mem_box.mpr ⟨jet_power (jet_tight h) (link_det h),jet_bound (jet_tight h).toShape⟩

lemma box_to_link_sum (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ box (s+n) n s 0 1, f M) =
      ∑ M ∈ links s s (X^(2*n)), f (jet s s n M) := by
  symm
  exact sum_nbij' (jet s s n) (jet s s n) (fun _ => link_to_box)
    (fun _ => box_to_link) (fun _ _ => jet_jet ..) (fun _ _ => jet_jet ..) (fun _ _ => rfl)

lemma by_frame (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ links s s (X^(2*n)), f M) =
      ∑ g : SL K, ∑ M ∈ framed (s+n) n s 0 (X^(2*n)) (mat g), f M := by
  simp only [framed,sum_filter,links,drift_X]
  rw [sum_comm]
  refine sum_congr rfl fun M h => ?_
  obtain ⟨hd,ht⟩ := mem_bases.mp h
  have he : (edge (s+n) n s 0 M).det=1 := by
    rw [edge_det ht.toShape,rim_eq ht.deg.2,hd,leadingCoeff_X_pow]
  let g : SL K := ⟨_,he⟩
  rw [sum_eq_single_of_mem g (mem_univ _),ite_eq_left (show edge (s+n) n s 0 M=mat g from rfl)]
  exact fun y _ hy => ite_eq_right (fun h' => hy (mat_ext h'.symm))

end DSWBlock.Cover

end

end zJetBox

section zJetSign

/-! Lifting a scalar frame acts bijectively on returns and preserves all scalar congruences. -/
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

variable {a : K} {D : Arr K}

section
omit [Fintype K]

lemma sign_twice (ha : a*a=1) (M : Arr K[X]) : scalar (C a)*(scalar (C a)*M)=M := by
  rw [← mul_assoc,scalar_mul,← dswRoot_map_mul,ha,dswRoot_map_one,scalar_one,one_mul]

lemma sign_bound (s : ℕ) (a : K) : Bound s s 0 (scalar (C a)) := by
  simpa only [natDegree_C] using bound_scalar s (C a)

lemma sign_tip (s : ℕ) (a : K) : tip s s 0 (scalar (C a))=scalar a := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge,scalar,rim]

lemma sign_jet (s : ℕ) (a : K) : jet s s 0 (scalar (C a))=scalar (C a) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [jet,mirror,scalar,reflect_C]

lemma sign_keep (a : K) (h : Bound s s n M) (he : Seal V s n M) :
    Seal V s n (scalar (C a)*M) := by
  have hh := jet_comp (sign_bound s a) h
  rw [zero_add,sign_jet] at hh
  obtain ⟨x,hx⟩ := he
  unfold Seal ScalarAt
  rw [hh,Arr.map_mul,map_scalar,hx,scalar_mul]
  exact ⟨_,rfl⟩

end

lemma sign_frame (ha : a*a=1) (h : M ∈ framed (s+n) n s 0 H D) :
    scalar (C a)*M ∈ framed (s+n) n s 0 H (scalar a*D) := by
  obtain ⟨⟨hd,hb⟩,he⟩ : (M.det=H ∧ Tight (s+n) n s 0 M) ∧ tip s s n M=D := by
    simpa only [framed,mem_filter,mem_bases,tip] using h
  have hu : (scalar (C a)).det=1 := by
    simp only [det,scalar,zero_mul,sub_zero,← dswRoot_map_mul,ha,dswRoot_map_one]
  have hp := (arc_one (sign_bound s a) hu).mul (show Arc s s n M from ⟨hb⟩)
  have hg := tip_mul (sign_bound s a) hb.toShape
  rw [zero_add,sign_tip,he] at hg
  rw [zero_add] at hp
  exact mem_filter.mpr ⟨mem_bases.mpr ⟨by rw [det_mul,hu,hd,one_mul],hp.toTight⟩,hg⟩

end DSWBlock.Cover

end

end zJetSign

section zJetSplit

/-! For a level divisible by X the scalar condition cuts out exactly the scalar frames, with identical counts. -/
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

def sealedAt (V : K[X]) (s n : ℕ) (D : Arr K) : ℝ :=
  ∑ M ∈ framed (s+n) n s 0 (X^(2*n)) D, if Seal V s n M then (1:ℝ) else 0

lemma framed_info {D : Arr K} (h : M ∈ framed (s+n) n s 0 H D) :
    Bound s s n M ∧ tip s s n M=D :=
  ⟨(mem_bases.mp (mem_filter.mp h).1).2.toShape,(mem_filter.mp h).2⟩

lemma sealed_scalar {a : K} (ha : a*a=1) (V : K[X]) (s n : ℕ) :
    sealedAt V s n (scalar a)=sealedAt V s n 1 := by
  apply sum_nbij' (scalar (C a)*·) (scalar (C a)*·)
  · intro M h
    simpa only [scalar_mul,ha,scalar_one] using sign_frame ha h
  · intro M h
    simpa only [mul_one] using sign_frame ha h
  · exact fun M _ => sign_twice ha M
  · exact fun M _ => sign_twice ha M
  intro M h
  have hb := (framed_info h).1
  have hb' := (framed_info (sign_frame ha h)).1
  have he : Seal V s n M ↔ Seal V s n (scalar (C a)*M) :=
    ⟨sign_keep a hb,fun h => (sign_twice ha M) ▸ sign_keep a hb' h⟩
  rw [he]

lemma sealed_exact (hv : X ∣ V) (s n : ℕ) (g : SL K) :
    sealedAt V s n (mat g)=isScalar g * sealedAt V s n 1 := by
  rw [isScalar]
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    have he := mat_det g
    rw [ha] at he ⊢
    rw [one_mul]
    exact sealed_scalar (by simpa [scalar,det] using he) V s n
  next h =>
    rw [zero_mul]
    refine sum_eq_zero fun M hm => ite_eq_right fun hs => h ?_
    obtain ⟨hb,hf⟩ := framed_info hm
    have he := seal_tip hv hb hs
    rw [hf] at he
    exact (central_units (C:=mat g) (by rw [mat_det];exact isUnit_one)).mp he

end DSWBlock.Cover

end

end zJetSplit

section zJetMass

/-! The identity frame carries all the weight of an ordinary marked return. -/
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

def centers (R : Type) [CommRing R] [Fintype R] : ℝ := ∑ g : SL R, isScalar g

lemma centers_pos (R : Type) [CommRing R] [Fintype R] : 0 < centers R := by
  have h := multiple_pos R
  rw [multiple] at h
  exact pos_of_mul_pos_right h (by positivity)

lemma stamp_id (D : Arr K) :
    (stamp (RingHom.id K) D:ℝ) = if D=1 then (Fintype.card (SL K):ℝ) else 0 := by
  rw [stamp]
  simp only [offset_id]
  by_cases h : D=1 <;> simp [h]

lemma jet_full (V : K[X]) (s n : ℕ) :
    fullAt (jetMark (RingHom.id K) V 1) (X^(2*n)) s =
      frameWeight K s * sealedAt V s n 1 := by
  rw [fullAt,frameWeight,sealedAt,framed,sum_filter,mul_assoc]
  unfold links
  rw [drift_X]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun M hm => ?_
  rw [jetMark,(mem_bases.mp hm).1,drift_X,token_id,stamp_id,face,drift_X]
  by_cases h : edge (s+n) n s 0 M=1 <;> simp [h]

lemma sealed_total (hv : X ∣ V) (s n : ℕ) :
    (∑ M ∈ links s s (X^(2*n)), if Seal V s n M then (1:ℝ) else 0) =
      centers K * sealedAt V s n 1 := by
  rw [by_frame,centers,sum_mul]
  exact sum_congr rfl fun g _ => sealed_exact hv s n g

lemma links_size (K : Type) [Field K] [Fintype K] (hn : s ≤ n) :
    ((links s s ((X:K[X])^(2*n))).card:ℝ) = Fintype.card (SL K) * (Fintype.card K:ℝ)^(n+n) := by
  have hi := by_frame s n (fun _ : Arr K[X] => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hi
  rw [hi,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun g _ => ?_
  rw [linear_count X irreducible_X monic_X natDegree_X (mat_det g)]
  simpa only [add_zero,tsub_zero,pow_add] using weightCol_full (t:=0) hn (mat g)

end DSWBlock.Cover

end

end zJetMass

section zJetBalance

/-! Exact normalization is the ratio of the two projective special linear group sizes. -/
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

def factor (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] : ℝ :=
  ((Fintype.card (SL R):ℝ)*centers K) / ((Fintype.card (SL K):ℝ)*centers R)

lemma factor_pos (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] :
    0 < factor K R := div_pos (mul_pos (by positivity) (centers_pos _))
      (mul_pos (by positivity) (centers_pos _))

variable [Fintype (AdjoinRoot V)]

lemma link_excess (h : M ∈ links s s (X^(2*n))) (V : K[X]) [Fintype (AdjoinRoot V)] :
    excess ((jet s s n M).map (res V)) =
      Fintype.card (SL (AdjoinRoot V)) * (if Seal V s n M then (1:ℝ) else 0) -
        centers (AdjoinRoot V) := by
  have hu : IsUnit ((jet s s n M).map (res V)).det := by
    rw [det_map,(mem_box.mp (link_to_box h)).1,dswRoot_map_one]
    exact isUnit_one
  unfold excess
  simp only [← central_units hu, Seal, ScalarAt, centers]
  split <;> simp [*]

lemma balance_exact (hv : X ∣ V) (hs : s ≤ n) :
    balanceAt (res V) s n =
      centers (AdjoinRoot V) * (factor K (AdjoinRoot V) *
        fullAt (jetMark (RingHom.id K) V 1) (X^(2*n)) s -
        frameWeight K s * (Fintype.card K:ℝ)^(n+n)) := by
  rw [balanceAt,box_to_link_sum, sum_congr rfl (fun _ h => link_excess h V)]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,links_size K hs,sealed_total hv,
    jet_full,factor,frameWeight]
  field_simp [(centers_pos (AdjoinRoot V)).ne']

lemma balance_sum (hv : X ∣ V) (hn : 0<n) :
    (∑ s ∈ range n, balanceAt (res V) s n) =
      centers (AdjoinRoot V) * (factor K (AdjoinRoot V) *
        fullMass X (jetMark (RingHom.id K) V 1) n n -
        expected (Fintype.card K) n + (Fintype.card K:ℝ)^n*Fintype.card K) := by
  rw [sum_congr rfl (fun s h => balance_exact hv (mem_range.mp h).le),← mul_sum,
    sum_sub_distrib,← mul_sum,← sum_mul,pow_add,← mul_assoc,full_mass K hn,expected,fullMass]
  ring

end DSWBlock.Cover

end

end zJetBalance

section zJetOther

/-! The other heights cost only a quadratic factor times the square root of the main term. -/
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

def correction (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] (n : ℕ) :=
  n*(2*n*(Fintype.card K:ℝ)^n*otherCost R)

lemma focus_zero (π : K[X] →+* R) (hn : 0<n) :
    balanceAt π 0 n ≤ (∑ s ∈ range n, balanceAt π s n)+correction K R n := by
  have hp : 0 ≤ 2*n*(Fintype.card K:ℝ)^n*otherCost R :=
    mul_nonneg (by positivity) (other_nonneg R)
  have hh := single_le_sum
    (f:=fun s => balanceAt π s n + 2*n*(Fintype.card K:ℝ)^n*otherCost R)
    (fun s _ => neg_le_iff_add_nonneg.mp (by rw [← neg_mul];exact balance_floor π s n))
    (mem_range.mpr hn)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  exact (le_add_of_nonneg_right hp).trans hh

lemma rate_plain (K : Type) [Field K] [Fintype K] :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (fun n => (Fintype.card K:ℝ)^n) := by
  intro B hb
  refine ⟨1,one_pos,fun n => ?_⟩
  rw [one_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (Real.sqrt_le_iff.mp hb.le).2

lemma correction_rate (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (correction K R) := by
  have hl : 0 < Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hp := other_nonneg R
  apply ((rate_power hl (rate_plain K) 2).scale (show 0<otherCost R+1 by positivity)).tail hl 0
  intro m _
  rw [correction]
  push_cast
  have he : (m:ℝ)*(2*m) ≤ (2*m+1:ℝ)^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card K)) m)) hp
  linarith only [h,mul_nonneg (sq_nonneg (2*m+1:ℝ)) (pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card K)) m)]

end DSWBlock.Cover

end

end zJetOther

section zJetScale

/-! A constant multiple of the scalar weight satisfies the same geometric recurrence. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {c : ℝ} {W : ℕ → Arr K[X] → ℝ}

def boost (c : ℝ) (W : ℕ → Arr K[X] → ℝ) (s : ℕ) (M : Arr K[X]) := c*W s M

lemma PathWeight.boosted (h : PathWeight θ P W) (hc : 0<c) :
    PathWeight θ P (boost c W) where
  nonneg s M := mul_nonneg hc.le (h.nonneg s M)
  dilate hm := by rw [boost,boost,h.dilate hm]
  shorten hm hb := by rw [boost,boost,h.shorten hm hb]

lemma full_boost (c : ℝ) (W : ℕ → Arr K[X] → ℝ) (P : K[X]) (k n : ℕ) :
    fullMass P (boost c W) k n=c*fullMass P W k n := by
  rw [fullMass,fullMass,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [fullAt,fullAt,mul_left_comm c]
  congr 1
  rw [mul_sum]
  rfl

lemma loop_boost (c : ℝ) (W : ℕ → Arr K[X] → ℝ) (θ : K →+* K) (P : K[X]) (k n : ℕ) :
    loopMass θ P (boost c W) k n=c*loopMass θ P W k n := by
  rw [loopMass,loopMass,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [loopAt,loopAt,mul_left_comm c]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun M _ => mul_left_comm _ _ _

lemma jet_first (V : K[X]) (hc : 0<c) :
    ∃ b : ℝ, 0 < b ∧ ∀ k : ℕ,
      fullMass X (boost c (jetMark (RingHom.id K) V 1)) k 1 ≤ k*b := by
  let := Plane.fin (one_ne_zero : (1:K[X])≠0)
  obtain ⟨b,hb,hh⟩ := first_mass irreducible_X monic_X natDegree_X (RingHom.id K)
    (RingHom.id (AdjoinRoot (1:K[X])))
  refine ⟨c*b,mul_pos hc hb,fun k => ?_⟩
  rw [full_boost,mul_left_comm (k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine le_trans ?_ (hh k)
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun M _ => ?_)
    (volume_pos K s).le
  rw [stamp_empty rfl,jetMark]
  split <;> simp

end DSWBlock.Cover

end

end zJetScale

section zJetRate

/-! It suffices to bound the normalized scalar count in a single extension of each degree. -/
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

def ConeBound (V : K[X]) [Fintype (AdjoinRoot V)] : Prop :=
  ∃ a : ℕ → ℝ, UpperRate (Real.sqrt (Fintype.card K:ℝ)) a ∧
    ∀ n, 2≤n → ∃ (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
      Fintype.card E=Fintype.card K^n ∧
      factor K (AdjoinRoot V)*((scalarCone (powerHom κ) (V.map κ) n).card:ℝ) ≤
        (Fintype.card E:ℝ)^2 + a n

variable [Fintype (AdjoinRoot V)]

lemma ConeBound.full (h : ConeBound V) (hn : V≠0) (ho : (2:K)≠0) :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (fun n =>
      factor K (AdjoinRoot V)*fullMass X (jetMark (RingHom.id K) V 1) n n -
        expected (Fintype.card K) n) := by
  obtain ⟨a,ha,h⟩ := h
  have hp := factor_pos K (AdjoinRoot V)
  have hb := (jet_weight V).boosted hp
  obtain ⟨c,hc,hz⟩ := jet_first V hp
  have hl : 0 < Real.sqrt (Fintype.card K:ℝ) := by positivity
  have he : (Fintype.card K:ℝ)=Real.sqrt (Fintype.card K:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hy := envelope_rate he hq hl hc (ha.scale (by norm_num : (0:ℝ)<2))
  have hr := rate_heights hl hy (envelope_nonneg (by positivity) hc _) 0 2
  have hi (n k : ℕ) (hn' : 2≤n) :
      loopMass (RingHom.id K) X (boost (factor K (AdjoinRoot V))
        (jetMark (RingHom.id K) V 1)) k n ≤ 2*((Fintype.card K:ℝ)^n)^2+2*a n := by
    obtain ⟨E,_,_,κ,he,hc⟩ := h n hn'
    rw [he,Nat.cast_pow] at hc
    rw [loop_boost]
    refine (mul_le_mul_of_nonneg_left (cone_transfer κ hn he hn' ho k) hp.le).trans ?_
    linarith only [hc]
  have hv := growth irreducible_X monic_X natDegree_X (Polynomial.map_X _) hb hc hz hi
  apply hr.tail hl 1
  intro n hn'
  have hx := hv n n hn'
  rw [full_boost] at hx
  rw [zero_add,mul_two]
  exact sub_le_iff_le_add'.mpr hx

end DSWBlock.Cover

end

end zJetRate

section zJetCentral

/-! The cone estimate at one modulus bounds every centered scalar return at that modulus. -/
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

variable [Fintype (AdjoinRoot V)]

lemma ConeBound.central (h : ConeBound V) (hn : V≠0) (hv : X ∣ V) (ho : (2:K)≠0) :
    CentralRate (res V) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  have hl : 0 < Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hp := (rate_plain K).scale (show 0 < (Fintype.card K:ℝ) by positivity)
  have hg := ((h.full hn ho).plus hp).scale (centers_pos (AdjoinRoot V))
  have he := hg.plus (correction_rate K (AdjoinRoot V))
  apply (he.scale (inv_pos.mpr (volume_pos K 0))).tail hl 1
  intro n hn'
  rw [← div_eq_inv_mul,le_div_iff₀ (volume_pos K 0),mul_comm]
  have hf := focus_zero (res V) hn'
  rw [balance_sum hv hn'] at hf
  rw [balanceAt,zero_add] at hf
  rw [mul_comm (Fintype.card K:ℝ) (_^n)]
  exact hf

def AllCones : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V≠0 → X ∣ V → ∀ [Fintype (AdjoinRoot V)], ConeBound V

end DSWBlock.Cover

end

end zJetCentral
