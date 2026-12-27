import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup053EqualCounts
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zMarkInner

/-! The real matrix coefficient of two centered orbit masses. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
def unitCount (R : Type) [CommRing R] [Fintype R] := Fintype.card Rˣ

lemma unitCount_pos (R : Type) [CommRing R] [Fintype R] :
    (0:ℝ) < unitCount R := by
  exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩ : 0 < Fintype.card Rˣ)

def weight (R : Type) [CommRing R] [Fintype R] : ℝ :=
  Fintype.card (SL R) * (unitCount (Tri R):ℝ)

lemma weight_pos (R : Type) [CommRing R] [Fintype R] :
    0 < weight R := mul_pos (by positivity) (unitCount_pos _)

lemma orbit_real {F : Vec R} (hf : Regular F) (x : R×R) :
    ⟪orb x,F⟫_ℝ = (unitCount R:ℝ)*(F x).re := by
  rw [real_re,orb_inner hf]
  change (↑(unitCount R) * F x).re = _
  rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul]

omit [Fintype K] in
lemma mark_inner {u : Rˣ} {g : SL R} (h : M.map π = scalar (u:R)*mat g) (x y : SL R) :
    ⟪op (triple π) M (mark x),mark y⟫_ℝ =
      weight R * bias (x⁻¹*(g*y)) := by
  have he (z : SL R) :
      ⟪orb (point z),op (triple π) M (mark x)⟫_ℝ =
        (unitCount (Tri R):ℝ) * bias (x⁻¹*g*z) := by
    rw [orbit_real ((mark_regular x).op _ _),mark_pair h,Complex.ofReal_re,mul_assoc]
  rw [real_inner_comm]
  have hy : mark y = (Fintype.card (SL R):ℝ) • orb (point y) - ∑ z : SL R, orb (point z) := by
    rw [mark,← Complex.ofReal_natCast,Complex.coe_smul]
  rw [hy]
  rw [inner_sub_left,real_inner_smul_left,sum_inner,he]
  simp only [he,← mul_sum,bias_left,mul_zero,sub_zero]
  rw [weight,← mul_assoc,mul_assoc _ g y]

end DSWBlock.Congruence

end

end zMarkInner

section zCentralCounts

/-! The single arithmetic observable and its realizations as returns at height zero. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
def excess (A : Arr R) : ℝ :=
  (Fintype.card (SL R):ℝ) * (if ∃ u : Rˣ, A=scalar (u:R) then 1 else 0) -
    ∑ g : SL R, isScalar g

lemma excess_eq {u : Rˣ} {A : Arr R} (h : A.det=(u:R)^2) :
    excess A = bias (scaleOff u A) := by
  simp only [excess,bias,isScalar,scale_is_central h]

def CentralRate (π : K[X] →+* R) (S : ℕ → Finset (Arr K[X])) (L : ℝ) :=
  UpperRate L (fun m => ∑ M ∈ S m, excess (M.map π))

structure Realizes (π : K[X] →+* R) (S : ℕ → Finset (Arr K[X])) (u : ℕ → Rˣ)
    (V : ℕ → FamilyEnd K (Tri R)) : Prop where
  det : ∀ m, ∀ M ∈ S m, (M.map π).det = (u m:R)^2
  value : ∀ m (f : Vec (Tri R)),
    V (2*m) (pin 0 1 f) 0 1 = volume K 0 • ∑ M ∈ S m, op (triple π) M f

omit [Fintype R] in
lemma realizes_move (hu : IsUnit (π P)) :
    Realizes π (finitePacket P 0) (fun m => hu.unit^m)
      (fun j => move (triple π) (P^j)) where
  det := by
    intro m M hm
    rw [det_map,(mem_bases.mp (mem_filter.mp hm).1).1,map_pow,Units.val_pow_eq_pow_val,IsUnit.unit_spec,
      ← pow_mul,Nat.mul_comm]
  value := fun m f => move_identity_frame _ _ _ _ _

omit [Fintype R] in
lemma realizes_travel (π : K[X] →+* R) :
    Realizes π (fun m => box m m 0 0 1) (fun _ => 1)
      (Infinity.travel (triple π)) where
  det := by
    intro m M hm
    rw [det_map,(mem_box.mp hm).1,dswRoot_map_one,Units.val_one,one_pow]
  value := by
    intro m f
    rw [Infinity.travel_origin,Infinity.far_self,zero_add]

def mass (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] :=
  volume K 0 ^ 2 * weight R

lemma mass_pos (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] :
    0 < mass K R := mul_pos (sq_pos_of_pos (volume_pos K 0)) (weight_pos R)

def start (K : Type) [Field K] (g : SL R) : HeckeFamily K (Tri R) :=
  pin 0 1 (mark g)

lemma start_clean (K : Type) [Field K] (g : SL R) : Clean (start K g) :=
  pin_clean (mark_regular g) (mark_total g) 0 1

lemma start_stops (K : Type) [Field K] (g : SL R) : Stops 1 (start K g) :=
  pin_stops 0 1 _

end DSWBlock.Congruence

end

end zCentralCounts

section zCentralMarks

/-! The diagonal entries are independent of the triple. A central upper bound controls all translated counts. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {V : ℕ → FamilyEnd K (Tri R)} {S : ℕ → Finset (Arr K[X])} {u : ℕ → Rˣ}
lemma start_pair (F : HeckeFamily K (Tri R)) (g : SL R) :
    pairN 1 F (start K g) = volume K 0 * ⟪F 0 1,mark g⟫_ℝ := by
  rw [pairN,sum_range_one,sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [start,pin]
  intro D _ hn
  simp [start,pin,hn]

lemma Realizes.pair (h : Realizes π S u V) (x y : SL R) (m : ℕ) :
    pairN 1 (V (2*m) (start K x)) (start K y) =
      mass K R * ∑ M ∈ S m, bias (x⁻¹ * (scaleOff (u m) (M.map π) * y)) := by
  rw [start_pair,start,h.value,real_inner_smul_left,sum_inner,mass,mul_sum,
    mul_sum,mul_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [mark_inner (restore_square (u m) (h.det m M hM)).symm]
  ring

lemma Realizes.diagonal (h : Realizes π S u V) (x : SL R) (m : ℕ) :
    pairN 1 (V (2*m) (start K x)) (start K x) =
      mass K R * ∑ M ∈ S m, excess (M.map π) := by
  rw [h.pair]
  congr 1
  refine sum_congr rfl fun M hM => ?_
  rw [← mul_assoc,bias_conj,excess_eq (h.det m M hM)]

lemma Realizes.rate (h : Realizes π S u V) (hc : CentralRate π S L) (x : SL R) :
    diagonalRate 1 L V (start K x) := by
  intro B hb
  obtain ⟨a,ha,hh⟩ := hc B hb
  refine ⟨mass K R * a,mul_pos (mass_pos ..) ha,fun m => ?_⟩
  dsimp only
  rw [h.diagonal,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh m) (mass_pos ..).le

end DSWBlock.Congruence

end

end zCentralMarks

section zCentralRate

/-! Uniform absolute bounds on the translated scalar conditions follow from a one-sided bound at the identity. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {V : ℕ → FamilyEnd K (Tri R)} {S : ℕ → Finset (Arr K[X])} {u : ℕ → Rˣ}
lemma Realizes.translate (h : Realizes π S u V) (law : GramLaw k L V) (hp : 0 < L)
    (hc : CentralRate π S L) (x : SL R) :
    UpperRate L fun m => |∑ M ∈ S m, bias (x⁻¹ * scaleOff (u m) (M.map π))| := by
  intro B hb
  obtain ⟨a,ha,hh⟩ := law.cross hp (start_clean K x) (start_clean K 1)
    (start_stops K x) (start_stops K 1) (h.rate hc _) (h.rate hc _) B hb
  have hm := mass_pos K R
  refine ⟨a / mass K R, div_pos ha hm, fun m => ?_⟩
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  simpa only [h.pair,mul_one,abs_mul,abs_of_pos hm] using hh m

lemma Realizes.uniform (h : Realizes π S u V) (law : GramLaw k L V) (hp : 0 < L)
    (hc : CentralRate π S L) {B : ℝ} (hb : L < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ m (x : SL R),
      |∑ M ∈ S m, bias (x⁻¹ * scaleOff (u m) (M.map π))| ≤ A * B^(2*m) := by
  have hu := fun x => h.translate law hp hc x B hb
  choose a ha hh using hu
  refine ⟨∑ x, a x, sum_pos (fun x _ => ha x) univ_nonempty, fun m x => ?_⟩
  exact (hh x m).trans <| mul_le_mul_of_nonneg_right
    (single_le_sum (fun y _ => (ha y).le) (mem_univ x)) (by have := hp.trans hb; positivity)

end DSWBlock.Congruence

end

end zCentralRate

section zResidueLifts

/-! Short representatives give periodic scalar tests on determinant-one matrices. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane
open Arr (scalar scalar_mul)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
open DSWBlock.Balanced

def liftM (hU : U ≠ 0) (A : Arr (AdjoinRoot U)) : Arr K[X] :=
  ⟨low hU A.a,low hU A.b,low hU A.c,low hU A.d⟩

lemma liftM_eq (hU : U≠0) (A : Arr (AdjoinRoot U)) :
    (liftM hU A).map (mk U) = A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [liftM,Arr.map,low_mk]

lemma liftM_shape (hU : U≠0) (hn : U.natDegree ≤ n) (A : Arr (AdjoinRoot U)) :
    Shape (0+n) n 0 0 (liftM hU A) :=
  ⟨low_slot hU (by omega) _,low_slot hU (by omega) _,
    low_slot hU (by omega) _,low_slot hU (by omega) _⟩

omit [Fintype K] in
lemma coprime_of_unit {p : K[X]} (h : IsUnit (mk U p)) : IsCoprime U p := by
  obtain ⟨t,ht⟩ := mk_surjective (↑h.unit⁻¹ : AdjoinRoot U)
  have he : mk U (t*p)=mk U 1 := by rw [dswRoot_map_mul,ht,h.val_inv_mul,dswRoot_map_one]
  obtain ⟨w,hw⟩ := mk_eq_mk.mp he
  exact ⟨-w,t,by linear_combination hw⟩

def Invariant (U : K[X]) (f : Arr K[X] → ℝ) : Prop :=
  ∀ p, IsCoprime U p → ∀ M, f (scalar p * M) = f M

def sample (hU : U≠0) (f : Arr K[X] → ℝ) (u : (AdjoinRoot U)ˣ) (x : SL (AdjoinRoot U)) :=
  f (liftM hU (scalar (u:AdjoinRoot U)*mat x))

variable {f : Arr K[X] → ℝ}

lemma sample_eq (hU : U≠0) (hf : Period U f) {u : (AdjoinRoot U)ˣ}
    (he : (M.map (mk U)).det=(u:AdjoinRoot U)^2) :
    sample hU f u (scaleOff u (M.map (mk U))) = f M :=
  hf _ _ ((liftM_eq _ _).trans (restore_square _ he))

lemma sample_invar (hU : U≠0) (hf : Period U f) (hi : Invariant U f)
    (u : (AdjoinRoot U)ˣ) (x y : SL (AdjoinRoot U)) (hy : Central y) :
    sample hU f u (y*x) = sample hU f u x := by
  obtain ⟨v,hv⟩ := hy
  obtain ⟨p,hp⟩ := mk_surjective (v:AdjoinRoot U)
  have hc : IsCoprime U p := coprime_of_unit (by rw [hp]; exact v.isUnit)
  rw [sample,sample,← hi p hc (liftM hU (scalar (u:AdjoinRoot U) * mat x))]
  apply hf
  have he : (scalar p).map (mk U) = scalar (v:AdjoinRoot U) := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,scalar,hp]
  rw [liftM_eq,Arr.map_mul,liftM_eq,he,mat_mul,hv,← mul_assoc,← mul_assoc,
    scalar_mul,scalar_mul,mul_comm (u:AdjoinRoot U)]

end DSWBlock.Congruence

end

end zResidueLifts

section zPostMultiply

/-! Every element of the residue special linear group permutes the free comparison sets. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {f : Arr K[X] → ℝ}
def post (hU : U≠0) (g : SL (AdjoinRoot U)) (M : Arr K[X]) :=
  retag hU M (M.map (mk U)*mat g)

lemma post_map (hU : U≠0) (g : SL (AdjoinRoot U)) (M : Arr K[X]) :
    (post hU g M).map (mk U)=M.map (mk U)*mat g := retag_map ..

lemma post_back (hU : U≠0) (g h : SL (AdjoinRoot U)) (he : g*h=1) (M : Arr K[X]) :
    post hU h (post hU g M)=M := by
  rw [post,post_map,mul_assoc,← mat_mul,he,mat_one,mul_one,post,retag_back]

lemma post_mem (hU : U≠0) (hn : U.natDegree ≤ n) (g : SL (AdjoinRoot U))
    (hm : M ∈ compareSet U H 0 n) : post hU g M ∈ compareSet U H 0 n := by
  obtain ⟨hs,he⟩ := compare_mem.mp hm
  refine compare_mem.mpr ⟨retag_shape hU (by simpa using hn) hs _,?_⟩
  rw [← Arr.det_map,post_map,Arr.det_mul,mat_det,mul_one,Arr.det_map,he]

lemma sum_post (hU : U≠0) (hn : U.natDegree ≤ n) (g : SL (AdjoinRoot U)) (H : K[X])
    (f : Arr K[X] → ℝ) :
    (∑ M ∈ compareSet U H 0 n, f (post hU g M)) =
      ∑ M ∈ compareSet U H 0 n, f M :=
  sum_nbij' (post hU g) (post hU g⁻¹) (fun _ => post_mem hU hn _)
    (fun _ => post_mem hU hn _) (fun M _ => post_back hU _ _ (mul_inv_cancel g) M)
    (fun M _ => post_back hU _ _ (inv_mul_cancel g) M) (fun _ _ => rfl)

lemma post_eval (hU : U≠0) (hf : Period U f) (u : (AdjoinRoot U)ˣ)
    (he : (M.map (mk U)).det=(u:AdjoinRoot U)^2) (g : SL (AdjoinRoot U)) :
    f (post hU g M) = sample hU f u (scaleOff u (M.map (mk U))*g) := by
  apply hf
  rw [post_map,liftM_eq,mat_mul,← mul_assoc,restore_square _ he]

end DSWBlock.Congruence

end

end zPostMultiply

section zSampleZero

/-! Centering in free determinant boxes implies exact mean zero on the residue group. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {f : Arr K[X] → ℝ}
variable [Fintype (AdjoinRoot U)]

lemma sample_zero (hU : U≠0) (hf : Period U f) (hn : Neutral U f)
    (u : (AdjoinRoot U)ˣ) : (∑ x, sample hU f u x) = 0 := by
  obtain ⟨N,hN⟩ := hn
  obtain ⟨H,hH⟩ := mk_surjective ((u:AdjoinRoot U)^2)
  have hc : IsCoprime U H := coprime_of_unit (by rw [hH]; exact u.isUnit.pow _)
  let n := N+U.natDegree
  have hdeg : U.natDegree ≤ n := Nat.le_add_left _ _
  have hz := hN n (Nat.le_add_right _ _) H hc
  let S := compareSet U H 0 n
  have hm : 0 < S.card := by
    apply card_pos.mpr
    refine ⟨liftM hU (scalar (u:AdjoinRoot U)),compare_mem.mpr ⟨liftM_shape hU hdeg _,?_⟩⟩
    rw [← Arr.det_map,liftM_eq,hH]
    simp [scalar,Arr.det,sq]
  have he (M) (hM : M ∈ S) :
      (∑ g : SL (AdjoinRoot U), f (post hU g M)) = ∑ g, sample hU f u g := by
    have ha : (M.map (mk U)).det = (u:AdjoinRoot U)^2 := by
      rw [Arr.det_map,(compare_mem.mp hM).2,hH]
    simp_rw [post_eval hU hf u ha]
    exact Equiv.sum_comp (Equiv.mulLeft _) _
  have hh : (∑ M ∈ S, ∑ g : SL (AdjoinRoot U), f (post hU g M)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun g _ => (sum_post hU hdeg g H f).trans hz
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hm.ne')

end DSWBlock.Congruence

end

end zSampleZero

section zBiasSum

/-! Convolution with the centered scalar indicator reproduces every centered function invariant under the center. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
def multiple (R : Type) [CommRing R] [Fintype R] : ℝ :=
  (Fintype.card (SL R):ℝ) * ∑ x : SL R, isScalar x

omit [Fintype R] in
lemma scalar_one_val (R : Type) [CommRing R] : isScalar (1 : SL R)=1 :=
  ite_eq_left ⟨1,rfl⟩

lemma multiple_pos (R : Type) [CommRing R] [Fintype R] : 0 < multiple R := by
  apply mul_pos (by positivity : (0:ℝ) < Fintype.card (SL R))
  have hp (x : SL R) : 0 ≤ isScalar x := by unfold isScalar; split <;> simp
  have h := single_le_sum (f:=isScalar) (fun x _ => hp x) (mem_univ (1:SL R))
  rw [scalar_one_val] at h
  exact one_pos.trans_le h

lemma bias_sum (F : SL R → ℝ) (hz : (∑ x, F x)=0)
    (hi : ∀ x y, Central y → F (y*x)=F x) (g : SL R) :
    (∑ x : SL R, F x * bias (x⁻¹*g)) = multiple R * F g := by
  have he (x : SL R) : F x * bias (x⁻¹*g) =
      (Fintype.card (SL R):ℝ) * F g * isScalar (x⁻¹*g) -
        F x * ∑ y : SL R, isScalar y := by
    rw [bias,mul_sub]
    by_cases h : Central (x⁻¹*g)
    · have hx := hi x _ h
      rw [central_comm h,mul_inv_cancel_left] at hx
      rw [hx]
      ring
    have hn : isScalar (x⁻¹*g) = 0 := ite_eq_right h
    rw [hn,mul_zero,mul_zero,mul_zero]
  simp only [he,sum_sub_distrib,← sum_mul,← mul_sum,hz,zero_mul,sub_zero,scalar_right,multiple]
  ring

end DSWBlock.Congruence

end

end zBiasSum

section zCentralApply

/-! Sum the translated bounds against arbitrary weights on the determinant-one group. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {V : ℕ → FamilyEnd K (Tri R)} {S : ℕ → Finset (Arr K[X])} {u : ℕ → Rˣ}
omit [Fintype K] in
lemma combine (z : Arr K[X] → SL R) (S : Finset (Arr K[X])) (F : SL R → ℝ)
    (hz : (∑ x, F x)=0) (hi : ∀ x y, Central y → F (y*x)=F x)
    {A : ℝ} (ha : ∀ x : SL R, |∑ M ∈ S, bias (x⁻¹*z M)| ≤ A) :
    multiple R * (∑ M ∈ S, F (z M)) ≤ (∑ x, |F x|)*A := by
  rw [mul_sum]
  simp_rw [← bias_sum F hz hi]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact (le_abs_self _).trans ((abs_mul ..).le.trans
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _)))

lemma Realizes.apply (h : Realizes π S u V) (law : GramLaw k L V) (hp : 0 < L)
    (hc : CentralRate π S L) (f : Arr K[X] → ℝ) (F : Rˣ → SL R → ℝ)
    (hz : ∀ v, (∑ x, F v x)=0) (hi : ∀ v x y, Central y → F v (y*x)=F v x)
    (he : ∀ m, ∀ M ∈ S m, F (u m) (scaleOff (u m) (M.map π)) = f M) :
    UpperRate L (fun m => ∑ M ∈ S m, f M) := by
  intro B hb
  have hb' := hp.trans hb
  obtain ⟨a,ha,hu⟩ := h.uniform law hp hc hb
  let D := 1 + ∑ v : Rˣ, ∑ x : SL R, |F v x|
  have hd : 0 < D := by unfold D; positivity
  have hm := multiple_pos R
  refine ⟨D*a / multiple R, by positivity, fun m => ?_⟩
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm,← sum_congr rfl (he m)]
  refine (combine (fun M => scaleOff (u m) (M.map π)) (S m) (F (u m)) (hz _) (hi _) (hu m)).trans ?_
  have ht : (∑ x, |F (u m) x|) ≤ D := by
    exact le_add_of_nonneg_of_le zero_le_one
      (single_le_sum (f:=fun v => ∑ x, |F v x|) (fun _ _ => by positivity) (mem_univ _))
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

end DSWBlock.Congruence

end

end zCentralApply

section zScalarTest

/-! The invariant centered tests needed for the height transfer are controlled by one central rate. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {f : Arr K[X] → ℝ}
variable [Fintype (AdjoinRoot U)]

lemma use_test {V : ℕ → FamilyEnd K (Tri (AdjoinRoot U))} {S : ℕ → Finset (Arr K[X])}
    {u : ℕ → (AdjoinRoot U)ˣ} (hU : U≠0) (h : Realizes (mk U) S u V)
    (law : GramLaw k L V) (hp : 0 < L) (hc : CentralRate (mk U) S L)
    (hf : Period U f) (hn : Neutral U f) (hi : Invariant U f) :
    UpperRate L (fun m => ∑ M ∈ S m, f M) :=
  h.apply law hp hc f (sample hU f) (sample_zero hU hf hn) (sample_invar hU hf hi)
    (fun m M hm => sample_eq hU hf (h.det m M hm))

lemma scalar_dev (u : Rˣ) (A : Arr R) :
    deviation (scalar (u:R)*A) = deviation A := by
  have he (x : R×R) : hits (scalar (u:R)*A) x = hits A x := by
    have hx : (scalar (u:R)*A).act x = turnPair u (A.act x) := by
      rw [Arr.act_mul]
      simp [scalar,Arr.act,turnPair]
    simp only [hits,card_filter,hx]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v => ?_
    simp only [Equiv.coe_mulLeft,turn_mul,(turn_inj u).eq_iff]
  simp only [deviation,he]

omit [Fintype K] in
lemma dev_invar (U : K[X]) [Fintype (AdjoinRoot U)] :
    Invariant U (fun M => deviation (M.map (mk U))) := by
  intro p h M
  have he : (scalar p).map (mk U) = scalar (mk U p) := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,scalar]
  dsimp only
  rw [Arr.map_mul,he,← (unit_mk h).unit_spec,scalar_dev]

end DSWBlock.Congruence

end

end zScalarTest

section zScalarHeight

/-! The height changes commute with multiplication by every local unit. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {f : Arr K[X] → ℝ}
variable {Q p : K[X]} {a : K}

section
omit [Fintype K]

lemma Invariant.expand (hf : Invariant U f) (hd : U ∣ Q) : Invariant Q f := by
  obtain ⟨L,rfl⟩ := hd
  exact fun p h => hf p h.of_mul_left_left

lemma nzero_at (hd : X-C a ∣ U) (hc : IsCoprime U p) : eval a p≠0 :=
  avoids_compare hd hc p 1 rfl

lemma scalar_up (h : eval a M.c=0) (p : K[X]) :
    goUp a (scalar p*M) = scalar p*goUp a M := by
  apply Switch.up
  refine ⟨by simp [scalar,goUp],?_,?_,by simp [scalar,goUp]⟩
  · simp [scalar,goUp,mul_left_comm p]
  simpa only [Arr.mul_c,scalar,zero_mul,zero_add,mul_left_comm (X-C a) p] using
    congrArg (p*·) (switched_up h).low

lemma Invariant.restore (hf : Invariant U f) (hd : X-C a ∣ U) :
    Invariant U (DSWBlock.Balanced.restore a f) := by
  intro p hp M
  have hn := nzero_at hd hp
  rw [DSWBlock.Balanced.restore,DSWBlock.Balanced.restore,hf p hp,
    ← mul_assoc,← Arr.scalar_comm,mul_assoc,hf p hp]
  simp only [Arr.mul_a,Arr.mul_c,scalar,zero_mul,zero_add,add_zero,eval_mul,
    mul_right_inj' hn]

end

lemma Invariant.picked (hf : Invariant U f) (hd : X-C a ∣ U) :
    Invariant U (DSWBlock.Balanced.picked a f) := by
  intro p hp M
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc]
  exact hf.restore hd p hp _

lemma Invariant.lower (hf : Invariant U f) (hd : X-C a ∣ U) :
    Invariant U (lowerTest a f) := by
  intro p hp M
  have hn := nzero_at hd hp
  rw [lowerTest,lowerTest]
  have he : eval a (scalar p * M).c = 0 ↔ eval a M.c=0 := by
    simp [scalar,hn]
  rw [he]
  split
  · rename_i h
    rw [scalar_up h,hf.picked hd p hp]
  rfl

lemma Invariant.flatten (hf : Invariant U f) (hd : X-C a ∣ U) (s : ℕ) :
    Invariant U (DSWBlock.Balanced.flatten a s f) := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    rw [DSWBlock.Balanced.flatten,Function.iterate_succ_apply']
    exact ih.lower hd

lemma test_invariant (Q : K[X]) [Fintype (AdjoinRoot Q)] (a : K) (s : ℕ) :
    Invariant (raised Q a s) (test Q a s) :=
  ((dev_invar Q).expand (raised_dvd Q a s)).flatten (raised_extra Q a s) s

end DSWBlock.Congruence

end

end zScalarHeight

section zCentralResult

/-! One-sided scalar-congruence estimates on two symmetric classes of polynomial matrices suffice for the frozen statement. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {f : Arr K[X] → ℝ}
structure CentralCounts (K : Type) [Field K] [Fintype K] : Prop where
  infinity : ∀ U : K[X], U≠0 → ∀ [Fintype (AdjoinRoot U)],
    CentralRate (AdjoinRoot.mk U) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ))
  finite : ∀ U : K[X], U≠0 → ∀ [Fintype (AdjoinRoot U)], ∀ P : K[X],
    Irreducible P → P.Monic → IsCoprime U P →
    CentralRate (AdjoinRoot.mk U) (finitePacket P 0) (rootSize P)

variable {Q : K[X]} {ψ : K → ℂ}

lemma CentralCounts.box (h : CentralCounts K) (hU : U ≠ 0)
    (hf : Period U f) (hn : Neutral U f) (hi : Invariant U f) :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (fun m => ∑ M ∈ box m m 0 0 1, f M) := by
  let := Plane.fin hU
  exact use_test hU (realizes_travel (AdjoinRoot.mk U)) (gram_travel (triple (AdjoinRoot.mk U)))
    (by positivity) (h.infinity U hU) hf hn hi

lemma CentralCounts.packet (h : CentralCounts K) (hU : U ≠ 0)
    (hf : Period U f) (hn : Neutral U f) (hi : Invariant U f)
    (hp : Irreducible P) (hm : P.Monic) (hc : IsCoprime U P) :
    UpperRate (rootSize P) (fun m => ∑ M ∈ finitePacket P 0 m, f M) := by
  let := Plane.fin hU
  have hu : IsUnit (triple (AdjoinRoot.mk U) P) := (unit_mk hc).map (diag _)
  exact use_test hU (realizes_move (unit_mk hc)) (gram_move hp hm hu)
    (rootSize_pos _) (h.finite U hU P hp hm hc) hf hn hi

lemma CentralCounts.traces (h : CentralCounts K) (hq : Q.Monic) (hr : 1≤Q.natDegree) :
    TraceBounds Q := by
  have := nontriv_residue hq hr
  constructor
  · intro _ s
    simp only [line_box_eq (Q:=Q) (0:K)]
    exact h.box (raised_ne hq.ne_zero 0 s) (test_period Q 0 s)
      (test_neutral hq.ne_zero 0 s) (test_invariant Q 0 s)
  intro _ P hp hm hc s
  obtain ⟨a,ha⟩ := away_exists hp
  simp only [line_finite_eq (Q:=Q) ha]
  exact h.packet (raised_ne hq.ne_zero a s) (test_period Q a s)
    (test_neutral hq.ne_zero a s) (test_invariant Q a s) hp hm (raised_coprime hc ha s)

theorem target_of_central (hψ : Good ψ) (ho : Odd (Fintype.card K)) (h : CentralCounts K) :
    Target ψ :=
  target_of_traces hψ ho (fun _ => h.traces)

end DSWBlock.Congruence

end

end zCentralResult

section zScalarEquiv

/-! The central observable depends only on the quotient ring, up to isomorphism. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
section
omit [Fintype R] [Fintype S]

def send (π : R →+* S) (g : SL R) : SL S :=
  ⟨(mat g).map π, by simp⟩

@[simp] lemma mat_send (π : R →+* S) (x : SL R) :
    mat (send π x) = (mat x).map π := rfl

lemma central_send (π : R →+* S) (hc : Central g) : Central (send π g) := by
  obtain ⟨u,hu⟩ := hc
  refine ⟨Units.map π.toMonoidHom u,?_⟩
  rw [mat_send,hu]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,Arr.map]

def correspond (e : R ≃+* S) : SL R ≃ SL S where
  toFun := send e.toRingHom
  invFun := send e.symm.toRingHom
  left_inv g := by apply mat_ext; (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  right_inv g := by apply mat_ext; (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]

lemma central_iff (e : R ≃+* S) (x : SL R) :
    Central (correspond e x) ↔ Central x := by
  refine ⟨fun h => ?_, central_send _⟩
  have hx := central_send e.symm.toRingHom h
  exact (correspond e).symm_apply_apply x ▸
    (show Central ((correspond e).symm (correspond e x)) from hx)

end

lemma bias_equiv (e : R ≃+* S) (x : SL R) :
    bias (correspond e x) = bias x := by
  have he (g : SL R) : isScalar (correspond e g) = isScalar g := by
    simp only [isScalar,central_iff]
  rw [bias,bias,he,Fintype.card_congr (correspond e)]
  congr 1
  exact (Fintype.sum_equiv (correspond e) _ _ (fun g => (he g).symm)).symm

lemma excess_equiv (e : R ≃+* S) (ha : A.det=1) :
    excess (A.map e.toRingHom) = excess A := by
  have h (B : Arr R) (hB : B.det=1) : B = mat (scaleOff 1 B) := by
    simpa only [Units.val_one,Arr.scalar_one,one_mul] using
      (restore_square (1:Rˣ) (A:=B) (by simpa)).symm
  rw [excess_eq (u:=1) (by simp [ha]),excess_eq (u:=1) (by simp [ha])]
  have hs : scaleOff 1 (A.map e.toRingHom) = correspond e (scaleOff 1 A) := by
    apply mat_ext
    change _ = (mat (scaleOff 1 A)).map _
    rw [← h A ha]
    simpa only [Units.val_one,Arr.scalar_one,one_mul] using
      restore_square (1:Sˣ) (A:=A.map e.toRingHom) (by simp [ha])
  rw [hs,bias_equiv]

end DSWBlock.Congruence

end

end zScalarEquiv
