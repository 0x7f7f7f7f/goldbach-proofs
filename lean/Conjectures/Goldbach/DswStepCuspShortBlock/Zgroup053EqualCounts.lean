import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup052BatchShear
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zEqualCounts

/-! Scalar periodic tests on two ordinary equal-degree boxes suffice. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

structure EqualCounts (K : Type) [Field K] [Fintype K] : Prop where
  infinity : ∀ U : K[X], U≠0 → ∀ f, Period U f → Neutral U f →
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) fun m => ∑ M ∈ box m m 0 0 1, f M
  finite : ∀ U : K[X], U≠0 → ∀ f, Period U f → Neutral U f →
    ∀ P, Irreducible P → P.Monic → IsCoprime U P →
    UpperRate (rootSize P) fun m => ∑ M ∈ finitePacket P 0 m, f M

lemma line_box_eq [Fintype (AdjoinRoot Q)] (a : K) (s m : ℕ) :
    lineSum (mk Q) (box (s+m) m s 0 1) = ∑ M ∈ box m m 0 0 1, test Q a s M := by
  have ha : Avoids (fun h _ => h=1) a := by
    intro H D he
    simp [he]
  simpa only [batch_box,zero_add,lineSum,test] using
    sum_flatten ha s m (fun M => deviation (M.map (mk Q)))

lemma line_finite_eq [Fintype (AdjoinRoot Q)] (ha : eval a P ≠ 0) (s m : ℕ) :
    lineSum (mk Q) (finitePacket P s m) = ∑ M ∈ finitePacket P 0 m, test Q a s M := by
  have hg : Avoids (fun h D => h=P^(2*m) ∧ D=1) a := by
    intro H D he
    rw [he.1,eval_pow]
    exact pow_ne_zero _ ha
  simpa only [batch_frame,lineSum,finitePacket,test] using
    sum_flatten hg s (m*P.natDegree) (fun M => deviation (M.map (mk Q)))

lemma EqualCounts.traces (h : EqualCounts K) (hq : Q.Monic) (hr : 1 ≤ Q.natDegree) :
    TraceBounds Q := by
  have := nontriv_residue hq hr
  constructor
  · intro _ s
    simp only [line_box_eq (Q:=Q) (0:K)]
    exact h.infinity _ (raised_ne hq.ne_zero 0 s) _ (test_period Q 0 s)
      (test_neutral hq.ne_zero 0 s)
  intro _ P hp hm hc s
  obtain ⟨a,ha⟩ := away_exists hp
  simp only [line_finite_eq (Q:=Q) ha]
  exact h.finite _ (raised_ne hq.ne_zero a s) _ (test_period Q a s)
    (test_neutral hq.ne_zero a s) P hp hm (raised_coprime hc ha s)

theorem target_of_equal {ψ : K → ℂ} (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (h : EqualCounts K) : Target ψ :=
  target_of_traces hψ ho (fun _ => h.traces)

end DSWBlock.Balanced

end

end zEqualCounts

section zFrameProject

/-! Projection by the determinant-one correspondence fixes every finite-place move. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

open Arr

omit [Fintype R] in
lemma along_right (π : K[X] →+* R) {A : Arr K[X]} (ha : A ∈ autos K s 0)
    (H : K[X]) (F : HeckeFamily K R) (t : ℕ) (D : Arr K) :
    op π A (along π H F s t (face s s 1 A * D)) = along π H F s t D := by
  rw [along,map_sum,along]
  have hd := (mem_autos.mp ha).1
  refine sum_bij' (fun M _ => M*A) (fun M _ => M*A.adj)
    (fun _ h => link_right ha h) (fun _ h => link_right (adj_auto ha) h) ?_ ?_ ?_
  · intro M _
    rw [mul_assoc,mul_adj,hd,scalar_one,mul_one]
  · intro M _
    rw [mul_assoc,adj_mul,hd,scalar_one,mul_one]
  intro M hm
  have he := (link_mul hm (link_auto ha)).2
  rw [mul_one] at he
  rw [← op_mul,he,mul_assoc]

omit [Fintype R] in
lemma move_project (π : K[X] →+* R) (H : K[X]) (F : HeckeFamily K R) :
    move π 1 (move π H F) = move π H F := by
  funext s D
  have ht : links s s (1:K[X]) = autos K s 0 := by
    ext M
    exact ⟨fun h => (link_one h).2, link_auto⟩
  rw [move_unit_at π isUnit_one,along,ht]
  have he (A) (ha : A ∈ autos K s 0) :
      op π A (move π H F s (face s s 1 A * D)) = move π H F s D := by
    rw [move,map_sum,move]
    refine sum_congr rfl fun t _ => ?_
    rw [LinearMap.map_smul_of_tower,along_right π ha]
  rw [sum_congr rfl he,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,volume,invAut,
    inv_mul_cancel₀ (card_autos_pos K _ _).ne',one_smul]

end DSWBlock.Plane

end

end zFrameProject

section zGramLaw

/-! Self-adjoint Hecke families with projected zero term. The shifts have finite propagation in the height. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

structure GramLaw (k : ℕ) (L : ℝ) (V : ℕ → FamilyEnd K R) : Prop where
  step : ∀ j, SymmetricStep (j*k) (V j)
  moments : MomentLaw (V 1) L V
  project : ∀ j F, V 0 (V j F) = V j F

lemma gram_move (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) :
    GramLaw P.natDegree (rootSize P) (fun j => move π (P^j)) where
  step j := by
    rw [← natDegree_pow]
    exact move_symmetric (hm.pow j) (by rw [map_pow]; exact hu.pow _)
  moments := by
    simpa only [pow_one] using move_moments hp hm hu
  project j F := by rw [pow_zero,move_project]

lemma gram_travel (π : K[X] →+* R) :
    GramLaw 1 (Real.sqrt (Fintype.card K:ℝ)) (Infinity.travel π) where
  step j := by rw [mul_one]; exact Infinity.travel_symmetric π j
  moments := Infinity.travel_moments π
  project j F := Infinity.zero_fixed π (Infinity.stationary π F j)

variable (h : GramLaw k L V)
include h

lemma GramLaw.stops (hf : Stops n F) (i : ℕ) (hl : n+i*k ≤ l) :
    Stops l (V i F) := ((h.step i).stops hf).mono hl

lemma GramLaw.drop (hg : Clean G) (hs : Stops n F) (ht : Stops n G) (i : ℕ)
    (hl : n+i*k ≤ l) :
    pairN l (V i F) (V 0 G) = pairN n (V i F) G := by
  rw [← (h.step 0).adj hg (h.stops hs i hl) (ht.mono (by omega)),h.project,
    ht.pair (by omega)]

end DSWBlock.Plane

end

end zGramLaw

section zGramShift

/-! A telescoping product identity at one fixed truncation. No ambient spectral bound is needed. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)
include h

lemma GramLaw.shift (hf : Clean F) (hg : Clean G) (hs : Stops n F) (ht : Stops n G)
    (i j : ℕ) (hl : n+(i+j+2)*k ≤ l) :
    pairN l (V (i+1) F) (V (j+1) G) =
      pairN n (V (i+j+2) F) G + L^2 * pairN l (V i F) (V j G) := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.add_zero]
    simp only [Nat.add_zero,Nat.add_mul] at hl
    rw [← (h.step 1).adj hg (h.stops hs (i+1) (by rw [Nat.add_mul]; omega))
      (ht.mono (by omega)), h.moments.succ hf,pairN_add,pairN_smul,h.drop hg hs ht i (by omega),
      ht.pair (n:=l) (by omega),ht.pair (n:=l) (by omega)]
  | succ j ih =>
    have hx := ih (i+1) (by rwa [show i+1+j+2=i+(j+1)+2 by omega])
    rw [show i+1+j+2=i+(j+1)+2 by omega] at hx
    simp only [Nat.add_mul] at hl
    have he := (h.step 1).adj ((h.step (j+1)).clean hg)
      (h.stops hs (i+1) (l:=l) (by rw [Nat.add_mul]; omega))
      (h.stops ht (j+1) (by rw [Nat.add_mul]; omega))
    rw [h.moments.succ hf,h.moments.succ hg,pairN_add,pairN_smul,pairN_add_right,
      pairN_smul_right,hx] at he
    exact by linarith

end DSWBlock.Plane

end

end zGramShift

section zGramSquare

/-! At even indices the return is the difference of two positive kernels. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

def kernel (k n : ℕ) (V : ℕ → FamilyEnd K R) (F G : HeckeFamily K R) (m : ℕ) :=
  pairN (n+m*k) (V m F) (V m G)

omit [CommRing R] in
lemma kernel_cost (k n : ℕ) (V : ℕ → FamilyEnd K R) (F G : HeckeFamily K R) (m : ℕ) :
    |kernel k n V F G m| ≤ kernel k n V F F m + kernel k n V G G m := by
  let N := n+m*k
  have hp : |pairN N (V m F) (V m G)| ≤ normN N (V m F) * normN N (V m G) := by
    rcases le_total 0 (pairN N (V m F) (V m G)) with h|h
    · rw [abs_of_nonneg h]
      exact pairN_le ..
    rw [abs_of_nonpos h]
    have hu := pairN_le N (V m F) ((-1:ℝ) • V m G)
    have he : normN N ((-1:ℝ) • V m G) = normN N (V m G) := by
      simp only [normN,pairN_smul,pairN_smul_right,neg_one_mul,neg_neg]
    simpa only [he,pairN_smul_right,neg_one_mul] using hu
  refine hp.trans ?_
  unfold kernel
  change _ ≤ pairN N _ _ + pairN N _ _
  rw [← normN_sq,← normN_sq]
  nlinarith [sq_nonneg (normN N (V m F) - normN N (V m G)),sq_nonneg (normN N (V m F)),
    sq_nonneg (normN N (V m G))]

lemma GramLaw.square (h : GramLaw k L V) (hf : Clean F) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G) (m : ℕ) :
    kernel k n V F G (m+1) =
      pairN n (V (2*(m+1)) F) G + L^2 * kernel k n V F G m := by
  have he := h.shift hf hg hs ht m m le_rfl
  have hi (i : ℕ) (hl : n+i*k ≤ n+(m+m+2)*k) :
      pairN (n+(m+m+2)*k) (V i F) (V i G) = kernel k n V F G i :=
    ((show Stops (n+i*k) (V i G) from (h.step i).stops ht).pair hl _)
  rw [hi (m+1) (by simp only [Nat.add_mul]; omega),hi m (by simp only [Nat.add_mul]; omega),
    show m+m+2=2*(m+1) by omega] at he
  exact he

end DSWBlock.Plane

end

end zGramSquare

section zGramRate

/-! One-sided rates control the positive kernel at the same exponential scale. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

lemma UpperRate.feedback {d f : ℕ → ℝ} (hd : UpperRate L d) (hp : 0 < L)
    (hf : ∀ m, f (m+1) = d (m+1) + L^2 * f m) : UpperRate L f := by
  intro B hb
  have hb' := hp.trans hb
  have he : 0 < B^2-L^2 := by nlinarith
  obtain ⟨a,ha,h⟩ := hd B hb
  let b := max (a*B^2 / (B^2-L^2)) (f 0)
  have hx : a*B^2 ≤ b*(B^2-L^2) :=
    (div_le_iff₀ he).mp (le_max_left _ _)
  have hb₀ : 0 < b := lt_of_lt_of_le (by positivity : 0 < a*B^2/(B^2-L^2)) (le_max_left _ _)
  refine ⟨b,hb₀,?_⟩
  intro m
  induction m with
  | zero => simp [b]
  | succ m ih =>
    rw [hf]
    refine (add_le_add (h _) (mul_le_mul_of_nonneg_left ih (sq_nonneg L))).trans ?_
    rw [Nat.mul_succ,pow_add]
    linear_combination (B^(2*m)) * hx

variable {V : ℕ → FamilyEnd K R}

def diagonalRate (n : ℕ) (L : ℝ) (V : ℕ → FamilyEnd K R) (F : HeckeFamily K R) :=
  UpperRate L (fun m => pairN n (V (2*m) F) F)

lemma GramLaw.cost (h : GramLaw k L V) (hp : 0 < L) (hf : Clean F) (hs : Stops n F)
    (ha : diagonalRate n L V F) : UpperRate L (kernel k n V F F) :=
  UpperRate.feedback ha hp (h.square hf hf hs hs)

end DSWBlock.Plane

end

end zGramRate

section zGramCross

/-! The diagonal upper estimates at a single starting height control signed off-diagonal entries. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

lemma GramLaw.cross (h : GramLaw k L V) (hp : 0 < L) (hf : Clean F) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G) (ha : diagonalRate n L V F) (hb : diagonalRate n L V G) :
    UpperRate L fun m => |pairN n (V (2*m) F) G| := by
  intro B hB
  have hb' := hp.trans hB
  obtain ⟨a,ha',hu⟩ := h.cost hp hf hs ha B hB
  obtain ⟨b,hb'',hv⟩ := h.cost hp hg ht hb B hB
  have he (m : ℕ) : |kernel k n V F G m| ≤ (a+b)*B^(2*m) := by
    rw [add_mul]
    exact (kernel_cost ..).trans (add_le_add (hu m) (hv m))
  let c := |pairN n (V 0 F) G|
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨2*(a+b)+c,by positivity,?_⟩
  rintro (_|m)
  · simp only [Nat.mul_zero,pow_zero,mul_one]
    change c ≤ _
    linarith
  dsimp only
  rw [← sub_eq_iff_eq_add.mpr (h.square hf hg hs ht m)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg L)]
  refine (add_le_add (he _) (mul_le_mul_of_nonneg_left (he m) (sq_nonneg L))).trans ?_
  have hm : L^2 ≤ B^2 := by nlinarith
  rw [Nat.mul_succ,pow_add]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ (a+b)*B^(2*m)))).trans ?_
  linear_combination (B^(2*m)*B^2) * hc

end DSWBlock.Plane

end

end zGramCross

section zResidueGroup

/-! Determinant-one matrices over a finite quotient and the indicator of scalar matrices. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
def SL (R : Type) [CommRing R] := {x : Arr R // x.det = 1}

instance : Fintype (SL R) := by unfold SL; infer_instance

def mat (g : SL R) : Arr R := g.val

omit [Fintype R] in
lemma mat_ext {g h : SL R} (he : mat g=mat h) : g=h := Subtype.ext he

omit [Fintype R] in
@[simp] lemma mat_det (g : SL R) : (mat g).det=1 := g.property

instance : One (SL R) := ⟨⟨1,det_one⟩⟩
instance : Mul (SL R) := ⟨fun g h => ⟨mat g * mat h,by simp⟩⟩
instance : Inv (SL R) := ⟨fun g => ⟨(mat g).adj,by simp⟩⟩

section
omit [Fintype R]

@[simp] lemma mat_one : mat (1:SL R) = 1 := rfl
@[simp] lemma mat_mul (g h : SL R) : mat (g*h) = mat g * mat h := rfl
@[simp] lemma mat_inv (g : SL R) : mat g⁻¹ = (mat g).adj := rfl

instance : Group (SL R) where
  mul_assoc g h l := mat_ext (by simp [mul_assoc])
  one_mul g := mat_ext (by simp)
  mul_one g := mat_ext (by simp)
  inv_mul_cancel g := mat_ext (by simp)

def Central (g : SL R) := ∃ u : Rˣ, mat g = scalar (u:R)

lemma central_comm {g : SL R} (hg : Central g) (h : SL R) : g*h=h*g := by
  obtain ⟨u,hu⟩ := hg
  exact mat_ext (by rw [mat_mul,mat_mul,hu,scalar_comm])

lemma central_conj (g h : SL R) : Central (g⁻¹ * h * g) ↔ Central h := by
  constructor
  · intro hh
    have he := congrArg (· * g⁻¹) (central_comm hh g)
    simp only [mul_assoc,mul_inv_cancel,mul_one] at he
    have hx : g⁻¹ * h * g = h := by simpa [mul_assoc] using he
    rwa [← hx]
  intro hh
  rwa [mul_assoc,central_comm hh,← mul_assoc,inv_mul_cancel,one_mul]

def isScalar (g : SL R) : ℝ := if Central g then 1 else 0

lemma scalar_conj (g h : SL R) : isScalar (g⁻¹*h*g) = isScalar h := by
  simp [isScalar,central_conj]

end

def bias (g : SL R) := (Fintype.card (SL R):ℝ)*isScalar g - ∑ u : SL R, isScalar u

lemma bias_conj (g h : SL R) : bias (g⁻¹*h*g) = bias h := by
  rw [bias,bias,scalar_conj]

end DSWBlock.Congruence

end

end zResidueGroup

section zThreePoints

/-! Embed three projective lines as one primitive vector over a product ring. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
abbrev Tri (R : Type) := R × R × R

def diag (R : Type) [CommRing R] : R →+* Tri R :=
  (RingHom.id R).prod ((RingHom.id R).prod (RingHom.id R))

def base (R : Type) [CommRing R] : Tri R × Tri R := ((1,0,1),(0,1,1))

def point (g : SL R) := ((mat g).map (diag R)).act (base R)

def unit3 (u : Rˣ) : (Tri R)ˣ := Units.map (diag R).toMonoidHom u

section
omit [Fintype R]

lemma base_prim (R : Type) [CommRing R] : prim (base R) :=
  ⟨(1,0,1),(0,1,0),by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [base]⟩

lemma point_prim (g : SL R) : prim (point g) :=
  act_prim (by simp) (base_prim _)

lemma point_mul (g h : SL R) : point (g*h) = ((mat g).map (diag R)).act (point h) := by
  rw [point,mat_mul,Arr.map_mul,Arr.act_mul,point]

lemma act_turn {S : Type} [CommRing S] (A : Arr S) (u : Sˣ) (v : S×S) :
    A.act (turnPair u v) = turnPair u (A.act v) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [Arr.act,turnPair] <;> ring

lemma point_central (g : SL R) :
    (∃ u : (Tri R)ˣ, turnPair u (base R) = point g) ↔ Central g := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨Units.map (RingHom.fst R (R×R)).toMonoidHom u,?_⟩
    unfold turnPair at h
    rw [show (u:Tri R) = ((u:Tri R).1,(u:Tri R).2.1,(u:Tri R).2.2) from rfl] at h
    simp only [point,Arr.act,Arr.map,diag,base,RingHom.prod_apply,RingHom.id_apply,
      Prod.mk_mul_mk,Prod.mk_add_mk,mul_zero,mul_one,zero_add,add_zero,Prod.mk.injEq] at h
    refine Arr.ext ?_ ?_ ?_ ?_
    · exact h.1.1.symm
    · exact h.1.2.1.symm
    · exact h.2.1.symm
    change (mat g).d = (u:Tri R).1
    rw [h.1.1]
    exact by linear_combination h.1.2.2 - h.2.2.2 + h.2.1 - h.1.2.1
  rintro ⟨u,h⟩
  refine ⟨unit3 u,?_⟩
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [turnPair,unit3,base,point,h,Arr.act,Arr.map,scalar,diag]

end

end DSWBlock.Congruence

end

end zThreePoints

section zThreeOrbits

/-! A match between two triples has multiplicity one and tests a central quotient. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
omit [Fintype R] in
lemma turn_free {x : R×R} (h : prim x) : Function.Injective (fun u : Rˣ => turnPair u x) := by
  intro u v e
  obtain ⟨a,b,he⟩ := h
  have hx : (u:R)*x.1 = (v:R)*x.1 := congrArg Prod.fst e
  have hy : (u:R)*x.2 = (v:R)*x.2 := congrArg Prod.snd e
  apply Units.ext
  linear_combination a*hx+b*hy-((u:R)-v)*he

omit [Fintype R] in
lemma turn_criterion (g h : SL R) :
    (∃ u, turnPair u (point g) = point h) ↔ Central (g⁻¹*h) := by
  rw [← point_central]
  refine exists_congr fun u => ?_
  constructor
  · intro e
    rw [point_mul,← e,act_turn,← point_mul,inv_mul_cancel,point,mat_one,
      Arr.map_one,act_one]
  intro e
  have he := congrArg ((mat g).map (diag R)).act e
  rwa [act_turn,← point_mul,mul_inv_cancel_left] at he

lemma orb_one {x y : R×R} (hx : prim x) (h : ∃ u : Rˣ, turnPair u x = y) :
    orb x y = 1 := by
  obtain ⟨u,rfl⟩ := h
  rw [orb,eval_sum,sum_eq_single_of_mem u (mem_univ _)]
  · simp [pointMass]
  intro v _ hv
  have hn : turnPair v x ≠ turnPair u x := fun h' => hv (turn_free hx h')
  simp [pointMass,hn]

lemma orb_eq (g h : SL R) : orb (point g) (point h) = (isScalar (g⁻¹*h):ℂ) := by
  rw [isScalar]
  by_cases he : Central (g⁻¹*h)
  · rw [ite_eq_left he,Complex.ofReal_one]
    exact orb_one (point_prim g) ((turn_criterion g h).mpr he)
  rw [ite_eq_right he,Complex.ofReal_zero,orb,eval_sum]
  refine sum_eq_zero fun u _ => ?_
  have hn : turnPair u (point g) ≠ point h :=
    fun h' => he ((turn_criterion g h).mp ⟨u,h'⟩)
  simp [pointMass,hn]

end DSWBlock.Congruence

end

end zThreeOrbits

section zThreeMarks

/-! Centered point masses indexed by the determinant-one group. Their values on the orbit are scalar indicators with mean removed. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
def mark (g : SL R) :=
  (Fintype.card (SL R):ℂ) • orb (point g) - ∑ h : SL R, orb (point h)

lemma mark_regular (g : SL R) : Regular (mark g) :=
  ((orb_regular (point_prim g)).smul _).sub (Regular.sum fun h _ => orb_regular (point_prim h))

lemma mark_total (g : SL R) : total (mark g) = 0 := by
  simp [mark,map_sum,total_orb]

lemma scalar_right (h : SL R) :
    (∑ g : SL R, isScalar (g⁻¹*h)) = ∑ g : SL R, isScalar g :=
  Equiv.sum_comp ((Equiv.inv (SL R)).trans (Equiv.mulRight h)) isScalar

lemma bias_left (h : SL R) : (∑ g : SL R, bias (h*g)) = 0 := by
  refine (Equiv.sum_comp (Equiv.mulLeft h) bias).trans ?_
  simp [bias,sum_sub_distrib,← mul_sum]

lemma mark_eval (g h : SL R) :
    mark g (point h) = (bias (g⁻¹*h):ℂ) := by
  rw [mark,PiLp.sub_apply,PiLp.smul_apply,eval_sum]
  simp only [smul_eq_mul,orb_eq,← Complex.ofReal_sum,scalar_right,bias,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]

lemma orb_inner {F : Vec R} (hf : Regular F) (x : R×R) :
    ⟪orb x,F⟫_ℂ = Fintype.card Rˣ * F x := by
  have h (u : Rˣ) : ⟪pointMass (turnPair u x),F⟫_ℂ = F x := by
    rw [PiLp.inner_apply,sum_eq_single_of_mem (turnPair u x) (mem_univ _)]
    · simp only [pointMass,WithLp.ofLp_toLp,↓reduceIte,RCLike.inner_apply,
        dswRoot_map_one,mul_one,turnPair]
      exact hf.scale u x.1 x.2
    intro y _ hn
    simp [pointMass,Ne.symm hn]
  simp only [orb,sum_inner,h,sum_const,card_univ,nsmul_eq_mul]

end DSWBlock.Congruence

end

end zThreeMarks

section zNormalizeSquare

/-! Normalize a square determinant in the residue ring. The central condition is independent of the square root. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane Arr
variable {R K : Type} [CommRing R] [Fintype R] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
section
omit [Fintype R]

def scaleOff (u : Rˣ) (A : Arr R) : SL R :=
  if h : A.det=(u:R)^2 then
    ⟨scalar (↑u⁻¹:R)*A,by
      rw [det_mul,h,show (scalar (↑u⁻¹:R)).det=(↑u⁻¹:R)^2 by simp [det,scalar,sq],
        ← mul_pow,Units.inv_mul,one_pow]⟩
  else 1

lemma restore_square (u : Rˣ) {A : Arr R} (h : A.det=(u:R)^2) :
    scalar (u:R) * mat (scaleOff u A) = A := by
  erw [scaleOff,dite_eq_left h]
  change scalar (u:R) * (scalar (↑u⁻¹:R)*A)=A
  rw [← mul_assoc,scalar_mul,Units.mul_inv,scalar_one,one_mul]

lemma restore_mul (u : Rˣ) (g : SL R) :
    scaleOff u (scalar (u:R)*mat g) = g := by
  have he : (scalar (u:R)*mat g).det=(u:R)^2 := by
    rw [det_mul,mat_det,mul_one]; simp [det,scalar,sq]
  erw [scaleOff,dite_eq_left he]
  apply mat_ext
  change scalar (↑u⁻¹:R) * (scalar (u:R)*mat g)=mat g
  rw [← mul_assoc,scalar_mul,Units.inv_mul,scalar_one,one_mul]

lemma scale_is_central {u : Rˣ} {A : Arr R} (h : A.det=(u:R)^2) :
    Central (scaleOff u A) ↔ ∃ v : Rˣ, A = scalar (v:R) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨u*v,?_⟩
    exact (restore_square u h).symm.trans (by rw [hv,scalar_mul]; rfl)
  rintro ⟨v,hv⟩
  refine ⟨u⁻¹*v,?_⟩
  erw [scaleOff,dite_eq_left h]
  change scalar (↑u⁻¹:R)*A=_
  rw [hv,scalar_mul]
  rfl

end

def triple (π : K[X] →+* R) := (diag R).comp π

omit [Fintype K] in
lemma mark_pair {u : Rˣ} {g : SL R} (h : M.map π = scalar (u:R)*mat g) (x y : SL R) :
    op (triple π) M (mark x) (point y) = (bias (x⁻¹*(g*y)):ℂ) := by
  have he : M.map (triple π) = scalar (↑(unit3 u):Tri R) * (mat g).map (diag R) := by
    change (M.map π).map (diag R)=_
    rw [h,Arr.map_mul]
    have hu : (scalar (u:R)).map (diag R) = scalar (↑(unit3 u):Tri R) := by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,Arr.map,diag,unit3]
    rw [hu]
  change mark x ((M.map (triple π)).act (point y))=_
  rw [he,Arr.act_mul,← point_mul,← mark_eval]
  simpa only [Arr.act,scalar,zero_mul,zero_add,add_zero] using
    (mark_regular x).scale (unit3 u) (point (g*y)).1 (point (g*y)).2

end DSWBlock.Congruence

end

end zNormalizeSquare
