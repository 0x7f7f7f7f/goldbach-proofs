import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup062OrbitByEdge
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup055IdentifyLevel

section zHeightOrdinary

/-! Fixed lines give the arithmetic form of the normalized traces at both places. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

def ordinaryStep (π : K[X] →+* R) (k : ℕ)
    (S : ℕ → ℕ → Finset (Arr K[X])) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => volume K s * (lineSum π (S s (m+1)) -
        (Fintype.card K:ℝ)^k * lineSum π (S s m))

def ordinarySum (π : K[X] →+* R) (k r : ℕ)
    (S : ℕ → ℕ → Finset (Arr K[X])) (m : ℕ) : ℝ :=
  ∑ s ∈ range (r+m*k), ordinaryStep π k S s m

lemma ordinary_aggregate {S : ℕ → ℕ → Finset (Arr K[X])}
    {V : ℕ → FamilyEnd K R} (hl : L^2=(Fintype.card K:ℝ)^k)
    (hu : ∀ s m, ∀ M ∈ S s m, IsUnit (π M.det))
    (hc : ∀ m {F}, Clean F → Clean (V (2*m) F))
    (ht : ∀ s m (f : Vec R), V (2*m) (pin s 1 f) s 1 =
      volume K s • ∑ M ∈ S s m, op π M f) (r : ℕ) :
    ordinarySum π k r S = aggregate k r L V := by
  have he (s m : ℕ) : heightTrace V s m = volume K s * lineSum π (S s m) := by
    rw [heightTrace,matrix_return (hu s m) (hc m) (ht s m)]
    field_simp [(volume_pos K s).ne']
  ext m
  refine sum_congr rfl fun s _ => ?_
  cases m with
  | zero => rfl
  | succ m => rw [ordinaryStep,heightDiff,he,he,hl]; ring

def ordinaryPrime (π : K[X] →+* R) (P : K[X]) (r : ℕ) :=
  ordinarySum π P.natDegree r (finitePacket P)

lemma ordinary_prime_eq (hu : IsUnit (π P)) (r : ℕ) :
    ordinaryPrime π P r =
      aggregate P.natDegree r (rootSize P) (fun j => move π (P^j)) := by
  refine ordinary_aggregate (by rw [rootSize,Real.sq_sqrt (by positivity)])
    (packet_unit hu) ?_ (move_identity_frame π P) r
  exact fun m _ hf => hf.move π (by rw [map_pow]; exact hu.pow _)

theorem ordinary_prime_iff (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (r : ℕ) :
    UpperRate (rootSize P) (ordinaryPrime π P r) ↔ PrimeBound π P := by
  rw [ordinary_prime_eq hu,(gram_move hp hm hu).total_iff hp.natDegree_pos (rootSize_pos P)]
  simp only [stepBound,PrimeBound,pow_one]

end DSWBlock.Plane

end

end zHeightOrdinary

section zHeightFar

/-! The infinite-place test is equivalent to a bound on the total trace of determinant-one matrices. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

open Infinity

def ordinaryFar (π : K[X] →+* R) (r : ℕ) :=
  ordinarySum π 1 r (fun s m => box (s+m) m s 0 1)

lemma ordinary_far_eq (π : K[X] →+* R) (r : ℕ) :
    ordinaryFar π r =
      aggregate 1 r (Real.sqrt (Fintype.card K:ℝ)) (travel π) := by
  refine ordinary_aggregate (by rw [Real.sq_sqrt (by positivity),pow_one])
    ?_ (fun m _ hf => clean π hf _) ?_ r
  · intro s m M hm
    rw [(mem_box.mp hm).1,dswRoot_map_one]
    exact isUnit_one
  intro s m f
  rw [travel_origin,far_self]

theorem ordinary_far_iff (π : K[X] →+* R) (r : ℕ) :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (ordinaryFar π r) ↔ BoxTrace π := by
  rw [ordinary_far_eq]
  refine ⟨fun hu s => ?_,fun ht => ((gram_travel π).total_iff (by decide)
    (by positivity) r).mpr (fun _ _ hf hs => ht.adjacency hf hs)⟩
  have hx := (gram_travel π).from_sum (by decide) (by positivity) hu s
  have he (m : ℕ) : heightTrace (travel π) s m =
      volume K s * lineSum π (box (s+m) m s 0 1) := by
    rw [heightTrace,matrix_return (π:=π) (S:=far K s s (2*m))
      (fun M h => by rw [far_det h,dswRoot_map_one]; exact isUnit_one)
      (fun {_} hf => clean π hf _) (travel_origin π s (2*m)),far_self]
    field_simp [(volume_pos K s).ne']
  simpa only [he,inv_mul_cancel_left₀ (volume_pos K s).ne'] using
    hx.scale (inv_pos.mpr (volume_pos K s))

end DSWBlock.Plane

end

end zHeightFar

section zTotalResult

/-! The two arithmetic tests at a fixed level, each summed over all relevant heights. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

structure TotalBounds (Q : K[X]) : Prop where
  infinity : ∀ [Fintype (AdjoinRoot Q)],
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (ordinaryFar (AdjoinRoot.mk Q) Q.natDegree)
  finite : ∀ [Fintype (AdjoinRoot Q)], ∀ P : K[X],
    Irreducible P → P.Monic → IsCoprime Q P →
      UpperRate (rootSize P) (ordinaryPrime (AdjoinRoot.mk Q) P Q.natDegree)

theorem total_iff_trace (Q : K[X]) : TotalBounds Q ↔ TraceBounds Q := by
  constructor
  · intro h
    refine ⟨fun [_] => (ordinary_far_iff _ _).mp h.infinity,?_⟩
    intro _ P hp hm hu
    exact (finiteTrace_iff hp hm (unit_mk hu)).mpr
      ((ordinary_prime_iff hp hm (unit_mk hu) _).mp (h.finite P hp hm hu))
  intro h
  refine ⟨fun [_] => (ordinary_far_iff _ _).mpr h.infinity,?_⟩
  intro _ P hp hm hu
  exact (ordinary_prime_iff hp hm (unit_mk hu) _).mpr
    ((finiteTrace_iff hp hm (unit_mk hu)).mp (h.finite P hp hm hu))

theorem target_of_total (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (ht : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → TotalBounds Q) : Target ψ :=
  target_of_traces hψ ho (fun Q hm hd => (total_iff_trace Q).mp (ht Q hm hd))

end DSWBlock

end

end zTotalResult

section zMixedReturn

/-! Polarization of even Chebyshev differences over two possibly different inputs. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

def mixedDiff (n : ℕ) (L : ℝ) (V : ℕ → FamilyEnd K R) (F G : HeckeFamily K R) :
    ℕ → ℝ
  | 0 => 0
  | m+1 => pairN n (V (2*(m+1)) F) G - L^2 * pairN n (V (2*m) F) G

lemma SymmetricStep.polar (h : SymmetricStep k T) (hg : Clean G) (hs : Stops n F)
    (ht : Stops n G) :
    4*pairN n (T F) G =
    pairN n (T (F+G)) (F+G) -
      pairN n (T (F+(-1:ℝ) • G)) (F+(-1:ℝ) • G) := by
  have he : T ((-1:ℝ) • G) = (-1:ℝ) • T G := by
    rw [← Complex.coe_smul,h.scale,Complex.coe_smul]
  rw [h.add,h.add,he]
  simp only [pairN_add,pairN_add_right,pairN_smul,pairN_smul_right]
  rw [pairN_comm n (T G) F,← h.adj hg hs ht]
  ring

lemma GramLaw.polar (h : GramLaw k L V) (hg : Clean G) (hs : Stops n F) (ht : Stops n G)
    (m : ℕ) :
    4*mixedDiff n L V F G m =
    mixedDiff n L V (F+G) (F+G) m -
      mixedDiff n L V (F+(-1:ℝ) • G) (F+(-1:ℝ) • G) m := by
  cases m with
  | zero => simp [mixedDiff]
  | succ m =>
    simp only [mixedDiff]
    linear_combination (h.step (2*(m+1))).polar hg hs ht -
      L^2 * (h.step (2*m)).polar hg hs ht

omit [CommRing R] in
lemma both_norms (n : ℕ) (F G : HeckeFamily K R) :
    normN n (F+G)^2 + normN n (F+(-1:ℝ) • G)^2 = 2*(normN n F^2+normN n G^2) := by
  simp only [normN_sq,pairN_add,pairN_add_right,pairN_smul,pairN_smul_right]
  ring

end DSWBlock.Plane

end

end zMixedReturn

section zMixedCap

/-! Uniform control of all off-diagonal Chebyshev differences at the Ramanujan bound. -/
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

lemma GramLaw.diag_diff (hb : stepBound L V) (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    |mixedDiff n L V F F m| ≤ 2*L^(2*m)*normN n F^2 := by
  cases m with
  | zero => rw [mixedDiff,abs_zero]; simp; positivity
  | succ m =>
    have hx : 0 ≤ 2*L^(2*(m+1)) := by rw [pow_mul]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.base_le hf hs) hx)
    rw [mixedDiff,abs_le,← neg_mul]
    exact ⟨h.lower hf hs m,h.upper hb hf hs m⟩

lemma GramLaw.mixed_le (hb : stepBound L V) (hf : Clean F) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G) (m : ℕ) :
    |mixedDiff n L V F G m| ≤ L^(2*m)*(normN n F^2+normN n G^2) := by
  have he := h.polar hg hs ht m
  have hm := abs_sub
    (mixedDiff n L V (F+G) (F+G) m)
    (mixedDiff n L V (F+(-1:ℝ) • G) (F+(-1:ℝ) • G) m)
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hm
  have hu := hm.trans (add_le_add (h.diag_diff hb (hf.add hg) (hs.add ht) m)
    (h.diag_diff hb (hf.add (hg.smul _)) (hs.add (ht.smul _)) m))
  rw [← mul_add,both_norms] at hu
  linarith only [hu]

end DSWBlock.Plane

end

end zMixedCap

section zTwistedLines

/-! Counting lines returned up to a prescribed map on residues. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {σ : R×R → R×R}

def twistedHits (σ : R×R → R×R) (A : Arr R) (x : R×R) :=
  (univ.filter fun u : Rˣ => turnPair u (σ x) = A.act x).card

def twistedDeviation (σ : R×R → R×R) (A : Arr R) : ℝ :=
  (∑ x ∈ prims R, (twistedHits σ A x:ℝ))/(Fintype.card Rˣ:ℝ) - 1

lemma twisted_at (σ : R×R → R×R) {A : Arr R} (hu : IsUnit A.det)
    {x : R×R} (hx : prim x) :
    (pulse (σ x) (A.act x)).re =
      (twistedHits σ A x:ℝ)/(Fintype.card Rˣ:ℝ) - (primCount R:ℝ)⁻¹ := by
  have e : orb (σ x) (A.act x) = (twistedHits σ A x:ℂ) := by
    rw [orb,eval_sum]
    simp [twistedHits,pointMass]
  rw [pulse,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,e,
    show constMass R (A.act x)=1 from ite_eq_left (act_prim hu hx)]
  simp only [smul_eq_mul,mul_one]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re,div_eq_inv_mul]

omit [Fintype K] in
lemma twisted_trace (σ : R×R → R×R) {M : Arr K[X]} (hu : IsUnit (π M.det)) :
    (∑ x ∈ prims R, (op π M (pulse (σ x)) x).re) = twistedDeviation σ (M.map π) := by
  have h : IsUnit (M.map π).det := by rwa [Arr.det_map]
  have e : (primCount R:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primCount_pos R).ne'
  have hc : (prims R).card = primCount R := rfl
  change (∑ x ∈ prims R, (pulse (σ x) ((M.map π).act x)).re) = _
  rw [sum_congr rfl (fun (x : R×R) (hx : x ∈ prims R) =>
    twisted_at σ (x:=x) h (mem_filter.mp hx).2),sum_sub_distrib,
    sum_const,hc,nsmul_eq_mul,mul_inv_cancel₀ e,twistedDeviation,← sum_div]

def twistedPacket (P : K[X]) (D : Arr K) (s m : ℕ) :=
  framed (s+m*P.natDegree) (m*P.natDegree) s 0 (P^(2*m)) D

def twistedSum (π : K[X] →+* R) (P : K[X]) (σ : R×R → R×R) (D : Arr K) (s m : ℕ) :=
  ∑ M ∈ twistedPacket P D s m, twistedDeviation σ (M.map π)

end DSWBlock.Plane

end

end zTwistedLines

section zTwistedPin

/-! Returns to a translated frame compute the twisted line count. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

omit [Fintype R] in
lemma twisted_pin (π : K[X] →+* R) (P : K[X]) (D : Arr K) (s m : ℕ)
    (f : Vec R) :
    move π (P^(2*m)) (pin s D f) s 1 =
      volume K s • ∑ M ∈ twistedPacket P D s m, op π M f := by
  have he : drift s s (P^(2*m))=m*P.natDegree := by
    rw [drift,natDegree_pow,Nat.add_sub_cancel,Nat.mul_assoc]
    omega
  rw [pin_at,he]
  rfl

variable {σ : R×R → R×R}

def correct (σ : R×R → R×R) := ∀ x, prim x → prim (σ x)

omit [Field K] [Fintype K] in
lemma correct.clean (hσ : correct σ) {x : R×R} (hx : x ∈ prims R) (s : ℕ) (D : Arr K) :
    Clean (pin s D (pulse (σ x))) :=
  pin_clean (pulse_regular (hσ x (mem_filter.mp hx).2)) (pulse_total _) s D

lemma twisted_return (hu : IsUnit (π P)) (hσ : correct σ) (D : Arr K) (s m : ℕ) :
    (∑ x ∈ prims R, pairN (s+1)
      (move π (P^(2*m)) (pin s D (pulse (σ x)))) (origin K s x)) =
      volume K s ^ 2 * twistedSum π P σ D s m := by
  have h (x : R×R) (hx : x ∈ prims R) :
      pairN (s+1) (move π (P^(2*m)) (pin s D (pulse (σ x)))) (origin K s x) =
        volume K s ^ 2 * ∑ M ∈ twistedPacket P D s m, (op π M (pulse (σ x)) x).re := by
    have hf := (hσ.clean hx s D).move π
      (show IsUnit (π (P^(2*m))) by rw [map_pow]; exact hu.pow _)
    rw [pairN_comm,origin_pair hf,twisted_pin,← Complex.coe_smul,
      PiLp.smul_apply,smul_eq_mul,eval_sum,Complex.re_ofReal_mul,Complex.re_sum,
      sq,mul_assoc]
  rw [sum_congr rfl h,← mul_sum,sum_comm]
  refine congrArg (volume K s ^ 2 * ·) (sum_congr rfl fun M hm => twisted_trace σ ?_)
  rw [(mem_bases.mp (mem_filter.mp hm).1).1,map_pow]
  exact hu.pow _

end DSWBlock.Plane

end

end zTwistedPin

section zTwistedStep

/-! One signed return, with uniform constants for all heights and frames. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {σ : R×R → R×R}

def twistedStep (π : K[X] →+* R) (P : K[X]) (σ : R×R → R×R)
    (D : Arr K) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => volume K s * (twistedSum π P σ D s (m+1) -
      (Fintype.card K:ℝ)^P.natDegree * twistedSum π P σ D s m)

lemma twisted_mixed (hu : IsUnit (π P)) (hσ : correct σ) (D : Arr K) (s m : ℕ) :
    (∑ x ∈ prims R, mixedDiff (s+1) (rootSize P) (fun j => move π (P^j))
      (pin s D (pulse (σ x))) (origin K s x) m) =
      volume K s * twistedStep π P σ D s m := by
  cases m with
  | zero => simp [twistedStep,mixedDiff]
  | succ m =>
    simp only [mixedDiff]
    rw [sum_sub_distrib,← mul_sum,twisted_return hu hσ,twisted_return hu hσ,
      twistedStep,rootSize_sq]
    ring

def twistedCharge (σ : R×R → R×R) : ℝ :=
  ∑ x ∈ prims R, (‖pulse (σ x)‖^2 + ‖pulse x‖^2)

lemma PrimeBound.twisted_le (hb : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (hσ : correct σ) (D : Arr K) (s m : ℕ) :
    |twistedStep π P σ D s m| ≤ rootSize P^(2*m)*twistedCharge σ := by
  have hv := volume_pos K s
  have h : stepBound (rootSize P) (fun j => move π (P^j)) := by
    simpa only [stepBound,PrimeBound,pow_one] using hb
  apply le_of_mul_le_mul_left _ hv
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,← twisted_mixed hu hσ,twistedCharge,
    mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  have he := (gram_move hp hm hu).mixed_le h (hσ.clean hx s D) (origin_clean hx s)
    (pin_stops s D _) (origin_stops K s x) m
  rw [origin,pin_norm (Nat.lt_succ_self s),pin_norm (Nat.lt_succ_self s)] at he
  refine he.trans (le_of_eq ?_)
  ring

end DSWBlock.Plane

end

end zTwistedStep

section zReverseValue

/-! Evaluate the reflected polynomial at the inverse of the residue of the variable. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
def reciprocal (hu : IsUnit (π X)) : K[X] →+* R :=
  eval₂RingHom (π.comp C) (↑hu.unit⁻¹:R)

section
omit [Fintype K] [Fintype R]

lemma reciprocal_X (hu : IsUnit (π X)) :
    reciprocal hu X = ↑hu.unit⁻¹ := by simp [reciprocal]

lemma flip_value (hu : IsUnit (π X)) {p : K[X]} (hp : p.natDegree ≤ m) :
    reciprocal hu (reflect m p) * π X ^ m = π p := by
  let : Invertible (π X) := ⟨↑hu.unit⁻¹,hu.val_inv_mul,hu.mul_val_inv⟩
  have he : eval₂RingHom (π.comp C) (π X) = π :=
    Polynomial.ringHom_ext (by intro a; simp) (by simp)
  exact (eval₂_reflect_mul_pow (π.comp C) (π X) m p hp).trans (DFunLike.congr_fun he p)

lemma flip_value_mat (hu : IsUnit (π X)) (h : Shape m m 0 0 M) :
    (flip m M).map (reciprocal hu) * scalar (π X^m) = M.map π := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [Arr.mul_a,Arr.mul_b,Arr.mul_c,Arr.mul_d,flip,Arr.map,scalar,mul_zero, add_zero,zero_add,flip_value hu (slot_degree h.a),flip_value hu (slot_degree h.b),
    flip_value hu (slot_degree h.c),flip_value hu (slot_degree h.d)]

lemma joint_surj (hs : Function.Surjective π) (hu : IsUnit (π X)) :
    Function.Surjective (joint π) := by
  rintro ⟨x,c⟩
  obtain ⟨p,hp⟩ := hs (↑hu.unit⁻¹*(x-π (C c)))
  refine ⟨X*p+C c,Prod.ext ?_ ?_⟩
  · change π (X*p+C c) = x
    rw [map_add,map_mul,hp,← mul_assoc,hu.mul_val_inv,one_mul,sub_add_cancel]
  change eval 0 (X*p+C c) = c
  simp

end

omit [Fintype K] in
lemma reciprocal_surj (hs : Function.Surjective π) (hu : IsUnit (π X)) :
    Function.Surjective (reciprocal hu) := by
  intro x
  obtain ⟨p,rfl⟩ := hs x
  let k := orderOf hu.unit
  have hk : 0 < k := orderOf_pos _
  refine ⟨reflect (k*p.natDegree) p,?_⟩
  have he : π X ^ k = 1 := by
    rw [← hu.unit_spec,← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (pow_orderOf_eq_one hu.unit)
  simpa only [pow_mul,he,one_pow,mul_one] using
    flip_value hu (Nat.le_mul_of_pos_left p.natDegree hk)

end DSWBlock.Congruence

end

end zReverseValue

section zReverseRate

/-! The finite return at the prime X equals the central discrepancy in the determinant-one box with the value at zero fixed. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
lemma excess_right (A : Arr R) {u : R} (hu : IsUnit u) :
    excess (A * scalar u) = excess A := by
  obtain ⟨v,rfl⟩ := hu
  have he : (∃ z : Rˣ, A * scalar (v:R) = scalar (z:R)) ↔
      ∃ z : Rˣ, A = scalar (z:R) := by
    constructor
    · rintro ⟨z,hz⟩
      have h := congrArg (· * scalar (↑v⁻¹:R)) hz
      rw [mul_assoc,Arr.scalar_mul,Units.mul_inv,Arr.scalar_one,mul_one,Arr.scalar_mul] at h
      exact ⟨z*v⁻¹,h⟩
    rintro ⟨z,rfl⟩
    exact ⟨z*v,Arr.scalar_mul _ _⟩
  simp only [excess,he]

lemma flip_sum (hu : IsUnit (π X)) (m : ℕ) :
    (∑ M ∈ finitePacket X 0 m, excess (M.map π)) =
      ∑ N ∈ baseBox K m, excess (N.map (reciprocal hu)) := by
  refine sum_nbij' (flip m) (flip m) (fun _ h => packet_flip h)
    (fun _ h => base_flip h) (fun M _ => flip_flip m M) (fun M _ => flip_flip m M) ?_
  intro M hm
  have hs := ((mem_linear_packet natDegree_X).mp hm).2.1
  rw [← flip_value_mat hu hs,excess_right _ (hu.pow _)]

lemma InfiniteCounts.atX (h : InfiniteCounts K) (hs : Function.Surjective π)
    (hu : IsUnit (π X)) :
    CentralRate π (finitePacket X 0) (Real.sqrt (Fintype.card K:ℝ)) := by
  have he : IsUnit (reciprocal hu X) := (reciprocal_X hu).symm ▸ hu.unit⁻¹.isUnit
  unfold CentralRate
  simp_rw [flip_sum hu]
  exact h.base (joint_surj (reciprocal_surj hs hu) he)

end DSWBlock.Congruence

end

end zReverseRate

section zLinearReturn

/-! A translated reversal treats every rational finite place. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
open Transfer

section
omit [Fintype K] [Fintype R]

lemma shift_surj (hs : Function.Surjective π) (a : K) :
    Function.Surjective (π.comp (shift (-a))) := by
  intro x
  obtain ⟨p,rfl⟩ := hs x
  exact ⟨shift a p,by rw [RingHom.comp_apply,shift_cancel]⟩

lemma shift_away (a : K) : shift a (X-C a) = X := by
  simp [shift_apply]

lemma shift_origin (a : K) : shift (-a) X = X-C a := by
  simp [shift_apply,sub_eq_add_neg]

end

lemma shift_linear_packet (a : K) (m : ℕ) (M : Arr K[X]) :
    M ∈ finitePacket (X-C a) 0 m ↔ M.map (shift a) ∈ finitePacket X 0 m := by
  simp only [finitePacket,natDegree_X_sub_C,natDegree_X,mul_one]
  constructor
  · intro h
    simpa only [map_pow,shift_away] using shift_mem_frame a h
  intro h
  simpa only [map_pow,shift_origin,map_cancel] using shift_mem_frame (-a) h

lemma shift_linear_sum (π : K[X] →+* R) (a : K) (m : ℕ) :
    (∑ M ∈ finitePacket (X-C a) 0 m, excess (M.map π)) =
      ∑ M ∈ finitePacket X 0 m, excess (M.map (π.comp (shift (-a)))) := by
  refine sum_nbij' (fun M => M.map (shift a)) (fun M => M.map (shift (-a)))
    (fun _ => (shift_linear_packet a m _).mp) ?_ (fun M _ => map_cancel _ M)
    (fun M _ => map_rev _ M) ?_
  · intro M hm
    rwa [shift_linear_packet,map_rev]
  intro M _
  have he : (M.map (shift a)).map (π.comp (shift (-a)))=M.map π := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,shift_cancel]
  rw [he]

lemma InfiniteCounts.linear (h : InfiniteCounts K) (hs : Function.Surjective π)
    (hm : P.Monic) (hp : P.natDegree=1) (hu : IsUnit (π P)) :
    CentralRate π (finitePacket P 0) (rootSize P) := by
  let a := -P.coeff 0
  have e : P=X-C a := by simpa [a,sub_eq_add_neg] using hm.eq_X_add_C hp
  rw [rootSize,hp,pow_one,e]
  rw [e] at hu
  unfold CentralRate
  simp_rw [shift_linear_sum]
  exact h.atX (shift_surj hs a) (by rw [RingHom.comp_apply,shift_origin]; exact hu)

end DSWBlock.Congruence

end

end zLinearReturn

section zLinearBridge

/-! The estimate at infinity gives the gap at infinity and the full finite-place bounds at the rational points. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Congruence
open Plane DSWBlock.Balanced
open Arr (scalar)
variable {R S K : Type} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [Field K] [Fintype K]
  {U P H : K[X]} {π : K[X] →+* R} {s n m k : ℕ} {M : Arr K[X]} {L : ℝ}
variable {g : SL R} {A : Arr R} {a : K}
variable {Q : K[X]} {ψ : K → ℂ}

lemma InfiniteCounts.level (h : InfiniteCounts K) (hq : Q.Monic) (hr : 1 ≤ Q.natDegree) :
    LevelGap Q := by
  have := nontriv_residue hq hr
  intro _
  apply Infinity.finite_of_gap (mk Q)
  · intro Y
    rw [← PP_le (mk Q) (show Q.natDegree ≤ Q.natDegree-2+2 by omega) Y,
      P_complete hq.ne_zero,AP]
  apply Infinity.BoxTrace.gap
  intro s
  simp only [line_box_eq (Q:=Q) (0:K)]
  let U := raised Q 0 s
  have hn : U ≠ 0 := raised_ne hq.ne_zero 0 s
  let := fin hn
  exact use_test hn (realizes_travel (mk U)) (gram_travel (triple (mk U)))
    (by positivity) (h U hn) (test_period Q 0 s) (test_neutral hq.ne_zero 0 s)
    (test_invariant Q 0 s)

lemma InfiniteCounts.prime [Fintype (AdjoinRoot Q)] (h : InfiniteCounts K)
    (hq : Q.Monic) (hr : 1 ≤ Q.natDegree) (hp : Irreducible P) (hm : P.Monic)
    (hc : IsCoprime Q P) (hd : P.natDegree=1) : PrimeBound (mk Q) P := by
  have := nontriv_residue hq hr
  apply (finiteTrace_iff hp hm (unit_mk hc)).mp
  intro s
  obtain ⟨a,ha⟩ := away_exists hp
  simp only [line_finite_eq (Q:=Q) ha]
  let U := raised Q a s
  have hn : U ≠ 0 := raised_ne hq.ne_zero a s
  let := fin hn
  have hu : IsUnit (mk U P) := unit_mk (raised_coprime hc ha s)
  have ht : IsUnit (triple (mk U) P) := hu.map (diag _)
  exact use_test hn (realizes_move hu) (gram_move hp hm ht) (rootSize_pos _)
    (h.linear mk_surjective hm hd hu) (test_period Q a s) (test_neutral hq.ne_zero a s)
    (test_invariant Q a s)

lemma InfiniteCounts.tame (h : InfiniteCounts K) (hq : Q.Monic) (hr : 1 ≤ Q.natDegree)
    (hn : H≠0) (hc : IsCoprime Q H) (hs : H.Splits) : TameAt Q H := by
  intro _ P ht hp hm
  have hd := (hs.of_dvd hn ht).natDegree_eq_one_of_irreducible hp
  obtain ⟨b,rfl⟩ := ht
  exact h.prime hq hr hp hm hc.of_mul_right_left hd

def HigherCounts (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ U : K[X], U≠0 → ∀ [Fintype (AdjoinRoot U)], ∀ P : K[X], Irreducible P →
    P.Monic → IsCoprime U P → 2 ≤ P.natDegree →
    CentralRate (mk U) (finitePacket P 0) (rootSize P)

theorem target_of_higher (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (h : InfiniteCounts K) (h' : HigherCounts K) : Target ψ := by
  apply target_of_central hψ ho
  refine ⟨h,?_⟩
  intro U hn _ P hp hm hc
  have := hp.natDegree_pos
  rcases eq_or_ne P.natDegree 1 with e|e
  · exact h.linear mk_surjective hm e (unit_mk hc)
  exact h' U hn P hp hm hc (by omega)

end DSWBlock.Congruence

end

end zLinearBridge

section zFrobCount

/-! A twisted trace with the same normalization on the two sides of extension of constants. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}


open Congruence

def resPair (ρ : R →+* R) (x : R×R) : R×R :=
  (ρ x.1,ρ x.2)

def frobFrame (q : ℕ) (D : Arr K) : Arr K :=
  ⟨D.a^q,D.b^q,D.c^q,D.d^q⟩

omit [Fintype R] in
lemma correct_res (ρ : R →+* R) : correct (resPair ρ) :=
  fun _ hx => (show IsCoprime _ _ from hx).map ρ

def twistedPrime (π : K[X] →+* R) (P : K[X]) (r q : ℕ) (ρ : R →+* R) (m : ℕ) : ℝ :=
  ∑ s ∈ range (r+m*P.natDegree), ∑ g : SL K,
    twistedStep π P (resPair ρ) (frobFrame q (mat g) * mat g⁻¹) s m

lemma trivial_frob (π : K[X] →+* R) (P : K[X]) (r m : ℕ) :
    twistedPrime π P r 1 (RingHom.id R) m = (Fintype.card (SL K):ℝ) * ordinaryPrime π P r m := by
  have he (g : SL K) : frobFrame 1 (mat g) * mat g⁻¹ = 1 := by
    rw [show frobFrame 1 (mat g) = mat g by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [frobFrame],
      ← mat_mul,mul_inv_cancel,mat_one]
  have ht : resPair (RingHom.id R) = id := rfl
  rw [twistedPrime,ordinaryPrime,ordinarySum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [he,ht,sum_const,card_univ,nsmul_eq_mul]
  cases m <;> rfl

end DSWBlock.Plane

end

end zFrobCount

section zCoverHits

/-! A twisted hit on a primitive pair occurs once exactly when the corresponding line returns. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

open Finset
variable [Fintype R] {ρ : R →+* R}

def fixedLines (ρ : R →+* R) (A : Arr R) : Finset (R×R) :=
  univ.filter fun z => Pivot z ∧ Route ρ A z

def fixedPairs (ρ : R →+* R) (A : Arr R) : Finset (R×R) :=
  (prims R).filter (Route ρ A)

lemma mem_fixedLines : z ∈ fixedLines ρ A ↔ Pivot z ∧ Route ρ A z := by simp [fixedLines]

lemma mem_fixedPairs : z ∈ fixedPairs ρ A ↔ prim z ∧ Route ρ A z := by simp [fixedPairs,prims]

lemma hits_route (ρ : R →+* R) (hu : IsUnit A.det) (hz : prim z) :
    twistedHits (resPair ρ) A z = if Route ρ A z then 1 else 0 := by
  rw [twistedHits]
  split
  next h =>
    obtain ⟨u,he⟩ := h
    have ht : IsUnit u := times_unit (z:=pair ρ z) (by rw [he]; exact act_regular hu hz)
    apply card_eq_one.mpr
    refine ⟨ht.unit,?_⟩
    ext v
    rw [mem_filter,mem_singleton,and_iff_right (mem_univ v)]
    constructor
    · intro hv
      exact Units.ext (times_cancel (show prim (pair ρ z) from correct_res ρ z hz)
        (hv.trans he.symm))
    rintro rfl
    exact he
  next h =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun v hv => h ⟨v,(mem_filter.mp hv).2⟩

end DSWBlock.Cover

end

end zCoverHits

section zCoverFixedCount

/-! Each normalized projective direction represents exactly one copy of the residue units. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

open Finset
variable [Fintype R] [IsArtinianRing R]

lemma fixed_count (ρ : R →+* R) (A : Arr R) :
    (fixedLines ρ A).card * Fintype.card Rˣ=(fixedPairs ρ A).card := by
  rw [← card_univ,← card_product]
  apply card_bij (fun p _ => turnPair p.2 p.1)
  · rintro ⟨z,u⟩ h
    obtain ⟨hp,hr⟩ := mem_fixedLines.mp (mem_product.mp h).1
    have hu := (turn_prim u z).mpr hp.prim
    exact mem_fixedPairs.mpr ⟨hu,hr.transfer hu ⟨u,rfl⟩⟩
  · rintro ⟨z,u⟩ h ⟨w,t⟩ h' he
    have hz := (mem_fixedLines.mp (mem_product.mp h).1).1
    have hw := (mem_fixedLines.mp (mem_product.mp h').1).1
    have h₁ : Ray z (turnPair t w) := ⟨u,he⟩
    have h₂ : Ray w (turnPair t w) := ⟨t,rfl⟩
    have h₃ := (h₁.trans (h₂.symm ((turn_prim t w).mpr hw.prim))).unique hz hw
    subst w
    exact Prod.ext rfl (Units.ext (times_cancel hz.prim he))
  intro z hz
  obtain ⟨hp,hr⟩ := mem_fixedPairs.mp hz
  obtain ⟨w,hw,he⟩ := represent hp
  obtain ⟨u,hu⟩ := he.symm hw.prim
  have hv : IsUnit u := times_unit (z:=w) (by rwa [hu])
  exact ⟨(w,hv.unit),mem_product.mpr ⟨mem_fixedLines.mpr ⟨hw,hr.transfer hw.prim he⟩,
    mem_univ _⟩,hu⟩

lemma deviation_lines (ρ : R →+* R) (hu : IsUnit A.det) :
    twistedDeviation (resPair ρ) A=(fixedLines ρ A).card-1 := by
  have he : ∑ x ∈ prims R, twistedHits (resPair ρ) A x=(fixedPairs ρ A).card := by
    rw [sum_congr rfl (fun (x : R×R) (hx : x ∈ prims R) => hits_route (z:=x) ρ hu (mem_filter.mp hx).2)]
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, fixedPairs]
  rw [twistedDeviation,← Nat.cast_sum,he,← fixed_count,Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

end DSWBlock.Cover

end

end zCoverFixedCount

section zOrbitFrameLines

/-! Cyclicity of the number of marked lines under a twisted conjugation. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

open Plane Finset

lemma coordinate_inj (hb : IsUnit B.det) : Function.Injective B.act := by
  intro z w he
  have hh := congrArg B.adj.act he
  rw [← act_mul,← act_mul,adj_mul,act_scalar,act_scalar] at hh
  obtain ⟨a,ha⟩ := hb.exists_left_inv
  simpa only [times_mul,ha,times_one] using congrArg (times a) hh

lemma rotated_route (ρ : R →+* R) (hb : IsUnit B.det) (A : Arr R) (z : R×R) :
    Route ρ (B.map ρ*A) (B.act z) ↔ Route ρ (A*B) z := by
  rw [Route,pair_act,act_mul,Route,act_mul]
  have hd : IsUnit (B.map ρ).det := by rw [det_map];exact hb.map _
  exact ⟨Ray.back hd,fun h => h.act _⟩

variable [Fintype R] [IsArtinianRing R]

lemma rotate_lines (ρ : R →+* R) (hb : IsUnit B.det) (A : Arr R) :
    (fixedLines ρ (A*B)).card = (fixedLines ρ (B.map ρ*A)).card := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=Rˣ))
  rw [fixed_count,fixed_count]
  apply card_bij (fun z _ => B.act z)
  · intro z hz
    rw [mem_fixedPairs,rotated_route ρ hb]
    exact ⟨act_regular hb (mem_fixedPairs.mp hz).1,(mem_fixedPairs.mp hz).2⟩
  · exact fun _ _ _ _ he => coordinate_inj hb he
  intro z hz
  obtain ⟨w,rfl⟩ := Finite.surjective_of_injective (coordinate_inj hb) z
  rw [mem_fixedPairs,rotated_route ρ hb] at hz
  exact ⟨w,mem_fixedPairs.mpr ⟨act_converse B hz.1,hz.2⟩,rfl⟩

end DSWBlock.Cover

end

end zOrbitFrameLines
