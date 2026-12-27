import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup071HilbertLocal
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zStampResidue

/-! Normalize the twisted scalar cut on the group of determinant-one matrices over the enlarged residue ring. -/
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

def atZero (hx : X ∣ V) : AdjoinRoot V →+* K :=
  Plane.evalRing (show V.eval 0=0 by rwa [← coeff_zero_eq_eval_zero,← X_dvd_iff])

omit [Fintype K] in
lemma atZero_res (hx : X ∣ V) (f : K[X]) : atZero hx (res V f) = f.eval 0 := by
  rw [atZero,evalRing,res,AdjoinRoot.lift_mk,eval₂_id]

omit [Fintype K] [Fintype E] in
lemma zero_map (κ : K →+* E) (hx : X ∣ V) : X ∣ V.map κ := by
  simpa using Polynomial.map_dvd κ hx

omit [Fintype E] in
lemma atZero_honors (hx : X ∣ V) (κ : K →+* E) :
    Honors (atZero (zero_map κ hx)) (residuePower κ V) (powerHom κ) := by
  intro x
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  change atZero _ (residuePower κ V (res _ f))=powerHom κ (atZero _ (res _ f))
  rw [← residuePower_honors κ V f,atZero_res,atZero_res,
    ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
  exact coeff_map .. 

variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]

lemma residue_average (hm : V.Monic) (hx : X ∣ V) (ho : Odd (Fintype.card K)) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) :
    factor K (AdjoinRoot V)*
      (∑ g, stampTest (atZero (zero_map κ hx)) (powerHom κ) (residuePower κ V) d g) ≤
      (Fintype.card (SL (AdjoinRoot (V.map κ))):ℝ) := by
  have hf := finite_fixed κ (powerHom_apply κ)
  have hh := hf.quotient hm (residuePower_honors κ V)
  refine stamp_average (ι:=(res V).comp C) (extend_inj κ V) hh hf
    (atZero_honors hx κ) (power_period κ he) (residue_period he κ V)
    (residue_fibres hm ho hd he) ?_
  intro k
  rw [RingHom.comp_apply,extend_apply,atZero_res,Polynomial.map_C,eval_C]

end DSWBlock.Cover

end

end zStampResidue

section zStampBox

/-! Read the twisted return weight on the opposite chart directly from the determinant-one residue. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

def groupValue (π : K[X] →+* R) (M : Arr K[X]) := scaleOff 1 (M.map π)

omit [Fintype K] [Fintype R] in
lemma mat_value (π : K[X] →+* R) (hm : M.det=1) :
    mat (groupValue π M)=M.map π := by
  have he : (M.map π).det=(↑(1:Rˣ):R)^2 := by
    rw [det_map,hm,dswRoot_map_one,Units.val_one,one_pow]
  simpa only [groupValue,Units.val_one,scalar_one,one_mul] using restore_square 1 he

def testSum (π : K[X] →+* R) (f : SL R → ℝ) (s n : ℕ) :=
  volume K s * ∑ M ∈ box (s+n) n s 0 1, f (groupValue π M)

variable {σ : AdjoinRoot V →+* AdjoinRoot V}

lemma stamp_value (hx : X ∣ V) (hp : Honors (res V) (frob θ) σ)
    (hm : M ∈ links s s (X^(2*n))) (d : ℕ) :
    stampTest (atZero hx) θ σ d (groupValue (res V) (jet s s n M)) = jetMark θ V d s M := by
  have hb := (jet_tight hm).toShape
  have hv := mat_value (res V) (mem_box.mp (link_to_box hm)).1
  have hf : ((jet s s n M).map (res V)).map (atZero hx) = tip s s n M := by
    rw [← jet_tip hb]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact atZero_res hx _
  rw [jetMark,link_det hm,drift_X,face,drift_X,stampTest,mat_send,hv,hf,Token,
    Seal,ScalarAt,jet_orbit hb,hp.orbit_map,Central,
    ← central_units (by rw [mat_det];exact isUnit_one),mat_product,hv]
  rfl

lemma stamp_rows (hx : X ∣ V) (hp : Honors (res V) (frob θ) σ) (d s n : ℕ) :
    fullAt (jetMark θ V d) (X^(2*n)) s =
      testSum (res V) (stampTest (atZero hx) θ σ d) s n := by
  rw [testSum,fullAt,box_to_link_sum]
  exact congrArg (_*·) (sum_congr rfl (fun _ h => (stamp_value hx hp h d).symm))

end DSWBlock.Cover

end

end zStampBox

section zStampSigns

/-! Multiplying by a central element does not change whether an ordered product is central. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {g h : SL R}

lemma product_central (hc : Central h) (ρ : R →+* R) (d : ℕ) :
    Central (frobProduct ρ d h) := by
  induction d with
  | zero =>
    apply (central_units (by rw [mat_det];exact isUnit_one)).mp
    rw [mat_product,orbit]
    exact ⟨1,scalar_one.symm⟩
  | succ d ih =>
    rw [product_step,central_mul (central_send ρ ih)]
    exact hc

lemma product_times_central (hc : Central h) (ρ : R →+* R) (d : ℕ) (g : SL R) :
    frobProduct ρ d (h*g)=frobProduct ρ d h*frobProduct ρ d g := by
  induction d with
  | zero =>
    apply mat_ext
    simp only [mat_mul,mat_product,orbit,mul_one]
  | succ d ih =>
    rw [product_step,product_step,product_step,ih,send_mul,mul_assoc,
      ← mul_assoc (send ρ (frobProduct ρ d g)),← central_comm hc]
    simp only [mul_assoc]

lemma product_central_iff (hc : Central h) (ρ : R →+* R) (d : ℕ) (g : SL R) :
    Central (frobProduct ρ d (h*g)) ↔ Central (frobProduct ρ d g) := by
  rw [product_times_central hc,central_mul (product_central hc ρ d)]

lemma stamp_translate {K : Type} [Field K] [Fintype K] {θ : K →+* K}
    (p : R →+* K) {h' : SL R} (hc : Central h) (hc' : Central h')
    (he : send p h=send p h') (ρ : R →+* R) (d : ℕ) (g : SL R) :
    stampTest p θ ρ d (h*g)=stampTest p θ ρ d (h'*g) := by
  rw [stampTest,stampTest,product_central_iff hc,product_central_iff hc',send_mul,send_mul,he]

end DSWBlock.Cover

end

end zStampSigns

section zStampShift

/-! The residue test is invariant in aggregate under every scalar translation, even for odd extension degrees. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {a : K} {σ : AdjoinRoot V →+* AdjoinRoot V}

lemma sign_box (ha : a*a=1) (hm : M ∈ box (s+n) n s 0 1) :
    scalar (C a)*M ∈ box (s+n) n s 0 1 := by
  obtain ⟨hd,hb⟩ := mem_box.mp hm
  have he := bound_mul (sign_bound s a) (show Bound s s n M from hb)
  rw [zero_add] at he
  refine mem_box.mpr ⟨?_,he⟩
  rw [det_mul,hd,mul_one]
  simp only [Arr.det,scalar,zero_mul,sub_zero,← dswRoot_map_mul,ha,dswRoot_map_one]

lemma stamp_shift (hx : X ∣ V) {h : SL (AdjoinRoot V)} (hc : Central h)
    (θ : K →+* K) (σ : AdjoinRoot V →+* AdjoinRoot V) (d s n : ℕ) :
    testSum (res V) (fun g => stampTest (atZero hx) θ σ d (h*g)) s n =
      testSum (res V) (stampTest (atZero hx) θ σ d) s n := by
  obtain ⟨a,ha⟩ := central_send (atZero hx) hc
  have hh := mat_det (send (atZero hx) h)
  rw [ha] at hh
  have hu : (a:K)*a=1 := by simpa [Arr.det,scalar] using hh
  rw [mat_send] at ha
  let f := send ((res V).comp C) (send (atZero hx) h)
  have hf : send (atZero hx) h=send (atZero hx) f := by
    apply mat_ext
    dsimp only [f,mat_send]
    rw [ha,map_scalar,map_scalar,RingHom.comp_apply,atZero_res,eval_C]
  unfold testSum
  congr 1
  refine sum_nbij' (scalar (C (a:K))*·) (scalar (C (a:K))*·) (fun _ => sign_box hu)
    (fun _ => sign_box hu) (fun _ _ => sign_twice hu _) (fun _ _ => sign_twice hu _) ?_
  intro M hm
  have he : groupValue (res V) (scalar (C (a:K))*M) = f*groupValue (res V) M := by
    apply mat_ext
    rw [mat_mul,mat_value _ (mem_box.mp hm).1,mat_value _ (mem_box.mp (sign_box hu hm)).1,
      Arr.map_mul,map_scalar]
    dsimp only [f,mat_send]
    rw [ha,map_scalar,RingHom.comp_apply]
  rw [he]
  exact stamp_translate _ hc (central_send _ (central_send _ hc)) hf σ d _

end DSWBlock.Cover

end

end zStampShift

section zBoxCenter

/-! A centre-invariant sum of a test can be recovered from matrix elements on three projective lines. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

def middle (f : SL R → ℝ) : ℝ := (∑ g, f g)/(Fintype.card (SL R):ℝ)
def discrepancy (π : K[X] →+* R) (g : SL R) (s n : ℕ) :=
  testSum π (fun u => bias (g⁻¹*u)) s n

def boxMass (K : Type) [Field K] [Fintype K] (s n : ℕ) :=
  volume K s * ((box (s+n) n s 0 (1:K[X])).card:ℝ)

def WeakBoxes (π : K[X] →+* R) (L : ℝ) : Prop :=
  ∀ B : ℝ, L<B → ∃ C : ℝ, 0<C ∧ ∀ (g : SL R) (s n : ℕ),
    |discrepancy π g s n| ≤ C*B^(2*n)

omit [Fintype R] in
lemma test_constant (π : K[X] →+* R) (c : ℝ) (s n : ℕ) :
    testSum π (fun _ => c) s n=boxMass K s n*c := by
  simp [boxMass,testSum,mul_assoc]

omit [Fintype R] in
lemma test_linear (π : K[X] →+* R) {α : Type} [Fintype α]
    (f : α → SL R → ℝ) (w : α → ℝ) (s n : ℕ) :
    (∑ i, w i*testSum π (f i) s n) =
      testSum π (fun g => ∑ i, w i*f i g) s n := by
  simp only [testSum,mul_left_comm (w _) (volume K s),← mul_sum (a:=volume K s)]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]

omit [Fintype K] in
lemma sum_shifted (f : SL R → ℝ) (g : SL R) :
    (∑ u, f u * bias (u⁻¹*g)) =
      (Fintype.card (SL R):ℝ)*(∑ z, isScalar z * f (z⁻¹*g)) -
        centers R*(∑ u, f u) := by
  have he : (∑ u, f u * isScalar (u⁻¹*g)) = ∑ z, isScalar z * f (z⁻¹*g) := by
    refine (Equiv.sum_comp ((Equiv.inv (SL R)).trans (Equiv.mulRight g))
      (fun z => isScalar z*f (z⁻¹*g))).symm ▸ ?_
    refine sum_congr rfl fun u _ => ?_
    change _=isScalar (u⁻¹*g)*f ((u⁻¹*g)⁻¹*g)
    by_cases h : Central (u⁻¹*g)
    · have hh := central_comm h u
      rw [mul_inv_cancel_left] at hh
      rw [mul_comm,inv_mul_eq_iff_eq_mul.mpr hh.symm]
    simp only [isScalar,ite_eq_right h,mul_zero,zero_mul]
  simp only [bias,mul_sub,sum_sub_distrib,← sum_mul,mul_left_comm (f _) (Fintype.card (SL R):ℝ),
    ← mul_sum,he,centers]
  ring

end DSWBlock.Cover

end

end zBoxCenter

section zBoxCombine

/-! Express the entire scalar excess of a test as a linear combination of centered discrepancies. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {f : SL R → ℝ}

omit [Fintype R] in
lemma test_prod_sub (π : K[X] →+* R) (f : SL R → ℝ) (y z : ℝ) (s n : ℕ) :
    testSum π (fun g => y*f g-z) s n =
      y*testSum π f s n - boxMass K s n*z := by
  rw [← test_constant π]
  simp only [testSum,sum_sub_distrib,← mul_sum]
  ring

lemma test_combine (h : ∀ z, Central z →
    testSum π (fun g => f (z*g)) s n = testSum π f s n) :
    (∑ g, f g*discrepancy π g s n) =
      multiple R*(testSum π f s n-boxMass K s n * middle f) := by
  have he : testSum π (fun g => ∑ z, isScalar z*f (z⁻¹*g)) s n =
      centers R*testSum π f s n := by
    rw [← test_linear π (fun z g => f (z⁻¹*g)) isScalar,centers,sum_mul]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : Central z
    · rw [show z⁻¹=z from inv_eq_of_mul_eq_one_right (central_square hz),h z hz]
    simp [isScalar,hz]
  unfold discrepancy
  rw [test_linear π (fun u g => bias (u⁻¹*g)) f]
  simp_rw [sum_shifted]
  rw [test_prod_sub,he,middle,multiple,centers]
  field_simp

end DSWBlock.Cover

end

end zBoxCombine

section zBoxApply

/-! A weak centered matrix estimate controls the same test at every height. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

lemma WeakBoxes.apply_test (hw : WeakBoxes π x) (f : SL R → ℝ)
    (hf : ∀ z, Central z → ∀ s n,
      testSum π (fun g => f (z*g)) s n = testSum π f s n) (hb : x<y) :
    ∃ C : ℝ, 0<C ∧ ∀ s n,
      |testSum π f s n - boxMass K s n * middle f| ≤ C*y^(2*n) := by
  obtain ⟨A,ha,hu⟩ := hw y hb
  have hp := multiple_pos R
  refine ⟨((∑ g, |f g|)+1)*A/multiple R,by positivity,fun s n => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (multiple R),← abs_of_pos hp,
    ← abs_mul,← test_combine (fun z hz => hf z hz s n),mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [add_mul,one_mul,sum_mul]
  refine le_add_of_le_of_nonneg (sum_le_sum fun g _ => ?_) (mul_nonneg ha.le ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu g s n) (abs_nonneg _)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

lemma box_mass_at (K : Type) [Field K] [Fintype K] (hs : s ≤ n) :
    boxMass K s n = frameWeight K s*(Fintype.card K:ℝ)^(n+n) := by
  have he := box_to_link_sum s n (fun _ : Arr K[X] => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [boxMass,he,links_size K hs,frameWeight,mul_assoc]

end DSWBlock.Cover

end

end zBoxApply

section zBoxMass

/-! Evaluate the full count through height n. The extra endpoint term cancels in the next difference. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

def mainAt (q : ℝ) (n : ℕ) := expected q n + q^n

lemma box_mass_sum (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (∑ s ∈ range (n+1), boxMass K s n) = mainAt (Fintype.card K) n := by
  rw [sum_congr rfl (fun s h => box_mass_at K (Nat.le_of_lt_succ (mem_range.mp h))),
    ← sum_mul,mainAt,expected]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [mainSeries,frameWeight_zero]
  rw [sum_range_succ,pow_add,← mul_assoc,add_mul,full_mass K hn,frameWeight_scale K hn]
  ring

lemma mainAt_succ (q : ℝ) (n : ℕ) :
    mainAt q (n+1)-q*mainAt q n = 2*(q^(n+1))^2 := by
  rw [mainAt,mainAt,expected_succ,pow_succ]
  ring

lemma sum_discrepancy {f : SL R → ℝ} {c : ℝ}
    (h : ∀ s n, |testSum π f s n - boxMass K s n * middle f| ≤ c*y^(2*n)) (n : ℕ) :
    |(∑ s ∈ range (n+1), testSum π f s n)-mainAt (Fintype.card K) n*middle f| ≤
      (n+1:ℝ)* (c*y^(2*n)) := by
  rw [← box_mass_sum, sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (s:=range (n+1)) fun i _ => h i n).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end DSWBlock.Cover

end

end zBoxMass

section zBoxArithmetic

/-! Subtract two consecutive return estimates at exactly the same leading density. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {F G H D : ℝ}

lemma subtract_main (hq : 0<q) (hc : 0<c) (hm : c*z≤1)
    (he : |F-mainAt q (n+1)*z| ≤ H) (hf : |G-mainAt q n*z| ≤ D) :
    c*(F-q*G)-2*(q^(n+1))^2 ≤ c*(H+q*D) := by
  have hy := (abs_le.mp he).2
  have hx := (abs_le.mp hf).1
  have ha := congrArg (· * z) (mainAt_succ q n)
  linear_combination c*hy+c*q*hx+c*ha+2*(q^(n+1))^2*hm

lemma scale_cost (hq : 0<q) (hc : 0<c) (hy : 1≤y) (hD : 0<D)
    (hF : 0<F) (n : ℕ) :
    c*(((n:ℝ)+1+1)*(F*y^(2*(n+1)))+q*(((n:ℝ)+1)*(F*y^(2*n))))+
      c*q*((n+1:ℝ)*D) ≤ c*(F*y^2+q*F+q*D)*(((n+1:ℝ)+1)*y^(2*(n+1))) := by
  have hi : (0:ℝ) ≤ y^(2*(n+1)) := by positivity
  have ht : 1≤y^2 := one_le_pow₀ hy
  have hu : 1≤y^(2*(n+1)) := one_le_pow₀ hy
  have hn : y^(2*n)≤y^(2*(n+1)) := pow_le_pow_right₀ hy (by omega)
  linear_combination c*((n:ℝ)+1+1)*F*y^(2*(n+1))*ht +
    c*q*((n:ℝ)+1)*F*hn + c*q*F*hi +
    c*q*((n:ℝ)+1)*D*hu + c*q*D*hi

end DSWBlock.Cover

end

end zBoxArithmetic

section zBoxWeight

/-! The zero-length packet has bounded mass per height. Positive lengths inherit the weak discrepancy bound. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {σ : AdjoinRoot V →+* AdjoinRoot V}

lemma stamp_zero (hx : X ∣ V) (hp : Honors (res V) (frob θ) σ) (d k : ℕ) :
    fullMass X (jetMark θ V d) k 0 ≤ (k:ℝ)*Fintype.card (SL K) := by
  have he (s : ℕ) : boxMass K s 0=1 := by
    rw [boxMass,Nat.add_zero,volume,invAut]
    exact inv_mul_cancel₀ (card_autos_pos K s 0).ne'
  rw [fullMass,show (k:ℝ)*Fintype.card (SL K) =
    ∑ _s ∈ range k, (Fintype.card (SL K):ℝ) by rw [sum_const,card_range,nsmul_eq_mul]]
  refine sum_le_sum fun s _ => ?_
  rw [stamp_rows hx hp]
  refine le_trans ?_ (show testSum (res V) (fun _ => (Fintype.card (SL K):ℝ)) s 0 ≤ _ from
    le_of_eq (by rw [test_constant,he,one_mul]))
  apply mul_le_mul_of_nonneg_left _ (volume_pos K s).le
  refine sum_le_sum fun M _ => ?_
  unfold stampTest
  split
  · exact Nat.cast_le.mpr (card_le_univ _)
  exact Nat.cast_nonneg _

lemma stamp_error [Fintype (AdjoinRoot V)] (hx : X ∣ V) (hp : Honors (res V) (frob θ) σ)
    (hw : WeakBoxes (res V) x) (hb : x<y) (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n,
      |fullMass X (jetMark θ V d) (n+1) n -
        mainAt (Fintype.card K) n*middle (stampTest (atZero hx) θ σ d)| ≤
          (n+1:ℝ)*(C*y^(2*n)) := by
  obtain ⟨C,hc,h⟩ := hw.apply_test _ (fun _ hz s n => stamp_shift hx hz θ σ d s n) hb
  refine ⟨C,hc,fun n => ?_⟩
  rw [fullMass]
  simp_rw [stamp_rows hx hp]
  exact sum_discrepancy h n

end DSWBlock.Cover

end

end zBoxWeight

section zBoxLoop

/-! The twisted cyclic trace grows at the weak rate once the main term is removed. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {σ : AdjoinRoot V →+* AdjoinRoot V} [Fintype (AdjoinRoot V)]

lemma weak_loop_cost (hx : X ∣ V) (hp : Honors (res V) (frob θ) σ) (ht : θ^d=1)
    (hw : WeakBoxes (res V) x) (hb : x<y) (hy : 1≤y)
    (hc : 0<c) (hm : c * middle (stampTest (atZero hx) θ σ d) ≤ 1) :
    ∃ C : ℝ, 0<C ∧ ∀ n, 0<n →
      c*loopMass θ X (jetMark θ V d) (n+1) n - 2*((Fintype.card K:ℝ)^n)^2 ≤
        C*((n+1:ℝ)*y^(2*n)) := by
  obtain ⟨F,hF,he⟩ := stamp_error hx hp hw hb d
  let q := (Fintype.card K:ℝ)
  let D := (Fintype.card (SL K):ℝ)
  have hq : 0<q := by unfold q;positivity
  have hD : 0<D := by unfold D;positivity
  refine ⟨c*(F*y^2+q*F+q*D),by positivity,?_⟩
  rintro (_|n) hn
  · omega
  have h := loop_from_full irreducible_X monic_X natDegree_X (Polynomial.map_X θ)
    (many_weight ht V) (n+1) n
  have hd := stamp_zero hx hp d (n+1)
  have ha := subtract_main hq hc hm (he (n+1)) (he n)
  have hg := scale_cost hq hc hy hD hF n
  push_cast at hd ha ⊢
  unfold q D at *
  linear_combination c*h + c*(Fintype.card K:ℝ)*hd + ha + hg

lemma linear_cost_rate (hy : 0<y) (hc : 0<c) :
    UpperRate y (fun n => c*((n+1:ℝ)*y^(2*n))) := by
  have h : UpperRate y (fun n => y^(2*n)) := by
    intro B hb
    exact ⟨1,one_pos,fun i => by rw [one_mul];exact pow_le_pow_left₀ hy.le hb.le _⟩
  refine ((rate_linear hy h).scale hc).tail hy 0 (fun m _ => ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
    (by positivity)) hc.le

end DSWBlock.Cover

end

end zBoxLoop

section zBoxExtension

/-! Control all multiples of one extension degree using just a weak estimate over that extension. -/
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

lemma weak_extension (hm : V.Monic) (hx : X ∣ V)
    (ho : Odd (Fintype.card K)) (hd : 2≤d) (he : Fintype.card E=Fintype.card K^d)
    {x B : ℝ} (hw : WeakBoxes (res (V.map κ)) x) (hp : 1≤x) (hb : x<B^d) :
    ∃ C : ℝ, 0<C ∧ ∀ u, 0<u → cyclicExcess V (u*d) ≤ C*B^(2*(u*d)) := by
  have hn := residue_average (κ:=κ) hm hx ho (by omega : 0<d) he
  let f := stampTest (atZero (zero_map κ hx)) (powerHom κ) (residuePower κ V) d
  have hz : factor K (AdjoinRoot V)*middle f≤1 := by
    rw [middle,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact hn
  obtain ⟨y,hy,hb'⟩ := exists_between hb
  have hy' := hp.trans hy.le
  obtain ⟨F,hF,h⟩ := weak_loop_cost (zero_map κ hx) (residuePower_honors κ V)
    (power_period κ he) hw hy hy' (factor_pos K (AdjoinRoot V)) hz
  obtain ⟨C,hc,hh⟩ := linear_cost_rate (by linarith : 0<y) hF _ hb'
  refine ⟨C,hc,fun u hu => ?_⟩
  have ht := many_cut κ hm.ne_zero he hd (Transfer.two_ne ho) hu
  have hr := (h u hu).trans (hh u)
  have hq := factor_pos K (AdjoinRoot V)
  rw [he,Nat.cast_pow,← pow_mul _ d u,← pow_mul B d (2*u),Nat.mul_comm d u,
    show d*(2*u)=2*(u*d) by ring] at hr
  rw [cyclicExcess]
  linear_combination hr + factor K (AdjoinRoot V)*ht

end DSWBlock.Cover

end

end zBoxExtension

section zBoxWeak

/-! The extension degree may be chosen separately for each candidate exponential rate. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

def WeakExtensions (V : K[X]) : Prop :=
  ∀ B : ℝ, Real.sqrt (Fintype.card K:ℝ)<B → ∃ (d : ℕ) (_ : 2≤d)
    (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
    Fintype.card E=Fintype.card K^d ∧ ∃ x : ℝ, 1≤x ∧ x<B^d ∧
      ∀ [Fintype (AdjoinRoot (V.map κ))], WeakBoxes (res (V.map κ)) x

lemma WeakExtensions.test [Fintype (AdjoinRoot V)] (h : WeakExtensions V)
    (hm : V.Monic) (hx : X ∣ V) (ho : Odd (Fintype.card K)) : SparseTest V := by
  intro B hb
  obtain ⟨d,hd,E,_,_,κ,he,x,hp,ht,hw⟩ := h B hb
  let := Plane.fin (hm.map κ).ne_zero
  obtain ⟨C,hc,hh⟩ := weak_extension hm hx ho hd he hw hp ht
  refine ⟨C,hc,fun k => ⟨(k+1)*d,?_,hh _ (Nat.succ_pos k)⟩⟩
  exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (by omega))

def AllWeak : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V.Monic → X ∣ V → WeakExtensions V

omit [Fintype K] in
lemma associated_equiv {U : K[X]} (ha : Associated U V) :
    ∃ e : AdjoinRoot U ≃+* AdjoinRoot V, ∀ p, e (res U p)=res V p := by
  let a := AdjoinRoot.algEquivOfAssociated K U V ha
  refine ⟨a.toRingEquiv,?_⟩
  have h : a.toRingEquiv.toRingHom.comp (res U)=res V := by
    apply Polynomial.ringHom_ext
    · intro k
      change a (AdjoinRoot.mk U (C k))=AdjoinRoot.mk V (C k)
      rw [AdjoinRoot.mk_C,AdjoinRoot.mk_C]
      exact a.commutes k
    change a (AdjoinRoot.mk U X)=AdjoinRoot.mk V X
    rw [AdjoinRoot.mk_X,AdjoinRoot.mk_X]
    exact AdjoinRoot.algEquivOfAssociated_root U V ha
  exact fun p => DFunLike.congr_fun h p

end DSWBlock.Cover

end

end zBoxWeak

section zBoxWhole

/-! Passing through a monic representative and adjoining evaluation at zero finishes weak descent. -/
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
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

lemma AllWeak.identified (h : AllWeak) (ho : Odd (Fintype.card K)) (hn : V≠0) (hx : X ∣ V)
    (e : AdjoinRoot V ≃+* R) (he : ∀ p, e (res V p)=π p) :
    CentralRate π (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  let U := dswRoot_normalize V
  have hm : U.Monic := monic_normalize hn
  let := Plane.fin hm.ne_zero
  have hu : X ∣ U := hx.trans (associated_normalize V).dvd
  obtain ⟨a,ha⟩ := associated_equiv (normalize_associated V)
  let b := a.trans e
  have hb (p : K[X]) : b (res U p)=π p :=
    (congrArg e (ha p)).trans (he p)
  have eq (n : ℕ) :
      (∑ M ∈ box n n 0 0 (1:K[X]), excess (M.map π)) =
        ∑ M ∈ box n n 0 0 1, excess (M.map (res U)) := by
    refine sum_congr rfl fun M hM => ?_
    have hh : M.map π = (M.map (res U)).map b.toRingHom := by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact (hb _).symm
    rw [hh,excess_equiv b (by rw [Arr.det_map,(mem_box.mp hM).1,dswRoot_map_one])]
  unfold CentralRate
  simp_rw [eq]
  exact ((h K ho U hm hu).test hm hu ho).central hu

theorem AllWeak.infinite (h : AllWeak) : AllInfinite := by
  intro K _ _ ho U hu _
  by_cases hx : X ∣ U
  · exact h.identified ho hu hx (RingEquiv.refl _) (fun _ => rfl)
  have hc := irreducible_X.coprime_iff_not_dvd.mpr hx
  apply joint_rate
  obtain ⟨V,hv,e,he⟩ := identify_level (joint_surj AdjoinRoot.mk_surjective (unit_mk hc.symm))
  apply h.identified ho hv _ e he
  have h₀ := he V
  rw [AdjoinRoot.mk_self,dswRoot_map_zero] at h₀
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  exact congrArg Prod.snd h₀.symm

end DSWBlock.Cover

end

end zBoxWhole

section zMeanOrbit

/-! Take the kernel of averaging on each diagonal orbit. This excludes the invariant linear combinations of different orbits. -/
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
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

def twistAct (g : SL R) := ((mat g).map (diag R)).act

omit [Fintype R] in
lemma twist_mul (g h : SL R) (z : Tri R × Tri R) :
    twistAct (g*h) z=twistAct g (twistAct h z) := by
  rw [twistAct,mat_mul,Arr.map_mul,act_mul]
  rfl

def meanOrbit (R : Type) [CommRing R] [Fintype R] : Submodule ℝ (Vec (Tri R)) := {
  carrier := {U | ∀ z, ∑ g : SL R, U (twistAct g z)=0}
  zero_mem' := by intro z; simp
  , add_mem' := by
    intro X Y h g z
    simp only [PiLp.add_apply,sum_add_distrib,h z,g z,add_zero]
  smul_mem' := by
    intro c X h z
    simp only [PiLp.smul_apply,← smul_sum,h z,smul_zero]
}

lemma meanOrbit_iff {U : Vec (Tri R)} :
    U ∈ meanOrbit R ↔ ∀ z, ∑ g : SL R, U (twistAct g z)=0 := Iff.rfl

omit [Fintype K] in
lemma meanOrbit_op (π : K[X] →+* R) (hm : M.det=1) {U : Vec (Tri R)}
    (h : U ∈ meanOrbit R) : op (triple π) M U ∈ meanOrbit R := by
  rw [meanOrbit_iff] at h ⊢
  intro z
  have ht : M.map (triple π)=(mat (groupValue π M)).map (diag R) := by
    rw [mat_value π hm]
    rfl
  simp only [op,pull_eval,ht]
  change (∑ g : SL R, U (twistAct (groupValue π M) (twistAct g z)))=0
  simp_rw [← twist_mul]
  exact (Equiv.sum_comp (Equiv.mulLeft (groupValue π M))
    (fun g => U (twistAct g z))).trans (h z)

end DSWBlock.Cover

end

end zMeanOrbit

section zMeanMark

/-! The marked impulses have zero mean on every orbit, including the orbit of the initial marked point. -/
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
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec R} {D : Arr K}

omit [Fintype R] in
lemma twist_one (z : Tri R × Tri R) : twistAct (1:SL R) z=z := by
  rw [twistAct,mat_one,Arr.map_one,act_one]

omit [Fintype R] in
lemma twist_eq (g h : SL R) (u : (Tri R)ˣ) (z : Tri R × Tri R) :
    turnPair u (point g)=twistAct h z ↔ turnPair u (point (h⁻¹*g))=z := by
  have he (b a : SL R) : twistAct b (turnPair u (point a))=turnPair u (point (b*a)) := by
    rw [twistAct,act_turn,point_mul]
  constructor
  · intro e
    simpa only [he,← twist_mul,inv_mul_cancel,twist_one] using congrArg (twistAct h⁻¹) e
  intro e
  simpa only [he,mul_inv_cancel_left] using congrArg (twistAct h) e

lemma orb_twist (g h : SL R) (z : Tri R × Tri R) :
    orb (point g) (twistAct h z)=orb (point (h⁻¹*g)) z := by
  simp only [orb,eval_sum,pointMass,twist_eq]
  refine sum_congr rfl (fun _ _ => ?_)
  split <;> rfl

lemma meanOrbit_mark (x : SL R) : mark x ∈ meanOrbit R := by
  rw [meanOrbit_iff]
  intro z
  have he (g : SL R) :
      ∑ h : SL R, orb (point g) (twistAct h z)=∑ h : SL R, orb (point h) z := by
    simp only [orb_twist]
    exact Equiv.sum_comp ((Equiv.inv (SL R)).trans (Equiv.mulRight g))
      (fun h => orb (point h) z)
  simp only [mark,PiLp.sub_apply,PiLp.smul_apply,eval_sum,sum_sub_distrib,← smul_sum,he]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul,sub_self]

end DSWBlock.Cover

end

end zMeanMark
