import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup040StripCount
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup038EdgeScore
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup033DoubleMove
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup037Ranges
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction

section zMeanMove

/-! Polynomial growth of the normalized translation means at powers
of a prime. No spectral assumption is used. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {r n : ℕ} {H P : K[X]} {F : HeckeFamily K R}

def sourceMass (n : ℕ) (F : HeckeFamily K R) :=
  ∑ t ∈ range n, volume K t * edgeMass F t

omit [CommRing R] in
lemma sourceMass_nonneg (n : ℕ) (F : HeckeFamily K R) : 0 ≤ sourceMass n F :=
  sum_nonneg fun t _ => mul_nonneg (volume_pos K t).le (edgeMass_nonneg F t)

lemma mean_move (hc : Covers π r) (hh : IsUnit (π H)) (hf : Clean F)
    (hs : Stops n F) (s : ℕ) (D : Arr K) :
    ‖A (move π H F s D)‖ ≤ rowRate H r n * heightScale K s * sourceMass n F := by
  rw [hs.truncate π,map_sum,sourceMass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [LinearMap.map_smul_of_tower,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K t),
    mul_left_comm _ (volume K t)]
  exact mul_le_mul_of_nonneg_left (mean_along hc hh hf (mem_range.mp ht) s D) (volume_pos K t).le

lemma divisors_prime (hp : Irreducible P) (hm : P.Monic) (m : ℕ) :
    (divs (P^m)).card ≤ m+1 := by
  have he : divs (P^m) ⊆ (range (m+1)).image (fun j => P^j) := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := (divs_mem (pow_ne_zero m hp.ne_zero)).mp hb
    obtain ⟨j,hj,ha⟩ := (dvd_prime_pow hp.prime m).mp h₂
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
      (eq_of_monic_of_associated h₁ (hm.pow j) ha).symm⟩
  exact (card_le_card he).trans (card_image_le.trans_eq (card_range _))

lemma rootSize_prime (P : K[X]) (m : ℕ) : rootSize (P^m) = rootSize P ^ m := by
  apply (sq_eq_sq₀ (rootSize_pos _).le (pow_nonneg (rootSize_pos P).le m)).mp
  rw [rootSize_sq,natDegree_pow,Nat.mul_comm,pow_mul,← pow_mul (rootSize P),Nat.mul_comm m 2,pow_mul,rootSize_sq]

def baseRate (P : K[X]) (r n : ℕ) :=
  ((n:ℝ)+P.natDegree+1) * (Fintype.card K:ℝ)^r

lemma baseRate_nonneg (P : K[X]) (r n : ℕ) : 0 ≤ baseRate P r n := by
  unfold baseRate; positivity

lemma rowRate_pow (hp : Irreducible P) (hm : P.Monic) (r n m : ℕ) :
    rowRate (P^m) r n ≤ baseRate P r n * ((m:ℝ)+1)^2 * rootSize P^m := by
  have h := rootSize_pos P
  have hd : ((divs (P^m)).card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast divisors_prime hp hm m
  have he : (n:ℝ)+(P^m).natDegree+1 ≤ ((n:ℝ)+P.natDegree+1)*((m:ℝ)+1) := by
    rw [natDegree_pow]
    push_cast
    nlinarith
  unfold rowRate baseRate
  rw [rootSize_prime]
  calc
    _ ≤ ((m:ℝ)+1) * (((n:ℝ)+P.natDegree+1)*((m:ℝ)+1)) *
        ((Fintype.card K:ℝ)^r * rootSize P^m) := by gcongr
    _ = _ := by ring

def initialRate (P : K[X]) (r n : ℕ) (F : HeckeFamily K R) :=
  baseRate P r n * sourceMass n F

omit [CommRing R] in
lemma initialRate_nonneg (P : K[X]) (r n : ℕ) (F : HeckeFamily K R) :
    0 ≤ initialRate P r n F := mul_nonneg (baseRate_nonneg ..) (sourceMass_nonneg ..)

lemma mean_power (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hf : Clean F) (hs : Stops n F) (m s : ℕ) (D : Arr K) :
    ‖A (move π (P^m) F s D)‖ ≤
      initialRate P r n F * ((m:ℝ)+1)^2 * rootSize P^m * heightScale K s := by
  have hh : IsUnit (π (P^m)) := by rw [map_pow]; exact hu.pow m
  refine (mean_move hc hh hf hs s D).trans ?_
  calc
    _ ≤ (baseRate P r n * ((m:ℝ)+1)^2 * rootSize P^m) * heightScale K s *
        sourceMass n F := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (rowRate_pow hp hm r n m) (heightScale_pos K s).le)
          (sourceMass_nonneg n F)
    _ = _ := by unfold initialRate; ring

end DSWBlock.Plane

end

end zMeanMove

section zLogGrowth

/-! Norm ratios of powers of a symmetric operator are nondecreasing.
An estimate with a polynomially bounded error suffices to exclude a
ratio larger than the exponential rate of the error. -/
noncomputable section
open Filter Topology
namespace DSWBlock

lemma ratio_growth {a : ℕ → ℝ} {B : ℝ} (hb : 0 < B) (ha : ∀ n, 0 ≤ a n)
    (hc : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) (h : B * a 0 < a 1) (n : ℕ) :
    B * a n < a (n+1) ∧ B^n * a 1 ≤ a (n+1) := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    have hn := lt_of_le_of_lt (mul_nonneg hb.le (ha n)) ih.1
    have he : B * a (n+1) < a (n+2) := by
      by_contra! hx
      have hl := (hc n).trans (mul_le_mul_of_nonneg_left hx (ha n))
      have hu := mul_lt_mul_of_pos_right ih.1 hn
      linarith only [hl,hu]
    refine ⟨he,le_trans ?_ he.le⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hb.le

lemma poly_smaller {B L c : ℝ} (hb : L < B) (hl : 0 < L) (hc : 0 < c)
    (C : ℝ) (k : ℕ) :
    ∃ n : ℕ, C * ((n:ℝ)+2)^k * L^n < c * B^n := by
  have h := hl.trans hb
  let x := L/B
  have hx : 0 < x := div_pos hl h
  have hy : x < 1 := (div_lt_one h).mpr hb
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one k hx.le hy).comp
    (tendsto_add_atTop_nat 2)).const_mul (C/x^2)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  change C/x^2 * (((n+2:ℕ):ℝ)^k * x^(n+2)) < c at hn
  rw [pow_add] at hn
  push_cast at hn
  have he : C/x^2 * (((n:ℝ)+2)^k * (x^n*x^2)) = C*((n:ℝ)+2)^k * x^n := by
    field_simp
  rw [he,show x=L/B by rfl,div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos h _)] at hn
  exact ⟨n,hn⟩

theorem growth_ceiling {a : ℕ → ℝ} {L : ℝ} (hl : 0 < L) (ha : ∀ n, 0 ≤ a n)
    (hc : ∀ n, a (n+1)^2 ≤ a n * a (n+2))
    (C : ℝ) (k : ℕ)
    (he : ∀ n : ℕ, a (n+2) ≤ L * a (n+1) + C * ((n:ℝ)+2)^k * L^n) :
    a 1 ≤ L * a 0 := by
  by_contra! h
  have ha0 : 0 < a 0 := by
    rcases (ha 0).eq_or_lt with e|e
    · have hz := hc 0
      rw [← e,zero_mul] at hz
      rw [← e,mul_zero] at h
      exact ((sq_pos_of_pos h).not_ge hz).elim
    exact e
  have ha1 := lt_trans (mul_pos hl ha0) h
  let B := a 1 / a 0
  obtain ⟨D,hd,hd'⟩ := exists_between ((lt_div_iff₀ ha0).mpr h)
  have hg := ratio_growth (hl.trans hd) ha hc ((lt_div_iff₀ ha0).mp hd')
  obtain ⟨n,hn⟩ := poly_smaller hd hl (mul_pos (sub_pos.mpr hd) ha1) C k
  have hx := mul_le_mul_of_nonneg_left (hg n).2 (sub_nonneg.mpr hd.le)
  linarith only [(hg (n+1)).1,hx,hn,he n]

end DSWBlock

end

end zLogGrowth

section zIterateHecke

/-! Ordinary powers of a prime Hecke correspondence and the positivity
of the successive norm ratios. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R} {n r : ℕ}

def stepN (π : K[X] →+* R) (P : K[X]) (m : ℕ) (F : HeckeFamily K R) :=
  (move π P)^[m] F

section
omit [Fintype R]
variable (π : K[X] →+* R) (P : K[X]) (m : ℕ) (X Y : HeckeFamily K R)

@[simp] lemma step_zero : stepN π P 0 X = X := rfl

lemma step_next : stepN π P (m+1) X = move π P (stepN π P m X) :=
  Function.iterate_succ_apply' _ _ _

lemma step_from : stepN π P (m+1) X = stepN π P m (move π P X) :=
  Function.iterate_succ_apply _ _ _

lemma step_add : stepN π P m (X+Y) = stepN π P m X + stepN π P m Y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [step_next,ih,move_add,step_next,step_next]

lemma step_smul (c : ℝ) : stepN π P m (c • X) = c • stepN π P m X := by
  induction m with
  | zero => rfl
  | succ m ih => rw [step_next,ih,move_smul,step_next]

lemma Stops.step (hs : Stops n F) : Stops (n+m*P.natDegree) (stepN π P m F) := by
  induction m with
  | zero => simpa only [zero_mul,add_zero,step_zero] using hs
  | succ m ih =>
    rw [step_next,Nat.succ_mul,← add_assoc]
    exact ih.move π P

end

lemma Clean.step (hf : Clean F) (hp : IsUnit (π P)) (m : ℕ) : Clean (stepN π P m F) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [step_next]; exact ih.move π hp

omit [Field K] [Fintype K] [CommRing R] [Fintype R] in
lemma Stops.sub {X Y : HeckeFamily K R} (hx : Stops n X) (hy : Stops n Y) : Stops n (X-Y) :=
  fun s hs D => by simp [hx s hs,hy s hs]

omit [CommRing R] in
lemma Stops.norm (hf : Stops n F) {l : ℕ} (hl : n ≤ l) : normN l F = normN n F := by
  rw [normN,normN,hf.pair hl]

omit [CommRing R] in
lemma normN_le_of_le (hl : n ≤ r) (F : HeckeFamily K R) : normN n F ≤ normN r F :=
  Real.sqrt_le_sqrt (pairN_mono hl F)

omit [CommRing R] in
lemma normN_add (n : ℕ) (F G : HeckeFamily K R) :
    normN n (F+G) ≤ normN n F + normN n G := by
  apply le_of_sq_le_sq _ (add_nonneg (normN_pos ..) (normN_pos ..))
  rw [normN_sq,pairN_add,pairN_add_right,pairN_add_right,pairN_comm n G F,
    ← normN_sq,← normN_sq]
  linarith only [pairN_le n F G]

def stepSize (π : K[X] →+* R) (P : K[X]) (n : ℕ) (F : HeckeFamily K R) (m : ℕ) :=
  normN (n+m*P.natDegree) (stepN π P m F)

lemma step_convex (hm : P.Monic) (hu : IsUnit (π P)) (hf : Clean F)
    (hs : Stops n F) (m : ℕ) :
    stepSize π P n F (m+1)^2 ≤ stepSize π P n F m * stepSize π P n F (m+2) := by
  let l := n+(m+2)*P.natDegree
  have hl : n+m*P.natDegree ≤ l := by unfold l; gcongr; omega
  have hh : n+(m+1)*P.natDegree ≤ l := by unfold l; gcongr; omega
  rw [stepSize,stepSize,stepSize,← (hs.step π P (m+1)).norm hh,← (hs.step π P m).norm hl,
    normN_sq]
  have he := move_adj π hm hu (hf.step hu (m+1)) ((hs.step π P m).mono hl)
    ((hs.step π P (m+1)).mono hh)
  rw [← step_next,← step_next] at he
  rw [he]
  exact pairN_le ..

end DSWBlock.Plane

end

end zIterateHecke

section zMeanIterate

/-! Expand ordinary powers against the prime-power correspondence.
The growing support in the height variable is kept explicit. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R} {n r : ℕ}

lemma mixed_mean (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hf : Clean F) (hs : Stops n F) (s : ℕ) (D : Arr K) (m j : ℕ) :
    ‖A (stepN π P m (move π (P^j) F) s D)‖ ≤
      initialRate P r n F * ((m:ℝ)+j+1)^2 * (2*rootSize P)^m * rootSize P^j * heightScale K s := by
  have hb := initialRate_nonneg P r n F
  have hl := rootSize_pos P
  have hx := heightScale_pos K s
  induction m generalizing j with
  | zero =>
    simpa only [step_zero,Nat.cast_zero,zero_add,pow_zero,mul_one] using
      mean_power hc hp hm hu hf hs j s D
  | succ m ih =>
    rw [step_from]
    cases j with
    | zero =>
      rw [pow_zero,move_coprime π hp (fun h => hp.not_isUnit (isUnit_of_dvd_one h)),one_mul]
      have e := ih 1
      rw [pow_one] at e
      apply e.trans
      push_cast
      rw [pow_succ (2*rootSize P) m]
      nlinarith only [show 0 ≤ initialRate P r n F * ((m:ℝ)+1+1)^2 * (2*rootSize P)^m *
        rootSize P * heightScale K s by positivity]
    | succ j =>
      have he := move_power π hp hm hu 1 hf j
      simp only [one_mul,← rootSize_sq P] at he
      rw [he,step_add,step_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,map_add,
        LinearMap.map_smul_of_tower]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply (add_le_add (ih (j+2)) (mul_le_mul_of_nonneg_left (ih j) (sq_nonneg _))).trans
      let b := initialRate P r n F
      let L := rootSize P
      let h := heightScale K s
      calc
        _ ≤ b * ((m:ℝ)+(j+2:ℕ)+1)^2 * (2*L)^m * L^(j+2) * h +
          L^2 * (b * ((m:ℝ)+(j+2:ℕ)+1)^2 * (2*L)^m * L^j * h) := by
            unfold b L h
            gcongr
            omega
        _ = _ := by
          unfold b L h
          push_cast
          rw [pow_succ (2*rootSize P),pow_add (rootSize P) j 2,pow_succ (rootSize P) j]
          ring

lemma step_mean (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hf : Clean F) (hs : Stops n F) (m s : ℕ) (D : Arr K) :
    ‖A (stepN π P (m+1) F s D)‖ ≤
      initialRate P r n F * ((m:ℝ)+2)^2 * (2*rootSize P)^(m+1) * heightScale K s := by
  rw [step_from]
  have e := mixed_mean hc hp hm hu hf hs s D m 1
  rw [pow_one,Nat.cast_one,add_assoc (m:ℝ),one_add_one_eq_two] at e
  apply e.trans
  rw [pow_succ (2*rootSize P) m]
  have hb := initialRate_nonneg P r n F
  have hl := rootSize_pos P
  have hx := heightScale_pos K s
  nlinarith only [show 0 ≤ initialRate P r n F * ((m:ℝ)+2)^2 * (2*rootSize P)^m *
    rootSize P * heightScale K s by positivity]

end DSWBlock.Plane

end

end zMeanIterate

section zWeightedHeight

/-! The volume of a height cancels its natural square-root growth.
A fixed finite set of output heights also permits a crude link count. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R} {B : ℝ}

def AtScale (F : HeckeFamily K R) (B : ℝ) :=
  ∀ s D, ‖F s D‖ ≤ B * heightScale K s

lemma volume_scale (K : Type) [Field K] [Fintype K] (s : ℕ) :
    volume K s * (heightScale K s)^2 ≤ 1 := by
  rw [heightScale_sq,volume,invAut,inv_mul_le_iff₀ (card_autos_pos ..),mul_one]
  exact_mod_cast (show Fintype.card K ^ s ≤ (autos K s 0).card by simpa using card_autos K s 0)

omit [CommRing R] in
lemma AtScale.norm (hf : AtScale F B) (hb : 0 ≤ B) (n : ℕ) :
    normN n F ≤ (n * (Fintype.card (Arr K):ℝ) + 1) * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [normN_sq,pairN_self]
  calc
    _ ≤ ∑ _s ∈ range n, ∑ _D : Arr K, B^2 := by
      refine sum_le_sum fun s _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun D _ => ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf s D) 2)
        (volume_pos K s).le).trans ?_
      rw [mul_pow,mul_left_comm]
      exact mul_le_of_le_one_right (sq_nonneg _) (volume_scale K s)
    _ ≤ _ := by
      simp only [sum_const,card_univ,card_range,nsmul_eq_mul]
      rw [mul_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [show 0 ≤ (n:ℝ) * Fintype.card (Arr K) by positivity]

def rowCount (P : K[X]) (s : ℕ) :=
  ∑ t ∈ range (s+P.natDegree+1),
    volume K t * ((links s t P).card * heightScale K t)

def linkCount (P : K[X]) (r : ℕ) :=
  Real.sqrt (∑ s ∈ range r, volume K s * ∑ _D : Arr K, rowCount P s ^ 2)

lemma linkCount_nonneg (P : K[X]) (r : ℕ) : 0 ≤ linkCount P r := Real.sqrt_nonneg _

lemma AtScale.along (hf : AtScale F B) (hu : IsUnit (π P)) (s t : ℕ) (D : Arr K) :
    ‖Plane.along π P F s t D‖ ≤ (links s t P).card * heightScale K t * B := by
  unfold Plane.along
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _M ∈ links s t P, B * heightScale K t := by
      refine sum_le_sum fun M h => ?_
      rw [op_norm π (by rwa [link_det h])]
      exact hf _ _
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

lemma AtScale.row (hf : AtScale F B) (hu : IsUnit (π P)) (s : ℕ) (D : Arr K) :
    ‖move π P F s D‖ ≤ rowCount P s * B := by
  rw [move,rowCount,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K t),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.along hu s t D) (volume_pos K t).le

lemma AtScale.low (hf : AtScale F B) (hb : 0 ≤ B) (hu : IsUnit (π P)) (r : ℕ) :
    normN r (move π P F) ≤ linkCount P r * B := by
  apply le_of_sq_le_sq _ (mul_nonneg (linkCount_nonneg ..) hb)
  rw [normN_sq,pairN_self,mul_pow,linkCount,Real.sq_sqrt,sum_mul]
  · refine sum_le_sum fun s _ => ?_
    rw [mul_assoc,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (volume_pos K s).le
    exact sum_le_sum fun D _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf.row hu s D) _
  exact sum_nonneg fun s _ =>
    mul_nonneg (volume_pos K s).le (sum_nonneg fun _ _ => sq_nonneg _)

end DSWBlock.Plane

end

end zWeightedHeight

section zLowPart

/-! Split off the part with zero translation mean. For every output
family this part is supported on heights strictly below the cover radius. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P : K[X]} {F G : HeckeFamily K R} {n r : ℕ}

def means (F : HeckeFamily K R) : HeckeFamily K R := fun s D => A (F s D)

def lowPart (F : HeckeFamily K R) := F - means F

def Shifted (π : K[X] →+* R) (F : HeckeFamily K R) :=
  ∀ s D, ∀ x ∈ V K s, T (π x) (F s D) = F s D

def NoMean (F : HeckeFamily K R) := ∀ s D, A (F s D) = 0

omit [Field K] [Fintype K] in
lemma low_join (F : HeckeFamily K R) : lowPart F + means F = F := sub_add_cancel _ _

omit [Field K] [Fintype K] in
lemma low_add (F G : HeckeFamily K R) :
    lowPart (F+G) = lowPart F + lowPart G := by
  funext s D
  simp only [lowPart,means,Pi.sub_apply,Pi.add_apply,map_add]
  abel

omit [Field K] [Fintype K] in
lemma Clean.low (hf : Clean F) : Clean (lowPart F) := by
  intro s D
  exact ⟨(hf s D).1.sub (hf s D).1.A,by simp [lowPart,means]⟩

omit [Field K] [Fintype K] in
lemma low_zero (F : HeckeFamily K R) : NoMean (lowPart F) := by
  intro s D
  simp [lowPart,means]

omit [Fintype R] in
lemma move_shifted (π : K[X] →+* R) (P : K[X]) (F : HeckeFamily K R) :
    Shifted π (move π P F) := by
  intro s D x hx
  simp only [move,along_framed,map_sum,LinearMap.map_smul_of_tower,hecke_fixed π hx]

lemma Shifted.low (hf : Shifted π F) : Shifted π (lowPart F) := by
  intro s D x hx
  simp only [lowPart,means,Pi.sub_apply,map_sub,hf s D x hx,TA]

lemma low_support (hc : Covers π r) (P : K[X]) (F : HeckeFamily K R) :
    Stops r (lowPart (move π P F)) := by
  intro s hs D
  simp only [lowPart,means,Pi.sub_apply,move_fixed hc hs,sub_self]

lemma low_contract (n : ℕ) (F : HeckeFamily K R) : normN n (lowPart F) ≤ normN n F := by
  unfold normN
  rw [pairN_self,pairN_self]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun D _ => ?_) (volume_pos K s).le
  have he : ⟪A (F s D),F s D-A (F s D)⟫_ℂ = 0 := by
    rw [A_inner,map_sub,AA,sub_self,inner_zero_right]
  have ht := orth_sq he
  rw [add_sub_cancel] at ht
  change ‖F s D - A (F s D)‖^2 ≤ _
  linarith only [ht,sq_nonneg ‖A (F s D)‖]

def LowTest (π : K[X] →+* R) (P : K[X]) (r : ℕ) : Prop :=
  ∀ F : HeckeFamily K R, Clean F → Shifted π F → Stops r F → NoMean F →
    normN r (lowPart (move π P F)) ≤ 2 * rootSize P * normN r F

lemma LowTest.project (ht : LowTest π P r) (hf : Clean F) (he : Shifted π F)
    (hs : Stops r (lowPart F)) :
    normN r (lowPart (move π P F)) ≤ 2 * rootSize P * normN r F +
      normN r (move π P (means F)) := by
  have hx := ht (lowPart F) hf.low he.low hs (low_zero F)
  have hb := low_contract r F
  have hi := rootSize_pos P
  conv_lhs => rw [← low_join F,move_add,low_add]
  refine (normN_add ..).trans (add_le_add ?_ (low_contract ..))
  exact hx.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end DSWBlock.Plane

end

end zLowPart

section zStepError

/-! Bound the error in passing from the compact test to the full
prime operator. The constants may depend on the starting vector,
prime and level, and are independent of the exponent. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P : K[X]} {F : HeckeFamily K R} {n r : ℕ}

lemma scaled_mean (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    AtScale (means (stepN π P (m+1) F))
      (initialRate P r n F * ((m:ℝ)+2)^2 * (2*rootSize P)^(m+1)) :=
  step_mean hc hp hm hu hf hs m

lemma low_le (hc : Covers π r) (P : K[X]) (F : HeckeFamily K R) (m : ℕ) :
    normN m (lowPart (move π P F)) ≤ normN r (lowPart (move π P F)) := by
  rcases le_total m r with h|h
  · exact normN_le_of_le h _
  exact ((low_support hc P F).norm h).le

lemma step_error (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (ht : LowTest π P r) (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    stepSize π P n F (m+2) ≤ 2*rootSize P * stepSize π P n F (m+1) +
      (linkCount P r * (initialRate P r n F * ((m:ℝ)+2)^2 * (2*rootSize P)^(m+1)) +
       (((n+(m+2)*P.natDegree:ℕ):ℝ) * Fintype.card (Arr K) + 1) *
        (initialRate P r n F * (((m+1:ℕ):ℝ)+2)^2 * (2*rootSize P)^(m+2))) := by
  let X := stepN π P (m+1) F
  let s := n+(m+1)*P.natDegree
  let t := n+(m+2)*P.natDegree
  have hx : Clean X := hf.step hu _
  have hy : Shifted π X := by unfold X; rw [step_next]; exact move_shifted π P (stepN π P m F)
  have hz : Stops r (lowPart X) := by unfold X; rw [step_next]; exact low_support hc _ _
  have hi : Stops s X := hs.step π P _
  have hl : normN r X ≤ normN s X := by
    rcases le_total r s with h|h
    · exact normN_le_of_le h X
    exact (hi.norm h).le
  have hq := rootSize_pos P
  have hb := initialRate_nonneg P r n F
  have ht₁ := (scaled_mean hc hp hm hu hf hs m).low (by positivity) hu r
  have ht₂ := (scaled_mean hc hp hm hu hf hs (m+1)).norm (by positivity) t
  change normN t (stepN π P (m+2) F) ≤ _
  conv_lhs => rw [← low_join (stepN π P (m+2) F)]
  rw [← add_assoc]
  refine (normN_add ..).trans (add_le_add ?_ ht₂)
  rw [step_next]
  exact (low_le hc P X t).trans ((ht.project hx hy hz).trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (by positivity)) ht₁))

lemma step_poly {a b c d p L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p) (hl : 0 < L)
    (m : ℕ) :
    a * (b * ((m:ℝ)+2)^2 * L^(m+1)) +
      ((c+((m:ℝ)+2)*p)*d+1) * (b * ((m:ℝ)+1+2)^2 * L^(m+2)) ≤
      (a*b*L + 4*((c+p)*d+1)*b*L^2) * ((m:ℝ)+2)^3 * L^m := by
  have he : (c+((m:ℝ)+2)*p)*d+1 ≤ ((c+p)*d+1)*((m:ℝ)+2) := by
    have hx : 0 ≤ c*d*(m:ℝ) := by positivity
    nlinarith [mul_nonneg hc hd]
  calc
    _ ≤ a * (b * ((m:ℝ)+2)^2 * L^(m+1)) * ((m:ℝ)+2) +
       (((c+p)*d+1)*((m:ℝ)+2)) * (b * (2*((m:ℝ)+2))^2 * L^(m+2)) := by
          refine add_le_add (le_mul_of_one_le_right (by positivity) (by linarith)) ?_
          gcongr
          linarith
    _ = _ := by rw [pow_add L m 2,pow_succ L m]; ring

end DSWBlock.Plane

end

end zStepError

section zLowTest

/-! Exact finite criterion for the prime bound. Both input and output
have heights below r, independently of the degree of the prime. -/
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {P Q : K[X]} {r : ℕ}

namespace Plane
theorem LowTest.prime (ht : LowTest π P r) (hc : Covers π r)
    (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) : PrimeBound π P := by
  intro n F hf hs
  have hl := rootSize_pos P
  let L := 2*rootSize P
  let b := initialRate P r n F
  let c := (Fintype.card (Arr K):ℝ)
  let C := linkCount P r * b * L + 4 * (((n:ℝ)+P.natDegree)*c+1)*b*L^2
  have hh : 0 < L := by unfold L; positivity
  have hx : stepSize π P n F 1 ≤ L * stepSize π P n F 0 := by
    refine growth_ceiling (a:=stepSize π P n F) hh (fun m => normN_pos (n+m*P.natDegree) (stepN π P m F)) (step_convex hm hu hf hs) C 3 ?_
    intro m
    refine (step_error hc hp hm hu ht hf hs m).trans (add_le_add le_rfl ?_)
    push_cast
    exact step_poly (linkCount_nonneg P r) (initialRate_nonneg P r n F)
      (Nat.cast_nonneg n) (Nat.cast_nonneg (Fintype.card (Arr K)))
      (Nat.cast_nonneg P.natDegree) hh m
  simp only [stepSize,step_next,step_zero,one_mul,zero_mul,add_zero] at hx
  exact (normN_le_of_le (Nat.le_add_right n P.natDegree) _).trans hx

lemma PrimeBound.low (hp : PrimeBound π P) (r : ℕ) : LowTest π P r := by
  intro F hf _ hs _
  exact (low_contract ..).trans (hp r F hf hs)

theorem low_iff (hc : Covers π r) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) : LowTest π P r ↔ PrimeBound π P :=
  ⟨fun h => h.prime hc hp hm hu,fun h => h.low r⟩

end Plane

def LowPrimes (Q : K[X]) : Prop :=
  ∀ [Fintype (AdjoinRoot Q)], ∀ P : K[X], Irreducible P → P.Monic → IsCoprime Q P →
    Plane.LowTest (mk Q) P Q.natDegree

lemma low_primes_iff (hQ : Q ≠ 0) : LowPrimes Q ↔ AllPrimes Q := by
  constructor
  · intro h _ P hp hm hc
    exact (h P hp hm hc).prime (cover_mk hQ) hp hm (Plane.unit_mk hc)
  intro h _ P hp hm hc
  exact (h P hp hm hc).low _

theorem target_of_low {ψ : K → ℂ} (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hg : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → LevelGap Q)
    (hf : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → LowPrimes Q) : Target ψ :=
  target_of_primes hψ ho hg (fun Q hm hn => (low_primes_iff hm.ne_zero).mp (hf Q hm hn))

end DSWBlock

end

end zLowTest

section zProjectivePlane

/-! Counting norms of homogeneous functions in the two projective charts. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
open Lin
variable {K R : Type} [Field K] [CommRing R]

lemma Regular.proj_eq {F : Vec K} (h : Regular F) {v : K × K} (hv : v ≠ 0) :
    F v=F (column (proj v)) := by
  obtain ⟨u,hu⟩ := normalize hv
  rw [← hu,proj_rescale,proj_column]
  exact h.scale u _ _

variable [Fintype K]

lemma Regular.proj_norm {F : Vec K} (h : Regular F) :
    ‖F‖^2 = (Fintype.card Kˣ:ℝ) * ∑ p, ‖F (column p)‖^2 := by
  have hd (x : K) (u : Kˣ) : F (x,u) = F (column (some (x/u))) := by
    rw [h.proj_eq (v:=(x,u)) (by simp [Prod.mk_eq_zero]),proj]
    simp
  have he (u : Kˣ) : (∑ x : K, ‖F (x,u)‖^2)=∑ y : K, ‖F (column (some y))‖^2 := by
    simp only [hd]
    exact Equiv.sum_comp (Equiv.divRight₀ (u:K) u.ne_zero) (fun x => ‖F (column (some x))‖^2)
  have hf (u : Kˣ) : F (u,0)=F (column none) := by
    rw [h.proj_eq (v:=(u,0)) (by simp [Prod.mk_eq_zero]),proj]
    simp
  have h₀ : F (0,0)=0 := h.vanish _ _ (by simp)
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_comm,Lin.units_sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  rw [Lin.units_sum (fun x => ‖F (x,0)‖^2),Fintype.sum_option]
  simp [hf,h₀,mul_add,add_comm]

def values (e : (K × K) ≃+* R) (F : Vec R) (p r : Lin.Pt K) :=
  Plane.changeRing e F (xy (column p) (column r))

lemma Regular.values_norm [Fintype R] (e : (K × K) ≃+* R) {F : Vec R} (h : Regular F) :
    ‖F‖^2=(Fintype.card Kˣ:ℝ)^2 * (∑ p, ∑ r, ‖values e F p r‖^2) := by
  have hk := h.changeRing e
  rw [← norm_changeRing e F,norm_left]
  simp only [(hk.left _).proj_norm,← mul_sum]
  rw [sum_comm]
  have hh (p : Lin.Pt K) :
      (∑ b, ‖Plane.left (Plane.changeRing e F) b (column p)‖^2)=
        (Fintype.card Kˣ:ℝ) * ∑ r, ‖values e F p r‖^2 := by
    have hx := (hk.right (column p)).proj_norm
    rw [EuclideanSpace.norm_sq_eq] at hx
    exact hx
  simp only [hh,← mul_sum]
  rw [sq,mul_assoc]

omit [Fintype K] in
lemma Regular.values_proj (e : (K × K) ≃+* R) {F : Vec R} (h : Regular F)
    {v w : K × K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Plane.changeRing e F (xy v w)=values e F (proj v) (proj w) :=
  ((h.changeRing e).left w |>.proj_eq hv).trans ((h.changeRing e).right _ |>.proj_eq hw)

end DSWBlock.Plane

end

end zProjectivePlane
