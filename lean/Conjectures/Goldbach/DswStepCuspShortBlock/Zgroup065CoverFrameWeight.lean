import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup064CoverTwistFrame
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup037Ranges
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoverFrameWeight

/-! Total frame weight at height zero and at positive heights. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

def frameWeight (K : Type) [Field K] [Fintype K] (s : ℕ) : ℝ :=
  volume K s * Fintype.card (SL K)

lemma frameWeight_pos (K : Type) [Field K] [Fintype K] (s : ℕ) : 0 < frameWeight K s :=
  mul_pos (volume_pos ..) (by positivity)

lemma frameWeight_zero (K : Type) [Field K] [Fintype K] : frameWeight K 0=1 := by
  have h : ((autos K 0 0).card:ℝ) = Fintype.card (SL K) := by
    rw [autos_sum,Nat.cast_sum]
    simp [unit_frame (mat_det _)]
  rw [frameWeight,volume,invAut]
  dsimp only
  rw [h,inv_mul_cancel₀ (by positivity)]

lemma autos_positive (K : Type) [Field K] [Fintype K] (hs : 0 < s) :
    ((autos K s 0).card:ℝ)=((borel K).card:ℝ)*(Fintype.card K:ℝ)^s := by
  rw [autos_sum,Nat.cast_sum]
  simp only [unit_frame (mat_det _),hs.ne',false_or]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma frameWeight_scale (K : Type) [Field K] [Fintype K] (hs : 0 < s) :
    frameWeight K s * (Fintype.card K:ℝ)^s=(Fintype.card K:ℝ)+1 := by
  rw [frameWeight,volume,invAut]
  dsimp only
  apply mul_left_cancel₀ (card_autos_pos K s 0).ne'
  rw [mul_assoc _ _ ((Fintype.card K:ℝ)^s),mul_inv_cancel_left₀ (card_autos_pos K s 0).ne',autos_positive K hs,borel_index K]
  push_cast
  ring

lemma frameWeight_bound (K : Type) [Field K] [Fintype K] (s : ℕ) :
    frameWeight K s * (Fintype.card K:ℝ)^s ≤ (Fintype.card K:ℝ)+1 := by
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · rw [frameWeight_zero,pow_zero,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  exact (frameWeight_scale K hs).le

end DSWBlock.Cover

end

end zCoverFrameWeight

section zCoverWeightSum

/-! Two exact finite sums of height weights, in a form without denominators. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

def mainSeries (a : ℝ) (m : ℕ) := ∑ i ∈ range m, 2*a^(m-i)

lemma mainSeries_succ (a : ℝ) (m : ℕ) :
    mainSeries a (m+1) = mainSeries a m * a + 2*a := by
  rw [mainSeries,mainSeries,sum_range_succ,sum_mul,show m+1-m=1 by omega,pow_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show m+1-i=m-i+1 by omega,pow_succ,mul_assoc]

lemma full_mass (K : Type) [Field K] [Fintype K] (hk : 0 < k) :
    let q := (Fintype.card K:ℝ)
    (∑ s ∈ range k, frameWeight K s) * q^k = mainSeries q k - q := by
  intro q
  induction k, hk using Nat.le_induction with
  | base => simp [mainSeries,frameWeight_zero];ring
  | succ k hk ih =>
    have hw : frameWeight K k * q^k=q+1 := frameWeight_scale K hk
    rw [sum_range_succ,pow_succ,← mul_assoc,add_mul,ih,hw,mainSeries_succ]
    ring

lemma diff_mass (K : Type) [Field K] [Fintype K] (hk : 0 < k) :
    let q := (Fintype.card K:ℝ)
    (∑ s ∈ range k, frameWeight K s) * (q^k-q^(k-1)) = 2*q^k - (q+1) := by
  intro q
  induction k, hk using Nat.le_induction with
  | base => simp [frameWeight_zero];ring
  | succ k hk ih =>
    have hw : frameWeight K k * q^k=q+1 := frameWeight_scale K hk
    have hp : q^(k-1)*q=q^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [sum_range_succ,Nat.add_sub_cancel,pow_succ,add_mul,
      show q^k*q-q^k=(q^k-q^(k-1))*q by rw [sub_mul,hp],← mul_assoc,ih,
      sub_mul (q^k) (q^(k-1)),hp,mul_sub,← mul_assoc (frameWeight K k),hw]
    ring

end DSWBlock.Cover

end

end zCoverWeightSum

section zCoverBulk

/-! Away from the short-column boundary, summing over heights leaves an exact two-term expression. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma weightCol_full (h : s+t ≤ n) (D : Arr K) :
    weightCol (s+n) n (s+t) D =
      (Fintype.card K:ℝ)^n * (Fintype.card K:ℝ)^(n-t) := by
  rw [weightCol,cols_exact (by omega) h,Nat.cast_pow,← pow_add,← pow_add]
  congr 1
  omega

lemma weightPrim_full (h : s+t < n) (hn : D.a≠0 ∨ D.c≠0) :
    weightPrim (s+n) n (s+t) D =
      (Fintype.card K:ℝ)^n * ((Fintype.card K:ℝ)^(n-t) - (Fintype.card K:ℝ)^(n-t-1)) := by
  rw [weightPrim_eq (by omega) hn,weightCol_full h.le,add_assoc,
    weightCol_full (show s+(t+1)≤n by omega),Nat.sub_add_eq,mul_sub]

lemma content_main (h : t < n) (hn : D.a≠0 ∨ D.c≠0) (r : ℕ) :
    let q := (Fintype.card K:ℝ)
    q^n*(2*q^(n-t)-(q+1)) ≤
      ∑ s ∈ range (r+n), frameWeight K s * weightPrim (s+n) n (s+t) D := by
  intro q
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun s => frameWeight K s * weightPrim (s+n) n (s+t) D) (range_mono (show n-t ≤ r+n by omega))
    (fun s _ _ => mul_nonneg (frameWeight_pos K s).le (weightPrim_nonneg ..)))
  apply le_of_eq
  rw [← diff_mass K (show 0<n-t by omega),sum_mul,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.mp hs
  rw [weightPrim_full (by omega) hn]
  exact mul_left_comm _ _ _

end DSWBlock.Cover

end

end zCoverBulk

section zCoverPlainLower

/-! A lower bound for the unmarked term before constant extension. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma ordinary_content (hp : Irreducible P) (hm : P.Monic) (r m : ℕ) :
    totalPlain (RingHom.id K) P r m =
      ∑ i ∈ range (2*m+1), ∑ s ∈ range (r+m*P.natDegree),
        frameWeight K s * weightPrim (s+m*P.natDegree) (m*P.natDegree)
          (s+i*P.natDegree) (1:Arr K) := by
  rw [totalPlain,sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [unmarked,oneFrame,offset_id,framed_prime hp hm Arr.det_one,
    sum_const,card_univ,nsmul_eq_mul,frameWeight,← mul_sum,mul_assoc]

lemma plain_lower (hp : Irreducible P) (hm : P.Monic) (r m : ℕ) :
    let q := (Fintype.card K:ℝ)
    let a := q^P.natDegree
    a^m * (mainSeries a m - m*(q+1)) ≤ totalPlain (RingHom.id K) P r m := by
  intro q a
  have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  rw [ordinary_content hp hm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show m ≤ 2*m+1 by omega)) (fun i _ _ => sum_nonneg
      (fun s _ => mul_nonneg (frameWeight_pos K s).le (weightPrim_nonneg ..))))
  rw [mainSeries,← nsmul_eq_mul,← card_range m,← sum_const,card_range,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have he (j : ℕ) : a^j=q^(j*P.natDegree) := by rw [show a=q^P.natDegree from rfl,← pow_mul,mul_comm P.natDegree]
  rw [he,he,Nat.sub_mul]
  exact content_main (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hd)
    (frame_left Arr.det_one) r

end DSWBlock.Cover

end

end zCoverPlainLower

section zCoverPlainUpper

/-! A matching upper bound at a linear prime, for an arbitrary coefficient action. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma unmarked_linear (θ : K →+* K) (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (m s : ℕ) :
    unmarked θ (P^(2*m)) s m ≤
      frameWeight K s * (Fintype.card K:ℝ)^(m+max m s) := by
  rw [unmarked,frameWeight,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun g _ => linear_upper P hp hm hd (offset_det θ g) s m) (volume_pos K s).le

lemma plain_upper (θ : K →+* K) (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (hu : 0 < m) (r : ℕ) :
    let q := (Fintype.card K:ℝ)
    totalPlain θ P r m ≤ q^m * (mainSeries q m + r*(q+1)) := by
  intro q
  rw [totalPlain,hd,mul_one,Nat.add_comm r m,sum_range_add,mul_add]
  apply add_le_add
  · calc
      _ ≤ ∑ s ∈ range m, frameWeight K s * q^(m+m) := by
        apply sum_le_sum
        intro s hs
        simpa only [max_eq_left (mem_range.mp hs).le] using unmarked_linear θ hp hm hd m s
      _ = q^m*(mainSeries q m - q) := by
        rw [← sum_mul,pow_add,← mul_assoc,full_mass K hu,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  calc
    _ ≤ ∑ _i ∈ range r, q^m*(q+1) := by
      refine sum_le_sum fun i _ => (unmarked_linear θ hp hm hd m (m+i)).trans_eq ?_
      rw [max_eq_right (Nat.le_add_right m i),pow_add,mul_left_comm,frameWeight_scale K (by omega)]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

end DSWBlock.Cover

end

end zCoverPlainUpper

section zCoverPlainCost

/-! The unmarked terms differ by at most a linear factor times the square-root scale. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {E : Type} [Field E] [Fintype E] {J : E[X]}

def plainCost (P : K[X]) (r m : ℕ) : ℝ :=
  let q := (Fintype.card K:ℝ)
  rootSize P^(2*m)*(r*(q^P.natDegree+1)+m*(q+1))

lemma plain_compare (θ : E →+* E) (hp : Irreducible P) (hm : P.Monic)
    (hj : Irreducible J) (hJ : J.Monic) (hd : J.natDegree=1)
    (he : Fintype.card E=Fintype.card K^P.natDegree) (hu : 0 < m) (r : ℕ) :
    totalPlain θ J r m - totalPlain (RingHom.id K) P r m ≤ plainCost P r m := by
  have ha := plain_upper θ hj hJ hd hu r
  have hb := plain_lower hp hm r m
  dsimp only at ha hb
  rw [he,Nat.cast_pow] at ha
  refine (sub_le_sub ha hb).trans_eq ?_
  rw [plainCost,pow_mul,rootSize_sq]
  ring

lemma plain_rate (P : K[X]) (r : ℕ) : UpperRate (rootSize P) (plainCost P r) := by
  let q := (Fintype.card K:ℝ)
  let b := (r:ℝ)*(q^P.natDegree+1)
  have hb : 0 ≤ b := by unfold b q;positivity
  have hq : 0 ≤ q := by unfold q;positivity
  apply slow_rate (rootSize_pos P) (C:=b+(q+1)) (by positivity)
  intro m
  rw [mul_comm _ (rootSize P^(2*m)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rootSize_pos P).le _)
  change b + (m:ℝ)*(q+1) ≤ _ * (b+(q+1))
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hb, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hq]

end DSWBlock.Cover

end

end zCoverPlainCost

section zCoverPowerDiv

/-! A polynomial-in-the-exponent bound for monic divisors over arbitrary ambient fields. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

omit [Fintype K] in
lemma monic_power_divisors (hf : f.Monic) (n : ℕ) :
    ∃ S : Finset K[X], S.card ≤ (n+1)^f.natDegree ∧
      ∀ g : K[X], g.Monic → g ∣ f^n → g ∈ S := by
  induction f using WellFounded.induction (measure (fun f : K[X] => f.natDegree)).wf with
  | h f ih =>
    by_cases hu : IsUnit f
    · refine ⟨{1},by rw [card_singleton];exact Nat.one_le_pow _ _ (by omega),?_⟩
      intro g hg hd
      have hy := isUnit_of_dvd_unit hd (hu.pow n)
      exact mem_singleton.mpr (eq_one_of_monic_natDegree_zero hg (natDegree_eq_zero_of_isUnit hy))
    obtain ⟨p,hp,hv⟩ := WfDvdMonoid.exists_irreducible_factor hu hf.ne_zero
    let P := dswRoot_normalize p
    have hm : P.Monic := monic_normalize hp.ne_zero
    have hr : Irreducible P := irreducible_normalize_iff.mpr hp
    obtain ⟨h,he⟩ := show P ∣ f from normalize_dvd_iff.mpr hv
    have hh : h.Monic := Monic.of_mul_monic_left hm (he ▸ hf)
    have hd : f.natDegree=P.natDegree+h.natDegree := by
      rw [he,natDegree_mul hm.ne_zero hh.ne_zero]
    have hp' := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hr)
    obtain ⟨S,hs,hS⟩ := ih h (show h.natDegree<f.natDegree by omega) hh
    refine ⟨((range (n+1) ×ˢ S).image (fun x => P^x.1*x.2)),card_image_le.trans ?_,?_⟩
    · rw [card_product,card_range]
      refine (Nat.mul_le_mul_left _ hs).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    intro g hg hg'
    rw [he,mul_pow] at hg'
    let b := common (P^n) g
    have hb : b.Monic := common_monic _ hg.ne_zero
    obtain ⟨j,hj,ha⟩ := (dvd_prime_pow hr.prime n).mp (common_dvd_left (P^n) g)
    have hb' : b=P^j := eq_of_monic_of_associated hb (hm.pow j) ha
    have hc : b*(g/b)=g := EuclideanDomain.mul_div_cancel' hb.ne_zero (common_dvd_right _ _)
    have hq : (g/b).Monic := Monic.of_mul_monic_left hb (by rwa [hc])
    exact mem_image.mpr ⟨(j,g/b),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
      hS _ hq (reduced_period hg.ne_zero hg')⟩,by simpa only [← hb'] using hc⟩

end DSWBlock.Cover

end

end zCoverPowerDiv

section zCoverSquareCode

/-! A square discriminant forces the full trace to be the sum of complementary monic divisors. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {F : Type} [Field F] {ι : K →+* F} {A : Arr K[X]}

omit [Fintype K] in
lemma square_code (ho : (2:K) ≠ 0) (ha : Bound s s n A) (ht : tip s s n A=1)
    (hn : 0<n) (hd : A.det=H) (he : ¬Eligible ι H A) :
    ∃ L : F[X], L.Monic ∧ L ∣ H.map ι ∧ (tr A).map ι=L+H.map ι/L := by
  obtain ⟨Z,hz⟩ := not_not.mp he
  have hdeg := disc_degree ho ha ht hn hd
  have hZ : Z.natDegree < n := by
    have he' : (discr H (halfTrace A)).natDegree=(Z^2).natDegree := by
      rw [← natDegree_map (f:=ι),hz,sq]
    rw [natDegree_pow] at he'
    omega
  obtain ⟨hm,hf⟩ := half_degree ho ha ht
  let b := (halfTrace A).map ι
  have hb : b.natDegree=n := by rw [show b=(halfTrace A).map ι from rfl,natDegree_map,hf]
  have hu : (b+Z).Monic := (hm.map ι).add_of_left (degree_lt_degree (hb.symm ▸ hZ))
  have hq : H.map ι=(b+Z)*(b-Z) := by
    rw [discr_map,discr] at hz
    change b^2-H.map ι=Z*Z at hz
    linear_combination -hz
  refine ⟨b+Z,hu,⟨b-Z,hq⟩,?_⟩
  have hi : H.map ι/(b+Z)=b-Z := mul_left_cancel₀ hu.ne_zero
    ((EuclideanDomain.mul_div_cancel' hu.ne_zero (show b+Z ∣ H.map ι from ⟨_,hq⟩)).trans hq)
  rw [hi,← twice_half ho,Polynomial.map_mul, show (2:K[X]).map ι=2 from map_ofNat (extPoly ι) 2]
  change 2*b=_
  ring

end DSWBlock.Cover

end

end zCoverSquareCode

section zCoverFewTraces

/-! Uniform polynomial cardinality bound for the exceptional traces, independent of the chosen overfield. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {F : Type} [Field F] {ι : K →+* F} {A : Arr K[X]}

lemma packet_data (h : A ∈ finitePacket P s m) :
    A.det=P^(2*m) ∧ Bound s s (m*P.natDegree) A ∧ tip s s (m*P.natDegree) A=1 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  obtain ⟨hd,ht⟩ := mem_bases.mp ha
  exact ⟨hd,ht.toShape,hb⟩

def outliers (ι : K →+* F) (P : K[X]) (s m : ℕ) :=
  (finitePacket P s m).filter fun A => ¬Eligible ι (P^(2*m)) A

lemma few_traces (ι : K →+* F) (ho : (2:K) ≠ 0) (hp : P.Monic)
    (hm : 0 < m*P.natDegree) (s : ℕ) :
    ((outliers ι P s m).image tr).card ≤ (2*m+1)^P.natDegree := by
  obtain ⟨S,hs,hS⟩ := monic_power_divisors (hp.map ι) (2*m)
  rw [natDegree_map] at hs
  let f := fun L => L+(P.map ι)^(2*m)/L
  refine le_trans ?_ ((card_image_le (s:=S) (f:=f)).trans hs)
  apply card_le_card_of_injOn (fun t => t.map ι) _ (Polynomial.map_injective ι ι.injective).injOn
  intro t ht
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
  obtain ⟨hv,he⟩ := mem_filter.mp hA
  obtain ⟨hd,hb,hg⟩ := packet_data hv
  obtain ⟨L,hl,hv,ht⟩ := square_code ho hb hg hm hd he
  rw [Polynomial.map_pow] at hv ht
  exact mem_image.mpr ⟨L,hS L hl hv,ht.symm⟩

end DSWBlock.Cover

end

end zCoverFewTraces

section zShiftMean

/-! Mean square for arbitrary translates of the multiplier, without degree,
coprimality, parity or cancellation assumptions on the translate. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q m : K[X]} {i j r d n : ℕ} {U : ℝ}

def DivisorCap (K : Type) [Field K] [Fintype K] (d : ℕ) (U : ℝ) : Prop :=
  ∀ a : K[X], a ≠ 0 → a.natDegree ≤ d → ((divs a).card : ℝ) ≤ U

lemma row_average (hψ : Good ψ) (hQ : Q.Monic) (hj : j ≤ d)
    (hn : n = d+(d-Q.natDegree)) (hm : m ≠ 0) (hd : m.natDegree ≤ d)
    (hU : DivisorCap K d U) (H : K[X]) (f : K[X] → ℂ) :
    (∑ Z ∈ V K n, ‖block ψ Q (H+Z) j d f m‖^2) ≤
      U*((Fintype.card K : ℝ)^(n+d)*mass (V K j) f)*∑ c ∈ mods Q d, weight c m := by
  apply (group_mass hψ hQ hj hn hm H f).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨⟨hc,he⟩,_⟩ := mem_mods.mp hc
  rw [mul_assoc U]
  apply mul_le_mul (hU _ hm hd) _ (mass_nonneg _ _)
    ((Nat.cast_nonneg _).trans (hU _ hm hd))
  rw [← he]
  exact tone_bound hψ hc.ne_zero (by omega) (by omega) H m f

lemma weight_block (hQ : Q.Monic) (hr : Q.natDegree = r) (hd : r ≤ d)
    (hU : DivisorCap K d U) (i : ℕ) :
    (∑ m ∈ (V K i).erase 0, ∑ c ∈ mods Q d, weight c m) ≤
      (Fintype.card K : ℝ)^(d-r)*(U*(Fintype.card K : ℝ)^i) := by
  rw [sum_comm,← Nat.cast_pow,← card_mods hQ hr hd,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c hc => ?_
  obtain ⟨⟨hc,he⟩,_⟩ := mem_mods.mp hc
  exact (weight_mean (Finset.Subset.refl _) hc.ne_zero).trans
    (mul_le_mul_of_nonneg_right (hU _ hc.ne_zero he.le) (by positivity))

lemma block_average (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hi : i ≤ d) (hj : j ≤ d) (hd : r ≤ d) (hn : n = d+(d-r))
    (hU : DivisorCap K d U) (H : K[X]) (f : K[X] → ℂ) :
    (∑ Z ∈ V K n, mass ((V K i).erase 0) (block ψ Q (H+Z) j d f)) ≤
      U^2*(Fintype.card K : ℝ)^(n+d+(d-r)+i)*mass (V K j) f := by
  have hu := (Nat.cast_nonneg _).trans (hU 1 one_ne_zero (by simp))
  have hf := mass_nonneg (V K j) f
  unfold mass
  rw [sum_comm]
  have hw := mul_le_mul_of_nonneg_left (weight_block hQ hr hd hU i)
    (show 0 ≤ U*((Fintype.card K : ℝ)^(n+d)*mass (V K j) f) by positivity)
  apply le_trans _ (hw.trans (le_of_eq ?_))
  · rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hz,hdeg⟩ := ne_zero_short hm
    exact row_average hψ hQ hj (by rw [hr,hn]) hz (hdeg.le.trans hi) hU H f
  · rw [pow_add _ (n+d+(d-r)),pow_add _ (n+d)]
    unfold mass
    ring

lemma divisor_cap (hodd : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ d, DivisorCap K d
      (A * (Fintype.card K : ℝ)^(ε*(d : ℝ))) := by
  obtain ⟨A,hA,h⟩ := budget hodd hε
  refine ⟨A,hA, fun d a ha hd => (h a ha).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fintype.one_lt_card (α := K)).le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hε.le

end DSWBlock

end

end zShiftMean

section zCoverTraceTypes

/-! Degree, diagonal and off-diagonal information for a return with prescribed trace. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {A B : Arr K[X]}

def Exact (H y : K[X]) (s n : ℕ) (A : Arr K[X]) :=
  A.det=H ∧ Bound s s n A ∧ tip s s n A=1 ∧ tr A=y

variable {y : K[X]}

omit [Fintype K] in
lemma Exact.diag (h : Exact H y s n A) :
    A.a.Monic ∧ A.a.natDegree=n ∧ A.d=y-A.a := by
  obtain ⟨ha,_,hc,_⟩ := diagonal_top h.2.1 h.2.2.1
  have ht := h.2.2.2
  rw [tr] at ht
  exact ⟨by rw [Monic,leadingCoeff,ha,hc],ha,by rw [← ht,add_sub_cancel_left]⟩

omit [Fintype K] in
lemma Exact.product (h : Exact H y s n A) :
    A.b*A.c=A.a*(y-A.a)-H := by
  have hd := h.1
  rw [Arr.det,h.diag.2.2] at hd
  linear_combination -hd

omit [Fintype K] in
lemma Exact.degree (h : Exact H y s n A) : (A.b*A.c).natDegree ≤ 2*n := by
  have hv := h.2.1.b.times h.2.1.c
  rcases hv with he|he
  · rw [he,natDegree_zero]
    exact Nat.zero_le _
  omega

lemma Exact.small (h : Exact H y s n A) :
    A.b ∈ V K (s+n+1) ∧ A.c ∈ V K (s+n+1) :=
  ⟨h.2.1.b.mem,V_subset (show n+1 ≤ s+n+1 by omega) h.2.1.c.mem⟩

omit [Fintype K] in
lemma Exact.ext (h : Exact H y s n A) (k : Exact H y s n B)
    (ha : A.a=B.a) (hb : A.b=B.b) (hc : A.c=B.c) : A=B :=
  Arr.ext ha hb hc (by rw [h.diag.2.2,k.diag.2.2,ha])

end DSWBlock.Cover

end

end zCoverTraceTypes

section zCoverTriCount

/-! For fixed trace the triangular returns have only one free off-diagonal polynomial. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {S : Finset (Arr K[X])} {y : K[X]} {Y : ℝ}

def triKey (A : Arr K[X]) : Bool × K[X] :=
  if A.b=0 then (true,A.c) else (false,A.b)

omit [Fintype K] in
lemma triKey_inj {A B : Arr K[X]} (hz : A.b*A.c=0) (hw : B.b*B.c=0)
    (he : triKey A=triKey B) : A.b=B.b ∧ A.c=B.c := by
  by_cases ha : A.b=0 <;> by_cases hb : B.b=0 <;> simp [triKey,ha,hb] at he
  · exact ⟨ha.trans hb.symm,he⟩
  exact ⟨he,((mul_eq_zero.mp hz).resolve_left ha).trans ((mul_eq_zero.mp hw).resolve_left hb).symm⟩

lemma triangle_count (he : ∀ A ∈ S, Exact H y s n A) (hz : ∀ A ∈ S, A.b*A.c=0)
    (hh : H≠0) (hd : H.natDegree=2*n) (hu : DivisorCap K (2*n) Y) :
    (S.card:ℝ) ≤ 2*(Fintype.card K:ℝ)^(s+n+1)*Y := by
  have ht : S.card ≤ ((divs H) ×ˢ ((univ : Finset Bool) ×ˢ V K (s+n+1))).card := by
    apply card_le_card_of_injOn (fun A => (A.a,triKey A))
    · intro A h
      have e := he A h
      have ha := e.1
      rw [Arr.det,hz A h,sub_zero] at ha
      refine mem_product.mpr ⟨(divs_mem hh).mpr ⟨e.diag.1,A.d,ha.symm⟩,?_⟩
      dsimp only [triKey]
      split
      · exact mem_product.mpr ⟨mem_univ _,e.small.2⟩
      exact mem_product.mpr ⟨mem_univ _,e.small.1⟩
    intro A ha B hb h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃,h₄⟩ := triKey_inj (hz A ha) (hz B hb) h₂
    exact (he A ha).ext (he B hb) h₁ h₃ h₄
  rw [card_product,card_product,card_univ,Fintype.card_bool,CuspWindow.count,mul_comm] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu H hh hd.le) (by positivity))
  exact_mod_cast ht

end DSWBlock.Cover

end

end zCoverTriCount

section zCoverSolid

/-! With the diagonal fixed, a nonzero off-diagonal product allows only a divisor and a scalar. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {S : Finset (Arr K[X])} {y : K[X]} {Y : ℝ}

lemma cap_nonneg (hu : DivisorCap K d Y) : 0≤Y :=
  (Nat.cast_nonneg _).trans (hu 1 one_ne_zero (by simp))

lemma solid_fiber (he : ∀ A ∈ S, Exact H y s n A) (hz : ∀ A ∈ S, A.b*A.c≠0)
    (ha : ∀ A ∈ S, A.a=f) (hu : DivisorCap K (2*n) Y) :
    (S.card:ℝ) ≤ (Fintype.card K:ℝ)*Y := by
  rcases S.eq_empty_or_nonempty with rfl|⟨A,hA⟩
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (cap_nonneg hu)
  let G := f*(y-f)-H
  have hb (B) (h : B ∈ S) : B.b*B.c=G := by
    rw [(he B h).product,ha B h]
  have hg : G≠0 := (hb A hA) ▸ hz A hA
  have hd : G.natDegree ≤ 2*n := by rw [← hb A hA];exact (he A hA).degree
  have ht : S.card ≤ ((univ : Finset K) ×ˢ divs G).card := by
    apply card_le_card_of_injOn (fun B => (B.b.leadingCoeff,dswRoot_normalize B.b))
    · intro B h
      have hn := (mul_ne_zero_iff.mp (hz B h)).1
      exact mem_product.mpr ⟨mem_univ _,(divs_mem hg).mpr
        ⟨monic_normalize hn,normalize_dvd_iff.mpr ⟨B.c,(hb B h).symm⟩⟩⟩
    intro B h C' k hk
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hk
    unfold dswRoot_normalize at h₂
    have hx : B.b=C'.b := by
      rw [← leadingCoeff_mul_normalize B.b,h₁,h₂,leadingCoeff_mul_normalize]
    have hy : B.c=C'.c := by
      apply mul_left_cancel₀ (mul_ne_zero_iff.mp (hz B h)).1
      rw [hb B h,hx,hb C' k]
    exact (he B h).ext (he C' k) ((ha B h).trans (ha C' k).symm) hx hy
  rw [card_product,card_univ] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu G hg hd) (Nat.cast_nonneg _))
  exact_mod_cast ht

lemma solid_count (he : ∀ A ∈ S, Exact H y s n A) (hz : ∀ A ∈ S, A.b*A.c≠0)
    (hu : DivisorCap K (2*n) Y) :
    (S.card:ℝ) ≤ (Fintype.card K:ℝ)^(s+n+1)*Y := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=M K n) (f:=Arr.a)
    (fun A h => mem_M.mpr ⟨(he A h).diag.1,(he A h).diag.2.1⟩),Nat.cast_sum]
  have hy := cap_nonneg hu
  calc
    _ ≤ ∑ _f ∈ M K n, (Fintype.card K:ℝ)*Y := by
      exact sum_le_sum fun _ _ => solid_fiber (fun A h => he A (mem_filter.mp h).1)
        (fun A h => hz A (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) hu
    _ ≤ _ := by
      rw [sum_const,card_M,nsmul_eq_mul,Nat.cast_pow,← mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (show (1:ℝ) ≤ Fintype.card K by exact_mod_cast (Fintype.one_lt_card (α:=K)).le)
        (by omega)) hy

end DSWBlock.Cover

end

end zCoverSolid

section zCoverOutliers

/-! Summing the two matrix types over exceptional traces gives a uniform bound at one height. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {S : Finset (Arr K[X])} {y : K[X]} {Y : ℝ}

lemma exact_count (he : ∀ A ∈ S, Exact H y s n A)
    (hh : H≠0) (hd : H.natDegree=2*n) (hu : DivisorCap K (2*n) Y) :
    (S.card:ℝ) ≤ 3*(Fintype.card K:ℝ)^(s+n+1)*Y := by
  let p := fun A : Arr K[X] => A.b*A.c=0
  rw [← card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  refine (add_le_add
    (triangle_count (fun A h => he A (mem_filter.mp h).1) (fun A h => (mem_filter.mp h).2) hh hd hu)
    (solid_count (fun A h => he A (mem_filter.mp h).1) (fun A h => (mem_filter.mp h).2) hu)).trans_eq ?_
  ring

lemma outlier_bound {F : Type} [Field F] (ι : K →+* F) (ho : (2:K) ≠ 0) (hp : P.Monic)
    (hm : 0 < m*P.natDegree) (hu : DivisorCap K (2*(m*P.natDegree)) Y) (s : ℕ) :
    let q := (Fintype.card K:ℝ)
    let n := m*P.natDegree
    ((outliers ι P s m).card:ℝ) ≤ ((2*m+1:ℕ):ℝ)^P.natDegree * (3*q^(s+n+1)*Y) := by
  intro q n
  let S := outliers ι P s m
  have hh : (P^(2*m)).natDegree=2*n := by rw [natDegree_pow,mul_assoc]
  have hy := cap_nonneg hu
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=S.image tr) (f:=tr)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
  calc
    _ ≤ ∑ _t ∈ S.image tr, 3*q^(s+n+1)*Y := by
      refine sum_le_sum fun t _ => exact_count (y:=t) ?_ (pow_ne_zero _ hp.ne_zero) hh hu
      intro A h
      obtain ⟨hv,ht⟩ := mem_filter.mp h
      obtain ⟨hd,hb,hg⟩ := packet_data (mem_filter.mp hv).1
      exact ⟨hd,hb,hg,ht⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold q;positivity)
      exact_mod_cast few_traces ι ho hp hm s

end DSWBlock.Cover

end

end zCoverOutliers

section zCoverOmitHeight

/-! The volume cancels the growing height factor even when all level directions are counted. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {F : Type} [Field F] [Fintype (AdjoinRoot Q)] {Y : ℝ}

def pairSize (Q : K[X]) [Fintype (AdjoinRoot Q)] := (Fintype.card (AdjoinRoot Q × AdjoinRoot Q):ℝ)

def outFactor (Q : K[X]) [Fintype (AdjoinRoot Q)] :=
  (Fintype.card K + 1 : ℝ)*3*Fintype.card K*pairSize Q

def missing (ι : K →+* F) (Q P : K[X]) [Fintype (AdjoinRoot Q)] (s m : ℕ) :=
  (entries (RingHom.id K) (RingHom.id (AdjoinRoot Q)) (P^(2*m)) s (m*P.natDegree)).filter
    fun z => ¬Eligible ι (P^(2*m)) z.mat

lemma frame_rough (B : Arr K[X] → Prop) (P : K[X]) (s m : ℕ) :
    volume K s * ((entries (RingHom.id K) (RingHom.id (AdjoinRoot Q)) (P^(2*m)) s
      (m*P.natDegree)).filter (fun z => B z.mat)).card ≤
      frameWeight K s * (((finitePacket P s m).filter B).card * pairSize Q) := by
  rw [entries_marked _ _ _ _ _ B,frameWeight,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (volume_pos K s).le
  rw [Nat.cast_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun g _ => ?_
  rw [oneFrame,offset_id,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_univ _)

lemma missing_le (ι : K →+* F) (P : K[X]) (s m : ℕ) :
    volume K s * (missing ι Q P s m).card ≤
      frameWeight K s * ((outliers ι P s m).card * pairSize Q) := by
  convert frame_rough (Q:=Q) (fun A => ¬Eligible ι (P^(2*m)) A) P s m using 1
  · congr 3
    ext z
    simp only [missing,mem_filter]
  · congr 4
    ext A
    simp only [outliers,mem_filter]

lemma missing_bound (ι : K →+* F) (ho : (2:K) ≠ 0) (hp : P.Monic)
    (hm : 0 < m*P.natDegree) (hu : DivisorCap K (2*(m*P.natDegree)) Y) (s : ℕ) :
    volume K s * (missing ι Q P s m).card ≤
      outFactor Q * ((2*m+1:ℕ):ℝ)^P.natDegree * (rootSize P^(2*m) * Y) := by
  refine (missing_le ι P s m).trans ?_
  let q := (Fintype.card K:ℝ)
  have hq : 0 < q := by unfold q;positivity
  have hY := cap_nonneg hu
  have hp' : 0 ≤ pairSize Q := Nat.cast_nonneg _
  have hb := outlier_bound ι ho hp hm hu s
  dsimp only at hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hp')
    (frameWeight_pos K s).le).trans ?_
  rw [outFactor,pow_add,pow_add,pow_one,pow_mul (rootSize P),rootSize_sq,← pow_mul,Nat.mul_comm P.natDegree m]
  have h := mul_le_mul_of_nonneg_right (frameWeight_bound K s)
    (show 0≤3*q*pairSize Q*((2*m+1:ℕ):ℝ)^P.natDegree*(q^(m*P.natDegree)*Y) by positivity)
  unfold q at h
  linarith only [h]

end DSWBlock.Cover

end

end zCoverOmitHeight

section zCoverOmitAll

/-! A bound for the entire omitted count using any common divisor bound at twice the matrix degree. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {F : Type} [Field F] [Fintype (AdjoinRoot Q)] {Y : ℝ}

lemma count_missing (ι : K →+* F) (P : K[X]) (m k : ℕ) :
    count (omitted ι Q (P^(2*m)) (m*P.natDegree) k) =
      ∑ s ∈ range k, volume K s * (missing ι Q P s m).card := by
  convert sum_subpack (RingHom.id K) (RingHom.id (AdjoinRoot Q)) (P^(2*m)) (m*P.natDegree)
    k (fun A => ¬Eligible ι (P^(2*m)) A) using 1
  · congr 1
    ext z
    simp only [omitted,mem_filter]
  refine sum_congr rfl fun s _ => ?_
  congr 3
  ext z
  simp only [missing,mem_filter]

def outCost (Q P : K[X]) [Fintype (AdjoinRoot Q)] (r m : ℕ) (Y : ℝ) : ℝ :=
  (↑(r+m*P.natDegree):ℝ) * (outFactor Q * ((2*m+1:ℕ):ℝ)^P.natDegree *
    (rootSize P^(2*m)*Y))

lemma omitted_le (ι : K →+* F) (ho : (2:K) ≠ 0) (hp : P.Monic)
    (hm : 0 < m*P.natDegree) (hu : DivisorCap K (2*(m*P.natDegree)) Y) (r : ℕ) :
    count (omitted ι Q (P^(2*m)) (m*P.natDegree) (r+m*P.natDegree)) ≤
      outCost Q P r m Y := by
  rw [count_missing,outCost]
  have h := sum_le_sum (s:=range (r+m*P.natDegree)) (fun s _ => missing_bound (Q:=Q) ι ho hp hm hu s)
  rwa [sum_const,card_range,nsmul_eq_mul] at h

end DSWBlock.Cover

end

end zCoverOmitAll
