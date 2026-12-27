import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup069JetForget
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zJetWhole

/-! The scalar cone criterion recovers the infinite-place norm at every level. -/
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

lemma AllCones.joint_level (h : AllCones) (ho : Odd (Fintype.card K))
    (hs : Function.Surjective π) (hx : IsUnit (π X)) :
    CentralRate (Congruence.joint π) (fun m => box m m 0 0 1)
      (Real.sqrt (Fintype.card K:ℝ)) := by
  obtain ⟨U,hu,e,he⟩ := identify_level (joint_surj hs hx)
  let := Plane.fin hu
  have h0 : X ∣ U := by
    have h₀ := he U
    rw [AdjoinRoot.mk_self,dswRoot_map_zero] at h₀
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact congrArg Prod.snd h₀.symm
  have eq (n : ℕ) :
      (∑ M ∈ box n n 0 0 (1:K[X]), excess (M.map (Congruence.joint π))) =
        ∑ M ∈ box n n 0 0 1, excess (M.map (res U)) := by
    refine sum_congr rfl fun M hm => ?_
    have hM : M.map (Congruence.joint π) = (M.map (res U)).map e.toRingHom := by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,res,he]
    rw [hM,excess_equiv e (by rw [Arr.det_map,(mem_box.mp hm).1,dswRoot_map_one])]
  unfold CentralRate
  simp_rw [eq]
  exact (h K ho U hu h0).central hu h0 (Transfer.two_ne ho)

theorem AllCones.infinite (h : AllCones) : AllInfinite := by
  intro K _ _ ho U hu _
  by_cases hx : X ∣ U
  · exact (h K ho U hu hx).central hu hx (Transfer.two_ne ho)
  have hc := irreducible_X.coprime_iff_not_dvd.mpr hx
  exact joint_rate (h.joint_level ho AdjoinRoot.mk_surjective (unit_mk hc.symm))

end DSWBlock.Cover

end

end zJetWhole

section zRareRate

/-! An exponential upper bound on just an unbounded set of indices. -/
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

def RareRate (L : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ B, L < B → ∃ C : ℝ, 0 < C ∧ ∀ j, ∃ i ≥ j, a i ≤ C * B^(2*i)

lemma RareRate.plus (ha : RareRate x a) (hb : UpperRate x b) :
    RareRate x (fun i => a i + b i) := by
  intro B h
  obtain ⟨C,hc,ic⟩ := ha B h
  obtain ⟨D,hd,id⟩ := hb B h
  refine ⟨C+D,add_pos hc hd,fun j => ?_⟩
  obtain ⟨i,hi,hv⟩ := ic j
  exact ⟨i,hi,by rw [add_mul];exact add_le_add hv (id i)⟩

lemma RareRate.scale (ha : RareRate x a) (hc : 0<c) :
    RareRate x (fun i => c*a i) := by
  intro B h
  obtain ⟨C,hp,ic⟩ := ha B h
  refine ⟨c*C,mul_pos hc hp,fun j => ?_⟩
  obtain ⟨i,hi,hv⟩ := ic j
  exact ⟨i,hi,by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hv hc.le⟩

lemma RareRate.tail (ha : RareRate x a) (n : ℕ)
    (h : ∀ i, n ≤ i → b i ≤ a i) : RareRate x b := by
  intro B hb
  obtain ⟨C,hc,ic⟩ := ha B hb
  refine ⟨C,hc,fun j => ?_⟩
  obtain ⟨i,hi,hv⟩ := ic (max n j)
  exact ⟨i,le_trans (le_max_right _ _) hi,(h i ((le_max_left _ _).trans hi)).trans hv⟩

lemma RareRate.shift (ha : RareRate x a) (hx : 0<x) (k : ℕ) :
    RareRate x (fun i => a (i+k)) := by
  intro B hb
  obtain ⟨C,hc,ic⟩ := ha B hb
  have hp := hx.trans hb
  refine ⟨C*B^(2*k),by positivity,fun j => ?_⟩
  obtain ⟨i,hi,hv⟩ := ic (j+k)
  exact ⟨i-k,by omega,by dsimp only; rwa [Nat.sub_add_cancel (by omega : k ≤ i),mul_assoc,← pow_add,
    show 2*k+2*(i-k)=2*i by omega]⟩

end DSWBlock.Cover

end

end zRareRate

section zRareForce

/-! A growing sequence with unboundedly many smaller exponential upper bounds has no positive values. -/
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

lemma RareRate.force (ha : RareRate x a) (hx : 0<x) (hy : x^2<y)
    (hs : ∀ i : ℕ, y*a i ≤ a (i+1)) (m : ℕ) : a m ≤ 0 := by
  by_contra! hm
  have hp : 0<y := (sq_pos_of_pos hx).trans hy
  obtain ⟨B,hb,he⟩ := exists_between (Real.lt_sqrt_of_sq_lt hy)
  have hb' := hx.trans hb
  have hu : B^2/y<1 := (div_lt_one hp).mpr ((Real.lt_sqrt hb'.le).mp he)
  obtain ⟨C,hc,hi⟩ := ha B hb
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0<a m/(C*y^m) by positivity) hu
  obtain ⟨i,hl,hv⟩ := hi (j+m)
  have hle : (B^2/y)^i < a m/(C*y^m) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hu.le (by omega : j≤ i)) hj
  have hg (n : ℕ) : y^n*a m ≤ a (m+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (hs _)
  have hn := hg (i-m)
  rw [Nat.add_sub_of_le (by omega : m≤ i)] at hn
  rw [div_pow,← pow_mul,div_lt_div_iff₀ (by positivity) (by positivity)] at hle
  have hg' := mul_le_mul_of_nonneg_right (hn.trans hv) (pow_nonneg hp.le m)
  rw [mul_right_comm (y^_) (a m),← pow_add,Nat.sub_add_cancel (by omega : m≤ i)] at hg'
  linarith only [hg',hle]

end DSWBlock.Cover

end

end zRareForce

section zRareSlope

/-! A lower inequality from an arbitrary weighted square controls all later slopes. -/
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

def slope (a : ℕ → ℝ) (q y c : ℝ) (m : ℕ) :=
  (y-q)*(a (m+1)-y*a m) - 2*y*q^(m+1)*c

def curvature (a : ℕ → ℝ) (q : ℝ) (m : ℕ) :=
  a (m+2)-2*q*a (m+1)+q^2*a m

lemma slope_step (hy : q<y) (m : ℕ)
    (h : 0 ≤ a (m+2) - 2*y*(a (m+1)-q^(m+1)*c) + y^2*a m) :
    y*slope a q y c m ≤ slope a q y c (m+1) := by
  unfold slope
  rw [pow_succ q (m+1)]
  linear_combination (y-q) * h

lemma slope_bound (hy : 0<y) (hq : 0<q) (hc : 0 ≤ c) (m : ℕ)
    (ha : 0 ≤ a m)
    (h : 0 ≤ a (m+2) - 2*y*(a (m+1)-q^(m+1)*c) + y^2*a m) :
    2*slope a q y c m ≤ curvature a q m := by
  unfold slope curvature
  linear_combination h + (y-q)^2 * ha + 2*y*q^(m+1)*hc

lemma slope_nonpos (hx : 0<x) (hqx : q=x^2) (hy : q<y) (hc : 0 ≤ c)
    (ha : ∀ m, 0 ≤ a m)
    (h : ∀ m, 0 ≤ a (m+2) - 2*y*(a (m+1)-q^(m+1)*c) + y^2*a m)
    (hr : RareRate x (curvature a q)) (m : ℕ) : slope a q y c m ≤ 0 := by
  have hq : 0<q := hqx.symm ▸ sq_pos_of_pos hx
  have ht : RareRate x (slope a q y c) := by
    apply (hr.scale (show (0:ℝ)<1/2 by norm_num)).tail 0
    intro i _
    linarith only [slope_bound (hq.trans hy) hq hc i (ha i) (h i)]
  exact ht.force hx (hqx ▸ hy) (fun i => slope_step hy i (h i)) m

end DSWBlock.Cover

end

end zRareSlope

section zRareShape

/-! A sparse upper estimate on the second difference suffices for the entire positive kernel. -/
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

lemma rate_of_slope (hx : 0<x) (hqx : q=x^2)
    (hs : ∀ y, q<y → ∀ m, slope a q y c m ≤ 0) (hc : 0 ≤ c) :
    UpperRate x a := by
  intro B hb
  have hq : 0<q := hqx.symm ▸ sq_pos_of_pos hx
  obtain ⟨y,hy,hb'⟩ := exists_between (show q<B^2 by rw [hqx];nlinarith)
  have hp := hq.trans hy
  let C := max (|a 0|+1) (2*y*q*c/((y-q)*(B^2-y)))
  have h₀ : |a 0|+1 ≤ C := le_max_left _ _
  have he : 2*y*q*c ≤ C*((y-q)*(B^2-y)) :=
    (div_le_iff₀ (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hb'))).mp (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le (by positivity) h₀,fun m => ?_⟩
  rw [pow_mul]
  induction m with
  | zero => simpa using (show a 0 ≤ C from (le_abs_self _).trans
      ((le_add_of_nonneg_right zero_le_one).trans h₀))
  | succ m ih =>
    have hi := hs _ hy m
    rw [slope,pow_succ] at hi
    have hg := pow_le_pow_left₀ hq.le (hy.trans hb').le m
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hy)
    linear_combination hi + (y-q)*y*ih + (B^2)^m*he + 2*y*q*c*hg

lemma rate_of_sparse (hx : 0<x) (hqx : q=x^2) (hc : 0 ≤ c)
    (ha : ∀ m, 0 ≤ a m)
    (h : ∀ y, q<y → ∀ m, 0 ≤ a (m+2) - 2*y*(a (m+1)-q^(m+1)*c) + y^2*a m)
    (hr : RareRate x (curvature a q)) : UpperRate x a :=
  rate_of_slope hx hqx (fun y hy => slope_nonpos hx hqx hy hc ha (h y hy) hr) hc

end DSWBlock.Cover

end

end zRareShape

section zRareGram

/-! Convert a sparse Chebyshev upper bound to a full moment bound without any spectral theorem. -/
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

variable {W : ℕ → FamilyEnd K R} {F : HeckeFamily K R}

lemma weighted_square (h : GramLaw k x W) (hf : Clean F) (hs : Stops n F) (y : ℝ) (m : ℕ) :
    0 ≤ kernel k n W F F (m+2) -
      2*y*(kernel k n W F F (m+1) - (x^2)^(m+1)*pairN n (W 0 F) F) +
      y^2*kernel k n W F F m := by
  let l := n+(2*m+2)*k
  have hh (i : ℕ) (hi : i ≤ 2*m+2) :
      pairN l (W i F) (W i F) = kernel k n W F F i :=
    ((show Stops (n+i*k) (W i F) from (h.step i).stops hs).pair
      (Nat.add_le_add_left (Nat.mul_le_mul_right k hi) n) _)
  have hn := pair_square_cut (a:=y) l (W (m+2) F) (W m F)
  rw [hh _ (by omega),hh m (by omega),h.second hf hs m le_rfl,pow_mul] at hn
  exact hn

lemma sparse_gram (h : GramLaw k x W) (hx : 0<x) (hf : Clean F) (hs : Stops n F)
    (hr : RareRate x (fun i => pairN n (W (2*(i+1)) F) F - x^2 * pairN n (W (2*i) F) F)) :
    diagonalRate n x W F := by
  have ha : UpperRate x (kernel k n W F F) := by
    apply rate_of_sparse (a:=kernel k n W F F) hx rfl (h.base_pos hf hs) (fun i => pairN_pos _ _)
      (fun y _ => weighted_square h hf hs y)
    apply (hr.shift hx 1).tail 0
    intro i _
    dsimp only [curvature]
    linear_combination h.square hf hf hs hs (i+1) - x^2 * h.square hf hf hs hs i
  apply ha.tail hx 1
  intro m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [h.square hf hf hs hs i]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pairN_pos _ _))

end DSWBlock.Cover

end

end zRareGram

section zRareEdge

/-! Control the two heights just above the main range by the first-column formula. -/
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

lemma sealed_edge (V : K[X]) (hs : n ≤ s) :
    fullAt (jetMark (RingHom.id K) V 1) (X^(2*n)) s ≤
      (Fintype.card K+1:ℝ)*(Fintype.card K:ℝ)^n := by
  let D : Arr K := 1
  have ht := linear_upper (X:K[X]) irreducible_X monic_X natDegree_X
    (show D.det=1 from det_one) s n
  have ha : sealedAt V s n D ≤ (Fintype.card K:ℝ)^(n+max n s) := by
    refine le_trans ?_ ht
    rw [sealedAt]
    simpa using sum_le_sum (s:=framed (s+n) n s 0 (X^(2*n)) D)
      (fun M _ => show (if Seal V s n M then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)
  rw [max_eq_right hs,Nat.add_comm,pow_add] at ha
  rw [jet_full]
  exact (mul_le_mul_of_nonneg_left ha (frameWeight_pos K s).le).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (frameWeight_bound K s) (by positivity))

lemma two_edges (V : K[X]) (n : ℕ) :
    fullMass X (jetMark (RingHom.id K) V 1) (n+2) n ≤
      fullMass X (jetMark (RingHom.id K) V 1) n n +
        2*(Fintype.card K+1:ℝ)*(Fintype.card K:ℝ)^n := by
  simp only [fullMass,sum_range_succ]
  linarith only [sealed_edge V (le_refl n),sealed_edge V (Nat.le_succ n)]

end DSWBlock.Cover

end

end zRareEdge

section zRareLoop

/-! Bound the difference of ordinary return masses by the cyclic count and two small errors. -/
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

def jetTotal (V : K[X]) (n : ℕ) :=
  fullMass X (jetMark (RingHom.id K) V 1) n n

def jetLoops (V : K[X]) (n : ℕ) :=
  loopMass (RingHom.id K) X (jetMark (RingHom.id K) V 1) n n

lemma return_cost (V : K[X]) :
    ∃ a, UpperRate (Real.sqrt (Fintype.card K:ℝ)) a ∧ ∀ n,
      jetTotal V (n+1)-(Fintype.card K:ℝ)*jetTotal V n ≤ jetLoops V (n+1)+a n := by
  let q := (Fintype.card K:ℝ)
  have hq : 0<q := by unfold q;positivity
  have hl : 0<Real.sqrt q := by positivity
  obtain ⟨c,hc,hc'⟩ := jet_first V one_pos
  have h₁ := (rate_plain K).scale (show 0<q*2*(q+1) by positivity)
  have h₂ := (rate_power hl (rate_plain K) 1).scale hc
  refine ⟨_,h₁.plus h₂,fun n => ?_⟩
  have ht := full_from_loop irreducible_X monic_X natDegree_X (Polynomial.map_X _)
    (jet_weight V) (n+1) n
  have h := hc' (n+1)
  rw [full_boost,one_mul,Nat.cast_add,Nat.cast_one] at h
  have hge : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have he : ((n:ℝ)+1)*c ≤ c*((2*n+1:ℝ)*(Fintype.card K:ℝ)^n) := by
    rw [mul_comm _ c]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact le_trans (by linarith : (n:ℝ)+1 ≤ 2*n+1)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hge))
  dsimp only [jetTotal,jetLoops,q]
  rw [pow_one]
  push_cast
  linear_combination ht + (Fintype.card K:ℝ)*two_edges V n + h + he

end DSWBlock.Cover

end

end zRareLoop

section zRareCentral

/-! The sparse criterion for the scalar residue trace at the origin. -/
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

def stepExcess (π : K[X] →+* R) (s n : ℕ) :=
  balanceAt π s (n+1) - (Fintype.card K:ℝ)*balanceAt π s n

lemma sparse_zero (hr : RareRate (Real.sqrt (Fintype.card K:ℝ)) (stepExcess π 0)) :
    CentralRate π (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  have hl : 0<Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hv := volume_pos K 0
  have hw := Congruence.weight_pos R
  have hh := sparse_gram (gram_travel (triple π)) hl
    (pin_clean (mark_regular 1) (mark_total 1) 0 1) (pin_stops 0 1 _)
  have ha := hr.scale (mul_pos hv hw)
  have hr' : diagonalRate 1 (Real.sqrt (Fintype.card K:ℝ)) (travel (triple π))
      (pin 0 1 (mark 1)) := by
    apply hh
    apply ha.tail 0
    intro i _
    rw [balance_pair,balance_pair,Real.sq_sqrt (by positivity),stepExcess]
    exact le_of_eq (by ring)
  have hb : UpperRate (Real.sqrt (Fintype.card K:ℝ))
      (fun m => pairN (0+1) (travel (triple π) (2*m) (pin 0 1 (mark 1))) (pin 0 1 (mark 1))) := hr'
  refine (hb.scale (inv_pos.mpr (mul_pos (mul_pos hv hw) hv))).tail hl 0 (fun i _ => ?_)
  dsimp only
  rw [balance_pair,balanceAt,zero_add,← div_eq_inv_mul,le_div_iff₀ (mul_pos (mul_pos hv hw) hv)]
  exact le_of_eq (by ring)

lemma step_floor (π : K[X] →+* R) (s n : ℕ) :
    -(2*(Fintype.card K:ℝ)^(n+1))*otherCost R ≤ stepExcess π s n := by
  have h := gram_travel (triple π)
  have hf := pin_clean (mark_regular (1:SL R)) (mark_total 1) (K:=K) s 1
  have hs := pin_stops s (1:Arr K) (mark (1:SL R))
  have hl := h.lower hf hs n
  have he := mul_le_mul_of_nonpos_left (h.base_le hf hs)
    (show -(2*Real.sqrt (Fintype.card K:ℝ)^(2*(n+1))) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  have hh := he.trans hl
  rw [pin_norm (Nat.lt_succ_self s),pow_mul,Real.sq_sqrt (by positivity),balance_pair,
    balance_pair] at hh
  rw [stepExcess,otherCost,← mul_div_assoc,div_le_iff₀ (Congruence.weight_pos R)]
  apply le_of_mul_le_mul_left _ (volume_pos K s)
  linear_combination hh

end DSWBlock.Cover

end

end zRareCentral

section zRareFocus

/-! Localize a summed Chebyshev difference using just a linear loss. -/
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

def stepCost (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] (n : ℕ) :=
  (n+1:ℝ)*(2*(Fintype.card K:ℝ)^(n+1)*otherCost R)

lemma stepCost_rate (K R : Type) [Field K] [Fintype K] [CommRing R] [Fintype R] :
    UpperRate (Real.sqrt (Fintype.card K:ℝ)) (stepCost K R) := by
  have hl : 0<Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hc := other_nonneg R
  apply ((rate_power hl (rate_plain K) 1).scale
    (show 0<2*(Fintype.card K:ℝ)*(otherCost R+1) by positivity)).tail hl 0
  intro m _
  dsimp only [stepCost]
  rw [pow_succ,pow_one]
  push_cast
  have hq : 0 < (Fintype.card K:ℝ) := by positivity
  nlinarith only [show 0≤(2*(m:ℝ)+1)*Fintype.card K*(Fintype.card K:ℝ)^m by positivity,
    show 0≤(m:ℝ)*Fintype.card K*(Fintype.card K:ℝ)^m*otherCost R by positivity]

lemma step_focus (π : K[X] →+* R) (n : ℕ) :
    stepExcess π 0 n ≤ (∑ s ∈ range (n+1), stepExcess π s n)+stepCost K R n := by
  have hh := single_le_sum
    (f:=fun s => stepExcess π s n + 2*(Fintype.card K:ℝ)^(n+1)*otherCost R)
    (fun s _ => neg_le_iff_add_nonneg.mp (by rw [← neg_mul];exact step_floor π s n))
    (mem_range.mpr (Nat.succ_pos n))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hh
  have hp := other_nonneg R
  exact (le_add_of_nonneg_right (by positivity :
    0 ≤ 2*(Fintype.card K:ℝ)^(n+1)*otherCost R)).trans hh

end DSWBlock.Cover

end

end zRareFocus

section zRareTotal

/-! The scalar main term is exact after taking the difference of adjacent indices. -/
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

def jump (V : K[X]) [Fintype (AdjoinRoot V)] (n : ℕ) :=
  factor K (AdjoinRoot V)*(jetTotal V (n+1)-(Fintype.card K:ℝ)*jetTotal V n) -
    2*((Fintype.card K:ℝ)^(n+1))^2

lemma last_step (π : K[X] →+* R) (n : ℕ) :
    -(Fintype.card K:ℝ)*balanceAt π n n ≤ stepCost K R n := by
  rw [stepCost,pow_succ]
  linear_combination (Fintype.card K:ℝ)*balance_floor π n n +
    2*(Fintype.card K:ℝ)^n*Fintype.card K*other_nonneg R

variable [Fintype (AdjoinRoot V)]

lemma steps_total (hv : X ∣ V) (hn : 0<n) :
    (∑ s ∈ range (n+1), stepExcess (res V) s n) =
      centers (AdjoinRoot V)*jump V n + -(Fintype.card K:ℝ)*balanceAt (res V) n n := by
  unfold stepExcess
  rw [sum_sub_distrib,← mul_sum,balance_sum hv (Nat.succ_pos n),
    sum_range_succ,balance_sum hv hn,expected_succ,jump,jetTotal,jetTotal]
  rw [pow_succ (Fintype.card K:ℝ) n]
  ring

lemma sparse_total (hv : X ∣ V) (hr : RareRate (Real.sqrt (Fintype.card K:ℝ)) (jump V)) :
    CentralRate (res V) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  have h := stepCost_rate K (AdjoinRoot V)
  apply sparse_zero
  apply (((hr.scale (centers_pos (AdjoinRoot V))).plus h).plus h).tail 1
  intro i hi
  refine (step_focus (res V) i).trans ?_
  rw [steps_total hv hi]
  exact add_le_add_left (add_le_add_right (last_step (res V) i) _) _

end DSWBlock.Cover

end

end zRareTotal

section zRareAll

/-! A sparse cyclic trace bound implies the estimate at all finite and infinite places. -/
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

def cyclicExcess (V : K[X]) [Fintype (AdjoinRoot V)] (n : ℕ) :=
  factor K (AdjoinRoot V)*jetLoops V n - 2*((Fintype.card K:ℝ)^n)^2

def SparseTest (V : K[X]) [Fintype (AdjoinRoot V)] : Prop :=
  RareRate (Real.sqrt (Fintype.card K:ℝ)) (cyclicExcess V)

def AllSparse : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V≠0 → X ∣ V → ∀ [Fintype (AdjoinRoot V)], SparseTest V

lemma SparseTest.central [Fintype (AdjoinRoot V)] (h : SparseTest V) (hv : X ∣ V) :
    CentralRate (res V) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  obtain ⟨a,ha,hc⟩ := return_cost V
  have hp := factor_pos K (AdjoinRoot V)
  have hl : 0<Real.sqrt (Fintype.card K:ℝ) := by positivity
  apply sparse_total hv
  unfold SparseTest at h
  apply ((h.shift hl 1).plus (ha.scale hp)).tail 0
  intro i _
  dsimp only [jump,cyclicExcess]
  linear_combination factor K (AdjoinRoot V)*hc i

lemma AllSparse.joint_level (h : AllSparse) (ho : Odd (Fintype.card K))
    (hs : Function.Surjective π) (hx : IsUnit (π X)) :
    CentralRate (Congruence.joint π) (fun m => box m m 0 0 1)
      (Real.sqrt (Fintype.card K:ℝ)) := by
  obtain ⟨U,hu,e,he⟩ := identify_level (joint_surj hs hx)
  let := Plane.fin hu
  have h0 : X ∣ U := by
    have h₀ := he U
    rw [AdjoinRoot.mk_self,dswRoot_map_zero] at h₀
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact congrArg Prod.snd h₀.symm
  have eq (n : ℕ) :
      (∑ M ∈ box n n 0 0 (1:K[X]), excess (M.map (Congruence.joint π))) =
        ∑ M ∈ box n n 0 0 1, excess (M.map (res U)) := by
    refine sum_congr rfl fun M hm => ?_
    have hM : M.map (Congruence.joint π) = (M.map (res U)).map e.toRingHom := by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,res,he]
    rw [hM,excess_equiv e (by rw [Arr.det_map,(mem_box.mp hm).1,dswRoot_map_one])]
  unfold CentralRate
  simp_rw [eq]
  exact (h K ho U hu h0).central h0

theorem AllSparse.infinite (h : AllSparse) : AllInfinite := by
  intro K _ _ ho U hu _
  by_cases hx : X ∣ U
  · exact (h K ho U hu hx).central hx
  have hc := irreducible_X.coprime_iff_not_dvd.mpr hx
  exact joint_rate (h.joint_level ho AdjoinRoot.mk_surjective (unit_mk hc.symm))

end DSWBlock.Cover

end

end zRareAll

section zRareCone

/-! It suffices to count over an unbounded sequence of extension degrees chosen separately for every modulus and error exponent. -/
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

def SparseCone (V : K[X]) [Fintype (AdjoinRoot V)] : Prop :=
  ∀ B : ℝ, (Fintype.card K:ℝ) < B → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ d ≥ k,
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
      Fintype.card E=Fintype.card K^d ∧
      factor K (AdjoinRoot V)*((scalarCone (powerHom κ) (V.map κ) d).card:ℝ) ≤
        (Fintype.card E:ℝ)^2 + C*B^d

def SparseCones : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V≠0 → X ∣ V → ∀ [Fintype (AdjoinRoot V)], SparseCone V

lemma SparseCone.test [Fintype (AdjoinRoot V)] (h : SparseCone V) (hn : V≠0) (ho : (2:K)≠0) :
    SparseTest V := by
  intro B hb
  obtain ⟨C,hc,hi⟩ := h (B^2) (by nlinarith [Real.sq_sqrt (show (0:ℝ)≤Fintype.card K by positivity),Real.sqrt_nonneg (Fintype.card K:ℝ)])
  refine ⟨2*C,by positivity,fun k => ?_⟩
  obtain ⟨d,hd,E,_,_,κ,he,hv⟩ := hi (k+2)
  have ht := cone_transfer κ hn he (by omega) ho d
  rw [he,Nat.cast_pow] at hv
  refine ⟨d,by omega,?_⟩
  rw [cyclicExcess,jetLoops,pow_mul]
  have hp := factor_pos K (AdjoinRoot V)
  linear_combination factor K (AdjoinRoot V)*ht + 2*hv

theorem SparseCones.infinite (h : SparseCones) : AllInfinite := by
  apply AllSparse.infinite
  intro K _ _ ho V hn hx _
  exact (h K ho V hn hx).test hn (Transfer.two_ne ho)

end DSWBlock.Cover

end

end zRareCone

section zManyPath

/-! The scalar test on the ordered norm is unchanged by deleting two opposite steps. -/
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

lemma many_dilate (θ : K →+* K) (d : ℕ) (Q : K[X]) (h : M ∈ links s s H) :
    jetMark θ Q d s (scalar X*M)=jetMark θ Q d s M := by
  have hf := scalar_lift (monic_X (R:=K)) h
  have hn := (link_tight h).deg.1
  rw [link_det h] at hn
  have hd : drift s s (H*(X*X))=1+drift s s H := by
    unfold drift
    rw [natDegree_mul hn (mul_ne_zero X_ne_zero X_ne_zero),
      natDegree_mul X_ne_zero X_ne_zero,natDegree_X];omega
  have hh : Bound s s 1 (scalar (X:K[X])) := by
    simpa only [natDegree_X] using bound_scalar s (X:K[X])
  rw [jetMark,jetMark,link_det hf.1,link_det h,hf.2,hd,Token,Token,Seal,Seal,
    jet_orbit (bound_mul hh (link_tight h).toShape),jet_orbit (link_tight h).toShape,
    jet_comp hh (link_tight h).toShape,jet_X,one_mul]

theorem many_weight (hd : θ^d=1) (Q : K[X]) : PathWeight θ X (jetMark θ Q d) := by
  refine ⟨fun s M => by unfold jetMark;split <;> simp,many_dilate θ d Q,?_⟩
  intro s t H M B hm hb
  have ha := link_frob (Polynomial.map_X θ) hb
  rw [sandwichAt,token_rotate hd Q (link_mul (link_adj ha) hm).1 hb,
    ← mul_assoc,mul_adj,link_det ha,many_dilate θ d Q hm]

end DSWBlock.Cover

end

end zManyPath

section zHilbertPatch

/-! Patch two Frobenius solutions on complementary idempotents while preserving every invertible reduction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

def Solves (ρ : R →+* R) (A B : Arr R) : Prop := B.map ρ=A*B

lemma Solves.fixed (ha : A.det=1) (hb : Solves ρ A B) : ρ B.det=B.det := by
  rw [← det_map,hb,det_mul,ha,one_mul]

lemma solution_patch (ha : A.det=1) (hb : Solves ρ A B) (hm : Solves ρ A M)
    (he : Support B.det e) : Solves ρ A (scalar e*B+scalar (1-e)*M) := by
  have hp := he.map ρ
  rw [hb.fixed ha] at hp
  have hh := hp.unique he
  unfold Solves
  rw [map_sum,Arr.map_mul,Arr.map_mul,map_scalar,map_scalar,dswRoot_map_sub,
    dswRoot_map_one,hh,hb,hm,mul_add]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar] <;> ring

lemma patch_det (he : Support B.det e) (M : Arr R) :
    (scalar e*B+scalar (1-e)*M).det=e*B.det+(1-e)*M.det := by
  simp [Arr.det,scalar]
  linear_combination (B.a*B.d-B.b*B.c-B.a*M.d-B.d*M.a+B.b*M.c+B.c*M.b+
    M.a*M.d-M.b*M.c) * he.idem

lemma patch_bad (he : Support B.det e) {I : Ideal R} (hi : I.IsMaximal)
    (hx : (scalar e*B+scalar (1-e)*M).det ∈ I) : B.det ∈ I ∧ M.det ∈ I := by
  rw [patch_det he] at hx
  have hh := I.mul_mem_left e hx
  rw [mul_add,← mul_assoc,he.idem,← mul_assoc,mul_sub,mul_one,he.idem,sub_self,
    zero_mul,add_zero] at hh
  have hb : B.det ∈ I := by
    rcases hi.isPrime.mem_or_mem hh with h|h
    · obtain ⟨n,hn⟩ := he.stable
      exact hi.isPrime.mem_of_pow_mem n (hn ▸ I.mul_mem_right _ h)
    exact h
  have hu : e ∈ I := I.mem_of_dvd he.dvd hb
  have hv := I.add_mem (show (1-e)*M.det ∈ I from (I.add_mem_iff_right
    (I.mul_mem_right B.det hu)).mp hx) (I.mul_mem_right M.det hu)
  exact ⟨hb,by simpa only [sub_mul,one_mul,sub_add_cancel] using hv⟩

end DSWBlock.Cover

end

end zHilbertPatch

section zHilbertRoll

/-! A sum of transported columns solves the semilinear equation when the ordered product closes. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

lemma arr_sum_map {α : Type} (f : α → Arr R) (s : Finset α) (π : R →+* S) :
    (∑ i ∈ s, f i).map π = ∑ i ∈ s, (f i).map π := by
  induction s using Finset.induction_on with
  | empty => (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,map_sum,ih]

def roll (ρ : R →+* R) (A : Arr R) (v : R) (i : ℕ) :=
  scalar ((ρ^i) v)*(orbit ρ A i).adj

lemma roll_step (ha : A.det=1) (ρ : R →+* R) (v : R) (i : ℕ) :
    (roll ρ A v i).map ρ = A * roll ρ A v (i+1) := by
  rw [roll,roll,Arr.map_mul,map_scalar,map_adj,pow_succ',orbit,adj_prod,
    ← mul_assoc A,← scalar_comm, mul_assoc,← mul_assoc A,mul_adj,ha,scalar_one,one_mul]
  rfl

lemma roll_solves (ha : A.det=1) (hn : orbit ρ A d=1) (hv : (ρ^d) v=v) :
    Solves ρ A (∑ i ∈ range d, roll ρ A v i) := by
  have he : roll ρ A v d=roll ρ A v 0 := by rw [roll,roll,hv,hn,pow_zero,orbit]; rfl
  have hs : (∑ i ∈ range d, roll ρ A v (i+1)) = ∑ i ∈ range d, roll ρ A v i := by
    have h := (sum_range_succ' (roll ρ A v) d).symm.trans (sum_range_succ _ _)
    rw [he] at h
    exact add_right_cancel h
  rw [Solves,arr_sum_map]
  simp only [roll_step ha,← mul_sum,hs]

end DSWBlock.Cover

end

end zHilbertRoll
