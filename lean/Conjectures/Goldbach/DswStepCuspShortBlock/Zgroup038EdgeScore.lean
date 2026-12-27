import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup037Ranges
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup028ActiveTest
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup005Row

section zEdgeScore

/-! Express the Hecke quadratic form as a sum over ordered pairs of heights.
Above the central region there is just one possible lower neighbor. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {P : K[X]} {s t : ℕ}

lemma link_jump {B : Arr K[X]} (hp : Irreducible P) (hb : B ∈ links s t P)
    (hst : s ≤ t) (ht : P.natDegree < t) : t = s+P.natDegree := by
  obtain ⟨hd,hb'⟩ := mem_links.mp hb
  obtain ⟨he,_,_,_⟩ := link_deg hb
  have hc := hb'.c.resolve_right (by omega)
  rw [Arr.det,hc,mul_zero,sub_zero] at hd
  have hn : B.a*B.d ≠ 0 := by rw [hd]; exact hp.ne_zero
  have ha := left_ne_zero_of_mul hn
  have hd' := right_ne_zero_of_mul hn
  have he' := congrArg natDegree hd
  rw [natDegree_mul ha hd'] at he'
  have hl := hb'.a.resolve_left ha
  have hr := hb'.d.resolve_left hd'
  rcases hp.isUnit_or_isUnit hd.symm with h|h
  · have := natDegree_eq_zero_of_isUnit h
    have := hp.natDegree_pos
    omega
  have := natDegree_eq_zero_of_isUnit h
  omega

namespace Plane
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R)
variable {F : HeckeFamily K R} {n : ℕ}

def cellMass (F : HeckeFamily K R) (s : ℕ) :=
  volume K s * ∑ D, ‖F s D‖^2

def score (P : K[X]) (F : HeckeFamily K R) (s t : ℕ) :=
  volume K s * (volume K t * ∑ D, ⟪along π P F s t D,F s D⟫_ℝ)

def quadN (P : K[X]) (F : HeckeFamily K R) (n : ℕ) :=
  ∑ s ∈ range n, ∑ t ∈ range n, score π P F s t

lemma quadN_eq (P : K[X]) (hs : Stops n F) :
    quadN π P F n = pairN n (move π P F) F := by
  simp_rw [pairN,left_sum π hs]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

lemma score_symm (hm : P.Monic) (hu : IsUnit (π P)) (hf : Clean F) (s t : ℕ) :
    score π P F s t = score π P F t s := by
  rw [score,score,along_adj π hm hu F hf,mul_left_comm]
  congr 2
  exact sum_congr rfl fun _ _ => real_inner_comm _ _

lemma score_zero (hp : Irreducible P) (F : HeckeFamily K R) (hst : s ≤ t)
    (ht : P.natDegree < t) (he : t ≠ s+P.natDegree) :
    score π P F s t = 0 := by
  have h : links s t P = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hb => he (link_jump hp hb hst ht)
  simp [score,along,h]

omit [CommRing R] in
lemma pairN_succ (F : HeckeFamily K R) (n : ℕ) :
    pairN (n+1) F F = pairN n F F + cellMass F n := by
  rw [pairN_self,pairN_self,sum_range_succ]
  rfl

end Plane
end DSWBlock

end

end zEdgeScore

section zEdgeCost

/-! Sharp cost of an edge in a tail. The stabilizer ratio is essential in
the arithmetic-geometric mean inequality. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {P : K[X]} {s t : ℕ}

lemma score_bound (hu : IsUnit (π P)) (F : HeckeFamily K R) (s t : ℕ) :
    |∑ D, ⟪along π P F s t D,F s D⟫_ℝ| ≤
      ((links s t P).card:ℝ) * Real.sqrt (∑ D, ‖F t D‖^2) * Real.sqrt (∑ D, ‖F s D‖^2) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ D, ‖along π P F s t D‖ * ‖F s D‖)
  · refine sum_le_sum fun D _ => ?_
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt (along_sq π hu F s t)).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

lemma amgm_weight {a b L x y : ℝ} (hb : 0 ≤ b) (hl : 0 < L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a=L^2*b) :
    2*(a*(Real.sqrt y*Real.sqrt x)) ≤ L*(a*x+b*y) := by
  subst a
  have ht := mul_nonneg (mul_nonneg hl.le hb) (sq_nonneg (L*Real.sqrt x - Real.sqrt y))
  rw [sub_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at ht
  linarith only [ht]

lemma score_cost (hp : P ≠ 0) (hu : IsUnit (π P)) (hs : 0 < s) (ht : t=s+P.natDegree)
    (F : HeckeFamily K R) :
    2*|score π P F s t| ≤ rootSize P * (cellMass F s + cellMass F t) := by
  obtain ⟨hw,hv⟩ := link_cost hp hs ht
  rw [score,abs_mul,abs_mul,abs_of_pos (volume_pos K s),abs_of_pos (volume_pos K t)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (score_bound π hu F s t) (volume_pos K t).le)
      (volume_pos K s).le) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc (volume K t),← mul_assoc (volume K t),hw,one_mul]
  apply amgm_weight (volume_pos K t).le (rootSize_pos P)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [rootSize_sq,hv]

end DSWBlock.Plane

end

end zEdgeCost

section zHeadTest

/-! A finite-dimensional test per prime. The test on N+deg P heights
charges a single copy of the mass in the last deg P layers. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {P : K[X]} {F : HeckeFamily K R} {n N : ℕ}

def HeadTest (P : K[X]) (N : ℕ) : Prop :=
  ∀ F : HeckeFamily K R, Clean F →
    |quadN π P F (N+P.natDegree)| ≤
      rootSize P * (pairN (N+P.natDegree) F F + pairN N F F)

lemma score_column (hp : Irreducible P) (h : P.natDegree < n) (F : HeckeFamily K R) :
    (∑ s ∈ range n, score π P F s n) = score π P F (n-P.natDegree) n := by
  have := hp.natDegree_pos
  apply sum_eq_single_of_mem _ (mem_range.mpr (by omega))
  intro s hs he
  have := mem_range.mp hs
  exact score_zero π hp F (by omega) h (by omega)

lemma quadN_succ (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hf : Clean F) (h : P.natDegree < n) :
    quadN π P F (n+1) = quadN π P F n + 2 * score π P F (n-P.natDegree) n := by
  have := hp.natDegree_pos
  have he : (∑ t ∈ range n, score π P F n t) = score π P F (n-P.natDegree) n :=
    (sum_congr rfl fun t _ => score_symm π hm hu hf n t).trans (score_column π hp h F)
  unfold quadN
  simp only [sum_range_succ,sum_add_distrib]
  rw [he,score_column π hp h F,score_zero π hp F (le_refl n) h (by omega)]
  ring

variable {π}

lemma HeadTest.succ (ht : HeadTest π P N) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (hn : 0 < N) : HeadTest π P (N+1) := by
  intro F hf
  have h : P.natDegree < N+P.natDegree := by omega
  rw [add_right_comm N 1,quadN_succ π hp hm hu hf h,Nat.add_sub_cancel,
    pairN_succ,pairN_succ F N]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ht F hf,score_cost π hp.ne_zero hu hn (rfl : N+P.natDegree=N+P.natDegree) F]

lemma HeadTest.larger (ht : HeadTest π P N) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (hn : 0 < N) (h : N ≤ n) : HeadTest π P n := by
  induction h with
  | refl => exact ht
  | step hle ih => exact ih.succ hp hm hu (hn.trans_le hle)

omit [CommRing R] in
lemma pairN_mono (h : N ≤ n) (F : HeckeFamily K R) : pairN N F F ≤ pairN n F F := by
  rw [pairN_self,pairN_self]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => mul_nonneg (volume_pos K _).le (sum_nonneg fun _ _ => sq_nonneg _))

omit [CommRing R] in
lemma Stops.pair (hf : Stops N F) (h : N ≤ n) (G : HeckeFamily K R) :
    pairN n G F = pairN N G F := by
  symm
  apply sum_subset (range_mono h)
  intro s _ hs
  have := le_of_not_gt (mt mem_range.mpr hs)
  simp [hf s this]

lemma HeadTest.diag (ht : HeadTest π P N) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (hn : 0 < N) (hf : Clean F) (hs : Stops n F) :
    |pairN n (move π P F) F| ≤ 2*rootSize P * pairN n F F := by
  let m := N+n
  have hv := ht.larger hp hm hu hn (show N ≤ m by unfold m; omega) F hf
  have hl : n ≤ m+P.natDegree := by unfold m; omega
  rw [quadN_eq π P (hs.mono hl),hs.pair hl,hs.pair hl,
    hs.pair (show n ≤ m by unfold m; omega)] at hv
  linarith only [hv]

end DSWBlock.Plane

end

end zHeadTest

section zFamilyOps

/-! Elementary operations on functions with bounded height support. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F G : HeckeFamily K R} {n : ℕ}

omit [Fintype R] in
lemma move_add (P : K[X]) (F G : HeckeFamily K R) :
    move π P (F+G) = move π P F + move π P G := by
  funext s D
  simp only [move,along,Pi.add_apply,map_add,sum_add_distrib,smul_add]

omit [Fintype R] in
lemma move_smul (P : K[X]) (r : ℝ) (F : HeckeFamily K R) :
    move π P (r • F) = r • move π P F := by
  funext s D
  simp only [move,along,Pi.smul_apply,LinearMap.map_smul_of_tower,smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

def cutN (n : ℕ) (F : HeckeFamily K R) : HeckeFamily K R :=
  fun s D => if s<n then F s D else 0

omit [Field K] [Fintype K] in
lemma Clean.add (hf : Clean F) (hg : Clean G) : Clean (F+G) := by
  intro s D
  simp only [Pi.add_apply,map_add,(hf s D).2,(hg s D).2,add_zero]
  exact ⟨(hf s D).1.add (hg s D).1,trivial⟩

omit [Field K] [Fintype K] in
lemma Clean.smul (hf : Clean F) (a : ℝ) : Clean (a • F) := by
  intro s D
  simp only [Pi.smul_apply,LinearMap.map_smul_of_tower,(hf s D).2,smul_zero]
  exact ⟨by rw [← Complex.coe_smul]; exact (hf s D).1.smul _,trivial⟩

omit [Field K] [Fintype K] in
lemma Clean.cut (hf : Clean F) (n : ℕ) : Clean (cutN n F) := by
  intro s D
  unfold cutN
  split
  · exact hf _ _
  exact ⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,map_zero _⟩

omit [Field K] [Fintype K] [CommRing R] [Fintype R] in
lemma Stops.add (hf : Stops n F) (hg : Stops n G) : Stops n (F+G) := by
  intro s hs D
  simp [hf s hs,hg s hs]

omit [Field K] [Fintype K] [CommRing R] [Fintype R] in
lemma Stops.smul (hf : Stops n F) (a : ℝ) : Stops n (a • F) := by
  intro s hs D
  simp [hf s hs]

omit [Field K] [Fintype K] [CommRing R] [Fintype R] in
lemma Stops.cut (n : ℕ) (F : HeckeFamily K R) : Stops n (cutN n F) := by
  intro s hs D
  simp [cutN,not_lt.mpr hs]

omit [CommRing R] in
lemma pairN_cut (n : ℕ) (F G : HeckeFamily K R) : pairN n F (cutN n G) = pairN n F G := by
  exact sum_congr rfl fun s hs => by simp [cutN,mem_range.mp hs]

end DSWBlock.Plane

end

end zFamilyOps

section zBalancedBound

/-! Square-root bound for the part with vanishing trivial and Steinberg
moments. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ} {H : K[X]} {ψ : K → ℂ}

def size (f : Arr K → ℂ) := ∑ M, ‖f M‖

omit [Field K] in
lemma size_nonneg (f : Arr K → ℂ) : 0 ≤ size f := sum_nonneg (fun _ _ => norm_nonneg _)

omit [Field K] in
lemma at_size (f : Arr K → ℂ) (M : Arr K) : ‖f M‖ ≤ size f :=
  single_le_sum (f := fun A => ‖f A‖) (fun _ _ => norm_nonneg _) (mem_univ M)

lemma at_trace (f : Arr K → ℂ) (a : K) : ‖tracePart f a‖ ≤ size f := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun M _ => ?_)
  by_cases he : half M=a <;> simp [he]

lemma sign_norm (hd : D ≠ 0) : ‖qSign K D‖ = 1 := by
  have hh := congrArg norm (qSign_sq hd)
  rw [norm_pow,norm_one] at hh
  nlinarith [norm_nonneg (qSign K D)]

lemma at_fibre (hd : D ≠ 0) (h : K) (f : Arr K → ℂ) (a b : K) :
    ‖fibre D h f a b‖ ≤ size f := by
  unfold fibre
  split
  · rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_two]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div,norm_mul,sign_norm hd,one_mul,Complex.norm_natCast]
      have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
      exact (div_le_self (norm_nonneg _) hq).trans (at_trace _ _)
    split
    · exact at_size _ _
    rw [norm_zero]
    exact size_nonneg _
  rw [norm_zero]
  exact size_nonneg _

lemma fibre_bound (Q : Quad K) (h : K) (f : Arr K → ℂ) (hd : D ≠ 0) (m : ℕ)
    (hc : ((solutions m H D).card:ℝ) ≤ Q.weight H) :
    ‖signed D ^ (m+1) * ∑ z ∈ solutions m H D, fibre D h f z.1.1 z.1.2‖ ≤
      (Fintype.card K:ℝ)^(m+1) * (Q.weight H * size f) := by
  rw [norm_mul,norm_pow,signed,norm_mul,sign_norm hd,one_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ solutions m H D, size f := sum_le_sum fun z _ => at_fibre hd _ _ _ _
    _ = _ * size f := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (size_nonneg _)

theorem balanced_bound (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hh : h ≠ 0) (hf : Balanced h f) (hH : H ≠ 0) (m : ℕ) :
    ‖∑ z ∈ matrices m H, f (assemble z.1)‖ ≤
      2 * (Fintype.card K:ℝ)^(m+1) * (Q.weight H * size f) := by
  rw [norm_identity ho hψ Q.sign hh hf,mul_assoc,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [signed_one] using
      fibre_bound Q h f one_ne_zero m (Q.split_count ho hH m)
  exact fibre_bound Q h f (nonsquare_ne Q.sign) m (Q.nonsplit_count ho hH m)

end DSWBlock.Transfer

end

end zBalancedBound

section zCoeffMatrix

/-! Reconstructing matrix polynomials from independent endpoint and
interior coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {n m : ℕ} {P : K[X]} {A B : Arr K[X]}

def layer (i : ℕ) (A : Arr K[X]) : Arr K :=
  ⟨A.a.coeff i,A.b.coeff i,A.c.coeff i,A.d.coeff i⟩

lemma layer_ext (h : ∀ i, layer i A = layer i B) : A=B := by
  apply Arr.ext <;> ext i
  · exact congrArg Arr.a (h i)
  · exact congrArg Arr.b (h i)
  · exact congrArg Arr.c (h i)
  · exact congrArg Arr.d (h i)

lemma layer_zero (A : Arr K[X]) : layer 0 A=A.map (evalRingHom 0) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [layer,Arr.map,coeff_zero_eq_eval_zero]

lemma layer_edge (n : ℕ) (A : Arr K[X]) : layer n A=edge n n 0 0 A := by
  simp [layer,edge,rim]

lemma within_iff : Slot n 0 P ↔ P.natDegree ≤ n := by
  by_cases hp : P=0 <;> simp [hp,Slot]

lemma layers_shape : Shape n n 0 0 A ↔ ∀ i, n < i → layer i A=Arr.scalar 0 := by
  constructor
  · intro h i hi
    apply Arr.ext
    · exact natDegree_le_iff_coeff_eq_zero.mp (within_iff.mp h.a) i hi
    · exact natDegree_le_iff_coeff_eq_zero.mp (within_iff.mp h.b) i hi
    · exact natDegree_le_iff_coeff_eq_zero.mp (within_iff.mp h.c) i hi
    · exact natDegree_le_iff_coeff_eq_zero.mp (within_iff.mp h.d) i hi
  intro h
  constructor <;> apply within_iff.mpr <;> apply natDegree_le_iff_coeff_eq_zero.mpr <;>
    intro i hi
  · exact congrArg Arr.a (h i hi)
  · exact congrArg Arr.b (h i hi)
  · exact congrArg Arr.c (h i hi)
  · exact congrArg Arr.d (h i hi)

lemma layer_assemble (i : ℕ) (A : Arr K[X]) :
    layer i (assemble A) = assemble (layer i A) := by
  simp [layer,assemble]

def unpack (A : Arr K[X]) : Arr K[X] :=
  ⟨C 2⁻¹*(A.a+A.d),C 2⁻¹*(A.a-A.d),C 2⁻¹*(A.b-A.c),C 2⁻¹*(A.b+A.c)⟩

lemma layer_unpack (i : ℕ) (A : Arr K[X]) : layer i (unpack A) = dissect (layer i A) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [layer,unpack,dissect,half,div_eq_mul_inv,mul_comm]

lemma assembled (ht : (2:K) ≠ 0) (A : Arr K[X]) : assemble (unpack A)=A := by
  apply layer_ext
  intro i
  rw [layer_assemble,layer_unpack]
  exact (recombine ht).right_inv _

lemma assemble_inj (ht : (2:K) ≠ 0) (h : assemble A=assemble B) : A=B := by
  apply layer_ext
  intro i
  apply (recombine ht).injective
  change assemble (layer i A) = assemble (layer i B)
  rw [← layer_assemble,← layer_assemble,h]

lemma entries_inj {z y : FourData K m} (e : entries z.1 z.2=entries y.1 y.2) : z=y := by
  have ha := component_inj (congrArg Arr.a e)
  have hb := component_inj (congrArg Arr.b e)
  have hc := component_inj (congrArg Arr.c e)
  have hd := component_inj (congrArg Arr.d e)
  exact Prod.ext (Arr.ext ha.1 hb.1 hc.1 hd.1) (Arr.ext ha.2 hb.2 hc.2 hd.2)

end DSWBlock.Transfer

end

end zCoeffMatrix

section zCentral

/-! Application of the binary norm estimate to the central frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m n : ℕ} {A : Arr K[X]} {H : K[X]}

def monicMatrix (z : FourData K m) := assemble (entries z.1 z.2)

lemma monicMatrix_spec (z : FourData K m) :
    Shape (m+1) (m+1) 0 0 (monicMatrix z) ∧
    layer (m+1) (monicMatrix z) = 1 ∧ layer 0 (monicMatrix z) = assemble z.1 := by
  have he : Shape (m+1) (m+1) 0 0 (entries z.1 z.2) :=
    ⟨within_iff.mpr (within _ _ _),within_iff.mpr (within _ _ _),
      within_iff.mpr (within _ _ _),within_iff.mpr (within _ _ _)⟩
  refine ⟨layers_shape.mpr (fun i hi => ?_),?_,?_⟩
  · rw [monicMatrix,layer_assemble,layers_shape.mp he i hi]
    simp [assemble,Arr.scalar]
  · (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [monicMatrix,layer,entries,assemble]
  rw [monicMatrix,layer_assemble]
  simp [layer,entries]

lemma monicMatrix_surj (ht : (2:K) ≠ 0) (hA : Shape (m+1) (m+1) 0 0 A)
    (he : layer (m+1) A=1) : ∃ z : FourData K m, monicMatrix z=A := by
  have hu : Shape (m+1) (m+1) 0 0 (unpack A) := by
    apply layers_shape.mpr
    intro i hi
    rw [layer_unpack,layers_shape.mp hA i hi]
    simp [dissect,half,Arr.scalar]
  have ha : layer (m+1) (unpack A) = axis 1 := by
    apply (recombine ht).injective
    change assemble _ = assemble _
    rw [← layer_assemble,assembled ht,he,assemble_axis,Arr.scalar_one]
  obtain ⟨a,ea⟩ := component_surj (within_iff.mp hu.a) (congrArg Arr.a ha)
  obtain ⟨b,eb⟩ := component_surj (within_iff.mp hu.b) (congrArg Arr.b ha)
  obtain ⟨c,ec⟩ := component_surj (within_iff.mp hu.c) (congrArg Arr.c ha)
  obtain ⟨d,ed⟩ := component_surj (within_iff.mp hu.d) (congrArg Arr.d ha)
  have ev : entries (layer 0 (unpack A)) ⟨a,b,c,d⟩ = unpack A := Arr.ext ea eb ec ed
  exact ⟨(layer 0 (unpack A),⟨a,b,c,d⟩), (congrArg assemble ev).trans (assembled ht _)⟩

variable [Fintype K]

lemma central_iff : A ∈ framed n n 0 0 H 1 ↔ A.det=H ∧ Shape n n 0 0 A ∧ layer n A=1 := by
  rw [framed,mem_filter,mem_bases,layer_edge]
  exact ⟨fun ⟨⟨h,h'⟩,e⟩ => ⟨h,h'.toShape,e⟩,
    fun ⟨h,h',e⟩ => ⟨⟨h,⟨h',by rw [e,Arr.det_one]; exact one_ne_zero⟩⟩,e⟩⟩

theorem central_sum (ht : (2:K) ≠ 0) (m : ℕ) (H : K[X]) (f : Arr K → ℂ) :
    (∑ z ∈ matrices m H, f (assemble z.1)) =
      ∑ A ∈ framed (m+1) (m+1) 0 0 H 1, f (layer 0 A) := by
  refine sum_bij (fun z _ => monicMatrix z)
    (fun z hz => central_iff.mpr ⟨(mem_filter.mp hz).2,(monicMatrix_spec z).1,
      (monicMatrix_spec z).2.1⟩)
    (fun _ _ _ _ h => entries_inj (assemble_inj ht h)) ?_
    (fun z _ => congrArg f (monicMatrix_spec z).2.2.symm)
  intro A hA
  obtain ⟨hd,hs,he⟩ := central_iff.mp hA
  obtain ⟨z,rfl⟩ := monicMatrix_surj ht hs he
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩

end DSWBlock.Transfer

end

end zCentral

section zSteinbergTrace

/-! Two first columns at a prescribed determinant. The difference of
the two sums separates the Steinberg moment from the trivial moment. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h : K}

lemma mult_pair_card (hh : h ≠ 0) :
    (∑ z : K × K, if z.1*z.2=h then (1:ℂ) else 0) = (Fintype.card K:ℂ) - 1 := by
  rw [Fintype.sum_prod_type,← units_sum_field]
  have hu (a : Kˣ) : (∑ b, if (a:K)*b=h then (1:ℂ) else 0) = 1 := by
    rw [sum_eq_single_of_mem (h/a) (mem_univ _)]
    · simp [mul_div_cancel₀ h a.ne_zero]
    intro b _ hb
    rw [ite_eq_right]
    exact fun he => hb ((eq_div_iff a.ne_zero).mpr ((mul_comm _ _).trans he))
  simp only [hu,sum_const,card_univ,nsmul_eq_mul,mul_one,zero_mul,
    ite_eq_right (Ne.symm hh),mul_zero,add_zero,Fintype.card_units,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one]

lemma sign_total (ho : Odd (Fintype.card K)) (hh : h ≠ 0) :
    (∑ a, qSign K (a^2-h)) = -1 := by
  have he : (∑ z : K × K, if binorm 1 z.1 z.2=h then (1:ℂ) else 0) =
      (Fintype.card K:ℂ) - 1 := by
    refine Eq.trans ?_ (mult_pair_card hh)
    refine Fintype.sum_equiv (plusMinus (two_ne ho)) _ _ fun z => ?_
    simp only [plusMinus,Equiv.coe_fn_mk]
    rw [show binorm 1 z.1 z.2 = (z.1+z.2)*(z.1-z.2) by unfold binorm; ring]
    congr 1
  rw [Fintype.sum_prod_type] at he
  simp only [count_binorm ho one_ne_zero,qSign_one,one_mul,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one] at he
  linear_combination he

def line (h c b : K) : Arr K := ⟨1,b,c,h+b*c⟩

lemma st_first (ho : Odd (Fintype.card K)) (h : K) :
    (∑ b, st h (line h 0 b)) = Fintype.card K := by
  have ht := two_ne ho
  by_cases hh : h=1
  · subst h
    have hs (b : K) : half (line 1 0 b)=1 := by
      simp only [half,line,mul_zero,add_zero,one_add_one_eq_two,div_self ht]
    have hd (b : K) : line 1 0 b = Arr.scalar (1:K) ↔ b=0 := by
      simp [line,Arr.scalar]
    simp only [st,hs,hd]
    simp
  have hd (b : K) : line h 0 b ≠ Arr.scalar (half (line h 0 b)) := by
    intro e
    have hv := (congrArg Arr.d e).trans (congrArg Arr.a e).symm
    exact hh (by simpa [line] using hv)
  have hs (b : K) : half (line h 0 b)^2-h = ((1-h)/2)^2 := by
    simp only [half,line]
    field_simp
    ring
  have hne := div_ne_zero (sub_ne_zero.mpr (Ne.symm hh)) ht
  have he : qSign K (((1-h)/2)^2) = 1 := by rw [sq,qSign_mul,← sq,qSign_sq hne]
  simp only [st,hd,ite_false,hs,he,add_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_one]

lemma st_other (ho : Odd (Fintype.card K)) (hh : h ≠ 0) :
    (∑ b, st h (line h 1 b)) = -1 := by
  have ht := two_ne ho
  let e : Equiv.Perm K :=
    { toFun := fun b => (1+(h+b))/2
      invFun := fun t => 2*t-1-h
      left_inv := fun b => by field_simp; ring
      right_inv := fun t => by field_simp; ring }
  refine Eq.trans ?_ (sign_total ho hh)
  refine Fintype.sum_equiv e _ _ fun b => ?_
  have he : line h 1 b ≠ Arr.scalar (half (line h 1 b)) :=
    fun h => one_ne_zero (congrArg Arr.c h)
  rw [st,ite_eq_right he,add_zero]
  simp [e,line,half]

end DSWBlock.Transfer

end

end zSteinbergTrace
