import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup066CoverPeak
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup064CoverTwistFrame
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zOrbitHeights

/-! A cyclic path with two edges must run between heights zero and one. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

omit [Fintype (AdjoinRoot Q)] in
lemma edge_above (hd : P.natDegree=1) (hb : B ∈ links s t P) (hs : 0<s) (ht : 0<t) :
    B.c=0 := by
  have hh := (link_deg hb).1
  exact (link_tight hb).c.resolve_right (by omega)

lemma no_two (hp : Irreducible P) (hd : P.natDegree=1) (ht : P.map θ=P)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (hne : ¬(s=0 ∧ t=1 ∨ s=1 ∧ t=0)) : twoEdges θ ρ P s t=0 := by
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sum_eq_zero fun B hb =>
    sum_eq_zero fun A ha => ?_))
  obtain ⟨he,_,_,_⟩ := link_deg hb
  have hs : 0<s := by omega
  have hu : 0<t := by omega
  have hx : (A*B).c=0 := by rw [mul_c,edge_above hd ha hu hs,edge_above hd hb hs hu,zero_mul,
    mul_zero,add_zero]
  have hg := (link_mul ha hb).1
  have h₀ := (link_deg hg).1
  rw [natDegree_mul hp.ne_zero hp.ne_zero] at h₀
  have hg' := (link_tight hg).toShape
  rw [show drift s s (P*P)=1 by omega] at hg'
  rw [cyclic,ite_eq_left (triangular_tail hp ht hd (link_det hg) hg' hx),zero_mul]

lemma two_root (hp : Irreducible P) (hd : P.natDegree=1) (ht : P.map θ=P)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q) :
    loopAt θ P (markings θ ρ) (P*P) 0 = twoEdges θ ρ P 0 1 := by
  rw [loop_two hp,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  exact fun _ _ h => no_two hp hd ht ρ (by omega)

end DSWBlock.Cover

end

end zOrbitHeights

section zOrbitParity

/-! The complete two-step cyclic table is twice its contribution at height zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma two_heights (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (ht : P.map θ=P) (hq : Q.Monic) (hc : IsCoprime Q P)
    (hr : Honors (res Q) (frob θ) ρ) :
    count (cycles θ ρ P 1 2) =
      2 * loopAt θ P (markings θ ρ) (P*P) 0 := by
  have he : loopAt θ P (markings θ ρ) (P*P) 1 = twoEdges θ ρ P 1 0 := by
    rw [loop_two hp,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    exact fun _ _ h => no_two hp hd ht ρ (by omega)
  rw [← marked_loops hd,loopMass,mul_one,pow_two,sum_range_succ,sum_range_succ,
    sum_range_zero,zero_add,he,twoEdges_swap hp hm ht hq hc hr 1 0,two_root hp hd ht,two_mul]

lemma loop_root (hd : P.natDegree=1)
    (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) :
    loopAt θ P (markings θ ρ) (P*P) 0 =
      volume K 0 * ∑ g : SL K, ∑ M ∈ oneFrame θ g (P*P) 0 1,
        cyclic θ P M*(fixedLines ρ (M.map (res Q))).card := by
  let test := fun M : Arr K[X] => ¬Tail (frob θ) P M
  have hH : (P*P).natDegree=2*1 := by
    have hP : P≠0 := fun h => by rw [h,natDegree_zero] at hd;omega
    rw [natDegree_mul hP hP,hd]
  have he := markings_entries hH 0 test θ ρ
  rw [entries_marked,Nat.cast_sum] at he
  simp_rw [Nat.cast_sum,sum_filter] at he
  rw [loopAt]
  congr 1
  have hh (M : Arr K[X]) [Decidable (test M)] (v : ℝ) : (if test M then v else 0) = cyclic θ P M*v := by
    by_cases hh : Tail (frob θ) P M <;> simp [test,cyclic,hh]
  simpa only [hh] using he.symm

end DSWBlock.Cover

end

end zOrbitParity

section zOrbitGauge

/-! Changing a constant frame by a twisted conjugation. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
open Congruence
variable {g h : SL K}

def baseMatrix (g : SL K) := (mat g).map (C : K →+* K[X])
def reframe (θ : K →+* K) (g : SL K) (M : Arr K[X]) :=
  (baseMatrix g).map (frob θ)*M*baseMatrix g⁻¹

lemma base_det (g : SL K) : (baseMatrix g).det=1 := by simp [baseMatrix]

lemma base_mul (g h : SL K) : baseMatrix (g*h)=baseMatrix g*baseMatrix h := by
  rw [baseMatrix,mat_mul,Arr.map_mul]
  rfl

lemma base_one (K : Type) [Field K] : baseMatrix (1:SL K)=1 := by simp [baseMatrix]

lemma reframe_mul (θ : K →+* K) (g h : SL K) (M : Arr K[X]) :
    reframe θ g (reframe θ h M)=reframe θ (g*h) M := by
  rw [reframe,reframe,reframe,base_mul,mul_inv_rev,base_mul,Arr.map_mul]
  simp only [mul_assoc]

lemma reframe_one (θ : K →+* K) (M : Arr K[X]) : reframe θ 1 M=M := by
  simp [reframe,base_one]

lemma reframe_det (θ : K →+* K) (g : SL K) (M : Arr K[X]) : (reframe θ g M).det=M.det := by
  simp [reframe,base_det]

lemma base_top (g : SL K) : tip 0 0 0 (baseMatrix g) = mat g := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge,baseMatrix,rim,Arr.map]

lemma base_bound (g : SL K) : Bound 0 0 0 (baseMatrix g) := by
  constructor <;> simp [Slot,baseMatrix,Arr.map]

end DSWBlock.Cover

end

end zOrbitGauge

section zOrbitGaugeMove

/-! Twisted conjugation preserves the two-step degree box, the frame constraint and cyclicity. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
open Congruence
variable {g h : SL K}

lemma base_inv (g : SL K) : baseMatrix g⁻¹*baseMatrix g=1 := by
  rw [← base_mul,inv_mul_cancel,base_one]

lemma reframe_bound (θ : K →+* K) (g : SL K) (hM : Bound 0 0 1 M) :
    Bound 0 0 1 (reframe θ g M) :=
  bound_mul (r:=1) (k:=0)
    (bound_mul (r:=0) (k:=1) ((bound_map θ).mpr (base_bound g)) hM)
    (base_bound g⁻¹)

lemma reframe_top (θ : K →+* K) (g : SL K) (hM : Bound 0 0 1 M) :
    tip 0 0 1 (reframe θ g M) = (mat g).map θ*tip 0 0 1 M*mat g⁻¹ := by
  have h := (bound_map θ).mpr (base_bound g)
  have he := tip_mul (bound_mul h hM) (base_bound g⁻¹)
  rw [tip_mul h hM,tip_map,base_top,base_top] at he
  exact he

lemma tail_reframe (g : SL K) (h : Tail (frob θ) P M) : Tail (frob θ) P (reframe θ g M) := by
  have he : (reframe θ g M).map (frob θ)*reframe θ g M =
      ((baseMatrix g).map (frob θ)).map (frob θ) *
      (M.map (frob θ)*M)*baseMatrix g⁻¹ := by
    have hi : (baseMatrix g⁻¹).map (frob θ)*(baseMatrix g).map (frob θ)=1 := by
      rw [← Arr.map_mul,base_inv,Arr.map_one]
    rw [reframe,Arr.map_mul,Arr.map_mul,mul_assoc _ ((baseMatrix g⁻¹).map (frob θ))]
    simp only [mul_assoc]
    rw [← mul_assoc ((baseMatrix g⁻¹).map (frob θ)),hi,one_mul]
  rw [Tail,he]
  exact (h.left _).right _

lemma cyclic_reframe (θ : K →+* K) (P : K[X]) (g : SL K) (M : Arr K[X]) :
    cyclic θ P (reframe θ g M)=cyclic θ P M := by
  have he : Tail (frob θ) P (reframe θ g M) ↔ Tail (frob θ) P M :=
    ⟨fun h => by simpa only [reframe_mul,inv_mul_cancel,reframe_one] using tail_reframe g⁻¹ h,
      tail_reframe g⟩
  rw [cyclic,cyclic,he]

end DSWBlock.Cover

end

end zOrbitGaugeMove

section zOrbitGaugeSum

/-! All frame fibers contribute equally at the root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

omit [Fintype K] in
lemma reframe_lines (hq : Q.Monic) (hr : Honors (res Q) (frob θ) ρ)
    (g : SL K) (M : Arr K[X]) :
    (fixedLines ρ ((reframe θ g M).map (res Q))).card =
      (fixedLines ρ (M.map (res Q))).card := by
  have := quotient_artinian hq
  have hu : IsUnit ((baseMatrix g).map (res Q)).det := by simp [base_det]
  have he := rotate_lines ρ hu ((M*baseMatrix g⁻¹).map (res Q))
  rw [← Arr.map_mul,mul_assoc,base_inv,mul_one,← hr.arr,← Arr.map_mul,← mul_assoc] at he
  exact he.symm

lemma reframe_member (g h : SL K) (hz : M ∈ oneFrame θ h H 0 1) :
    reframe θ g M ∈ oneFrame θ (g*h) H 0 1 := by
  obtain ⟨hd,hb,he⟩ := mem_oneFrame.mp hz
  apply mem_oneFrame.mpr
  rw [reframe_det,reframe_top _ _ hb,mat_mul,Arr.map_mul,hd,mul_assoc _ (mat g⁻¹),
    ← mul_assoc (mat g⁻¹),← mat_mul,inv_mul_cancel,mat_one,one_mul,mul_assoc,he]
  exact ⟨rfl,reframe_bound _ _ hb,rfl⟩

lemma same_frame_sum (hq : Q.Monic) (hr : Honors (res Q) (frob θ) ρ)
    (P : K[X]) (g : SL K) :
    (∑ M ∈ oneFrame θ 1 (P*P) 0 1, cyclic θ P M*(fixedLines ρ (M.map (res Q))).card) =
      ∑ M ∈ oneFrame θ g (P*P) 0 1, cyclic θ P M*(fixedLines ρ (M.map (res Q))).card := by
  apply sum_nbij' (reframe θ g) (reframe θ g⁻¹)
  · exact fun _ h => by simpa only [mul_one] using reframe_member g 1 h
  · exact fun _ h => by simpa only [inv_mul_cancel] using reframe_member g⁻¹ g h
  · exact fun _ _ => by simp only [reframe_mul,inv_mul_cancel,reframe_one]
  · exact fun _ _ => by simp only [reframe_mul,mul_inv_cancel,reframe_one]
  exact fun M _ => by rw [cyclic_reframe,reframe_lines hq hr]

end DSWBlock.Cover

end

end zOrbitGaugeSum

section zJetGauge

/-! Twisted conjugation removes the frame without changing the scalar condition. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

open Congruence
variable {d : ℕ}

omit [Fintype K] in
lemma token_reframe (hd : θ^d=1) (Q : K[X]) (g : SL K) (h : Bound 0 0 1 M) :
    Token θ Q d 0 1 M ↔ Token θ Q d 0 1 (reframe θ g M) := by
  have he : (baseMatrix g).map (frob θ)*M=reframe θ g M*baseMatrix g := by
    rw [reframe,mul_assoc,base_inv,mul_one]
  apply token_transport hd (base_bound g) _ h (reframe_bound θ g h) he
  rw [jet_one (base_bound g) (base_det g),mul_zero,pow_zero,dswRoot_map_one]
  exact isUnit_one

def tokenValue (θ : K →+* K) (Q : K[X]) (d : ℕ) (M : Arr K[X]) : ℝ :=
  if Token θ Q d 0 1 M then cyclic θ X M else 0

lemma frame_tokens (hd : θ^d=1) (Q : K[X]) (g : SL K) :
    (∑ M ∈ oneFrame θ 1 (X*X) 0 1, tokenValue θ Q d M) =
      ∑ M ∈ oneFrame θ g (X*X) 0 1, tokenValue θ Q d M := by
  apply sum_nbij' (reframe θ g) (reframe θ g⁻¹)
  · exact fun _ h => by simpa only [mul_one] using reframe_member g 1 h
  · exact fun _ h => by simpa only [inv_mul_cancel] using reframe_member g⁻¹ g h
  · exact fun _ _ => by simp only [reframe_mul,inv_mul_cancel,reframe_one]
  · exact fun _ _ => by simp only [reframe_mul,mul_inv_cancel,reframe_one]
  exact fun M h => by
    rw [tokenValue,tokenValue,cyclic_reframe,token_reframe hd Q g (mem_oneFrame.mp h).2.1]

end DSWBlock.Cover

end

end zJetGauge

section zOrbitNil

/-! A rank two nilpotent shift describes a degree-one packet with identity leading frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
open Congruence
variable {g h : SL K}

def nilShift (P : K[X]) (N : Arr K) := scalar P + N.map C

lemma nilShift_inj (P : K[X]) : Function.Injective (nilShift P) := by
  intro U V h
  exact matrix_inj Polynomial.C_injective (add_left_cancel h)

lemma nilShift_det (P : K[X]) (N : Arr K) :
    (nilShift P N).det=P*P+P*C (tr N)+C N.det := by
  simp [nilShift,Arr.det,scalar,tr,Arr.map]
  ring

lemma nilShift_bound (hd : P.natDegree=1) (N : Arr K) : Bound 0 0 1 (nilShift P N) := by
  have h := bound_scalar 0 P
  rw [hd] at h
  have hb : Bound 0 0 1 (N.map (C : K →+* K[X])) := by
    constructor <;> simp [Slot,Arr.map]
  exact ⟨h.a.add hb.a,h.b.add hb.b,h.c.add hb.c,h.d.add hb.d⟩

lemma nilShift_tip (hm : P.Monic) (hd : P.natDegree=1) (N : Arr K) :
    tip 0 0 1 (nilShift P N)=1 := by
  have hh := tip_scalar 0 hm
  rw [hd] at hh
  rw [← hh]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [nilShift,tip,edge,Arr.map,rim]

lemma exists_nilShift (hm : P.Monic) (hd : P.natDegree=1)
    (hb : Bound 0 0 1 M) (hf : tip 0 0 1 M=1) :
    ∃ N, M=nilShift P N := by
  have he := bound_scalar 0 P
  have ht := tip_scalar 0 hm
  rw [hd] at he ht
  have hv : Bound 0 0 1 (M-scalar P) :=
    by
      constructor <;> simp only [sub_a,sub_b,sub_c,sub_d]
      · exact hb.a.sub he.a
      · exact hb.b.sub he.b
      · exact hb.c.sub he.c
      exact hb.d.sub he.d
  have hg : tip 0 0 1 (M-scalar P)=0 := by
    rw [show tip 0 0 1 (M-scalar P) = tip 0 0 1 M-tip 0 0 1 (scalar P) by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge],hf,ht,sub_self]
  have hy := lower_bound hv hg (by decide)
  let B := M-scalar P
  refine ⟨⟨rim 0 0 B.a,rim 0 0 B.b,rim 0 0 B.c,rim 0 0 B.d⟩,?_⟩
  rw [nilShift,add_comm,← sub_eq_iff_eq_add]
  exact Arr.ext hy.a.constant.symm hy.b.constant.symm hy.c.constant.symm hy.d.constant.symm

end DSWBlock.Cover

end

end zOrbitNil

section zOrbitCone

/-! Identification of the identity-frame packet and the condition for a cyclic return. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
open Congruence
variable {g h : SL K}

lemma shift_iff (hm : P.Monic) (hd : P.natDegree=1) (N : Arr K) :
    (nilShift P N).det=P*P ↔ tr N=0 ∧ N.det=0 := by
  rw [nilShift_det,add_assoc,add_eq_left]
  constructor
  · intro h
    have hh := congrArg (fun p : K[X] => p.coeff 1) h
    have hl : P.coeff 1=1 := by rw [← hd];exact hm
    simp only [coeff_add,coeff_mul_C,hl,one_mul,coeff_C,one_ne_zero,↓reduceIte,add_zero,
      coeff_zero] at hh
    refine ⟨hh,?_⟩
    simpa only [hh,dswRoot_map_zero,mul_zero,zero_add,Polynomial.C_eq_zero] using h
  rintro ⟨h,t⟩
  simp [h,t]

lemma shift_comp (ht : P.map θ=P) (N : Arr K) :
    (nilShift P N).map (frob θ) = nilShift P (N.map θ) := by
  rw [nilShift,map_sum,map_scalar,show frob θ P=P from ht,nilShift]
  congr 1
  apply Arr.ext <;> simp only [Arr.map] <;> exact Polynomial.map_C θ

lemma shift_tail (hd : P.natDegree=1) (ht : P.map θ=P) (N : Arr K) :
    Tail (frob θ) P (nilShift P N) ↔ N.map θ*N=0 := by
  rw [Tail,shift_comp ht,div_zero,Arr.map_mul,nilShift,nilShift,map_sum,map_sum,map_scalar,
    AdjoinRoot.mk_self,scalar_zero,zero_add,zero_add,← Arr.map_mul,← Arr.map_mul]
  rw [div_zero.symm,div_iff_blank]
  have hu (a : K) : P ∣ C a ↔ a=0 := by
    refine ⟨fun h => Classical.byContradiction fun ha => ?_,fun h => by simp [h]⟩
    have hz := natDegree_le_of_dvd h (Polynomial.C_ne_zero.mpr ha)
    rw [natDegree_C,hd] at hz
    omega
  simp only [Arr.Blank,Arr.map,AdjoinRoot.mk_eq_zero,hu]
  exact ⟨fun h => Arr.ext h.1 h.2.1 h.2.2.1 h.2.2.2,fun h => by rw [h];exact ⟨rfl,rfl,rfl,rfl⟩⟩

end DSWBlock.Cover

end

end zOrbitCone

section zOrbitSurface

/-! The twisted marked trace at a linear prime is a sum over the nilpotent cone. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

def cone (K : Type) [Field K] [Fintype K] :=
    (univ : Finset (Arr K)).filter fun N => tr N=0 ∧ N.det=0

def surface (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (P : K[X]) : ℝ :=
    ∑ N ∈ cone K, if N.map θ*N=0 then 0 else
      ((fixedLines ρ ((nilShift P N).map (res Q))).card:ℝ)

lemma shift_mem (hm : P.Monic) (hd : P.natDegree=1) (θ : K →+* K) (N : Arr K) :
    nilShift P N ∈ oneFrame θ 1 (P*P) 0 1 ↔ N ∈ cone K := by
  rw [mem_oneFrame,shift_iff hm hd,nilShift_tip hm hd,mat_one,Arr.map_one,mul_one]
  simp [cone,nilShift_bound hd]

lemma surface_eq (hm : P.Monic) (hd : P.natDegree=1) (ht : P.map θ=P)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q) :
    surface θ ρ P = ∑ M ∈ oneFrame θ 1 (P*P) 0 1,
      cyclic θ P M * (fixedLines ρ (M.map (res Q))).card := by
  apply sum_bij (fun N _ => nilShift P N)
  · exact fun N => (shift_mem hm hd θ N).mpr
  · exact fun _ _ _ _ h => nilShift_inj P h
  · intro M hM
    obtain ⟨_,hb,hf⟩ := mem_oneFrame.mp hM
    rw [mat_one,mul_one,Arr.map_one] at hf
    obtain ⟨N,rfl⟩ := exists_nilShift hm hd hb hf
    exact ⟨N,(shift_mem hm hd _ _).mp hM,rfl⟩
  intro N _
  rw [cyclic,shift_tail hd ht,ite_mul,zero_mul,one_mul]

theorem two_surface (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (ht : P.map θ=P) (hq : Q.Monic) (hc : IsCoprime Q P)
    (hr : Honors (res Q) (frob θ) ρ) :
    count (cycles θ ρ P 1 2) = 2 * surface θ ρ P := by
  rw [two_heights hp hm hd ht hq hc hr,loop_root hd,surface_eq hm hd ht]
  conv_lhs =>
    rhs
    rhs
    arg 2
    ext g
    rw [← same_frame_sum hq hr P g]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc (volume K 0),← frameWeight,
    frameWeight_zero,one_mul]

end DSWBlock.Cover

end

end zOrbitSurface

section zJetPath

/-! Scalar normalization at X leaves the reversed matrix unchanged, giving the return recurrence. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

omit [Fintype K] in
lemma jet_X (s : ℕ) : jet s s 1 (scalar (X:K[X]))=1 := by
  have he : reflect 1 (X:K[X]) = 1 := by simp
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [jet,mirror,scalar,he]

lemma jet_dilate (Q : K[X]) (h : M ∈ links s s H) :
    jetMark (RingHom.id K) Q 1 s (scalar X*M)=jetMark (RingHom.id K) Q 1 s M := by
  have hf := scalar_lift (monic_X (R:=K)) h
  have hn := (link_tight h).deg.1
  rw [link_det h] at hn
  have hd : drift s s (H*(X*X))=1+drift s s H := by
    unfold drift
    rw [natDegree_mul hn (mul_ne_zero X_ne_zero X_ne_zero),
      natDegree_mul X_ne_zero X_ne_zero,natDegree_X];omega
  have hh : Bound s s 1 (scalar (X:K[X])) := by
    simpa only [natDegree_X] using bound_scalar s (X:K[X])
  rw [jetMark,jetMark,link_det hf.1,link_det h,hf.2,hd,token_id,token_id,Seal,Seal,
    jet_comp hh (link_tight h).toShape,jet_X,one_mul]

theorem jet_weight (Q : K[X]) : PathWeight (RingHom.id K) X (jetMark (RingHom.id K) Q 1) := by
  refine ⟨fun s M => by unfold jetMark;split <;> simp,jet_dilate Q,?_⟩
  intro s t H M B hm hb
  have ha := link_frob (Polynomial.map_X (RingHom.id K)) hb
  rw [sandwichAt,token_rotate (pow_one (RingHom.id K)) Q (link_mul (link_adj ha) hm).1 hb,
    ← mul_assoc,mul_adj,link_det ha,jet_dilate Q hm]

end DSWBlock.Cover

end

end zJetPath

section zJetCone

/-! The surface consists of nilpotent matrices whose ordered product is scalar after reduction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

def straight (N : Arr K) : Arr K[X] := 1 + N.map C * scalar X

def scalarCone (θ : K →+* K) (V : K[X]) (d : ℕ) :=
  (cone K).filter fun N => ScalarAt V (orbit (frob θ) (straight N) d)

omit [Fintype K] in
lemma reverse_nil (N : Arr K) : jet 0 0 1 (nilShift X N)=straight N := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [straight,jet,mirror,nilShift,reflect_add,reflect_C,Arr.map,scalar]

omit [Fintype K] in
lemma token_nil (θ : K →+* K) (V : K[X]) (d : ℕ) (N : Arr K) :
    Token θ V d 0 1 (nilShift X N) ↔ ScalarAt V (orbit (frob θ) (straight N) d) := by
  rw [Token,Seal,jet_orbit (nilShift_bound natDegree_X _) θ d,reverse_nil]

lemma scalar_count (θ : K →+* K) (V : K[X]) (d : ℕ) :
    (∑ M ∈ oneFrame θ 1 (X*X) 0 1, tokenValue θ V d M) ≤
      ((scalarCone θ V d).card:ℝ) := by
  have he : (∑ M ∈ oneFrame θ 1 (X*X) 0 1, tokenValue θ V d M) =
      ∑ N ∈ cone K, tokenValue θ V d (nilShift X N) := by
    symm
    apply sum_bij (fun N _ => nilShift X N)
    · exact fun _ h => (shift_mem monic_X natDegree_X θ _).mpr h
    · exact fun _ _ _ _ h => nilShift_inj X h
    · intro M h
      obtain ⟨_,hb,hf⟩ := mem_oneFrame.mp h
      rw [Congruence.mat_one,mul_one,Arr.map_one] at hf
      obtain ⟨N,rfl⟩ := exists_nilShift monic_X natDegree_X hb hf
      exact ⟨N,(shift_mem monic_X natDegree_X θ _).mp h,rfl⟩
    exact fun _ _ => rfl
  rw [he,scalarCone,← sum_boole]
  refine sum_le_sum fun N _ => ?_
  rw [tokenValue,token_nil]
  split
  · unfold cyclic;split <;> simp
  simp

end DSWBlock.Cover

end

end zJetCone

section zJetBraid

/-! The two-step decomposition for an arbitrary extra weight. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

def forkTwo (θ : K →+* K) (W : ℕ → Arr K[X] → ℝ) (P : K[X]) (s t : ℕ) : ℝ :=
  volume K s * (volume K t * ∑ B ∈ links s t P, ∑ A ∈ links t s P,
    cyclic θ P (A*B)*W s (A*B))

lemma fork_two (hp : Irreducible P) (θ : K →+* K) (W : ℕ → Arr K[X] → ℝ)
    (s : ℕ) :
    loopAt θ P W (P*P) s =
    ∑ t ∈ range (s+P.natDegree+1), forkTwo θ W P s t := by
  have h := path_sum hp P s s (fun M => cyclic θ P M * W s M)
  have he : (∑ M ∈ links s s (P*P), if (M.map (AdjoinRoot.mk P)).Blank
      then cyclic θ P M * W s M else 0)=0 := by
    refine sum_eq_zero fun M _ => ?_
    rw [← div_iff_blank]
    split
    next hv => simp [cyclic,Tail.of_div θ hv]
    rfl
  rw [he,nsmul_zero,add_zero] at h
  rw [loopAt,← h,mul_sum]
  exact sum_congr rfl fun _ _ => rfl

lemma fork_vanish (hp : Irreducible P) (hd : P.natDegree=1) (ht : P.map θ=P)
    (W : ℕ → Arr K[X] → ℝ)
    (hne : ¬(s=0 ∧ t=1 ∨ s=1 ∧ t=0)) : forkTwo θ W P s t=0 := by
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (sum_eq_zero fun B hb =>
    sum_eq_zero fun A ha => ?_))
  obtain ⟨he,_,_,_⟩ := link_deg hb
  have hs : 0<s := by omega
  have hu : 0<t := by omega
  have hx : (A*B).c=0 := by rw [mul_c,edge_above hd ha hu hs,edge_above hd hb hs hu,zero_mul,
    mul_zero,add_zero]
  have hg := (link_mul ha hb).1
  have h₀ := (link_deg hg).1
  rw [natDegree_mul hp.ne_zero hp.ne_zero] at h₀
  have hg' := (link_tight hg).toShape
  rw [show drift s s (P*P)=1 by omega] at hg'
  rw [cyclic,ite_eq_left (triangular_tail hp ht hd (link_det hg) hg' hx),zero_mul]

lemma fork_zero (hp : Irreducible P) (hd : P.natDegree=1) (ht : P.map θ=P)
    (W : ℕ → Arr K[X] → ℝ) :
    loopAt θ P W (P*P) 0 = forkTwo θ W P 0 1 := by
  rw [fork_two hp,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  exact fun _ _ h => fork_vanish hp hd ht W (by omega)

end DSWBlock.Cover

end

end zJetBraid

section zJetParity

/-! Each twisted cyclic trajectory of length two contributes equally at the two heights. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {d : ℕ}

lemma fork_flip (hd : θ^d=1) (Q : K[X]) (s t : ℕ) :
    forkTwo θ (jetMark θ Q d) X s t=forkTwo θ (jetMark θ Q d) X t s := by
  rw [forkTwo,forkTwo,mul_left_comm,sum_comm]
  refine congrArg (fun z => volume K t*(volume K s*z)) ?_
  refine sum_congr rfl fun A ha => ?_
  refine Eq.trans ?_ (sum_links_frob (s:=s) (t:=t) (Polynomial.map_X θ)
    (fun D => cyclic θ X (D*A)*jetMark θ Q d t (D*A)))
  refine sum_congr rfl fun B hb => ?_
  exact congrArg₂ (· * ·) (cyclic_flip irreducible_X (Polynomial.map_X θ)
    (link_det hb) (link_det ha)) (token_rotate hd Q ha hb)

lemma jet_parity (hd : θ^d=1) (Q : K[X]) :
    loopMass θ X (jetMark θ Q d) 2 1 =
      2 * loopAt θ X (jetMark θ Q d) (X*X) 0 := by
  have he : loopAt θ X (jetMark θ Q d) (X*X) 1 = forkTwo θ (jetMark θ Q d) X 1 0 := by
    rw [fork_two irreducible_X,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    exact fun _ _ h => fork_vanish irreducible_X natDegree_X (Polynomial.map_X θ) _ (by omega)
  rw [loopMass,mul_one,pow_two,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,he,
    fork_flip hd Q 1 0,fork_zero irreducible_X natDegree_X (Polynomial.map_X θ),two_mul]

end DSWBlock.Cover

end

end zJetParity

section zJetRoot

/-! Only the height-zero sum with identity frame is needed for the twisted count. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

open Congruence
variable {d : ℕ}

lemma token_root (θ : K →+* K) (Q : K[X]) (d : ℕ) :
    loopAt θ X (jetMark θ Q d) (X*X) 0 =
      volume K 0 * ∑ g : SL K, ∑ M ∈ oneFrame θ g (X*X) 0 1,
        tokenValue θ Q d M := by
  have hH : ((X:K[X])*X).natDegree=2*1 := by rw [← sq,natDegree_X_pow]
  rw [loopAt]
  simp_rw [frame_as_filter _ _ hH,sum_filter]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun M hm => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,jetMark,stamp,tokenValue]
  have he : drift 0 0 M.det=1 := by rw [link_det hm,drift,hH]
  rw [he]
  split <;> ring

lemma tokens_identity (hd : θ^d=1) (Q : K[X]) :
    loopMass θ X (jetMark θ Q d) 2 1 =
      2 * ∑ M ∈ oneFrame θ 1 (X*X) 0 1, tokenValue θ Q d M := by
  rw [jet_parity hd,token_root]
  conv_lhs =>
    rhs
    rhs
    arg 2
    ext g
    rw [← frame_tokens hd Q g]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc (volume K 0),← frameWeight,
    frameWeight_zero,one_mul]

end DSWBlock.Cover

end

end zJetRoot

section zJetVacant

/-! With the unit modulus the projective marking is unique. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

omit [Fintype K] [Fintype (AdjoinRoot Q)] in
lemma vacant (hq : Q=1) : Subsingleton (AdjoinRoot Q) := by
  apply subsingleton_of_zero_eq_one
  have h : AdjoinRoot.mk Q Q=0 := AdjoinRoot.mk_self
  subst Q
  rw [dswRoot_map_one] at h
  exact h.symm

omit [Fintype K] in
lemma blank_lines (hq : Q=1) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (C : Arr (AdjoinRoot Q)) : (fixedLines ρ C).card=1 := by
  have := vacant hq
  have := quotient_artinian (show Q.Monic by rw [hq];exact monic_one)
  apply card_eq_one.mpr
  refine ⟨(0,0),?_⟩
  ext z
  rw [mem_singleton,mem_fixedLines]
  obtain ⟨e,he⟩ := support_exists z.1
  exact ⟨fun _ => Subsingleton.elim _ _,fun _ =>
    ⟨⟨e,he,Subsingleton.elim _ _⟩,0,Subsingleton.elim _ _⟩⟩

lemma stamp_empty (hq : Q=1) (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (s : ℕ) (M : Arr K[X]) :
    markings θ ρ s M=(stamp θ (face s s M.det M):ℝ) := by
  rw [markings,blank_lines hq,Nat.cast_one,mul_one]

end DSWBlock.Cover

end

end zJetVacant

section zJetCount

/-! Summing a marked congruence at each height of the cyclic table. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma sum_subpack_at (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (H : K[X])
    (n r : ℕ) (B : ℕ → Arr K[X] → Prop) :
    count ((pack θ ρ H n r).filter fun z => B z.1 z.2.mat) =
      ∑ s ∈ range r, volume K s * ((entries θ ρ H s n).filter fun z => B s z.mat).card := by
  rw [pack,count,sum_filter,sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
    dsimp only
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj he).1.symm


variable {V : K[X]} {d : ℕ}

lemma counted (hq : Q=1) (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (V : K[X]) (d n k : ℕ) :
    count ((cycles θ ρ X n k).filter fun z => Token θ V d z.1 n z.2.mat) =
      loopMass θ X (jetMark θ V d) k n := by
  let f := fun s (M : Arr K[X]) => ¬Tail (frob θ) X M ∧ Token θ V d s n M
  rw [loopMass]
  refine Eq.trans ?_ ((sum_subpack_at θ ρ (X^(2*n)) n k f).trans ?_)
  · apply congrArg count
    ext z
    simp only [cycles,mem_filter,and_assoc,f]
  refine sum_congr rfl fun s _ => ?_
  erw [markings_entries (natDegree_X_pow (2*n)) s (f s) θ ρ,loopAt]
  congr 1
  refine sum_congr rfl fun M hm => ?_
  have he : drift s s ((X:K[X])^(2*n))=n := by unfold drift;rw [natDegree_X_pow];omega
  rw [jetMark,link_det hm,he,stamp_empty hq,link_det hm,cyclic]
  by_cases hh : Tail (frob θ) X M <;> simp [f,hh]

end DSWBlock.Cover

end

end zJetCount
