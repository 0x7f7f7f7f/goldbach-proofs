import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup030MixedCosets
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup029TorusFourier
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup021AffineStep

section zMixedNorm

/-! From the spectrum of the two torus sums to the norm on the centered subspace. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

private lemma op_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V} (ht : T.IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ μ x, T.HasEigenvector μ x → ‖μ‖ ≤ c)
    (x : V) : ‖T x‖ ≤ c*‖x‖ := by
  let b := ht.eigenvectorBasis rfl
  have ha (v : V) : ‖v‖^2 = ∑ i, ‖b.repr v i‖^2 :=
    (congrArg (· ^2) (b.repr.norm_map v).symm).trans (EuclideanSpace.norm_sq_eq _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,ha,ha x,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : b.repr (T x) i=(ht.eigenvalues rfl i : ℂ)*b.repr x i :=
    ht.eigenvectorBasis_apply_self_apply rfl x i
  rw [hb,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (he _ _ (ht.hasEigenvector_eigenvectorBasis rfl i)) _)
    (sq_nonneg _)

lemma mixed_norm (ho : Odd (Fintype.card K)) (hf : f ∈ pairs K) :
    ‖B.mixedOp f‖ ≤ ceiling K*‖f‖ :=
  op_bound B.pair_symm (by unfold ceiling; positivity) (B.pair_eigen ho) ⟨f,hf⟩

lemma tor_invariant (f : Func K) (z : Eˣ) : rightRep K (B.tor z) (B.torOp f)=B.torOp f := by
  simp only [torOp,LinearMap.sum_apply,map_sum,← mul_apply_eq_comp,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft z) (fun w => rightRep K (B.tor w) f)

lemma tor_scaled (hf : ∀ z, rightRep K (B.tor z) f=f) :
    B.torOp f=(Fintype.card Eˣ:ℂ) • f := by
  simp only [torOp,LinearMap.sum_apply,hf,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

lemma norm_self (f : Func K) : ‖⟪f,f⟫_ℂ‖=‖f‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

lemma tor_sq (f : Func K) : ‖B.torOp f‖^2 = (Fintype.card Eˣ:ℝ)*‖⟪B.torOp f,f⟫_ℂ‖ := by
  rw [← norm_self,← B.tor_inner,B.tor_scaled (B.tor_invariant f),
    inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_natCast]

lemma tor_norm (ho : Odd (Fintype.card K)) (hf : f ∈ pairs K) :
    ‖B.torOp f‖^2 ≤ (Fintype.card Eˣ:ℝ)*(4*Fintype.card K*‖f‖^2) := by
  rw [B.tor_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Kˣ:ℝ) by positivity)
  rw [← Complex.norm_natCast (Fintype.card Kˣ),← norm_mul,← B.mixed_inner f hf,
    Complex.norm_natCast]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (B.mixed_norm ho hf) (norm_nonneg _)).trans_eq ?_)
  unfold ceiling
  ring

end DSWBlock.Lin.Basis

end

end zMixedNorm

section zMixedAdjoint

/-! The rectangular operator between the two projective orbits. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

def project (f : Func K) := adjOp (rightRep K) 1 f

lemma project_apply (f : Func K) (a : Lin K) : project f a=∑ t, f (a*scale t) := by
  simp [project,adj_apply]

lemma project_mem (hf : ∀ z, rightRep K (B.tor z) f=f) (hs : ∑ a, f a=0) :
    project f ∈ pairs K := by
  refine ⟨fun z => ?_,adj_mem (rightRep K) 1 f,?_⟩
  · have he := hf (incl K E z)
    rw [B.tor_incl] at he
    simp only [project,adjOp,LinearMap.sum_apply,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_apply_eq_comp,← map_mul,center_comm,map_mul,mul_apply_eq_comp,he]
  ext a
  simp only [app_sum,right_apply,project_apply,PiLp.zero_apply]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  exact (Equiv.sum_comp ((Equiv.mulLeft a).trans (Equiv.mulRight (scale t))) f).trans hs

lemma rect_inner (hf : ∀ z, rightRep K (B.tor z) f=f) (hh : h ∈ pairs K) :
    ((Fintype.card K:ℂ)+1)*⟪project f,h⟫_ℂ=⟪f,B.torOp h⟫_ℂ := by
  rw [← B.tor_inner,B.tor_scaled hf,inner_smul_left,map_natCast,B.ext_card]
  simp only [project,adjOp,LinearMap.sum_apply,sum_inner,right_scale _ _ hh,
    map_one,one_apply_eq_self,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma project_bound (ho : Odd (Fintype.card K)) (hf : ∀ z, rightRep K (B.tor z) f=f)
    (hs : ∑ a, f a=0) :
    ((Fintype.card K:ℝ)+1)*‖project f‖^2 ≤
      Fintype.card Kˣ*(4*Fintype.card K*‖f‖^2) := by
  have hm := B.project_mem hf hs
  have ht := (congrArg norm (B.rect_inner hf hm)).le.trans (norm_inner_le_norm ..)
  rw [norm_mul,norm_self,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at ht
  by_cases hz : ‖project f‖=0
  · rw [hz]; simp; positivity
  have hb := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow] at hb
  have hx := hb.trans (mul_le_mul_of_nonneg_left (B.tor_norm ho hm) (sq_nonneg _))
  have hc : (Fintype.card Eˣ:ℝ)=((Fintype.card K:ℝ)+1)*Fintype.card Kˣ :=
    Complex.ofReal_injective (by push_cast; exact B.ext_card)
  rw [hc] at hx
  apply le_of_mul_le_mul_left _ (show 0 < ((Fintype.card K:ℝ)+1)*‖project f‖^2 by positivity)
  linear_combination hx

lemma project_orth (hf : ∀ z, rightRep K (B.tor z) f=f)
    (hh : h ∈ pairs K) (hz : B.torOp h=0) : ⟪project f,h⟫_ℂ=0 := by
  have ht := B.rect_inner hf hh
  rw [hz,inner_zero_right] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Nat.succ_ne_zero (Fintype.card K))

end DSWBlock.Lin.Basis

end

end zMixedAdjoint

section zSpecial

/-! The determinant-one group acts transitively on ordered pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K]

def detHom (K : Type) [Field K] : Lin K →* Kˣ where
  toFun := detU
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp)

abbrev Special (K : Type) [Field K] := ↥(detHom K).ker

lemma special_det (a : Special K) : a.val.val.det=1 :=
  congrArg Units.val (show detU a.val=1 from a.property)

def special (g : Lin K) (h : g.val.det=1) : Special K := ⟨g,Units.ext h⟩

lemma det_scale (t : Kˣ) : detHom K (scale t)=t := Units.ext (by change (scale t).val.det=_;simp)

def specialEquiv (K : Type) [Field K] : Lin K ≃ Special K × Kˣ where
  toFun g := (⟨g*scale (detHom K g)⁻¹,by
    change detHom K _=1
    rw [map_mul,det_scale,mul_inv_cancel]⟩,detHom K g)
  invFun p := p.1.val*scale p.2
  left_inv g := by simp [mul_assoc]
  right_inv := by
    rintro ⟨a,t⟩
    have he : detHom K a.val=1 := a.property
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [map_mul,he,det_scale,mul_assoc]

lemma special_card (K : Type) [Field K] [Fintype K] :
    Fintype.card (Special K)=Fintype.card K * Fintype.card Kˣ * (Fintype.card K + 1) := by
  have hx := Fintype.card_congr (specialEquiv K)
  rw [card_lin,Fintype.card_prod] at hx
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=Kˣ))
  rw [← hx]
  ring

@[simp] lemma mob_swap_top : mob (swap K) none=some 0 := by
  simp [mob,proj,Arr.act,column,Arr.turn]
@[simp] lemma mob_swap_zero : mob (swap K) (some 0)=none := by
  simp [mob,proj,Arr.act,column,Arr.turn]
@[simp] lemma mob_pair_top (t : Kˣ) : mob (pair t) none=some (t:K) := by
  simp [mob,proj,Arr.act,column]
@[simp] lemma mob_pair_zero (t : Kˣ) : mob (pair t) (some 0)=some 0 := by
  simp [mob,proj,Arr.act,column]

lemma special_trans {p r : Pt K} (hne : p ≠ r) :
    ∃ a : Special K, mob a.val none=p ∧ mob a.val (some 0)=r := by
  cases p with
  | none =>
    cases r with
    | none => exact (hne rfl).elim
    | some b => exact ⟨special (shift b) (by simp),by simp [special]⟩
  | some x =>
    cases r with
    | none => exact ⟨special (shift x * swap K) (by simp),by simp [special,mob_mul]⟩
    | some y =>
      let t := Units.mk0 (x-y) (sub_ne_zero.mpr fun e => hne (by rw [e]))
      have he : (shift y * pair t * scale t⁻¹).val.det=1 := by
        simp
        simp [Arr.det]
      refine ⟨special _ he,?_⟩
      simp [special,mob_mul,t]

end DSWBlock.Lin

end

end zSpecial

section zPairCount

/-! Uniform measures on ordered pairs, obtained either from GL₂ or SL₂. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Fintype K] {M : Type} [AddCommGroup M]

def offSum (F : Pt K → Pt K → M) := ∑ p, ∑ r, if p=r then 0 else F p r

lemma offSum_diag (F : Pt K → Pt K → M) :
    offSum F + (∑ r, F r r) = ∑ p, ∑ r, F p r := by
  rw [offSum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← show (∑ r, if p=r then F p r else 0)=F p p by simp,← sum_add_distrib]
  exact sum_congr rfl fun r _ => by split <;> simp

lemma offSum_second (f : Pt K → M) :
    offSum (fun _ r => f r)=Fintype.card K • ∑ r, f r := by
  apply add_right_cancel (b:=∑ r, f r)
  rw [offSum_diag (fun _ r => f r),sum_const,card_univ,Fintype.card_option,add_smul,one_smul]

lemma offSum_const (K : Type) [Fintype K] (b : M) :
    offSum (fun _ _ : Pt K => b)=(Fintype.card K*(Fintype.card K+1)) • b := by
  rw [offSum_second (fun _ => b),sum_const,card_univ,Fintype.card_option,mul_smul]

lemma offSum_perm (F : Pt K → Pt K → M) (e : Equiv.Perm (Pt K)) :
    offSum (fun p r => F (e p) (e r))=offSum F := by
  unfold offSum
  refine Fintype.sum_equiv e _ _ fun p => Fintype.sum_equiv e _ _ fun r => ?_
  simp only [e.injective.eq_iff]

variable [Field K]

def TransitivePair {H : Type} [Group H] (ι : H →* Lin K) : Prop :=
  ∀ p r : Pt K, p ≠ r → ∃ a : H, mob (ι a) none=p ∧ mob (ι a) (some 0)=r

lemma special_pair (K : Type) [Field K] : TransitivePair (detHom K).ker.subtype :=
  fun _ _ h => special_trans h

lemma lin_pair (K : Type) [Field K] : TransitivePair (MonoidHom.id (Lin K)) := by
  intro _ _ h
  obtain ⟨a,ha⟩ := special_trans h
  exact ⟨a.val,ha⟩

lemma TransitivePair.count {H : Type} [Group H] [Fintype H] {ι : H →* Lin K}
    (ht : TransitivePair ι) (F : Pt K → Pt K → M) :
    (Fintype.card K*(Fintype.card K+1)) •
      (∑ a, F (mob (ι a) none) (mob (ι a) (some 0)))=Fintype.card H • offSum F := by
  let b := ∑ a, F (mob (ι a) none) (mob (ι a) (some 0))
  have aux (p r : Pt K) (hne : p ≠ r) : ∑ a, F (mob (ι a) p) (mob (ι a) r)=b := by
    obtain ⟨x,rfl,rfl⟩ := ht p r hne
    simp only [← mob_mul,← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight x) (fun a => F (mob (ι a) none) (mob (ι a) (some 0)))
  have he : offSum (fun _ _ : Pt K => b)=
      offSum (fun p r => ∑ a, F (mob (ι a) p) (mob (ι a) r)) := by
    refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    split
    · rfl
    exact (aux p r ‹p ≠ r›).symm
  rw [← offSum_const K b,he]
  have hs : (∑ a, offSum (fun p r => F (mob (ι a) p) (mob (ι a) r))) =
      Fintype.card H • offSum F := by
    have hh (a : H) : offSum (fun p r => F (mob (ι a) p) (mob (ι a) r))=offSum F :=
      offSum_perm F (perm (ι a))
    simp only [hh,sum_const,card_univ]
  rw [← hs]
  unfold offSum
  rw [sum_comm (f:=fun a : H => fun p => ∑ r, if p=r then 0 else F (mob (ι a) p) (mob (ι a) r))]
  refine sum_congr rfl fun p _ => ?_
  symm
  rw [sum_comm]
  exact sum_congr rfl fun r _ => by split <;> simp_all only [sum_const_zero]
end DSWBlock.Lin

end

end zPairCount

section zProjectiveLift

/-! Lift the two parts of a function of two projective points to the
linear group, keeping the counting measures explicit. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K]

def liftPair (F : Pt K → Pt K → ℂ) : Func K :=
  WithLp.toLp 2 fun a => F (mob a none) (mob a (some 0))
def second (f : Pt K → ℂ) := liftPair fun _ r => f r
def first (f : Pt K → ℂ) := liftPair fun p _ => f p

lemma liftPair_apply (F : Pt K → Pt K → ℂ) (a : Lin K) :
    liftPair F a=F (mob a none) (mob a (some 0)) := rfl

lemma liftPair_scale (F : Pt K → Pt K → ℂ) (t : Kˣ) :
    rightRep K (scale t) (liftPair F)=liftPair F := by
  ext a
  simp [liftPair_apply,mob_mul]

variable [Fintype K]

lemma liftPair_mem {F : Pt K → Pt K → ℂ} (hf : offSum F=0) : liftPair F ∈ pairs K := by
  refine ⟨fun z => ?_,liftPair_scale F,?_⟩
  · ext a
    simp [liftPair_apply,mob_mul]
  ext a
  rw [app_sum]
  simp only [right_apply,PiLp.zero_apply]
  refine (Equiv.sum_comp (Equiv.mulLeft a) (fun x => liftPair F x)).trans ?_
  have he := (lin_pair K).count F
  rw [hf,smul_zero,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr (mul_ne_zero Fintype.card_ne_zero (Nat.succ_ne_zero _)))

lemma second_mem {f : Pt K → ℂ} (hf : ∑ p, f p=0) : second f ∈ pairs K := by
  apply liftPair_mem
  rw [offSum_second,hf,smul_zero]

lemma liftPair_sq (F : Pt K → Pt K → ℂ) :
    (Fintype.card K:ℝ)*(Fintype.card K+1)*‖liftPair F‖^2=
      Fintype.card (Lin K)*offSum (fun p r => ‖F p r‖^2) := by
  have he := (lin_pair K).count (fun p r => ‖F p r‖^2)
  rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add_one] at he
  rw [EuclideanSpace.norm_sq_eq]
  exact he

lemma second_sq (f : Pt K → ℂ) :
    (Fintype.card K:ℝ)*(Fintype.card K+1)*‖second f‖^2=
      Fintype.card (Lin K)*(Fintype.card K*∑ p, ‖f p‖^2) := by
  rw [second,liftPair_sq,offSum_second (fun p => ‖f p‖^2),nsmul_eq_mul]

lemma finite_sum {f : Pt K → ℂ} (hf : ∑ p, f p=0) (a : Lin K) (b : Kˣ) :
    (∑ t : Kˣ, f (mob a (some ((t:K)*b)))) =
      -(f (mob a none)+f (mob a (some 0))) := by
  have he : (∑ x, f (mob a x))=0 := (Equiv.sum_comp (perm a) f).trans hf
  rw [Fintype.sum_option,units_sum] at he
  refine (Equiv.sum_comp (Equiv.mulRight b) (fun x : Kˣ => f (mob a (some (x:K))))).trans ?_
  linear_combination he

end DSWBlock.Lin

end

end zProjectiveLift

section zPairDiagonal

/-! On a function of one point only, adjacency sums all values except
those at the two current points. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] {g : Lin K}

lemma Full.pt₁ (hg : Full g) : mob g none=some (g.val.a/g.val.c) := by
  simp [mob,Arr.act,proj,column,hg.2.2.1]

lemma Full.pt₂ (hg : Full g) : mob g (some 0)=some (g.val.b/g.val.d) := by
  simp [mob,Arr.act,proj,column,hg.2.2.2]

variable [Fintype K] {f : Pt K → ℂ}

lemma Full.first (hg : Full g) (hf : ∑ p, f p=0) :
    adjOp (rightRep K) g (Lin.first f)=-(Lin.first f+second f) := by
  ext a
  rw [adj_apply,PiLp.neg_apply,PiLp.add_apply]
  simp only [Lin.first,second,liftPair_apply,mob_mul,hg.pt₁,mob_scale]
  exact finite_sum hf a (Units.mk0 _ (div_ne_zero hg.1 hg.2.2.1))

lemma Full.second (hg : Full g) (hf : ∑ p, f p=0) :
    adjOp (rightRep K) g (Lin.second f)=-(Lin.first f+Lin.second f) := by
  ext a
  rw [adj_apply,PiLp.neg_apply,PiLp.add_apply]
  simp only [Lin.first,Lin.second,liftPair_apply,mob_mul,hg.pt₂,mob_scale]
  exact finite_sum hf a (Units.mk0 _ (div_ne_zero hg.2.1 hg.2.2.2))

lemma Full.diagonal (hg : Full g) (hf : ∑ p, f p=0) :
    adjOp (rightRep K) g (adjOp (rightRep K) g (Lin.second f))=
      (-2:ℂ) • adjOp (rightRep K) g (Lin.second f) := by
  rw [hg.second hf,map_neg,map_add,hg.first hf,hg.second hf,neg_smul,two_smul]

lemma Full.joined (hg : Full g) (ho : Odd (Fintype.card K)) {F : Pt K → Pt K → ℂ}
    (hF : offSum F=0) (hf : ∑ p, f p=0) :
    ‖adjOp (rightRep K) g (liftPair F)+Lin.second f‖^2 ≤
      4*Fintype.card K*‖liftPair F‖^2+4*‖Lin.second f‖^2 :=
  hg.adj_norm ho (liftPair_mem hF) (second_mem hf) (hg.diagonal hf)

end DSWBlock.Lin

end

end zPairDiagonal

section zPairMean

/-! Center the two summands independently before using the adjacency bound. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin
variable {K : Type} [Field K] [Fintype K]

lemma center_off (F : Pt K → Pt K → ℂ) : ∃ c : ℂ, offSum (fun p r => F p r-c)=0 := by
  let n := Fintype.card K * (Fintype.card K+1)
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero Fintype.card_ne_zero (Nat.succ_ne_zero _))
  let c := offSum F / (n:ℂ)
  refine ⟨c,?_⟩
  have he : offSum (fun p r => F p r-c) = offSum F - offSum (fun _ _ : Pt K => c) := by
    unfold offSum
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by split <;> simp
  rw [he,offSum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self]

lemma center_diag (f : Pt K → ℂ) : ∃ c : ℂ, ∑ p, (f p-c)=0 := by
  have hn : (Fintype.card (Pt K):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(∑ p, f p)/Fintype.card (Pt K),?_⟩
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self]

lemma pairs_orth {f : Func K} (hf : f ∈ pairs K) (c : ℂ) :
    ⟪f,(WithLp.toLp 2 (fun _ : Lin K => c) : Func K)⟫_ℂ=0 := by
  have hs := congrArg (fun u : Func K => u 1) hf.2.2
  simp only [app_sum,right_apply,one_mul,PiLp.zero_apply] at hs
  rw [PiLp.inner_apply]
  change (∑ g, ⟪f g,c⟫_ℂ) = 0
  rw [← sum_inner,hs,inner_zero_left]

lemma centered_sq {F : Pt K → Pt K → ℂ} {c : ℂ} (hf : offSum (fun p r => F p r-c)=0) :
    ‖liftPair (fun p r => F p r-c)‖^2 ≤ ‖liftPair F‖^2 := by
  let f := liftPair (fun p r => F p r-c)
  let d : Func K := WithLp.toLp 2 (fun _ => c)
  have hx : ⟪f,d⟫_ℂ=0 := pairs_orth (liftPair_mem hf) _
  have hy : liftPair F=f+d := by
    ext g
    simp [f,d,liftPair_apply]
  rw [hy,sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hx]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

def joint (g : Lin K) (F : Pt K → Pt K → ℂ) (x : Lin K) :=
  (∑ t, liftPair F (x*scale t*g)) + F (mob x (some 0)) (mob x (some 0))

theorem Full.centered {g : Lin K} (hg : Full g) (ho : Odd (Fintype.card K))
    (F : Pt K → Pt K → ℂ) :
    ∃ c : ℂ, (∑ x, ‖joint g F x-c‖^2) ≤
      4*Fintype.card K*‖liftPair F‖^2 + 4*‖Lin.second (fun p => F p p)‖^2 := by
  obtain ⟨a,ha⟩ := center_off F
  obtain ⟨b,hb⟩ := center_diag (fun p => F p p)
  have hl := hg.joined ho ha hb
  have hh := centered_sq (F:=fun _ r => F r r) (c:=b)
    (by rw [offSum_second (fun r => F r r-b),hb,smul_zero])
  refine ⟨Fintype.card Kˣ * a+b,?_⟩
  refine le_trans ?_ (hl.trans (add_le_add
    (mul_le_mul_of_nonneg_left (centered_sq ha) (by positivity))
    (mul_le_mul_of_nonneg_left hh (by norm_num))))
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => le_of_eq ?_
  simp only [joint,PiLp.add_apply,adj_apply,Lin.second,liftPair_apply,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  congr 2
  ring

end DSWBlock.Lin

end

end zPairMean

section zPairNorm

/-! A projective pair estimate with both the diagonal and off-diagonal
parts and the output centered by one scalar. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] [Fintype K] {g : Lin K}

lemma Full.joint_norm (hg : Full g) (ho : Odd (Fintype.card K)) (F : Pt K → Pt K → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1)*(∑ x, ‖joint g F x-c‖^2) ≤
      4*Fintype.card (Lin K)*(∑ p, ∑ r, ‖F p r‖^2) := by
  obtain ⟨c,hc⟩ := hg.centered ho F
  refine ⟨c,?_⟩
  have hq : 0 < (Fintype.card K:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hq
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (Fintype.card K:ℝ)*(Fintype.card K+1))).trans_eq ?_
  rw [← offSum_diag (fun p r => ‖F p r‖^2)]
  linear_combination 4*(Fintype.card K:ℝ)*liftPair_sq F + 4*second_sq (fun p => F p p)

lemma joint_scale (g : Lin K) (F : Pt K → Pt K → ℂ) (x : Lin K) (u : Kˣ) :
    joint g F (x*scale u)=joint g F x := by
  simp only [joint,mob_mul x (scale u),mob_scale,mul_zero,mul_assoc x (scale u),
    scale_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun t => liftPair F (x*scale t*g))

lemma joint_sum (g : Lin K) (F : Pt K → Pt K → ℂ) (c : ℂ) :
    ∑ x, ‖joint g F x-c‖^2 = Fintype.card Kˣ * ∑ a : Special K, ‖joint g F a.val-c‖^2 := by
  rw [← Equiv.sum_comp (specialEquiv K).symm (fun x => ‖joint g F x-c‖^2),
    Fintype.sum_prod_type]
  change (∑ a : Special K, ∑ t, ‖joint g F (a.val*scale t)-c‖^2)=_
  simp only [joint_scale,sum_const,card_univ,nsmul_eq_mul,mul_sum]

theorem Full.special_norm (hg : Full g) (ho : Odd (Fintype.card K)) (F : Pt K → Pt K → ℂ) :
    ∃ c : ℂ, ((Fintype.card K:ℝ)+1)*(∑ a : Special K, ‖joint g F a.val-c‖^2) ≤
      4*Fintype.card (Special K)*(∑ p, ∑ r, ‖F p r‖^2) := by
  obtain ⟨c,hc⟩ := hg.joint_norm ho F
  have he := Fintype.card_congr (specialEquiv K)
  rw [Fintype.card_prod] at he
  rw [joint_sum,he,Nat.cast_mul] at hc
  refine ⟨c,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Kˣ:ℝ) from Nat.cast_pos.mpr Fintype.card_pos)
  linear_combination hc

end DSWBlock.Lin

end

end zPairNorm

section zMixedDiagonal

/-! The nonsplit torus is transitive on the ground-field projective line. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

lemma stabilize {w : Eˣ} (h : mob (B.tor w) (some 0)=some 0) : ∃ u, incl K E u=w := by
  have he : (B.tor w).val.b=0 := by
    simp only [mob,column,Arr.act,mul_zero,mul_one,zero_add,proj] at h
    split at h
    · contradiction
    rename_i hn
    exact (div_eq_zero_iff.mp (Option.some.inj h)).resolve_right hn
  have hr : B.r ≠ 0 := fun e => B.away (by rw [e,map_zero])
  have ha := (B.tor_form w).1
  rw [he,map_zero,add_zero] at ha
  rw [← rational,← mul_right_cancel₀ hr ha,bar_scalar]

lemma orbit_bij : Function.Bijective (fun p => mob (B.tor (B.coset p)) (some 0)) := by
  apply Fintype.bijective_iff_injective_and_card _ |>.mpr
  refine ⟨?_,rfl⟩
  intro p q h
  dsimp only at h
  obtain ⟨u,hu⟩ := B.stabilize (w:=B.coset p/(B.coset q)) (by
    rw [div_eq_inv_mul,map_mul,map_inv,mob_mul,h,← mob_mul,inv_mul_cancel,mob_one])
  have he : (q,u)=(p,(1:Kˣ)) := B.coset_bij.injective (by
    change incl K E u*B.coset q=incl K E 1*B.coset p
    rw [map_one,one_mul,hu,div_mul_cancel])
  exact (congrArg Prod.fst he).symm

include B in
lemma tor_second {d : Pt K → ℂ} (hd : ∑ p, d p=0) : B.torOp (Lin.second d)=0 := by
  ext a
  rw [torOp,LinearMap.sum_apply,app_sum]
  have h := second_mem hd
  have hc (u : Kˣ) (x : Lin K) : Lin.second d (x*center u)=Lin.second d x :=
    congrArg (fun f : Func K => f x) (h.1 u)
  rw [← Equiv.sum_comp (Equiv.ofBijective _ B.coset_bij)
    (fun w => rightRep K (B.tor w) (Lin.second d) a),Fintype.sum_prod_type]
  change (∑ p, ∑ u, Lin.second d (a*B.tor (incl K E u*B.coset p)))=0
  simp only [map_mul,B.tor_incl,center_comm,← mul_assoc,hc,sum_const,card_univ,← Finset.smul_sum]
  have he : (∑ p, Lin.second d (a*B.tor (B.coset p)))=0 := by
    simp only [Lin.second,liftPair_apply,mob_mul]
    exact (Equiv.sum_comp ((Equiv.ofBijective _ B.orbit_bij).trans (perm a)) d).trans hd
  rw [he,smul_zero]

end DSWBlock.Lin.Basis

end

end zMixedDiagonal
