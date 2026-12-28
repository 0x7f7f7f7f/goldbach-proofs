import Conjectures.Goldbach.Bsd386Dispersion.Volume019
import Conjectures.Goldbach.Bsd386Dispersion.Volume024
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Subgroup
open scoped FiberAlg
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
def normBlock (v:Place K):Ide L →* v.Completionˣ where
 toFun x := ∏ w:Fiber L v,normTo v.Completion (x w.1)
 map_one':=Finset.prod_eq_one (fun _ _ => map_one (normTo _))
 map_mul' x y:=by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ _ => map_mul (normTo _) ..)
lemma tower_U_norm {v:Place K} {w:Place L} [NormedAlgebra v.Completion w.Completion]
  (h:v.IsCompletionTower w) {x:w.Completionˣ} (hx:x∈U w):
  normTo v.Completion x∈U v:=by
 refine ⟨tower_O_norm h hx.1,?_⟩
 rw [← map_inv]
 exact tower_O_norm h hx.2
lemma normBlock_U (v:Place K) (x:Ide L) (h : ∀ w:Fiber L v,x w.1∈U w.1):
  normBlock v x∈U v:=
 prod_mem (fun w _ => tower_U_norm (fiberTower w) (h w))
variable (K) in
def normIde:Ide L →* Ide K where
 toFun x:=⟨fun v => normBlock v x,(fiber_tail (Place.below K) x.2).mono (fun v => normBlock_U v x)⟩
 map_one':=RestrictedProduct.ext _ _ fun _ => map_one (normBlock _)
 map_mul' _ _:=RestrictedProduct.ext _ _ fun _ => map_mul (normBlock _) _ _
lemma normIde_principal (x:Lˣ):normIde K (principal L x)=principal K (normTo K x):=
 RestrictedProduct.ext _ _ (norm_prod x)
lemma normIde_inject {v:Place K} (w:Fiber L v) (x:w.1.Completionˣ):
  normIde K (inject w.1 x)=inject v (normTo v.Completion x):=by
 classical
 apply RestrictedProduct.ext
 intro u
 change ∏ y:Fiber L u,normTo u.Completion (inject w.1 x y.1)=_
 by_cases h:u=v
 · subst u
   rw [Finset.prod_eq_single w,inject_same,inject_same]
   · intro y _ hy
     rw [inject_ne _ _ _ (mt Subtype.ext hy),map_one]
   · simp
 rw [inject_ne _ _ _ h]
 refine Finset.prod_eq_one (fun y _ => ?_)
 have e:y.1≠w.1:=fun g => h (y.property.symm.trans ((congrArg _ g).trans w.property))
 rw [inject_ne _ _ _ e,map_one]
namespace GChar
variable (m:GChar K)
def locNorm:Subgroup (Ide K) where
 carrier:={x | ∀ v,x v∈m.N v}
 one_mem' _:=one_mem _
 mul_mem' hx hy v:=mul_mem (hx v) (hy v)
 inv_mem' hx v:=inv_mem (hx v)
lemma locNorm_open:IsOpen (m.locNorm:Set (Ide K)):=
 m.locNorm.isOpen_of_mem_nhds (RP.box_nhds U_open (x:=1) (fun v => (m.N_open v).mem_nhds ((m.N v).one_mem)) m.N_tail)
def classNorm:=m.locNorm.map q
lemma classNorm_open:IsOpen (m.classNorm:Set (Classes K)):=
 open_q.isOpenMap _ m.locNorm_open
lemma inject_N (v) {x} (hx:x∈m.N v):q (inject v x)∈m.classNorm:=by
 refine ⟨_,fun u => ?_,rfl⟩
 by_cases e:u=v
 · subst u; rwa [inject_same]
 rw [inject_ne _ _ _ e]; exact one_mem _
variable [IsGalois K L] {m} (c:m.Cuts L)
include c in
lemma normIde_loc (x:Ide L):normIde K x∈m.locNorm:=by
 intro v
 change ∏ w:Fiber L v,normTo v.Completion (x w.1)∈_
 refine prod_mem fun w _ => ?_
 rw [c.N_eq (fiberTower w)]
 exact ⟨_,rfl⟩
namespace Large
private lemma split_index {B C:Type} [CommGroup B] [CommGroup C]
  {H L:Subgroup B} (h:H≤L) (q:B →* C):
  H.relIndex (q.ker⊓L)*(H.map q).relIndex (L.map q)=H.relIndex L:=by
 rw [← relIndex_comap,comap_map_eq,
  ← relIndex_sup_left _ H, ← sup_inf_assoc_of_le _ h,relIndex_inf_mul_relIndex,
  inf_of_le_left le_sup_left]
variable {S:Finset (Place K)} (s:m.Large L S)
include s
omit [IsGalois K L] in
private lemma image_restrict:(restricted (S:Set (Place K))).map q=⊤:=by
 apply top_unique
 intro x _
 obtain ⟨y,rfl⟩:=open_q.surjective x
 obtain ⟨k,h⟩:=s.clears y
 exact ⟨_,h,by rw [map_div,q_one]; exact div_one (q y)⟩
include c in
private lemma image_loc:(m.locNorm⊓restricted (S:Set (Place K))).map q=m.classNorm:=by
 let H:=(m.locNorm⊓restricted (S:Set (Place K))).map q
 have o:IsOpen (H:Set (Classes K)):=open_q.isOpenMap _ (m.locNorm_open.inter (restricted_open (S:Set (Place K))))
 have lift (x:Ide L):q (normIde K x)∈H:=by
  obtain ⟨k,h⟩:=s.upstairs x
  refine ⟨normIde K (x/principal L k),⟨normIde_loc c _,fun v hv => ?_⟩, ?_⟩
  · exact normBlock_U _ _ (fun w => h w.1 (by change w.1.below K∉S; rwa [w.property]))
  · rw [map_div,normIde_principal,map_div,q_one]
    exact div_one _
 refine le_antisymm (map_mono inf_le_left) ?_
 rintro _ ⟨x,hx,rfl⟩
 apply (H.isClosed_of_isOpen o).mem_of_tendsto ((hasProd_inject x).map q open_q.continuous)
 refine .of_forall (fun _ => prod_mem (fun v _ => ?_))
 obtain ⟨w,e⟩:=Place.below_surjective K L v
 let w':Fiber L v:=⟨w,e⟩
 generalize w'=w'
 have n:=hx v
 rw [c.N_eq (fiberTower w')] at n
 obtain ⟨y,hy⟩:=n
 have t:=lift (inject w'.val y)
 rwa [normIde_inject w',show normTo v.Completion y=x v from hy] at t
omit [IsGalois K L] in
private lemma local_weight:
  (m.locNorm⊓restricted (S:Set (Place K))).relIndex (restricted (S:Set (Place K)))=m.weight S:=by
 let f:Ide K →* (∀ i:S,i.1.Completionˣ ⧸ m.N i):=
  { toFun x i:=QuotientGroup.mk' _ (x i.1)
    map_one':=funext fun i => map_one (QuotientGroup.mk' (m.N i))
    map_mul':=fun x y => funext fun i => map_mul (QuotientGroup.mk' (m.N i)) (x i.1) (y i.1) }
 have ker (x:Ide K):x∈f.ker ↔ ∀ v∈S,x v∈m.N v:=by
  rw [MonoidHom.mem_ker,funext_iff,Subtype.forall]
  exact forall_congr' fun _ => forall_congr' fun _ => QuotientGroup.eq_one_iff _
 have eq:m.locNorm⊓restricted (S:Set (Place K))=f.ker⊓restricted (S:Set (Place K)):=by
  apply le_antisymm (fun x hx => ⟨(ker x).mpr (fun _ _ => hx.1 _),hx.2⟩)
  rintro x ⟨k,h⟩
  refine ⟨fun v => ?_,h⟩
  by_cases e:v∈S
  · exact (ker _).mp k _ e
  · cases v with
    | finite v => exact m.U_le_N (s.good v e) (h _ e)
    | infinite v => exact (e (s.arch v)).elim
 have surj:(restricted (S:Set (Place K))).map f=(⊤:Subgroup (∀ i:S,i.1.Completionˣ ⧸ m.N i)):=by
  classical
  apply top_unique
  intro x _
  choose y h using fun i => QuotientGroup.mk_surjective (x i)
  let a (v:Place K):v.Completionˣ:=if hv:v∈S then y ⟨v,hv⟩ else 1
  have b : ∀ v∉S,a v∈U v:=by
   intro v hv; unfold a; rw [dite_eq_right hv]; exact one_mem _
  refine ⟨⟨a,Eventually.mono S.finite_toSet.compl_mem_cofinite b⟩,b,?_⟩
  funext i
  change QuotientGroup.mk' (m.N i) (a i.1)=_
  unfold a; rw [dite_eq_left i.property]
  exact h i
 rw [eq,inf_relIndex_right,relIndex_ker _ (G':=∀ i:S,i.1.Completionˣ ⧸ m.N i) f,surj,card_top,Nat.card_pi]
 simp_rw [← index_eq_card,m.N_index]
 exact S.prod_attach (fun v => (m.atV v).order)
include c
private lemma count:
  (m.locNorm.comap (principal K)).relIndex (units S)*m.classNorm.index=m.weight S:=by
 let R:=restricted (S:Set (Place K))
 have eq:=split_index (C:=Classes K) (show m.locNorm⊓R≤R from inf_le_right) q
 have ker:(units S).map (principal K)=q.ker⊓R:=by
  unfold units
  rw [map_comap_eq]; congr 1
  exact (QuotientGroup.ker_mk' _).symm
 rw [s.image_loc c,s.image_restrict,s.local_weight,relIndex_top_right] at eq
 rw [relIndex_comap,ker]
 have same:(m.locNorm⊓R).relIndex (q.ker⊓R)=m.locNorm.relIndex (q.ker⊓R):=by
  rw [← inf_relIndex_right,inf_assoc,inf_eq_right.mpr inf_le_right,inf_relIndex_right]
 rwa [same] at eq
lemma defect:
  let H:=(units (above L S)).map (normTo K)
  let D:=m.locNorm.comap (principal K)⊓units S
  H ≤ D ∧ 0 < m.classNorm.index ∧ m.classNorm.index = m.order * H.relIndex D := by
 let:=c.cyclic
 intro H D
 have le:H≤D:=by
  apply le_inf _ s.norm_mem
  rintro _ ⟨x,_,rfl⟩
  exact c.norm_local x
 have cnt:D.relIndex (units S)*m.classNorm.index=m.weight S:=by
  unfold D
  rw [inf_relIndex_right,s.count c]
 have p:0<D.relIndex (units S)*m.classNorm.index:=cnt.symm ▸ m.weight_pos S
 obtain ⟨p,r⟩:=mul_ne_zero_iff.mp p.ne'
 refine ⟨le,Nat.pos_of_ne_zero r,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero p) ?_⟩
 rw [cnt,mul_comm,mul_assoc,relIndex_mul_relIndex _ _ _ le inf_le_right,s.index c]
end Large
variable (m)
lemma first : m.order ≤ m.classNorm.index := by
 apply m.with_extension; intro L _ _ _ _ _ c
 obtain ⟨_,s⟩:=(m.eventually_large L).exists
 obtain ⟨_,p,e⟩:=s.defect c
 exact Nat.le_of_dvd p ⟨_,e⟩
lemma hasse_of_upper (g : m.classNorm.index ≤ m.order) (x : Kˣ) :
  x∈m.norms ↔ ∀ v,atPlace v x∈m.N v:=by
 apply m.with_extension; intro L _ _ _ _ _ c
 rw [c.norms]
 constructor
 · rintro ⟨y,rfl⟩; exact c.norm_local y
 intro h
 obtain ⟨S,s,hx⟩:=((m.eventually_large L).and (RP.tail (principal K x).2)).exists
 obtain ⟨le,p,e⟩:=s.defect c
 rw [le_antisymm g m.first,eq_comm,mul_eq_left₀ m.pos.ne',relIndex_eq_one] at e
 obtain ⟨y,_,hy⟩:=e (show x∈_ from ⟨h,hx⟩)
 exact ⟨y,hy⟩
end GChar
end CurveBSD.BSD.CFT
end
section
open Filter
private alias normOfCharProduct:=norm_prod
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Common Finset
namespace GChar
private lemma orth {G:Type} [Group G] [Fintype G] (f:G →* ℂ) (n:ℕ):
  0 ≤ ∑ x,(f x^n).re:=by
 by_cases h : ∀ x,f x^n=1
 · simp [h]
 push Not at h
 obtain ⟨x,hx⟩:=h
 have : ∑ y,f y^n=0:=by
  by_contra hz
  apply hx
  rw [← mul_left_inj' hz,mul_sum,one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => by simp [mul_pow])
 rw [← Complex.re_sum,this,Complex.zero_re]
private lemma local_log (a:ℂ) {z:ℝ} (h : ‖a*z‖ < 1):
  HasSum (fun n:ℕ => (a^n).re*z^n/n) (Real.log ‖(1-a*z)⁻¹‖):=by
 simpa [norm_inv,Complex.log_re,mul_pow, ← Complex.ofReal_pow] using
  Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)
private lemma local_le {G:Type} [Group G] [Fintype G] (f:G →* ℂ) {d:ℕ} (p:0<d)
  (h : ∀ x,f x^d=1) {z:ℝ} (p0:0<z) (p1:z<1):
  ‖(1-((z^d:ℝ):ℂ))⁻¹‖ ^ Fintype.card G ≤
  (∏ x, ‖(1-f x*z)⁻¹‖)^d:=by
 have sd : ‖((z^d:ℝ):ℂ)‖ < 1:=by
  rwa [Complex.norm_of_nonneg (by positivity),pow_lt_one_iff_of_nonneg p0.le p.ne']
 have sm x : ‖f x*z‖ < 1:=by
  rwa [norm_mul,Complex.norm_of_nonneg p0.le,
   pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne' |>.mp (by rw [← norm_pow,h,norm_one,one_pow]),
   one_mul]
 have pos (w:ℂ) (hw : ‖w‖ < 1):0 < ‖(1-w)⁻¹‖ :=
  norm_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr (by rintro rfl; simp at hw)))
 rw [← Real.log_le_log_iff (pow_pos (pos _ sd) _)
   (pow_pos (prod_pos (fun x _ => pos _ (sm x))) _),
  Real.log_pow,Real.log_pow,Real.log_prod (fun x _ => (pos _ (sm x)).ne')]
 have l:=local_log 1 (z:=z^d) (by rwa [one_mul])
 simp only [one_pow,Complex.one_re,one_mul] at l
 refine hasSum_le_inj (d * ·) (mul_right_injective₀ p.ne') ?_ ?_
  (l.mul_left _) ((hasSum_sum (fun x _ => local_log _ (sm x))).mul_left _)
 · intro c _
   rw [← sum_div, ← sum_mul]
   have:=orth f c
   positivity
 · intro i
   simp [pow_mul,h]
   apply le_of_eq; field_simp
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (m:GChar K)
local instance:m.classNorm.Normal:=⟨fun n h g => by rwa [mul_comm g,mul_inv_cancel_right]⟩
private abbrev Dual:=(Classes K ⧸ m.classNorm) →* ℂˣ
private lemma pos_index : 0 < m.classNorm.index := m.pos.trans_le m.first
private lemma card_dual:Nat.card m.Dual=m.classNorm.index:=by
 have:Finite (Classes K ⧸ m.classNorm):=Nat.finite_of_card_ne_zero m.pos_index.ne'
 let:CommGroup (Classes K ⧸ m.classNorm):={ (inferInstance:Group _) with
  mul_comm:=fun a b => QuotientGroup.induction_on a fun a =>
   QuotientGroup.induction_on b fun b => congrArg (QuotientGroup.mk' _) (mul_comm a b) }
 exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Classes K ⧸ m.classNorm) ℂ
private abbrev duals:Fintype m.Dual:=
 haveI:Finite m.Dual:=Nat.finite_of_card_ne_zero (m.card_dual ▸ m.pos_index.ne')
 Fintype.ofFinite _
noncomputable local instance projection634L94p1:BsdAux.TypeOf (@duals) := @duals
variable {m}
private def ray (x:m.Dual):Ray K where
 χ:=(Units.coeHom ℂ).comp (x.comp (QuotientGroup.mk' _))
 small:=by
  filter_upwards [m.classNorm_open.mem_nhds m.classNorm.one_mem] with y hy
  simp [(QuotientGroup.eq_one_iff y).mpr hy]
 finite:=by
  refine ⟨_,m.pos_index,fun y => ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply, ← map_pow, ← map_pow,
   Subgroup.index,pow_card_eq_one',map_one,map_one]
private lemma kills (x:m.Dual) (v:Place K) {z} (h:z∈m.N v):
  (ray x).atV v z=1:=by
 have:=(QuotientGroup.eq_one_iff _).mpr (m.inject_N v h)
 change ((x ((q (inject v z):Classes K):Classes K ⧸ m.classNorm)):ℂ)=1
 rw [this,map_one,Units.val_one]
private lemma pole (x:m.Dual) [Decidable (x=1)]:
  (ray x).pole=if x=1 then 1 else 0:=by
 have:(ray x).χ=1 ↔ x=1:=by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  refine MonoidHom.ext (fun y => Units.ext ?_)
  induction y using QuotientGroup.induction_on with
  | _ y => exact DFunLike.congr_fun h y
 unfold Ray.pole; simp only [this]
variable [IsGalois K L] (t:m.Cuts L)
include t in
private lemma place_le {v:FPlace K} (hv:m.unr v) {s:ℝ} (hs:1<s):
  ‖(((1:Ray L).euler.induce K).D v s)⁻¹‖ ^ Fintype.card m.Dual ≤
  (∏ x:m.Dual, ‖((ray x).euler.D v s)⁻¹‖)^m.order:=by
 rw [Euler.D_induce, ← t.degree, ← v.sum_relDegree L, ← prod_inv_distrib,normOfCharProduct,
  ← prod_pow, ← prod_pow_eq_pow_sum]
 refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
 rintro ⟨w,hw⟩ _
 let d:=(m.atV (.finite v)).order
 let:NormedAlgebra (Place.finite v).Completion (Place.finite w).Completion:=w.completionAlg hw
 have ed:w.relDegree K=d:=t.relDegree (w.isCompletionTower hw)
 dsimp only
 rw [ed]
 let f:m.Dual →* ℂ:={
  toFun:=fun x => (ray x).atV (.finite v) (DVR.π v)
  map_one':=rfl
  map_mul':=fun _ _ => rfl }
 have hf (x):f x^d=1:=by
  change (ray x).atV _ _^_=_
  rw [← map_pow]
  exact kills x _ ((m.atV _).pow_norm _)
 have hx (x:m.Dual):(ray x).Unr v:=fun _ h => kills x _ (m.U_le_N hv h)
 let z:=(v.q:ℝ)^(-s)
 have q0:0<(v.q:ℝ):=Euler.q_pos v
 have cp (n:ℕ):(n:ℂ)^(-(s:ℂ))=(((n:ℝ)^(-s):ℝ):ℂ):=by
  rw [Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg]
 have cw:(w.q:ℝ)^(-s)=z^d:=by
  rw [t.q hv hw,Nat.cast_pow, ← Real.rpow_natCast_mul q0.le,mul_comm,Real.rpow_mul_natCast q0.le]
 have hw1:(1:Ray L).atV (.finite w) (DVR.π w)=1:=rfl
 simp only [Ray.D_unr _ (hx _),Ray.D_unr (1:Ray L) (v:=w) (fun _ _ => rfl),
  cp,hw1,one_mul,cw]
 exact local_le f (m.atV _).pos hf (Real.rpow_pos_of_pos q0 _)
  (Real.rpow_lt_one_of_one_lt_of_neg (Euler.one_lt_q v) (by linarith))
private def incomplete (E:Euler (FPlace K)) (S:Finset (FPlace K)) (s:ℝ):ℝ:=
 ‖(E.without S).L s‖
include t in
private lemma comparison {S:Finset (FPlace K)} (h : ∀ v∉S,m.unr v)
  {s:ℝ} (hs:1<s):
  incomplete ((1:Ray L).euler.induce K) S s^Fintype.card m.Dual ≤
  (∏ x:m.Dual,incomplete (ray x).euler S s)^m.order:=by
 classical
 have prod {E:Euler (FPlace K)} (g:E.Good 0):
   HasProd (fun v => ‖((E.without S).D v s)⁻¹‖) (incomplete E S s):=
  ((g.without _).hasProd_L (by simpa)).map normHom continuous_norm
 refine le_of_tendsto_of_tendsto' ((prod ((1:Ray L).good.induce K)).pow _)
  ((hasProd_prod (fun x _ => prod (ray x).good)).pow _) (fun _ => ?_)
 refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun v _ => ?_)
 by_cases hv:v∈S
 · simp [Euler.D_without,hv]
 · simp only [Euler.D_without,mem_coe,hv,ite_false]
   exact place_le t (h _ hv) hs
private def c (s:ℝ) := ‖(s:ℂ)*(s-1)‖
omit [Algebra K L] [IsGalois K L] in
private lemma lead (M:Ray L) {E:Euler (FPlace K)} (g:E.Good 0)
  (h : ∀ s:ℂ,0+1<s.re → E.L s=M.euler.L s) (S:Finset (FPlace K)):
  ∃ a,Tendsto (fun s => c s^M.pole*incomplete E S s) (𝓝[>] 1) (𝓝 a) ∧
   (M.χ=1 → 0<a):=by
 obtain ⟨f,hf⟩:=M.continuation
 let F (s:ℂ):=f s*E.DS S s*Complex.exp (-(s*M.logConductor/2)) *
  ((Complex.Gammaℝ s)⁻¹^M.plus*(Complex.Gammaℝ (s+1))⁻¹^M.minus)
 have ct:ContinuousAt F 1:=by
  have:=Complex.differentiable_Gammaℝ_inv.continuous
  refine (((hf.diff.continuous.continuousAt.mul
   (E.analyticAt_DS S _).continuousAt).mul (by fun_prop)).mul ?_)
  exact (this.continuousAt.pow _).mul ((this.continuousAt.comp (by fun_prop)).pow _)
 refine ⟨‖F 1‖, ?_, ?_⟩
 · have t0:Tendsto (fun s:ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 1):=
    Complex.ofReal_one ▸ Complex.continuous_ofReal.continuousAt.continuousWithinAt
   apply ((ct.tendsto.comp t0).norm).congr'
   filter_upwards [self_mem_nhdsWithin] with s hs
   change 1<s at hs
   have hs':0+1<(s:ℂ).re:=by simpa
   rw [c,incomplete, ← norm_pow, ← norm_mul,g.L_without hs',h _ hs']
   apply congrArg
   simp only [Function.comp_apply,F,hf.right _ (show 1<(s:ℂ).re from hs),
    Ray.completed,Ray.unscaled,Complex.exp_neg,inv_pow]
   have g0:Complex.Gammaℝ s≠0:=Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
   have g1:Complex.Gammaℝ (s+1)≠0:=Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
   field_simp
 · intro hm
   exact norm_pos_iff.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hf.at_one hm) (g.DS_ne_zero (by simp) S)) (Complex.exp_ne_zero _))
    (mul_ne_zero
     (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))))
     (pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))))))
variable (m)
lemma classNorm_index:m.classNorm.index=m.order:=by
 classical
 refine le_antisymm ?_ m.first
 rw [← m.card_dual,Nat.card_eq_fintype_card]
 by_contra! lt
 apply m.with_extension
 intro L _ _ _ _ _ t
 have fin:{v | ¬ m.unr v}.Finite:=m.tail
 let S:=fin.toFinset
 have h : ∀ v∉S,m.unr v:=by simp [S]
 obtain ⟨a,la,pa⟩:=lead (1:Ray L) ((1:Ray L).good.induce K)
  (fun s => (1:Ray L).good.L_induce K) S
 choose b lb _ using fun x:m.Dual => lead (ray x) (ray x).good (fun _ _ => rfl) S
 have lc:Tendsto c (𝓝[>] 1) (𝓝 0):=by
  rw [← show c 1=0 by simp [c]]
  exact (show Continuous c by unfold c; fun_prop).continuousAt.continuousWithinAt
 apply not_le.mpr (pow_pos (pa rfl) (Fintype.card m.Dual))
 have rhs:=(lc.pow (Fintype.card m.Dual-m.order)).mul
  ((tendsto_finsetProd univ (fun x _ => lb x)).pow m.order)
 rw [zero_pow (Nat.sub_pos_of_lt lt).ne',zero_mul] at rhs
 refine le_of_tendsto_of_tendsto (la.pow _) rhs ?_
 filter_upwards [self_mem_nhdsWithin] with s hs
 have sum : ∑ x:m.Dual,(ray x).pole=1:=by simp [pole]
 rw [show (1:Ray L).pole=1 by simp [Ray.pole],pow_one,mul_pow,
  prod_mul_distrib,prod_pow_eq_pow_sum,sum,pow_one,mul_pow,
  ← mul_assoc, ← pow_add,Nat.sub_add_cancel lt.le]
 exact mul_le_mul_of_nonneg_left (comparison t h hs) (pow_nonneg (norm_nonneg _) _)
lemma hasse (x:Kˣ):x∈m.norms ↔ ∀ v,atPlace v x∈m.N v:=
 m.hasse_of_upper m.classNorm_index.le x
end GChar
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open scoped FiberAlg
variable {K:Type} [Field K] [NumberField K] [Places K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
lemma normIde_cont:Continuous (normIde K (L:=L)):=by
 refine continuous_of_continuousAt_one _ (RP.tendsto U_open ?_ (eventually_true _) ?_)
 · intro v
   have:Continuous (normBlock v (L:=L)):=by
    refine continuous_finsetProd _ (fun w _ => ?_)
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact (tower_norm_cont (fiberTower w)).comp
     (Units.continuous_val.comp (continuous_eval w.1))
   exact this.tendsto _
 · have:RP.box (fun w => U w)∈𝓝 (1:Ide L):=
    RP.box_nhds U_open (fun w => (U_open w).mem_nhds (U w).one_mem)
     (Eventually.of_forall fun _ => Set.Subset.rfl)
   filter_upwards [this] with y hy v _
   exact normBlock_U _ _ (fun _ => hy _)
variable (K) in
def normClass:Classes L →* Classes K:=
 QuotientGroup.lift _ (q.comp (normIde K)) (by
  rintro _ ⟨x,rfl⟩
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,normIde_principal,q_one])
lemma normClass_cont:Continuous (normClass K (L:=L)):=
 open_q.isQuotientMap.continuous_iff.mpr (open_q.continuous.comp normIde_cont)
def lip (v:Place K):v.Completionˣ →* Classes K:=q.comp (inject v)
lemma normClass_lip {v:Place K} (w:Fiber L v) (x:w.1.Completionˣ):
  normClass K (lip w.1 x)=lip v (normTo v.Completion x):=congrArg q (normIde_inject w x)
lemma continuous_lip (v:Place K):Continuous (lip v):=
 open_q.continuous.comp (continuous_inject v)
lemma q_mem_of_lip {H:Subgroup (Classes K)} (ho:IsOpen (H:Set (Classes K))) (y:Ide K)
  (h : ∀ v,lip v (y v)∈H):q y∈H:=
 (H.isClosed_of_isOpen ho).mem_of_tendsto ((hasProd_inject y).map q open_q.continuous)
  (Eventually.of_forall (fun s => Subgroup.prod_mem (G:=Classes K) H
   (t:=s) (f:=fun v => lip v (y v)) (fun v _ => h v)))
private lemma weak {s:Set (Place K)} (hs:s.Finite) (y:Ide K)
  (P : ∀ v:Place K,Set v.Completionˣ)
  (h : ∀ v,P v∈𝓝 (y v)) : ∃ x:Kˣ, ∀ v∈s,atPlace v x∈P v:=by
 rcases s.eq_empty_or_nonempty with rfl|⟨v,hv⟩
 · exact ⟨1,by simp⟩
 let:=hs.fintype
 have : ∀ᶠ z in 𝓝 (fun w:s => (y w:w.1.Completion)), ∀ w:s,z w∈Units.val '' P w:=
  eventually_all.mpr fun w => (tendsto_pi_nhds.mp tendsto_id w)
   (Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds (h w))
 obtain ⟨x,hx⟩:=(Place.denseRange_pi _ Subtype.val_injective).mem_nhds this
 have nz:x≠0:=by
  rintro rfl
  obtain ⟨u,_,hu⟩:=hx ⟨v,hv⟩
  simp at hu
 refine ⟨Units.mk0 x nz,fun w hw => ?_⟩
 obtain ⟨u,hu,e⟩:=hx ⟨w,hw⟩
 rwa [show atPlace w (Units.mk0 x nz)=u from Units.ext e.symm]
lemma top_of_tail (H:Subgroup (Classes K)) (ho:IsOpen (H:Set (Classes K)))
  (h : ∀ᶠ v in cofinite, ∀ x,lip v x∈H):H=⊤:=by
 refine top_unique (fun z _ => ?_)
 obtain ⟨y,rfl⟩:=open_q.surjective z
 let s:={v | ¬ ∀ x,lip v x∈H}
 obtain ⟨a,ha⟩:=weak (s:=s) h y (fun v => {x | lip v (y v/x)∈H}) (fun v =>
  ((continuous_lip v).comp (continuous_const.div' continuous_id)).tendsto _
   (ho.mem_nhds (by simp)))
 have:q (y/principal K a)∈H:=by
  refine q_mem_of_lip ho _ (fun v => ?_)
  by_cases hv : ∀ x,lip v x∈H
  · exact hv _
  · exact ha v hv
 rwa [map_div,q_one,div_one] at this
namespace GChar
variable (m:GChar K)
lemma frob_detect (h : ∀ᶠ v:FPlace K in cofinite,m.χ v.arithFrob=1)
  (σ):m.χ σ=1:=by
 have H:m.classNorm=⊤:=by
  refine top_of_tail _ m.classNorm_open (Place.eventually_cofinite_iff.mpr ?_)
  filter_upwards [m.tail,h] with v hv he x
  exact m.inject_N _ ((m.frob_test hv x).mpr (by rw [he,one_zpow]))
 simpa [← m.classNorm_index,H] using m.pow_order σ
omit [Places K] in
lemma order_dvd (n:ℕ) (h : ∀ σ,m.χ σ^n=1):m.order∣n:=by
 have:Finite m.χ.range:=Nat.finite_of_card_ne_zero m.pos.ne'
 have:IsCyclic m.χ.range:=isCyclic_of_injective_ringHom (QZ.e.comp m.χ.range.subtype)
  (QZ.inj.comp Subtype.val_injective)
 obtain ⟨⟨_,σ,rfl⟩,e⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=m.χ.range)
 rw [order, ← e]
 exact orderOf_dvd_of_pow_eq_one (Subtype.ext (h σ))
lemma frob_order_dvd (n:ℕ) (h : ∀ᶠ v:FPlace K in cofinite,m.χ v.arithFrob^n=1):
  m.order∣n:=by
 let t:GChar K:=⟨(powMonoidHom n).comp m.χ,
  Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (m.small.mem_nhds m.χ.ker.one_mem)
   fun σ (h:m.χ σ=1) => show m.χ σ^n=1 by rw [h,one_pow])⟩
 exact m.order_dvd n (t.frob_detect h)
def Match (f:Classes K →* QZ) (v:FPlace K):=
 m.unr v ∧ ∀ x,f (lip (.finite v) x)=m.χ v.arithFrob^DVR.ord v x
lemma norm_le {H:Subgroup (Classes K)} (ho:IsOpen (H:Set (Classes K)))
  (tail : ∀ᶠ v in cofinite, ∀ x∈m.N v,lip v x∈H):m.classNorm≤H:=by
 apply m.with_extension
 intro L _ _ _ _ _ t
 have top:H.comap (normClass K (L:=L))=⊤:=by
  refine top_of_tail _ (ho.preimage normClass_cont) ?_
  filter_upwards [(Place.tendsto_below K L).eventually tail] with w hw x
  let w':Fiber L (w.below K):=⟨w,rfl⟩
  rw [Subgroup.mem_comap,normClass_lip w']
  let:=w.completionAlg (K:=K) rfl
  exact hw _ (by rw [t.N_eq (fiberTower w')]; exact ⟨x,rfl⟩)
 rintro _ ⟨y,hy,rfl⟩
 refine q_mem_of_lip ho y (fun v => ?_)
 obtain ⟨w,hw⟩:=Place.below_surjective K L v
 let w':Fiber L v:=⟨w,hw⟩
 have:=hy v
 let alg:=w.completionAlg hw
 rw [t.N_eq (fiberTower w')] at this
 obtain ⟨x,hx⟩:=this
 change normTo v.Completion x=y v at hx
 rw [← hx, ← normClass_lip w', ← Subgroup.mem_comap,top]
 exact trivial
lemma reciprocity (f:Classes K →* QZ) (o:IsOpen (f.ker:Set (Classes K)))
  (h : ∀ᶠ v in cofinite,m.Match f v):m.classNorm=f.ker:=by
 have le:m.classNorm≤f.ker:=by
  refine m.norm_le o (Place.eventually_cofinite_iff.mpr ?_)
  filter_upwards [h] with v hv x hx
  rwa [MonoidHom.mem_ker,hv.2, ← m.frob_test hv.1]
 have dvd:m.order∣f.ker.index:=by
  apply m.frob_order_dvd
  filter_upwards [h] with v hv
  have e:=hv.2 (DVR.π v)
  rw [DVR.ord_pi,zpow_one] at e
  rw [← e, ← map_pow]
  exact f.ker.pow_index_mem _
 have e:=Subgroup.relIndex_mul_index le
 rw [m.classNorm_index] at e
 have eq:m.order=f.ker.index:=Nat.dvd_antisymm dvd ⟨_,e.symm.trans (mul_comm ..)⟩
 refine le_antisymm le (Subgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right m.pos ?_))
 rw [← eq] at e
 rw [one_mul]
 exact e
lemma mem_classNorm (y:Ide K):
  q y∈m.classNorm ↔ ∃ x:Kˣ,y/principal K x∈m.locNorm:=by
 constructor
 · rintro ⟨z,hz,e⟩
   obtain ⟨x,hx⟩:=QuotientGroup.eq_iff_div_mem.mp e.symm
   exact ⟨x,by rwa [hx,div_div_cancel]⟩
 · rintro ⟨x,hx⟩
   exact ⟨_,hx,by rw [map_div,q_one,div_one]⟩
lemma auxiliary {S:Finset (FPlace K)} {n:ℕ}
  (f:Classes K →* QZ) (o:IsOpen (f.ker:Set (Classes K)))
  (h : ∀ᶠ v in cofinite,m.Match f v)
  (hs : ∀ v∈S,m.Match f v)
  (high : ∀ v∈S,n∣orderOf (m.χ v.arithFrob))
  (odd : ∀ v:IPlace K,v.localDegree=1 → f (lip (.infinite v) (-1))≠1):
  Nonempty (CyclicAux S n):=by
 have E:=m.reciprocity f o h
 refine ⟨⟨m.χ,fun v => f.comp (lip v),m.small,fun v hv => (hs v hv).1,high, ?_,odd, ?_, ?_⟩⟩
 · intro v hv x k hk
   have:DVR.ord v x=k:=by
    apply neg_injective
    apply (zpow_right_strictMono₀ (show 1<(v.q:ℝ) by exact_mod_cast v.one_lt_q)).injective
    exact (DVR.mod v x).symm.trans hk
   exact this ▸ (hs v hv).2 x
 · intro v hv e
   apply odd v hv
   rw [← MonoidHom.mem_ker, ← E]
   exact m.inject_N _ ((m.arch_minus v).mpr (DFunLike.congr_fun e v.localConj))
 · intro y hy
   have fin : ∀ᶠ v in cofinite,y v=1:=hy
   let z:Ide K:=⟨y,fin.mono (fun v e => e ▸ (U v).one_mem)⟩
   have s:Function.HasFiniteMulSupport (fun v => inject v (z v)):=
    fin.mono (fun v (e:z v=1) => by simp only [e,map_one])
   have r:=(hasProd_inject z).tprod_eq
   rw [tprod_eq_finprod s] at r
   have:f (q z) = ∏ᶠ v,(f.comp (lip v)) (y v):=
    (congrArg (f.comp q) r.symm).trans (map_finprod _ s)
   rw [← this, ← MonoidHom.mem_ker, ← E]
   exact (m.mem_classNorm z).symm
end GChar
end CurveBSD.BSD.CFT
end
end
namespace CurveBSD.BSD
open scoped LocalNorm
open Common.Herbrand Filter
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
section
variable (E:Type*) [NormedField E] [IsUltrametricDist E]
 [NormedAlgebra F E] [FiniteDimensional F E]
noncomputable local instance projection542L19p1:BsdAux.TypeOf (@galIntAction) := @galIntAction
lemma isLower_localLower:IsLower (localLower F E):=by
 have:ProperSpace E:=FiniteDimensional.proper F E
 have:IsPrincipalIdealRing (LocalInt E):=by
  refine ⟨fun I ↦ ?_⟩
  obtain ⟨x,hx,hm⟩:=(LocalInt.isClosed_ideal I).isCompact.exists_isMaxOn
   ⟨0,I.zero_mem⟩ continuous_norm.continuousOn
  refine ⟨x,le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
  intro y hy
  exact Ideal.mem_span_singleton.mpr (LocalInt.dvd_iff.mpr (hm hy))
 apply isLower_inertia _ Ideal.IsPrime.ne_top'
 intro g hg
 ext x
 change g x=x
 rcases le_total ‖x‖ 1 with h|h
 · exact congrArg Subtype.val (hg ⟨x,h⟩)
 · apply inv_injective
   rw [← map_inv₀]
   exact congrArg Subtype.val (hg ⟨x⁻¹,by change ‖x⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩)
lemma isUpper_localUpperOver:IsUpper (localUpperOver F E):=
 (isLower_localLower F E).isUpper
lemma localUpperOver_nonpos {r:ℝ} (h:r≤0):
  localUpperOver F E r=localLower F E 0:=
 upper_nonpos _ h
lemma mem_localLower_zero (σ):
  σ∈localLower F E 0 ↔ ∀ x:E, ‖x‖ ≤ 1 → ‖σ x-x‖ < 1:=by
 rw [localLower]; simp only [Nat.reduceAdd,pow_one]
 constructor
 · intro h x hx
   exact LocalInt.mem_maximalIdeal_iff.mp (h ⟨x,hx⟩)
 · intro h x
   exact LocalInt.mem_maximalIdeal_iff.mpr (h _ x.2)
end
lemma antitone_localUpper:Antitone (localUpper F):=by
 intro r s hrs σ h
 rw [mem_localUpper] at h ⊢
 exact fun L ↦ (isUpper_localUpperOver F L).anti hrs (h L)
lemma localUpper_nonpos {r:ℝ} (h:r≤0):localUpper F r=localInertia F:=by
 ext σ
 rw [mem_localUpper]
 simp only [localUpperOver_nonpos _ _ h]
 have key (L:FiniteGaloisIntermediateField F (AlgebraicClosure F)) (x:L):
   ‖GalAbs.quotient L.val σ x-x‖ = ‖σ (L.val x)-L.val x‖ := by
  rw [← GalAbs.quotient_apply]
  rfl
 constructor
 · intro a x hx
   let L:=FiniteGaloisIntermediateField.adjoin F {x}
   let y:L:=⟨x,FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
   exact (key L y).symm.trans_lt ((mem_localLower_zero F L _).mp (a L) y hx)
 · intro a L
   refine (mem_localLower_zero F L _).mpr (fun y hy ↦ ?_)
   exact (key L y).trans_lt (a _ hy)
lemma localUpper_le_inertia (r:ℝ):localUpper F r≤localInertia F:=
 (antitone_localUpper F (min_le_left r 0)).trans_eq (localUpper_nonpos F (min_le_right _ _))
lemma eventually_localUpper_le (S:Subgroup (GalAbs F)) (h:IsOpen (S:Set (GalAbs F))):
  ∀ᶠ r in Filter.atTop,localUpper F r≤S:=by
 obtain ⟨L,hL⟩:=GalAbs.exists_quotient_ker_le S h
 filter_upwards [(isUpper_localUpperOver F L).eventually_bot] with r hr
 intro σ hσ
 apply hL
 have:=(mem_localUpper ..).mp hσ L
 exact Subgroup.mem_bot.mp (hr.le this)
end CurveBSD.BSD
noncomputable section
namespace CurveBSD.BSD
section
open IntermediateField LocalFld WithZero Common.Herbrand IsLocalRing
open scoped LocalNorm LocalIntAlgebra
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
  (E:Type*) [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]
omit [LocalFld E] [FiniteDimensional F E] in
lemma quotient_localFrob (i:E →ₐ[F] AlgebraicClosure F) (x:E) (hx : ‖x‖ ≤ 1):
  ‖GalAbs.quotient i (localFrob F) x-x^Nat.card (LocalRes F)‖ < 1:=by
 rw [← norm_algHom i,map_sub,map_pow,GalAbs.quotient_apply]
 exact localFrob_spec F _ (by rwa [norm_algHom])
lemma localDeg_of_inertia (h : ∀ σ,σ∈localLower F E 0):
  localDeg F E=1:=by
 let:=Fintype.ofFinite (LocalRes F)
 let i:E →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 let σ:=GalAbs.quotient i (localFrob F)
 rw [localDeg, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,orderOf_eq_one_iff]
 ext x
 rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← Nat.card_eq_fintype_card]
 obtain ⟨x,rfl⟩:=residue_surjective x
 change _=residue _ x
 rw [← map_pow,LocalInt.residue_eq, ← LocalInt.norm_coe]
 change ‖(x:E)^_-(x:E)‖ < 1
 rw [← sub_add_sub_cancel _ (σ x)]
 apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
 rw [max_lt_iff,norm_sub_rev]
 exact ⟨quotient_localFrob F E i _ x.2,(mem_localLower_zero ..).mp (h σ) _ x.2⟩
lemma localDeg_fixed (H:Subgroup Gal(E/F)) (h:H≤localLower F E 0):
  localDeg (fixedField H) E=1:=by
 apply localDeg_of_inertia
 intro σ
 let σ':=(fixedField H).fixingSubgroupEquiv.symm σ
 have hσ':=h ((fixingSubgroup_fixedField H).le σ'.2)
 rw [mem_localLower_zero] at hσ' ⊢
 exact hσ'
lemma localRam_fixed (H:Subgroup Gal(E/F)) (h:H≤localLower F E 0):
  localRam (fixedField H) E=Nat.card H:=by
 rw [localRam_eq_iff,localDeg_fixed F E H h,mul_one,
  ← IsGalois.card_aut_eq_finrank,
  ← Nat.card_congr (fixedField H).fixingSubgroupEquiv.toEquiv,
  fixingSubgroup_fixedField]
private lemma card_map_localInertia (i:E →ₐ[F] AlgebraicClosure F):
  Nat.card ((localInertia F).map (GalAbs.quotient i).toMonoidHom)=localRam F E:=by
 have hidx:((localInertia F).map (GalAbs.quotient i).toMonoidHom).index=localDeg F E:=by
  rw [Subgroup.index_map,MonoidHom.range_eq_top.mpr (GalAbs.quotient_surjective i),
   Subgroup.index_top,mul_one,sup_comm]
  obtain ⟨j,rfl⟩:=GalAbs.embedding_surjective i
  have hk:(GalAbs.quotient (GalAbs.embedding j)).toMonoidHom.ker =
    (GalAbs.restrict j).range:=by
   ext σ
   rw [GalAbs.mem_range_restrict]
   simp_rw [← GalAbs.quotient_apply]
   exact ⟨fun (h:GalAbs.quotient _ σ=1) x ↦ by rw [h]; rfl,
    fun h ↦ AlgEquiv.ext fun x ↦ (GalAbs.embedding j).injective (h x)⟩
  rw [hk,index_range_restrict_sup_localInertia]
 rw [eq_comm,localRam_eq_iff, ← hidx,Subgroup.card_mul_index,IsGalois.card_aut_eq_finrank]
lemma map_localInertia_quotient (i:E →ₐ[F] AlgebraicClosure F):
  (localInertia F).map (GalAbs.quotient i).toMonoidHom=localLower F E 0:=by
 apply Subgroup.eq_of_le_of_card_ge
 · rintro _ ⟨σ,hσ,rfl⟩
   rw [mem_localLower_zero]
   intro x hx
   change ‖GalAbs.quotient i σ x-x‖ < 1
   rw [← norm_algHom i,map_sub,GalAbs.quotient_apply]
   exact hσ _ (by rwa [norm_algHom])
 · rw [card_map_localInertia, ← localRam_fixed F E _ le_rfl,
    localRam_mul F (fixedField (localLower F E 0)) E]
   exact Nat.le_mul_of_pos_left _ (localRam_pos ..)
lemma card_localLower_zero:
  Nat.card (localLower F E 0)=localRam F E:=by
 rw [← map_localInertia_quotient F E IsAlgClosed.lift,card_map_localInertia]
omit [FiniteDimensional F E] [IsGalois F E] in
lemma exists_residue_eq (h:localDeg F E=1) (x:E) (hx : ‖x‖ ≤ 1):
  ∃ y:F, ‖x-algebraMap F E y‖ < 1:=by
 have hs:Function.Surjective (algebraMap (LocalRes F) (LocalRes E)):=
  (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
 obtain ⟨z,hz⟩:=hs (residue (LocalInt E) ⟨x,hx⟩)
 obtain ⟨y,rfl⟩:=residue_surjective z
 rw [← LocalRes.map_algebraMap,LocalRes.map_residue,eq_comm,LocalInt.residue_eq] at hz
 exact ⟨y,hz⟩
lemma step_Zm0 {x:ℤᵐ⁰} {n:ℤ} (h:x<exp n):x≤exp (n-1):=by
 by_cases hx:x=0
 · simp [hx]
 rw [← exp_log hx,exp_lt_exp] at h
 rwa [← exp_log hx,exp_le_exp,Int.le_sub_one_iff]
lemma norm_displacement_le (σ:Gal(E/F)) (hσ:σ∈localLower F E 0)
  (H:Subgroup Gal(E/F)) (hH:H≤localLower F E 0)
  (x y:E) (hx:x∈fixedField H) (hy:y∈fixedField H)
  (hx':val E x=exp (-(Nat.card H:ℤ))) (hy' : ‖y‖ ≤ 1):
  ‖σ y-y‖ ≤ ‖σ x-x‖ := by
 have hx0:x≠0:=by rintro rfl; exact exp_ne_zero (hx'.symm.trans (map_zero _))
 have hx1 : ‖x‖ < 1:=by
  rw [← val_lt_one,hx',← exp_zero,exp_lt_exp]
  simp
 let M:=fixedField H
 have hc:Continuous (fun z:M ↦ ‖σ z-z‖):=by
  exact ((σ.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).sub
   continuous_subtype_val).norm
 have hcomp:IsCompact {z:M | ‖z‖ ≤ 1}:=by
  simpa [Metric.closedBall] using isCompact_closedBall (0:M) 1
 obtain ⟨z,hz,hmax⟩:=hcomp.exists_isMaxOn ⟨⟨y,hy⟩,hy'⟩ hc.continuousOn
 apply (hmax (a:=⟨y,hy⟩) hy').trans
 change ‖σ z-z‖ ≤ _
 by_contra! b
 obtain ⟨w,hw⟩:=exists_residue_eq _ E (localDeg_fixed F E _ le_rfl) z hz
 let t:M:=z-⟨w,(mem_fixedField_iff _ _).mpr fun g hg ↦
  (mem_fixedField_iff _ _).mp w.2 g (hH hg)⟩
 have ht : ‖(t:E)‖ ≤ ‖x‖ := by
  change ‖algebraMap M E t‖ ≤ _
  rw [← val_le_val,hx',LocalFld.val_algebraMap,localRam_fixed F E H hH]
  have ht':LocalFld.val M t≤exp (-1):=step_Zm0 (n:=0) (by rw [exp_zero,val_lt_one]; exact hw)
  simpa [← exp_nsmul] using pow_le_pow_left' ht' (Nat.card H)
 let u:E:=(t:E)/x
 have hu : ‖u‖ ≤ 1:=by simpa [u,div_le_one (norm_pos_iff.mpr hx0)] using ht
 have hu' : ‖σ u-u‖ ≤ ‖σ z-z‖ := hmax (a:=⟨u,M.div_mem t.2 hx⟩) hu
 have e:σ z-z=(σ x-x)*σ u+x*(σ u-u):=by
  have hz:(z:E)=u*x+w:=by simp [u,hx0,t]
  rw [hz,map_add,map_mul,(mem_fixedField_iff _ _).mp w.2 σ hσ]
  ring
 apply lt_irrefl ‖σ z-z‖
 conv_lhs => rw [e]
 apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
 rw [max_lt_iff,norm_mul,norm_mul,norm_gal_apply]
 exact ⟨(mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt b,
  (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)).trans_lt
   (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt b) hx1)⟩
omit [FiniteDimensional F E] in
lemma mem_localLower_val (σ:Gal(E/F)) (i:ℕ):
  σ∈localLower F E i ↔ ∀ x:E, ‖x‖ ≤ 1 → val E (σ x-x)≤exp (-((i+1:ℕ):ℤ)):=by
 let:=galIntAction F E
 constructor
 · intro h x hx
   exact (mem_pow_iff ..).mp (h ⟨x,hx⟩)
 · intro h x
   exact (mem_pow_iff ..).mpr (h _ x.2)
lemma mem_localLower_uniformizer (σ:Gal(E/F)) (hσ:σ∈localLower F E 0)
  (π:E) (hπ:val E π=exp (-1)) (i:ℕ):
  σ∈localLower F E i ↔ val E (σ π-π)≤exp (-((i+1:ℕ):ℤ)):=by
 rw [mem_localLower_val]
 constructor
 · intro h
   exact h π (by rw [← val_le_one,hπ,← exp_zero,exp_le_exp]; decide)
 · intro h x hx
   refine le_trans ((val_le_val E).mpr ?_) h
   exact norm_displacement_le F E σ hσ ⊥ bot_le π x (by simp) (by simp) (by simp [hπ]) hx
lemma val_displacement (σ:Gal(E/F)) (hσ:σ∈localLower F E 0) (hs:σ≠1)
  (π:E) (hπ:val E π=exp (-1)):
  val E (σ π-π)=exp (-(jump (localLower F E) σ:ℤ)):=by
 have h (i):=((isLower_localLower F E).lt_jump hs i).trans
  (mem_localLower_uniformizer F E σ hσ π hπ i)
 apply le_antisymm
 · have hp:=((isLower_localLower F E).lt_jump hs _).mpr hσ
   obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
   rw [hj]
   exact (h j).mp (by omega)
 · by_contra! b
   have:=step_Zm0 b
   exact lt_irrefl _ ((h (jump (localLower F E) σ)).mpr (by
    rw [Nat.cast_add,Nat.cast_one,neg_add,← sub_eq_add_neg]
    exact this))
omit [FiniteDimensional F E] in
lemma normal_localLower (i:ℕ):(localLower F E i).Normal where
 conj_mem σ hσ g:=by
  rw [mem_localLower_val] at hσ ⊢
  intro x hx
  obtain ⟨x,rfl⟩:=g.surjective x
  rw [norm_gal_apply] at hx
  simpa only [AlgEquiv.mul_apply,show g⁻¹ (g x)=x from g.symm_apply_apply x,← map_sub,
   show ∀ y,val E (g y)=val E y from fun _ ↦ (val_eq_val E).mpr (norm_gal_apply ..)]
   using hσ x hx
omit [FiniteDimensional F E] in
lemma normal_localUpperOver (r:ℝ):(localUpperOver F E r).Normal:=
 normal_localLower F E _
end
section
open LocalFld IntermediateField Common.Herbrand Polynomial WithZero
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
  (L:Type*) [NontriviallyNormedField L] [LocalFld L]
  [NormedAlgebra F L] [FiniteDimensional F L] [IsGalois F L]
lemma exp_int_sum {ι:Type*} (s:Finset ι) (f:ι → ℤ):
  exp (∑ i∈s,f i) = ∏ i∈s,exp (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,exp_add,ih]
private lemma norm_eval (P:L[X]) (h : ∀ i, ‖P.coeff i‖ ≤ ‖P.coeff 0‖)
  (x:L) (hx : ‖x‖ < 1):
  ‖P.eval x‖ = ‖P.coeff 0‖ := by
 by_cases hp:P.coeff 0=0
 · have:P=0:=by ext i; simpa [hp] using h i
   simp [this]
 apply LocalFld.norm_eq_of_close
 rw [dist_eq_norm,eval_eq_sum_range,Finset.sum_range_succ',pow_zero,mul_one,add_sub_cancel_right]
 have hp':=norm_pos_iff.mpr hp
 generalize P.natDegree=n
 induction n with
 | zero => simpa
 | succ n ih =>
   rw [Finset.sum_range_succ]
   apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
   apply max_lt ih
   rw [norm_mul,norm_pow]
   exact (mul_le_mul_of_nonneg_right (h _) (by positivity)).trans_lt
    (mul_lt_of_lt_one_right hp' (pow_lt_one₀ (norm_nonneg _) hx (by omega)))
omit [FiniteDimensional F L] in
private lemma exists_poly (π:L) (hπ:val L π=exp (-1))
  (H:Subgroup Gal(L/F)) [Fintype H]:
  ∃ P:L[X],P = ∏ h:H,(X-C (h.1 π)) ∧
   (∀ i,P.coeff i∈fixedField H) ∧
   (∀ i, ‖P.coeff i‖ ≤ 1) ∧
   val L (P.coeff 0)=exp (-(Nat.card H:ℤ)):=by
 let P:L[X] := ∏ h:H,(X-C (h.1 π))
 refine ⟨P,rfl,?_,?_,?_⟩
 · intro i
   refine (mem_fixedField_iff ..).mpr (fun g hg ↦ ?_)
   have he:P.map (g:L →+* L)=P:=by
    simp only [P,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g,hg⟩:H)) _ _ (fun _ ↦ rfl)
   exact (coeff_map ..).symm.trans (congrArg (fun p:L[X] ↦ p.coeff i) he)
 · let c (h:H):LocalInt L:=⟨h.1 π,by
    change ‖_‖ ≤ _
    rw [norm_gal_apply, ← val_le_one,hπ,← exp_zero,exp_le_exp]; decide⟩
   let Q:Polynomial (LocalInt L) := ∏ h:H,(X-C (c h))
   have he:Q.map (algebraMap (LocalInt L) L)=P:=by
    simp only [Q,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
   intro i
   rw [← he,coeff_map]
   exact (Q.coeff i).2
 · have he (h:Gal(L/F)):val L (h π)=exp (-1):=
    ((val_eq_val L).mpr (norm_gal_apply ..)).trans hπ
   rw [coeff_zero_eq_eval_zero]
   simp only [P,eval_prod,eval_sub,eval_X,eval_C,zero_sub,map_prod,
    Valuation.map_neg,he,Finset.prod_const, ← exp_nsmul]
   simp [Nat.card_eq_fintype_card]
lemma sum_jump_coset (σ:Gal(L/F)) (hσ:σ∈localLower F L 0)
  (H:Subgroup Gal(L/F)) [Fintype H] (hH:H≤localLower F L 0) (hs:σ∉H)
  (x:L) (hx:x∈fixedField H) (hx':val L x=exp (-(Nat.card H:ℤ))):
  exp (-((∑ h:H,jump (localLower F L) (σ*h.1):ℕ):ℤ))=val L (σ x-x):=by
 obtain ⟨π,hπ⟩:=val_surjective L (exp (-1))
 obtain ⟨P,rP,hf,h1,h0⟩:=exists_poly F L π hπ H
 let Q:=P.map (σ:L →+* L)-P
 have coeff (i):Q.coeff i=σ (P.coeff i)-P.coeff i:=by rw [coeff_sub,coeff_map]; rfl
 have hπ' : ‖π‖ < 1:=by rw [← val_lt_one,hπ,← exp_zero,exp_lt_exp]; decide
 have hm:=norm_displacement_le F L σ hσ H hH
 have hval:val L (Q.eval π)=val L (σ x-x):=by
  rw [val_eq_val,norm_eval L Q _ π hπ',coeff]
  · exact (hm _ _ hx (hf 0) hx' (h1 0)).antisymm (hm _ _ (hf 0) hx h0
     (by rw [← val_le_one,hx',← exp_zero,exp_le_exp]; simp))
  · intro i
    rw [coeff,coeff]
    exact hm _ _ (hf 0) (hf i) h0 (h1 i)
 have he:P.eval π=0:=by
  rw [rP,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
 rw [← hval,Nat.cast_sum, ← Finset.sum_neg_distrib,exp_int_sum,
  eval_sub,he,sub_zero,rP,Polynomial.map_prod,eval_prod,map_prod]
 refine Finset.prod_congr rfl (fun h _ ↦ ?_)
 rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,
  ← neg_sub,Valuation.map_neg]
 refine (val_displacement F L (σ*h.1) ((localLower ..).mul_mem hσ (hH h.2)) ?_ π hπ).symm
 intro a
 exact hs (by rw [eq_inv_of_mul_eq_one_left a]; exact H.inv_mem h.2)
lemma ker_inf_card {G G':Type*} [Group G] [Group G'] [Finite G]
  (I:Subgroup G) (φ:G →* G'):
  Nat.card (φ.ker⊓I:Subgroup G)*Nat.card (I.map φ)=Nat.card I:=by
 apply mul_right_cancel₀ (show I.index≠0 from Nat.card_pos.ne')
 rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right,
  mul_assoc,Subgroup.relIndex_mul_index inf_le_right,
  Subgroup.card_mul_index,Subgroup.card_mul_index]
variable {F L} {E:Type*} [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]
omit [LocalFld F] [LocalFld L] [FiniteDimensional F L] [LocalFld E] [FiniteDimensional F E] in
lemma quotient_factor (i:E →ₐ[F] L) (j:L →ₐ[F] AlgebraicClosure F)
  (φ:Gal(L/F) →* Gal(E/F)) (hφ : ∀ σ x,i (φ σ x)=σ (i x)):
  φ.comp (GalAbs.quotient j).toMonoidHom=(GalAbs.quotient (j.comp i)).toMonoidHom:=by
 apply MonoidHom.ext
 intro σ
 apply AlgEquiv.ext
 intro x
 change φ (GalAbs.quotient j σ) x=GalAbs.quotient (j.comp i) σ x
 apply (show Function.Injective (j.comp i) from (j.comp i).injective)
 rw [GalAbs.quotient_apply,AlgHom.comp_apply,hφ,GalAbs.quotient_apply]
 rfl
lemma map_localLower_zero (i:E →ₐ[F] L) (φ:Gal(L/F) →* Gal(E/F))
  (hφ : ∀ σ x,i (φ σ x)=σ (i x)):
  (localLower F L 0).map φ=localLower F E 0:=by
 rw [← map_localInertia_quotient F L IsAlgClosed.lift,Subgroup.map_map,
  quotient_factor i _ φ hφ,map_localInertia_quotient]
private lemma val_map (i:E →ₐ[F] L) (φ:Gal(L/F) →* Gal(E/F))
  (hφ : ∀ σ x,i (φ σ x)=σ (i x)) (x:E):
  val L (i x)=val E x^Nat.card (φ.ker⊓localLower F L 0:Subgroup Gal(L/F)):=by
 let:NormedAlgebra E L:=
  { i.toRingHom.toAlgebra with
    norm_smul_le:=by
     intro a z
     change ‖i a*z‖ ≤ _
     rw [norm_mul,norm_algHom] }
 let:IsScalarTower F E L:=
  .of_algebraMap_eq (fun x ↦ (i.commutes x).symm)
 have h:=ker_inf_card (localLower F L 0) φ
 rw [map_localLower_zero i φ hφ,card_localLower_zero,card_localLower_zero,
  localRam_mul F E L,mul_comm (localRam F E)] at h
 rw [mul_right_cancel₀ (NeZero.ne _) h]
 exact LocalFld.val_algebraMap E L x
lemma sum_jump (i:E →ₐ[F] L) (φ:Gal(L/F) →* Gal(E/F))
  (hφ : ∀ σ x,i (φ σ x)=σ (i x)) (τ:Gal(E/F)) (hτ:τ≠1)
  [Fintype Gal(L/F)] [DecidableEq Gal(E/F)]:
  ∑ σ with φ σ=τ,jump (localLower F L) σ =
   jump (localLower F E) τ*Nat.card (φ.ker⊓localLower F L 0:Subgroup Gal(L/F)):=by
 classical
 let I:=localLower F L 0
 have hi:I.map φ=_:=map_localLower_zero i φ hφ
 have he:
   ∑ σ with φ σ=τ,jump (localLower F L) σ =
    ∑ σ with φ σ=τ∧σ∈I,jump (localLower F L) σ:=by
  rw [← Finset.filter_filter]
  refine (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
  intro σ hσ hn
  exact jump_of_notMem (fun h ↦ hn (Finset.mem_filter.mpr ⟨hσ,h⟩))
 rw [he]
 by_cases ht:τ∈localLower F E 0; swap
 · rw [jump_of_notMem ht,zero_mul]
   exact Finset.sum_eq_zero fun σ hσ ↦ by
    obtain ⟨_,he,h⟩:=Finset.mem_filter.mp hσ
    exact (ht (hi.le ⟨σ,h,he⟩)).elim
 obtain ⟨σ,hσ,e⟩:=hi.ge ht
 let H:=φ.ker⊓I
 trans ∑ h:H,jump (localLower F L) (σ*h.1)
 · symm
   refine Finset.sum_bij (fun h _ ↦ σ*h.1) ?_
    (fun _ _ _ _ he ↦ Subtype.ext (mul_left_cancel he)) ?_ (fun _ _ ↦ rfl)
   · intro h _
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,I.mul_mem hσ h.2.2⟩
     rw [map_mul,show φ h.1=1 from h.2.1,mul_one,e]
   · intro b hb
     obtain ⟨_,eb,hb⟩:=Finset.mem_filter.mp hb
     refine ⟨⟨σ⁻¹*b,?_,I.mul_mem (I.inv_mem hσ) hb⟩,Finset.mem_univ _,mul_inv_cancel_left ..⟩
     change φ _=1
     rw [map_mul,map_inv,e,eb,inv_mul_cancel]
 obtain ⟨π,hπ⟩:=val_surjective E (exp (-1))
 rw [← Int.ofNat_inj,← neg_inj,← exp_inj,
  sum_jump_coset F L σ hσ H inf_le_right _ (i π)]
 · rw [← hφ,e,← map_sub,val_map i φ hφ,val_displacement F E τ ht hτ π hπ,
    ← exp_nsmul]
   congr 1; rw [Nat.cast_mul,nsmul_eq_mul,mul_neg,mul_comm]
 · refine (mem_fixedField_iff ..).mpr (fun g hg ↦ ?_)
   rw [← hφ,show φ g=1 from hg.1]; rfl
 · rw [val_map i φ hφ,hπ,← exp_nsmul]; simp [H,I]
 · exact fun hs ↦ hτ (e.symm.trans hs.1)
lemma map_localUpperOver (i:E →ₐ[F] L) (φ:Gal(L/F) →* Gal(E/F))
  (hφ : ∀ σ x,i (φ σ x)=σ (i x)) (r:ℝ):
  (localUpperOver F L r).map φ=localUpperOver F E r:=by
 refine congrFun (((isUpper_localUpperOver F L).map φ).eq_of_mass
  (isUpper_localUpperOver F E) fun τ hτ ↦ ?_) r
 classical
 let:=Fintype.ofFinite Gal(L/F)
 rw [(isUpper_localUpperOver F L).mass_map φ τ hτ]
 unfold localUpperOver
 rw [(isLower_localLower F E).mass_eq hτ]
 trans ∑ σ with φ σ=τ,(jump (localLower F L) σ:ℝ)/Nat.card (localLower F L 0)
 · refine Finset.sum_congr rfl (fun σ hσ ↦ (isLower_localLower F L).mass_eq ?_)
   rintro rfl; exact hτ ((Finset.mem_filter.mp hσ).2.symm.trans (map_one φ))
 rw [← Finset.sum_div,← Nat.cast_sum,sum_jump i φ hφ τ hτ,
  ← ker_inf_card (localLower F L 0) φ,map_localLower_zero i φ hφ,
  Nat.cast_mul,Nat.cast_mul,mul_comm,mul_div_mul_left]
 exact (Nat.cast_pos.mpr Nat.card_pos).ne'
end
section
open IntermediateField Common.Herbrand
open scoped LocalNorm
variable {F:Type*} [NontriviallyNormedField F] [LocalFld F]
  {E:Type*} [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]
lemma compact_exists {X ι:Type*} [TopologicalSpace X] [CompactSpace X]
  [SemilatticeSup ι] [Nonempty ι] (S:ι → Set X) (hc : ∀ i,IsClosed (S i))
  (ha:Antitone S) (hn : ∀ i,(S i).Nonempty) : ∃ x, ∀ i,x∈S i:=by
 obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
  (fun i j ↦ ⟨i⊔j,ha le_sup_left,ha le_sup_right⟩) hn
  (fun i ↦ (hc i).isCompact) hc
 exact ⟨x,Set.mem_iInter.mp hx⟩
private def W (r:ℝ) (L:(FiniteGaloisIntermediateField F (AlgebraicClosure F))):=
 (localUpperOver F L r).comap (GalAbs.quotient L.val).toMonoidHom
private lemma map_aux {L:Type*} [NontriviallyNormedField L] [LocalFld L]
  [NormedAlgebra F L] [FiniteDimensional F L] [IsGalois F L]
  (r:ℝ) (i:E →ₐ[F] L) (j:L →ₐ[F] AlgebraicClosure F):
  ((localUpperOver F L r).comap (GalAbs.quotient j).toMonoidHom).map
   (GalAbs.quotient (j.comp i)).toMonoidHom=localUpperOver F E r:=by
 let φ:Gal(L/F) →* Gal(E/F):=galRestrictHom i
 have hφ : ∀ σ x,i (φ σ x)=σ (i x):=galRestrictHom_apply i
 rw [← quotient_factor i j φ hφ, ← Subgroup.map_map,
  Subgroup.map_comap_eq_self_of_surjective,map_localUpperOver i φ hφ]
 exact GalAbs.quotient_surjective _
private lemma W_map (r:ℝ) (L:(FiniteGaloisIntermediateField F (AlgebraicClosure F))) (i:E →ₐ[F] L):
  (W r L).map (GalAbs.quotient (L.val.comp i)).toMonoidHom=localUpperOver F E r:=by
 exact map_aux r i L.val
private lemma W_anti (r:ℝ):Antitone (W (F:=F) r):=by
 intro L M h
 refine Subgroup.map_le_iff_le_comap.mp ?_
 exact (W_map r M (show L →ₐ[F] M from inclusion h)).le
private lemma closed_W (r:ℝ) (L:(FiniteGaloisIntermediateField F (AlgebraicClosure F))):
  IsClosed (W r L:Set (GalAbs F)):=
 (Set.toFinite (localUpperOver F L r:Set Gal(L/F))).isClosed.preimage (GalAbs.quotient L.val).continuous
lemma map_localUpper (i:E →ₐ[F] AlgebraicClosure F) (r:ℝ):
  (localUpper F r).map (GalAbs.quotient i).toMonoidHom=localUpperOver F E r:=by
 let e:E ≃ₐ[F] i.fieldRange:=AlgEquiv.ofInjectiveField i
 have:=e.toLinearEquiv.finiteDimensional
 have:=IsGalois.of_algEquiv e
 let L₀:(FiniteGaloisIntermediateField F (AlgebraicClosure F)):=⟨i.fieldRange⟩
 have hi (L:(FiniteGaloisIntermediateField F (AlgebraicClosure F))) (h:L₀≤L):
   (W r L).map (GalAbs.quotient i).toMonoidHom=localUpperOver F E r:=
  W_map r L (i.codRestrict L.toSubalgebra fun x ↦ h ⟨x,rfl⟩)
 refine le_antisymm ((Subgroup.map_mono (show localUpper F r≤W r L₀ from
  iInf_le _ _)).trans_eq (hi L₀ le_rfl)) ?_
 intro τ hτ
 obtain ⟨σ,hσ⟩:=compact_exists
  (fun L:(FiniteGaloisIntermediateField F (AlgebraicClosure F)) ↦ (W r L:Set (GalAbs F))∩{σ | GalAbs.quotient i σ=τ})
  (fun L ↦ (closed_W r L).inter (isClosed_eq (GalAbs.quotient i).continuous continuous_const))
  (fun _ _ h _ hx ↦ ⟨W_anti r h hx.1,hx.2⟩)
  (fun L ↦ by
   obtain ⟨σ,hσ,e⟩:=(hi (L⊔L₀) le_sup_right).ge hτ
   exact ⟨σ,W_anti r le_sup_left hσ,e⟩)
 exact ⟨σ,Subgroup.mem_iInf.mpr fun L ↦ (hσ L).1,(hσ L₀).2⟩
variable (F)
instance normal_localUpper (r:ℝ):(localUpper F r).Normal where
 conj_mem σ hσ g:=by
  rw [mem_localUpper] at hσ ⊢
  intro L
  rw [map_mul,map_mul,map_inv]
  exact (normal_localUpperOver F L r).conj_mem _ (hσ L) _
instance normal_localWild:(localWild F).Normal where
 conj_mem σ hσ g:=by
  rw [mem_localWild] at hσ ⊢
  intro L
  rw [map_mul,map_mul,map_inv]
  exact (normal_localLower F L 1).conj_mem _ (hσ L) _
end
end CurveBSD.BSD
end
namespace CurveBSD.BSD
section
open NumberField Common.Herbrand GalAbs
variable {K:Type} [Field K] [NumberField K]
  {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
section
variable [Places K]
namespace Place.IsCompletionTower
variable {v:FPlace K} {w:FPlace L} [NormedAlgebra v.Completion w.Completion]
  (h:v.IsCompletionTower w)
section
variable [IsGalois v.Completion w.Completion]
lemma toGlobal_mem_lower (σ:Gal(w.Completion/v.Completion)) (i:ℕ):
  h.toGlobal σ∈w.lower K i ↔ σ∈localLower v.Completion w.Completion i:=by
 let:=galIntAction v.Completion w.Completion
 have he (x:𝓞 L):
   w.intMap (h.toGlobal σ•x)=σ•w.intMap x:=
  Subtype.ext (h.galEquiv_fin_apply σ (x:L))
 rw [FPlace.mem_lower]
 simp_rw [← w.intMap_mem_pow,map_sub,he]
 constructor
 · intro hg x
   refine w.denseRange_intMap.induction_on x ?_ hg
   apply (LocalInt.isClosed_ideal _).preimage
   apply Continuous.sub _ continuous_id
   exact (LocalInt.isometry_map (σ:w.Completion →+* w.Completion)
    (norm_gal_apply _ _ σ)).continuous
 · exact fun hg x ↦ hg _
lemma toGlobal_lower (i:ℕ):
  (localLower v.Completion w.Completion i).map h.toGlobal=w.lower K i:=by
 refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
  (fun σ hσ ↦ (h.toGlobal_mem_lower σ i).mpr hσ)) ?_
 intro g hg
 have hm:=w.antitone_lower K (Nat.zero_le _) hg
 rw [FPlace.lower_zero] at hm
 obtain ⟨σ,hσ⟩:=h.galEquiv_fin.surjective ⟨g,w.inertiaOver_le K hm⟩
 have e:h.toGlobal σ=g:=congrArg Subtype.val hσ
 exact ⟨σ,(h.toGlobal_mem_lower σ i).mp (e.symm ▸ hg),e⟩
lemma toGlobal_upper (r:ℝ):
  (localUpperOver v.Completion w.Completion r).map h.toGlobal=w.upper K r:=
 map_upper _ _ _ h.toGlobal_injective h.toGlobal_lower _
end
include h in
lemma map_absUpper (a:L →ₐ[K] AlgebraicClosure K) (ha:v.over a=w) (r:ℝ):
  (v.absUpper r).map (quotient a).toMonoidHom=w.upper K r:=by
 have:=h.isGalois_fin
 have:=LocalFld.finiteDimensional v.Completion w.Completion
 obtain ⟨b,hab⟩:=h.exists_embedding_of_over a (congrArg finite ha)
 rw [FPlace.absUpper, ← h.toGlobal_upper, ← map_localUpper b,
  Subgroup.map_map,Subgroup.map_map]
 exact congrArg (fun f ↦ (localUpper _ r).map f)
  (MonoidHom.ext (h.quotient_loc_fin a b hab))
end Place.IsCompletionTower
lemma FPlace.map_absUpper (v:FPlace K) (a:L →ₐ[K] AlgebraicClosure K) (r:ℝ):
  (v.absUpper r).map (quotient a).toMonoidHom=(v.over a).upper K r:=by
 let:=(v.over a).completionAlg (v.below_over a)
 exact ((v.over a).isCompletionTower (v.below_over a)).map_absUpper a rfl r
end
namespace FPlace
variable (K) (E:Type) [Field E] [NumberField E] [Places E]
  [Algebra K E] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]
  (w:FPlace L)
lemma map_upper_aux (r:ℝ):
  (w.upper K r).map (AlgEquiv.restrictNormalHom E)=(w.below E).upper K r:=by
 let:=Places.canonical K
 obtain ⟨v,hv⟩ : ∃ v:FPlace K,w.below K=v:=⟨_,rfl⟩
 obtain ⟨a,rfl⟩:=v.exists_over hv
 rw [below_over_tower, ← map_absUpper, ← map_absUpper,map_restrictNormal_quotient]
lemma image_frobCoset_aux (n:ℤ):
  AlgEquiv.restrictNormalHom E '' w.frobCoset K n =
   (w.below E).frobCoset K n:=by
 symm
 exact frobCoset_eq_image _ _ _ (w.map_inertiaOver K E)
  (mem_frobCoset_of_isArithFrobAt _ (w.restrictNormal_frobOver_spec K E)) n
end FPlace
end
namespace FPlace
variable (K E:Type) [Field K] [NumberField K] [Field E] [NumberField E] [Places E]
  [Algebra K E] [IsGalois K E]
  {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
  [Algebra E L] [IsScalarTower K E L]
  (w:FPlace L)
lemma image_frobCoset (n:ℤ):
  AlgEquiv.restrictNormalHom E '' w.frobCoset K n =
   (w.below E).frobCoset K n:=by
 exact image_frobCoset_aux K E w n
lemma map_upper (r:ℝ):
  (w.upper K r).map (AlgEquiv.restrictNormalHom E)=(w.below E).upper K r:=by
 exact map_upper_aux K E w r
end CurveBSD.BSD.FPlace
noncomputable section
namespace CurveBSD
namespace BSD.Common.Law
variable {G H:Type*} [Group G] [Group H] [Finite G] [Finite H]
def centralize (μ:Law G):Law G:=
 (uniform G).bind (fun g ↦ μ.map (MulAut.conj g))
lemma isCentral_centralize (μ:Law G):μ.centralize.IsCentral:=by
 intro x g
 rw [centralize,bind_apply,bind_apply]
 conv_lhs =>
  rw [← map_uniform_of_bijective (Group.mulLeft_bijective x),expect_map]
 congr 1
 funext y
 rw [show ⇑(MulAut.conj (x*y))=MulAut.conj x∘MulAut.conj y from
  by rw [map_mul]; rfl, ← map_map]
 exact map_apply_of_injective _ (MulAut.conj x).injective g
lemma uniform_bind_eq_centralize {α:Type*} [Nonempty α] [Finite α]
  (t:G → α → α) (ht : ∀ x y a,t x (t y a)=t (x*y) a)
  (hi : ∀ x,Function.Injective (t x)) (hs : ∀ a b, ∃ x,t x a=b)
  (μ:α → Law G) (he : ∀ x a,(μ a).map (MulAut.conj x)=μ (t x a)) (a:α):
  (uniform α).bind μ=(μ a).centralize:=by
 have hm:(uniform G).map (fun x ↦ t x a)=uniform α:=by
  apply map_uniform_of_homogeneous
  intro b c
  obtain ⟨x,rfl⟩:=hs b c
  exact ⟨_,_,Group.mulLeft_bijective x,hi x,rfl,funext fun y ↦ (ht x y a).symm⟩
 apply Law.ext; intro
 rw [← hm,bind_apply,expect_map,centralize,bind_apply]
 simp_rw [he]
omit [Group G] [Group H] in
lemma point_map (f:G → H) (x:G):(point x).map f=point (f x):=by
 apply ext_expect; simp
end BSD.Common.Law
namespace BSD.FPlace
open Common
variable (K:Type) [Field K] [NumberField K]
  {L E:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
  [Field E] [NumberField E] [Places E] [Algebra K E]
  (w:FPlace L)
lemma map_ramDist_of (v:FPlace E) (r:ℝ) (φ:Gal(L/K) →* Gal(E/K))
  (h:(w.upper K r).map φ=v.upper K r):
  (w.ramDist K r).map φ=v.ramDist K r:=by
 rw [ramDist,ramDist,Law.map_subgroup,h]
lemma coset_eq_frobDist [IsGalois K L] (n:ℤ) (g:Gal(L/K)) (hg:g∈w.frobCoset K n):
  Law.coset (w.inertiaOver K) g=w.frobDist K n:=by
 classical
 apply Law.ext; intro x
 simp only [frobDist,Law.coset_apply, ← mem_frobCoset,mem_frobCoset_iff _ _ hg]
lemma map_frobDist_of [IsGalois K L] [IsGalois K E]
  (v:FPlace E) (n:ℤ) (φ:Gal(L/K) →* Gal(E/K))
  (h:(w.inertiaOver K).map φ=v.inertiaOver K)
  (hf:φ '' w.frobCoset K n=v.frobCoset K n):
  (w.frobDist K n).map φ=v.frobDist K n:=by
 rw [frobDist,Law.map_coset,h]
 apply coset_eq_frobDist
 rw [← hf]
 exact ⟨_,by simp [mem_frobCoset],rfl⟩
lemma map_conj_ramDist (r:ℝ) (σ:Gal(L/K)):
  (w.ramDist K r).map (MulAut.conj σ)=(σ•w).ramDist K r:=
 map_ramDist_of K w _ _ (MulAut.conj σ).toMonoidHom (w.upper_smul σ r).symm
lemma map_conj_frobDist [IsGalois K L] (n:ℤ) (σ:Gal(L/K)):
  (w.frobDist K n).map (MulAut.conj σ)=(σ•w).frobDist K n:=
 map_frobDist_of K w _ _ (MulAut.conj σ).toMonoidHom
  (w.inertiaOver_smul σ).symm (w.frobCoset_smul σ n).symm
variable [IsGalois K L] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]
lemma map_frobDist' (n:ℤ):
  (w.frobDist K n).map (AlgEquiv.restrictNormalHom E)=(w.below E).frobDist K n:=
 map_frobDist_of _ _ _ _ _ (map_inertiaOver ..) (image_frobCoset ..)
lemma map_ramDist' (r:ℝ):
  (w.ramDist K r).map (AlgEquiv.restrictNormalHom E)=(w.below E).ramDist K r:=
 map_ramDist_of _ _ _ _ _ (map_upper ..)
end BSD.FPlace
namespace BSD.Common
variable (F:Type) [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
private lemma above_aux (p:Nat.Primes) (a:AbovePrime F p)
  (μ:FPlace F → Law Gal(F/ℚ))
  (he : ∀ x w,(μ w).map (MulAut.conj x)=μ (x•w)):
  (Law.uniform (AbovePrime F p)).bind (fun b ↦ μ b.1)=(μ a.1).centralize:=by
 apply Law.uniform_bind_eq_centralize (fun x b ↦ ⟨x•b.1,(b.1.below_smul x).trans b.2⟩)
 · exact fun x y b ↦ Subtype.ext (mul_smul ..).symm
 · exact fun x b c h ↦ Subtype.ext (MulAction.injective x (congrArg Subtype.val h))
 · intro b c
   obtain ⟨x,hx⟩:=FPlace.exists_smul_eq (b.2.trans c.2.symm)
   exact ⟨x,Subtype.ext hx⟩
 · exact fun x b ↦ he x b.1
lemma ramLaw_eq (p:Nat.Primes) (r:ℝ) (w:FPlace F) (hw:w.below ℚ=ratPlace p):
  ramLaw F p r=(w.ramDist ℚ r).centralize:=
 above_aux F p ⟨w,hw⟩ _ (fun x v ↦ v.map_conj_ramDist ℚ r x)
lemma frobLaw_eq (p:Nat.Primes) (n:ℤ) (w:FPlace F) (hw:w.below ℚ=ratPlace p):
  frobLaw F p n=(w.frobDist ℚ n).centralize:=
 above_aux F p ⟨w,hw⟩ _ (fun x v ↦ v.map_conj_frobDist ℚ n x)
lemma archLaw_eq (w:IPlace F):
  archLaw F=(Law.point (w.conjOver ℚ)).centralize:=by
 let:=nonempty_iPlace F
 exact Law.uniform_bind_eq_centralize (· • ·) (fun _ _ _ ↦ (mul_smul ..).symm)
  MulAction.injective (fun _ _ ↦ IPlace.exists_smul_eq (Subsingleton.elim ..))
  (fun v ↦ Law.point (v.conjOver ℚ)) (fun x v ↦ by
   rw [Law.point_map,IPlace.conjOver_smul]; rfl) w
variable (E:Type) [Field E] [NumberField E] [Places E] [IsGalois ℚ E] [Algebra E F]
end BSD.Common
end CurveBSD
end
namespace CurveBSD
namespace BSD.FPlace
open Common
variable (K:Type) [Field K] [NumberField K]
  {L:Type} [Field L] [NumberField L] [Places L]
  [Algebra K L] [IsGalois K L]
  (w:FPlace L)
lemma frobDist_apply (n:ℤ) (g:Gal(L/K)) [Decidable (g∈w.frobCoset K n)]:
  w.frobDist K n g =
   if g∈w.frobCoset K n then (Nat.card (w.inertiaOver K):ℝ)⁻¹ else 0:=by
 classical
 simp [frobDist,Law.coset_apply,mem_frobCoset]
omit [IsGalois K L] in
lemma ramDist_apply (r:ℝ) (g:Gal(L/K)) [Decidable (g∈w.upper K r)]:
  w.ramDist K r g =
   if g∈w.upper K r then (Nat.card (w.upper K r):ℝ)⁻¹ else 0:=
 Law.subgroup_apply _ _
variable {K}
variable (K) (E:Type) [Field E] [NumberField E] [Places E]
  [Algebra K E] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]
lemma map_frobDist (n:ℤ):
  (w.frobDist K n).map (AlgEquiv.restrictNormalHom E)=(w.below E).frobDist K n:=by
  exact map_frobDist' K w n
lemma map_ramDist (r:ℝ):
  (w.ramDist K r).map (AlgEquiv.restrictNormalHom E)=(w.below E).ramDist K r:=by
  exact map_ramDist' K w r
end BSD.FPlace
namespace BSD.Common
variable (F:Type) [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
lemma isCentral_frobLaw (p:Nat.Primes) (n:ℤ):
  (frobLaw F p n).IsCentral:=by
  obtain ⟨w⟩:=(inferInstance:Nonempty (AbovePrime F p))
  rw [frobLaw_eq _ _ _ _ w.2]
  exact Law.isCentral_centralize _
lemma isCentral_ramLaw (p:Nat.Primes) (r:ℝ):
  (ramLaw F p r).IsCentral:=by
  obtain ⟨w⟩:=(inferInstance:Nonempty (AbovePrime F p))
  rw [ramLaw_eq _ _ _ _ w.2]
  exact Law.isCentral_centralize _
lemma isCentral_archLaw:
  (archLaw F).IsCentral:=by
  obtain ⟨w⟩:=nonempty_iPlace F
  rw [archLaw_eq _ w]
  exact Law.isCentral_centralize _
variable (E:Type) [Field E] [NumberField E] [Places E] [IsGalois ℚ E] [Algebra E F]
end BSD.Common
end CurveBSD
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
open MeasureTheory Filter Module
namespace BSD
variable {K L:Type} [Field K] [NumberField K] [Places K]
  [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
namespace FPlace
lemma antitone_absUpper (v:FPlace K):Antitone v.absUpper:=
 fun _ _ h ↦ Subgroup.map_mono (antitone_localUpper _ h)
lemma absUpper_le (v:FPlace K) (r:ℝ):v.absUpper r≤v.inertia:=
 Subgroup.map_mono (localUpper_le_inertia _ _)
lemma eventually_absUpper_le (v:FPlace K) (S:Subgroup (GalAbs K)) (h:IsOpen (S:Set (GalAbs K))):
  ∀ᶠ r in atTop,v.absUpper r≤S:=by
 simp only [absUpper,Subgroup.map_le_iff_le_comap]
 exact eventually_localUpper_le v.Completion (S.comap v.loc.toMonoidHom) (h.preimage v.loc.continuous)
end FPlace
namespace Common.ArtinRep
variable (A:ArtinRep K) (v:FPlace K)
lemma antitone_codim:Antitone (A.codim v):=by
 intro r s h
 rw [codim,codim,sub_le_sub_iff_left,Nat.cast_le]
 apply Submodule.finrank_mono
 intro x hx g
 exact hx ⟨g,v.antitone_absUpper h g.2⟩
lemma eventually_codim_atTop : ∀ᶠ r in atTop,A.codim v r=0:=by
 filter_upwards [v.eventually_absUpper_le _ A.openKer] with r hr
 exact A.codim_zero_of_ker v r hr
lemma integrableOn_codim':
  IntegrableOn (A.codim v) (Set.Ioi (-1:ℝ)):=by
 obtain ⟨t,ht⟩:=eventually_atTop.1 (A.eventually_codim_atTop v)
 have h:IntegrableOn (A.codim v) (Set.Icc (-1:ℝ) t):=
  ((A.antitone_codim v).antitoneOn _).integrableOn_isCompact isCompact_Icc
 refine h.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
 rintro r ⟨(hr : -1<r),hr'⟩
 exact ht r (le_of_not_ge (fun h ↦ hr' ⟨hr.le,h⟩))
lemma eventually_codim':
  ∀ᶠ w:FPlace K in cofinite, ∀ r,A.codim w r=0:=by
 filter_upwards [FPlace.eventually_inertia_le A.openKer] with w hw r
 exact A.codim_zero_of_ker w r ((w.absUpper_le r).trans hw)
lemma hasSum_logConductor':
  HasSum (fun w:FPlace K => Real.log w.q*A.conductorExp w) A.logConductor:=by
 apply (summable_of_hasFiniteSupport _).hasSum
 change ∀ᶠ w:FPlace K in cofinite,_=0
 filter_upwards [A.eventually_codim'] with w hw
 simp [conductorExp,hw]
variable {A} {ι:Type} [Fintype ι] {B:ι → ArtinRep K} {c:ι → ℤ}
lemma Combo.conductorExp' (h:Combo A B c) (w:FPlace K):
  A.conductorExp w = ∑ i,(c i:ℝ)*(B i).conductorExp w:=by
 unfold conductorExp
 simp_rw [h.codim]
 rw [integral_finsetSum _ (fun i _ ↦ ((B i).integrableOn_codim' w).const_mul _)]
 simp only [integral_const_mul]
lemma Combo.logConductor' (h:Combo A B c):
  A.logConductor = ∑ i,(c i:ℝ)*(B i).logConductor:=by
 apply A.hasSum_logConductor'.unique
 simp_rw [h.conductorExp',Finset.mul_sum,mul_left_comm (Real.log _)]
 exact hasSum_sum fun i _ ↦ (B i).hasSum_logConductor'.mul_left _
end Common.ArtinRep
namespace Common
variable {v:FPlace K}
namespace FiniteRep
variable (U:FiniteRep ℂ Gal(L/K)) (w:FPlace L)
lemma expect_frobDist (hw:w.below K=v) (n:ℤ):
  (w.frobDist K n).expect U.character =
   (inertiaRep U.artin.ρ v.inertia).character (v.frob false^n):=by
 obtain ⟨a,rfl⟩:=v.exists_over hw
 rw [U.character_inertia_artin a,v.map_inertia,FPlace.coset_eq_frobDist K _ n]
 change GalAbs.quotient a ((v.arithFrob:GalAbs K)^n)∈_
 rw [map_zpow]
 have h:=FPlace.mem_frobCoset_of_isArithFrobAt _ (v.quotient_arithFrob_spec a)
 simpa using FPlace.zpow_mem_frobCoset K _ h n
lemma codim_artin (hw:w.below K=v) (u:ℝ):
  (U.artin.codim v u:ℂ) =
   U.dim-(w.ramDist K u).expect U.character:=by
 obtain ⟨a,rfl⟩:=v.exists_over hw
 have h:=U.character_inertia_artin a (v.absUpper u) 1
 rw [Representation.char_one,FPlace.map_absUpper,Subgroup.coe_one,map_one] at h
 rw [ArtinRep.codim,Complex.ofReal_sub,Complex.ofReal_natCast,
  Complex.ofReal_natCast]
 exact congrArg ((U.dim:ℂ) - ·) h
lemma character_conj (v:IPlace K) (w:IPlace L) (hw:w.below K=v):
  U.artin.character v.conj=U.character (w.conjOver K):=by
 obtain ⟨a,rfl⟩:=v.exists_over hw
 rw [U.character_artin a,v.quotient_conj]
end FiniteRep
namespace Irr
variable (r:Irr Gal(L/K)) (w:FPlace L)
lemma expect_frobDist' (hw:w.below K=v) (n:ℤ):
  (w.frobDist K n).expect r.char =
   (inertiaRep r.artin.ρ v.inertia).character (v.frob false^n):=by
 rw [← r.character_rep]
 exact (FiniteRep.of r.rep).expect_frobDist w hw n
lemma expect_ramDist' (hw:w.below K=v) (u:ℝ):
  (w.ramDist K u).expect r.char=r.d-(r.artin.codim v u:ℂ):=by
 rw [← r.dim_artin, ← r.character_rep,artin,FiniteRep.codim_artin _ w hw]
 exact (sub_sub_cancel _ _).symm
lemma char_conjOver' [IsGalois ℚ L] (r:Irr Gal(L/ℚ)) (w:IPlace L):
  r.char (w.conjOver ℚ)=(r.artin.dPlus:ℂ)-r.artin.dMinus:=by
 rw [← r.character_rep, ← r.artin.character_qbarConj, ← IPlace.ratInf_conj]
 exact ((FiniteRep.of r.rep).character_conj _ w (Subsingleton.elim ..)).symm
end Irr
namespace FiniteRep
open Herbrand
variable (U:FiniteRep ℂ Gal(L/K)) (w:FPlace L)
lemma conductorExp_jump (hw:w.below K=v):
  w.ramificationIdx K * (U.artin.conductorExp v:ℂ) =
   ∑ g,jump (w.lower K) g*(U.dim-U.character g):=by
 have hone:(U.dim:ℂ)-U.character 1=0:=sub_eq_zero.mpr U.ρ.char_one.symm
 have h (r:ℝ):(U.artin.codim v r:ℂ) =
   (Law.subgroup (upper (w.lower K) r)).expect fun g ↦ U.dim-U.character g:=by
  rw [U.codim_artin w hw]
  conv_lhs => lhs; rw [← Law.expect_const (w.ramDist K r) (U.dim:ℂ)]
  simp only [Law.expect,smul_sub,Finset.sum_sub_distrib]
  rfl
 rw [ArtinRep.conductorExp, ← integral_complex_ofReal]
 simp_rw [h]
 rw [(w.isLower K).isUpper.integral_expect _ hone,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro g _
 by_cases hg:g=1
 · simp [hg]
 rw [(w.isLower K).mass_eq hg,FPlace.lower_zero,FPlace.card_inertiaOver,
  Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
 have:(w.ramificationIdx K:ℂ)≠0:=by exact_mod_cast (w.ramificationIdx_pos K).ne'
 field_simp
end FiniteRep
end Common
end BSD
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter
namespace BSD.Common.ArtinRep
variable {K:Type} [Field K] [NumberField K] [Places K]
  (A:ArtinRep K)
lemma integrableOn_codim (v:FPlace K):
  IntegrableOn (A.codim v) (Set.Ioi (-1:ℝ)):=by exact A.integrableOn_codim' v
lemma hasSum_logConductor:
  HasSum (fun v:FPlace K => Real.log v.q*A.conductorExp v) A.logConductor:=by exact A.hasSum_logConductor'
variable {A} {ι:Type} [Fintype ι] {B:ι → ArtinRep K} {c:ι → ℤ}
lemma Combo.logConductor (h:Combo A B c):
  A.logConductor = ∑ i,(c i:ℝ)*(B i).logConductor:=by exact h.logConductor'
end BSD.Common.ArtinRep
end CurveBSD
end
namespace CurveBSD.BSD.Common.Irr
section
variable {K L:Type} [Field K] [NumberField K] [Places K]
  [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
  (r:Irr Gal(L/K)) {v:FPlace K} (w:FPlace L)
lemma expect_frobDist (hw:w.below K=v) (n:ℤ):
  (w.frobDist K n).expect r.char =
   (inertiaRep r.artin.ρ v.inertia).character (v.frob false^n):=by
 exact r.expect_frobDist' w hw n
lemma expect_ramDist (hw:w.below K=v) (u:ℝ):
  (w.ramDist K u).expect r.char=r.d-(r.artin.codim v u:ℂ):=by
 exact r.expect_ramDist' w hw u
end
variable {F:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
  (r:Irr Gal(F/ℚ))
lemma char_conjOver (w:IPlace F):
  r.char (w.conjOver ℚ)=(r.artin.dPlus:ℂ)-r.artin.dMinus:=by
 exact r.char_conjOver' w
lemma expect_archLaw:
  (archLaw F).expect r.char=(r.artin.dPlus:ℂ)-r.artin.dMinus:=by
 let:=nonempty_iPlace F
 simp [archLaw,char_conjOver]
variable (p:Nat.Primes)
lemma expect_frobLaw_zpow (n:ℤ):
  (frobLaw F p n).expect r.char =
   (inertiaRep r.artin.ρ (ratPlace p).inertia).character ((ratPlace p).frob false^n):=by
 rw [frobLaw,Law.expect_bind]
 refine Eq.trans ?_ (Law.expect_const (Law.uniform (AbovePrime F p)) _)
 congr 1
 ext1 w
 exact r.expect_frobDist w.1 w.2 _
lemma expect_ramLaw (u:ℝ):
  (ramLaw F p u).expect r.char=r.d-(r.artin.codim (ratPlace p) u:ℂ):=by
 rw [ramLaw,Law.expect_bind]
 refine Eq.trans ?_ (Law.expect_const (Law.uniform (AbovePrime F p)) _)
 congr 1
 ext1 w
 exact r.expect_ramDist w.1 w.2 _
end CurveBSD.BSD.Common.Irr
noncomputable section
section
open CurveBSD
namespace CurveBSD.BSD.Common.Duty
open CurveBSD
open MeasureTheory Herbrand
open scoped Classical
variable {G G':Type} [Group G] [Group G'] (V:FiniteRep ℂ G)
def fee (S:Subgroup G):ℝ:=
 V.dim-(V.pull S.subtype).invDim
lemma fee_map (S:Subgroup G') (φ:G' →* G):
  fee (V.pull φ) S=fee V (S.map φ):=by
 have e:(V.ρ.pull ((S.map φ).subtype)).invariants =
   ((V.ρ.pull φ).pull S.subtype).invariants:=by
  ext x
  exact ⟨fun h g ↦ h ⟨φ g.1,g.1,g.2,rfl⟩,
   by rintro h ⟨_,g,hg,rfl⟩; exact h ⟨g,hg⟩⟩
 unfold fee FiniteRep.invDim
 change _=(V.dim:ℝ)-Module.finrank ℂ (V.ρ.pull (S.map φ).subtype).invariants
 rw [e]
private lemma inv_iff (S:Subgroup G):
  (V.pull S.subtype).invDim=V.dim ↔ S≤V.ρ.ker:=by
 constructor
 · intro h g hg
   rw [MonoidHom.mem_ker]
   ext x
   have e:(V.pull S.subtype).ρ.invariants=⊤:=Submodule.eq_top_of_finrank_eq h
   exact (show x∈(V.pull S.subtype).ρ.invariants from e.symm ▸ trivial) ⟨g,hg⟩
 · intro h
   have e:(V.pull S.subtype).ρ.invariants=⊤:=by
    apply eq_top_iff.mpr
    intro x _ g
    change V.ρ g x=x
    rw [show V.ρ g=1 from h g.property]
    rfl
   unfold FiniteRep.invDim
   rw [e,finrank_top]
lemma fee_line (S:Subgroup G) (hd:V.dim=1):
  fee V S=if S≤V.ρ.ker then 0 else 1:=by
 split
 · exact sub_eq_zero.mpr (Nat.cast_inj.mpr ((inv_iff ..).mpr ‹_›).symm)
 · have m:(V.pull S.subtype).invDim<V.dim:=lt_of_le_of_ne
    (Submodule.finrank_le _) (mt (inv_iff ..).mp ‹_›)
   have e:(V.pull S.subtype).invDim=0:=by omega
   simp [fee,hd,e]
variable [Fintype G]
end CurveBSD.BSD.Common.Duty
end
namespace CurveBSD.BSD.Common
section
open Function
variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Places K] [Places L] [Algebra K L]
section Enumerate
variable {I:Type}
structure Above (v:Place K) (w:I → Place L):Prop where
 below : ∀ i,(w i).below K=v
 inj:Injective w
 cover : ∀ {z:Place L},z.below K=v → z∈Set.range w
namespace Above
variable {v:Place K} {w:I → Place L}
def equiv (h:Above v w):I ≃ {z:Place L // z.below K=v}:=
 .ofBijective (fun i => ⟨w i,h.below i⟩) ⟨
  (fun _ _ e => h.inj (congrArg Subtype.val e)),
  fun z => (h.cover z.prop).imp fun _ hz => Subtype.ext hz⟩
lemma finite (h:Above v w):Finite I:=
 .of_equiv _ h.equiv.symm
variable (L)
lemma fiberF (v:FPlace K):
  Above (.finite v) (fun z:{z:FPlace L // z.below K=v} => .finite z.val) where
 below z:=congrArg Place.finite z.prop
 inj _ _ e:=Subtype.ext (Place.finite.inj e)
 cover {z} e:=by
  cases z with
  | infinite => cases e
  | finite z => exact ⟨⟨z,Place.finite.inj e⟩,rfl⟩
end Above
lemma Above.pushout {v:Place K} {w:I → Place L} (h:Above v w)
  [∀ i,NormedAlgebra v.Completion (w i).Completion]
  (tower : ∀ i,v.IsCompletionTower (w i)):
  RingPushout (algebraMap K L) (algebraMap K v.Completion)
   (.pi fun i => algebraMap L (w i).Completion)
   (.pi fun i => algebraMap v.Completion (w i).Completion):=by
 refine (RingPushout.tensorProduct K v.Completion L).flip.ofEquiv
  (Place.tensorEquiv w tower h.inj (fun _ => h.cover)).toRingEquiv ?_ ?_
 · refine RingHom.ext fun y => funext fun i => ?_
   exact (Place.tensorEquiv_tmul w tower h.inj (fun _ => h.cover) 1 y i).trans
    (by rw [map_one,one_mul]; rfl)
 · exact RingHom.ext fun x => (Place.tensorEquiv w tower h.inj (fun _ => h.cover)).commutes x
end Enumerate
section Translator
variable {v:Place K} {w:Place L} (hw:w.below K=v)
def localLift:letI:=w.completionAlg hw
  AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion:=
 letI:=w.completionAlg hw
 GalAbs.lift _ _
def localRestrict (hw:w.below K=v):GalAbs w.Completion →ₜ* GalAbs v.Completion:=
 letI:=w.completionAlg hw
 GalAbs.restrict (localLift hw)
lemma localRestrict_isOpenEmbedding:Topology.IsOpenEmbedding (localRestrict hw):=
 letI:=w.completionAlg hw
 have:=(w.isCompletionTower hw).finiteDimensional
 GalAbs.restrict_isOpenEmbedding (localLift hw)
namespace Ref
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (r:Ref K) (s:Ref L)
def translator (hw:w.below K=v):GalAbs K:=
 letI:=w.completionAlg hw
 (exists_translator i (r v) (s w) (localLift hw)
  (RingHom.ext fun x => ((w.isCompletionTower hw).comm x).symm)).choose
lemma isTranslator (hw:w.below K=v):
  letI:=w.completionAlg hw
  IsTranslator i (r v) (s w) (localLift hw) (translator i r s hw):=
 letI:=w.completionAlg hw
 (exists_translator i (r v) (s w) (localLift hw)
  (RingHom.ext fun x => ((w.isCompletionTower hw).comm x).symm)).choose_spec
end Ref
end Translator
open Ref
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (r:Ref K) (s:Ref L)
  {v:Place K} {I:Type} {w:I → Place L} (h:Above v w)
lemma Above.mackey_ofTower
  [∀ a,NormedAlgebra v.Completion (w a).Completion]
  (tower : ∀ a,v.IsCompletionTower (w a))
  (j : ∀ a,AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure (w a).Completion)
  (t:I → GalAbs K) (ht : ∀ a,IsTranslator i (r v) (s (w a)) (j a) (t a))
  (h:Above v w):
  IsCMackey (GalAbs.restrict i) (r.loc v) (fun a => s.loc (w a))
   (fun a => GalAbs.restrict (j a)) t:=by
 have:=h.finite
 have fd (a):=(tower a).finiteDimensional
 exact galMackey i (r v) (h.pushout tower) _ j ht
lemma Above.mackey:
  IsCMackey (GalAbs.restrict i) (r.loc v) (fun a => s.loc (w a))
   (fun a => localRestrict (h.below a)) (fun a => translator i r s (h.below a)):=by
 let:=fun a => (w a).completionAlg (h.below a)
 exact h.mackey_ofTower i r s (fun a => (w a).isCompletionTower (h.below a))
  (fun a => localLift (h.below a)) _ (fun a => isTranslator i r s (h.below a))
namespace Ref
variable {z:Place L}
open GalAbs
open scoped PlaceNorm
end Ref
end
section
structure LineMod (R:Type) [CommRing R] where
 carrier:Type
 [add:AddCommGroup carrier]
 [mod:Module R carrier]
 inv:Module.Invertible R carrier
noncomputable instance projection332L20p1:BsdAux.TypeOf (@LineMod.add) := @LineMod.add
noncomputable instance projection332L20p2:BsdAux.TypeOf (@LineMod.mod) := @LineMod.mod
noncomputable instance projection332L20p3:BsdAux.TypeOf (@LineMod.inv) := @LineMod.inv
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
instance:CoeSort (LineMod R) Type:=⟨LineMod.carrier⟩
namespace LineMod
abbrev of (R:Type) [CommRing R] (M:Type) [AddCommGroup M] [Module R M]
  [Module.Invertible R M]:LineMod R:=⟨M,inferInstance⟩
open scoped TensorProduct
instance:One (LineMod R):=⟨of R R⟩
instance:Mul (LineMod R):=⟨fun M N => of R (M ⊗[R] N)⟩
instance:Inv (LineMod R):=⟨fun M => of R (Module.Dual R M)⟩
variable {M M' M'':LineMod R} {N N':LineMod S} {O:LineMod T} {i:R →+* S}
structure Frame (M:LineMod R) where
 val:M
 spans : ∀ x:M, ∃ r:R,r•val=x
lemma Frame.ext {M:LineMod R} {a₁ a₂:Frame M}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Frame.mk.injEq]
 exact h1
namespace Frame
def ofEquiv (e:R ≃ₗ[R] M):Frame M:=
 ⟨e 1,fun x => ⟨e.symm x,by simpa using (e.map_smul (e.symm x) 1).symm⟩⟩
instance [IsLocalRing R]:Nonempty (Frame M):=
 let ⟨e⟩:=Module.Invertible.free_iff_linearEquiv.mp (inferInstance:Module.Free R M)
 ⟨ofEquiv e.symm⟩
def o:Frame (1:LineMod R):=ofEquiv (LinearEquiv.refl R R)
def coord (e:Frame M):M ≃ₗ[R] R:=
 (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M e.val)
  (Module.Invertible.bijective_of_surjective e.spans)).symm
@[simp] theorem coord_symm_apply (e:Frame M) (r:R):
  e.coord.symm r=r•e.val:=rfl
@[simp] theorem coord_val (e:Frame M):e.coord e.val=1:=by
 apply e.coord.symm.injective; simp
@[simp] theorem coord_smul_val (e:Frame M) (x:M):
  e.coord x•e.val=x:=e.coord.symm_apply_apply x
lemma eq_coord_iff (e:Frame M) (r:R) (x:M):
  r=e.coord x ↔ r•e.val=x:=(e.coord.symm.injective.eq_iff.symm).trans (by simp)
instance:SMul Rˣ (Frame M):=
 ⟨fun r e => ⟨(r:R)•e.val,fun x =>
  let ⟨s,h⟩:=e.spans x; ⟨s * ↑(r⁻¹),by simpa [smul_smul] using h⟩⟩⟩
@[simp] theorem val_smul (r:Rˣ) (e:Frame M):(r•e).val=(r:R)•e.val:=rfl
instance:MulAction Rˣ (Frame M) where
 one_smul e:=by apply Frame.ext; simp
 mul_smul r s e:=by apply Frame.ext; simp [mul_smul]
lemma smul_injective (e:Frame M):Function.Injective (fun r:Rˣ => r•e):=
 fun _ _ h => Units.ext (by simpa using congrArg (fun x => e.coord (Frame.val x)) h)
def ratio (u v:Frame M):Rˣ:=
 let h (u v:Frame M):v.coord u.val*u.coord v.val=1:=by
  simpa only [map_smul,coord_val,smul_eq_mul] using congrArg (fun x => u.coord x) (v.coord_smul_val u.val)
 ⟨v.coord u.val,u.coord v.val,h u v,h v u⟩
@[simp] theorem ratio_smul (u v:Frame M):u.ratio v•v=u:=
 Frame.ext (v.coord_smul_val u.val)
lemma eq_ratio_iff (u v:Frame M) (r:Rˣ):r=u.ratio v ↔ r•v=u:=by
 constructor
 · rintro rfl; simp
 · intro h; apply v.smul_injective; simp [h]
lemma coord_smul (r:Rˣ) (e:Frame M) (x:M):
  (r•e).coord x = ↑(r⁻¹)*e.coord x:=by
 symm
 rw [eq_coord_iff,mul_comm]; simp [smul_smul]
end Frame
structure Trans (i:R →+* S) (M:LineMod R) (N:LineMod S) where
 linear:M →ₛₗ[i] N
 spans:Submodule.span S (Set.range linear)=⊤
lemma Trans.ext {i:R →+* S} {M:LineMod R} {N:LineMod S} {a₁ a₂:Trans i M N}
  (h1:a₁.linear=a₂.linear):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Trans.mk.injEq]
 exact h1
namespace Trans
instance:FunLike (Trans i M N) M N where
 coe f:=f.linear
 coe_injective _ _ h:=Trans.ext (DFunLike.coe_injective h)
instance:SemilinearMapClass (Trans i M N) i M N where
 map_add f:=f.linear.map_add
 map_smulₛₗ f:=f.linear.map_smul'
lemma ind (f:Trans i M N) {P:N → Prop} (x:N)
  (map : ∀ x,P (f x)) (zero:P 0) (add : ∀ x y,P x → P y → P (x+y))
  (smul : ∀ (s:S) x,P x → P (s•x)):P x:=
 Submodule.span_induction (p:=fun x _ => P x)
  (by rintro _ ⟨y,rfl⟩; exact map y) zero
  (fun x y _ _ => add x y) (fun s x _ => smul s x)
  (show x∈Submodule.span S (Set.range f.linear) by rw [f.spans]; trivial)
@[simp] theorem map_smul (f:Trans i M N) (r:R) (x:M):
  f (r•x)=i r•f x:=f.linear.map_smul' _ _
def frame (f:Trans i M N) (e:Frame M):Frame N:=
 ⟨f e.val,fun x => by
  rw [← Submodule.mem_span_singleton]
  refine f.ind x (fun y => ?_) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
   (fun s _ => Submodule.smul_mem _ s)
  rw [Submodule.mem_span_singleton]
  exact ⟨_,by rw [← f.map_smul (e.coord y) e.val,e.coord_smul_val]⟩⟩
@[simp] theorem frame_smul (f:Trans i M N) (r:Rˣ) (e:Frame M):
  f.frame (r•e)=Units.map i.toMonoidHom r•f.frame e:=Frame.ext (f.map_smul ..)
lemma coord (f:Trans i M N) (e:Frame M) (x:M):
  i (e.coord x)=(f.frame e).coord (f x):=by
 rw [Frame.eq_coord_iff]
 change _•f e.val=_
 rw [← f.map_smul,Frame.coord_smul_val]
def ofEquiv (f:M ≃ₗ[R] M'):Trans (.id R) M M' where
 linear:=f
 spans:=by
  change Submodule.span _ (Set.range f)=_
  rw [Set.range_eq_univ.mpr f.surjective,Submodule.span_univ]
end Trans
end LineMod
end
end CurveBSD.BSD.Common
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f:R →+* S} {g:R →+* T} {k:R →+* U} {X Y Z:Sch R}
lemma point_triangle {x:X.pt f} {y:X.pt g} {z:X.pt k}
  {i:S →+* T} {hi:i.comp f=g} (ei:X.map i hi x=y)
  {j:T →+* U} {hj:j.comp g=k} (ej:X.map j hj y=z):
  X.map (j.comp i) (ringHom_triangle hi hj) x=z:=by rw [← X.map_map i hi j hj,ei,ej]
lemma point_naturality (u:X ⟶ Y) {x:X.pt f} {y:X.pt g}
  {i:S →+* T} {h:i.comp f=g} (e:X.map i h x=y):
  Y.map i h (u.app f x)=u.app g y:=by rw [← u.naturality,e]
structure LineBundle (X:Sch R) where
 fiber {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):LineMod S
 map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} {x:X.pt f} {y:X.pt g}
   (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y):
  LineMod.Trans i (fiber x) (fiber y)
 map_id {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f) (a:fiber x):
  map (.id S) rfl (X.map_id x) a=a
 map_map {S T U:Type} [CommRing S] [CommRing T] [CommRing U]
   {f:R →+* S} {g:R →+* T} {k:R →+* U} {x:X.pt f} {y:X.pt g} {z:X.pt k}
   (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y)
   (j:T →+* U) (h':j.comp g=k) (e':X.map j h' y=z)
   (a:fiber x):
  map j h' e' (map i h e a)=map (j.comp i) (ringHom_triangle h h') (point_triangle e e') a
namespace LineBundle
abbrev bc (L:LineBundle X) (a:R →+* S):LineBundle (X.bc a) where
 fiber:=L.fiber
 map i h e:=L.map i (right_whisker a h) e
 map_id _:=L.map_id _
 map_map i _ e j _ e':=L.map_map i _ e j _ e'
abbrev pull (L:LineBundle X) (u:Y ⟶ X):LineBundle Y where
 fiber x:=L.fiber (u.app _ x)
 map i h e:=L.map i h (point_naturality u e)
 map_id _:=L.map_id _
 map_map i h e j h' e':=L.map_map i h (point_naturality u e) j h' (point_naturality u e')
@[simp] theorem rewrite333L65p1:BsdAux.TypeOf (@map_id) := @map_id
variable {L M N:LineBundle X}
structure Section (L:LineBundle X) where
 app {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):L.fiber x
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} {x:X.pt f} {y:X.pt g}
   (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y):
  L.map i h e (app x)=app y
@[simp] theorem rewrite333L77p1:BsdAux.TypeOf (@Section.naturality) := @Section.naturality
abbrev Section.pull (s:L.Section) (u:Y ⟶ X):(L.pull u).Section where
 app x:=s.app (u.app _ x)
 naturality i h e:=s.naturality i h (point_naturality u e)
abbrev Section.bc (s:L.Section) (a:R →+* S):(L.bc a).Section where
 app:=s.app
 naturality i h e:=s.naturality i (right_whisker a h) e
structure Iso (L M:LineBundle X) where
 app {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):L.fiber x ≃ₗ[S] M.fiber x
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} {x:X.pt f} {y:X.pt g}
   (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y)
   (a:L.fiber x):
  M.map i h e (app x a)=app y (L.map i h e a)
structure TotalRaw {P:Type} (M:P → LineMod S) where
 point:P
 frame:(M point).Frame
abbrev Total (L:LineBundle X) (f:R →+* S):=
 TotalRaw (P:=X.pt f) L.fiber
def Total.coord (u:L.Total f) (s:L.Section):S:=u.frame.coord (s.app u.point)
instance {P} (M:P → LineMod S):SMul Sˣ (TotalRaw M):=⟨fun a u => ⟨u.point,a•u.frame⟩⟩
@[simp] theorem TotalRaw.point_smul {P} {M:P → LineMod S} (u:TotalRaw M) (a:Sˣ):
  (a•u).point=u.point:=rfl
@[simp] theorem Total.smul_coord (u:L.Total f) (a:Sˣ) (s:L.Section):
  (a•u).coord s = ↑(a⁻¹)*u.coord s:=u.frame.coord_smul a _
instance {P} (M:P → LineMod S):MulAction Sˣ (TotalRaw M) where
 one_smul u:=congrArg (TotalRaw.mk u.point) (one_smul _ u.frame)
 mul_smul a b u:=congrArg (TotalRaw.mk u.point) (mul_smul a b u.frame)
def Total.mapTo (u:L.Total f) {y:X.pt g} (i:S →+* T)
  (h:i.comp f=g) (e:X.map i h u.point=y):
  L.Total g:=⟨y,(L.map i h e).frame u.frame⟩
def mapTotal (L:LineBundle X) (i:S →+* T) (h:i.comp f=g):
  L.Total f → L.Total g:=fun u => u.mapTo i h rfl
@[simp] theorem Total.mapTo_eq (u:L.Total f) {y:X.pt g} (i:S →+* T)
  (h:i.comp f=g) (e:X.map i h u.point=y):
  u.mapTo i h e=L.mapTotal i h u:=by subst y; rfl
@[simp] theorem point_mapTotal (u:L.Total f) (i:S →+* T) (h:i.comp f=g):
  (L.mapTotal i h u).point=X.map i h u.point:=rfl
@[simp] theorem mapTotal_id (u:L.Total f):
  L.mapTotal (g:=f) (.id S) rfl u=u:=by
 rw [← u.mapTo_eq _ _ (X.map_id u.point)]
 exact congrArg (TotalRaw.mk u.point) (LineMod.Frame.ext (L.map_id _ _))
lemma mapTotal_mapTotal (u:L.Total f) (i:S →+* T) (h:i.comp f=g)
  (j:T →+* U) (h':j.comp g=k):
  L.mapTotal j h' (L.mapTotal i h u) =
   L.mapTotal (j.comp i) (ringHom_triangle h h') u:=by
 rw [← u.mapTo_eq _ _ (X.map_map i h j h' u.point).symm]
 exact congrArg (TotalRaw.mk _) (LineMod.Frame.ext (L.map_map i h rfl j h' rfl _))
@[simp] theorem mapTotal_smul (u:L.Total f) (i:S →+* T) (h:i.comp f=g) (r:Sˣ):
  L.mapTotal i h (r•u)=Units.map i.toMonoidHom r•L.mapTotal i h u:=
 congrArg (TotalRaw.mk _) ((L.map i h rfl).frame_smul _ _)
@[simp] theorem mapTotal_coord (u:L.Total f) (i:S →+* T) (h:i.comp f=g)
  (s:L.Section):
  (L.mapTotal i h u).coord s=i (u.coord s):=by
 have e:=((L.map i h rfl).coord u.frame (s.app u.point)).symm
 rw [s.naturality] at e
 exact e
def Generated {ι:Type*} (s:ι → L.Section):Prop:=
 ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f),
  Submodule.span S (Set.range (fun j => (s j).app x))=⊤
structure Presents {ι:Type} (s:ι → L.Section) (E:Set (MvPolynomial ι R)):Prop where
 generated:Generated s
 vanishes {S:Type} [CommRing S] {f:R →+* S} (u:L.Total f) (p:MvPolynomial ι R) (hp:p∈E):
  MvPolynomial.eval₂ f (fun i => u.coord (s i)) p=0
 lift {S:Type} [CommRing S] {f:R →+* S} (v:ι → S)
   (gen:Ideal.span (Set.range v)=⊤)
   (van : ∀ p∈E,MvPolynomial.eval₂ f v p=0):
  ∃! u:L.Total f,(fun i => u.coord (s i))=v
def IsVeryAmpleClosed (L:LineBundle X):Prop:=
 ∃ (n:ℕ) (s:Fin n → L.Section) (E:Set (MvPolynomial (Fin n) R)),Presents s E
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f:R →+* S} {g:R →+* T} {k:R →+* U} {X Y Z:Sch R}
open TensorProduct
namespace LineMod
def Trans.one (i:S →+* T):Trans i 1 1 where
 linear:={ toFun:=i,map_add':=i.map_add,map_smul':=i.map_mul }
 spans:=by
  change Submodule.span T (Set.range i)=⊤
  rw [eq_top_iff]; intro x _
  exact (show x•(i 1)=x by simp) ▸
   Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_range_self 1))
variable {M M':LineMod S} {N N':LineMod T} {i:S →+* T}
def Trans.tensor (f:Trans i M N) (g:Trans i M' N'):
  Trans i (M*M') (N*N') where
 linear:=TensorProduct.map f.linear g.linear
 spans:=by
  change Submodule.span T (Set.range (TensorProduct.map f.linear g.linear))=⊤
  rw [eq_top_iff]
  rintro x -
  induction x with
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | tmul x y =>
    induction x using f.ind with
    | zero => simp
    | add _ _ h h' => rw [add_tmul]; exact Submodule.add_mem _ h h'
    | smul _ _ h => rw [← smul_tmul']; exact Submodule.smul_mem _ _ h
    | map x =>
      induction y using g.ind with
      | zero => simp
      | add _ _ h h' => rw [tmul_add]; exact Submodule.add_mem _ h h'
      | smul _ _ h => rw [tmul_smul]; exact Submodule.smul_mem _ _ h
      | map y => exact Submodule.subset_span ⟨_,TensorProduct.map_tmul _ _ x y⟩
def tmul (x:M) (y:M'):(M*M'):=x ⊗ₜ[S] y
@[simp] theorem Trans.tensor_tmul (f:Trans i M N) (g:Trans i M' N') (x:M) (y:M'):
  f.tensor g (tmul x y)=tmul (f x) (g y):=TensorProduct.map_tmul ..
lemma tensor_ind {P:(M*M') → Prop} (x:M*M') (zero:P 0)
  (tmul : ∀ x y,P (tmul x y)) (add : ∀ x y,P x → P y → P (x+y)):P x:=by
 obtain ⟨n,u,v,rfl⟩:=TensorProduct.exists_sum_tmul_eq x
 exact Finset.sum_induction _ P add zero (fun i _ => tmul (u i) (v i))
abbrev pow (M:LineMod S) (n:ℕ):LineMod S:=
 Nat.rec 1 (fun _ p => p*M) n
instance:Pow (LineMod S) ℕ:=⟨pow⟩
def Trans.pow (f:Trans i M N) (n:ℕ):Trans i (M^n) (N^n):=
 Nat.rec (motive:=fun n => Trans i (M^n) (N^n)) (.one i) (fun _ p => p.tensor f) n
end LineMod
namespace LineBundle
abbrev trivial (X:Sch R):LineBundle X where
 fiber _:=1
 map i _ _ := .one i
 map_id _ _:=rfl
 map_map _ _ _ _ _ _ _:=rfl
instance:One (LineBundle X):=⟨trivial X⟩
abbrev tensor (L M:LineBundle X):LineBundle X where
 fiber x:=L.fiber x*M.fiber x
 map i h e:=(L.map i h e).tensor (M.map i h e)
 map_id x a:=by induction a using LineMod.tensor_ind <;> simp_all
 map_map i h e j h' e' a:=by induction a using LineMod.tensor_ind <;> simp_all [map_map]
instance:Mul (LineBundle X):=⟨tensor⟩
abbrev pow (L:LineBundle X) (n:ℕ):LineBundle X where
 fiber x:=L.fiber x^n
 map i h e:=(L.map i h e).pow n
 map_id x a:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((L.map ..).pow n |>.tensor (L.map ..)) a=a
    induction a using LineMod.tensor_ind <;> simp_all
 map_map i h e j h' e' a:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((L.map ..).pow n |>.tensor (L.map ..)) (((L.map ..).pow n |>.tensor (L.map ..)) a) =
     ((L.map ..).pow n |>.tensor (L.map ..)) a
    induction a using LineMod.tensor_ind <;> simp_all [map_map]
instance:Pow (LineBundle X) ℕ:=⟨pow⟩
lemma pow_zero (L:LineBundle X):L^0=1:=rfl
lemma pow_succ (L:LineBundle X) (n:ℕ):L^(n+1)=(L^n)*L:=rfl
def IsAmpleClosed (L:LineBundle X):Prop:=
 ∃ n:ℕ,0<n∧(L^n).IsVeryAmpleClosed
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f:R →+* S} {g:R →+* T} {k:R →+* U} {X Y Z:Sch R}
namespace LineBundle
variable {L M N:LineBundle X}
namespace Section
lemma ext {s t:L.Section}
  (h : ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f),s.app x=t.app x):s=t:=by
 cases s; cases t
 congr; funext S _ f x; exact h x
instance:Zero L.Section where zero:=⟨fun _ => 0,by simp⟩
instance:Add L.Section where add s t:=⟨fun x => s.app x+t.app x,by simp⟩
instance:Neg L.Section where neg s:=⟨fun x => -s.app x,by simp⟩
instance:Sub L.Section where sub s t:=⟨fun x => s.app x-t.app x,by simp⟩
instance:SMul R L.Section where
 smul r s:={
  app {_} _ {f} x:=f r•s.app x
  naturality i h e:=by simp; rw [← RingHom.comp_apply,h] }
@[simp] theorem zero_app (x:X.pt f):(0:L.Section).app x=0:=rfl
@[simp] theorem add_app (s t:L.Section) (x:X.pt f):
  (s+t).app x=s.app x+t.app x:=rfl
@[simp] theorem neg_app (s:L.Section) (x:X.pt f):
  (-s).app x = -s.app x:=rfl
@[simp] theorem sub_app (s t:L.Section) (x:X.pt f):
  (s-t).app x=s.app x-t.app x:=rfl
@[simp] theorem smul_app (r:R) (s:L.Section) (x:X.pt f):
  (r•s).app x=f r•s.app x:=rfl
instance:AddCommGroup L.Section:=
 letI:SMul ℕ L.Section:=⟨fun n s => (n:R)•s⟩
 letI:SMul ℤ L.Section:=⟨fun n s => (n:R)•s⟩
 Function.Injective.addCommGroup
  (fun s => (fun S (_:CommRing S) f x => s.app x:
   ∀ S (_:CommRing S) (f:R →+* S) (x:X.pt f),L.fiber x))
  (fun _ _ h => ext (fun {S} _ {f} x => congr($h S _ f x)))
  rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  (fun s n => by
   funext S _ f x
   change f (n:R)•s.app x=n•_
   simp [Nat.cast_smul_eq_nsmul])
  (fun s n => by
   funext S _ f x
   change f (n:R)•s.app x=n•_
   simp [Int.cast_smul_eq_zsmul])
instance:Module R L.Section :=
 { smul_zero _:=by apply Section.ext; intro S _ f x; simp
 , zero_smul _:=by apply Section.ext; intro S _ f x; simp
 , one_smul _:=by apply Section.ext; intro S _ f x; simp
 , smul_add _ _ _:=by apply Section.ext; intro S _ f x; simp [smul_add]
 , add_smul _ _ _:=by apply Section.ext; intro S _ f x; simp [add_smul]
 , mul_smul _ _ _:=by apply Section.ext; intro S _ f x; simp [mul_smul] }
end Section
def evalSection (L:LineBundle X) (x:X.pt f):L.Section →ₛₗ[f] L.fiber x where
 toFun s:=s.app x
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def bcSection (L:LineBundle X) (f:R →+* S):L.Section →ₛₗ[f] (L.bc f).Section where
 toFun s:=s.bc f
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def Section.mul (s:L.Section) (t:M.Section):(L*M).Section where
 app x:=LineMod.tmul (s.app x) (t.app x)
 naturality i h e:=by
  change ((L.map i h e).tensor _) _=_
  simp
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory TensorProduct
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace LineMod
variable {M M' M'':LineMod S} {N N':LineMod T} {i:S →+* T}
namespace Frame
def map (e:M.Frame) (f:M ≃ₗ[S] M'):M'.Frame:=
 (Trans.ofEquiv f).frame e
@[simp] theorem val_map (e:M.Frame) (f:M ≃ₗ[S] M'):
  (e.map f).val=f e.val:=rfl
@[simp] theorem map_refl (e:M.Frame):e.map (.refl S M)=e:=rfl
@[simp] theorem map_trans (e:M.Frame) (f:M ≃ₗ[S] M') (g:M' ≃ₗ[S] M''):
  e.map (f.trans g)=(e.map f).map g:=rfl
@[simp] theorem map_symm_map (e:M.Frame) (f:M ≃ₗ[S] M'):
  (e.map f).map f.symm=e:=Frame.ext (f.symm_apply_apply _)
@[simp] theorem map_map_symm (e:M'.Frame) (f:M ≃ₗ[S] M'):
  (e.map f.symm).map f=e:=Frame.ext (f.apply_symm_apply _)
@[simp] theorem coord_map (e:M.Frame) (f:M ≃ₗ[S] M') (x:M):
  (e.map f).coord (f x)=e.coord x:=((Trans.ofEquiv f).coord e x).symm
@[simp] theorem smul_map (e:M.Frame) (f:M ≃ₗ[S] M') (a:Sˣ):
  (a•e).map f=a•e.map f:=Frame.ext (f.map_smul _ _)
def mul (e:M.Frame) (e':M'.Frame):(M*M').Frame where
 val:=tmul e.val e'.val
 spans x:=by
  induction x using tensor_ind with
  | zero => exact ⟨0,zero_smul _ _⟩
  | tmul x y =>
    refine ⟨e.coord x*e'.coord y, ?_⟩
    change _•(_ ⊗ₜ[S] _)=_ ⊗ₜ[S] _
    rw [mul_smul, ← tmul_smul,smul_tmul',coord_smul_val,coord_smul_val]
  | add x y hx hy =>
    rcases hx with ⟨a,rfl⟩
    rcases hy with ⟨b,rfl⟩
    exact ⟨a+b,add_smul ..⟩
@[simp] theorem val_mul (e:M.Frame) (e':M'.Frame):
  (e.mul e').val=tmul e.val e'.val:=rfl
@[simp] theorem coord_mul (e:M.Frame) (e':M'.Frame) (x:M) (y:M'):
  (e.mul e').coord (tmul x y)=e.coord x*e'.coord y:=by
 symm
 rw [eq_coord_iff,val_mul]
 change _•(_ ⊗ₜ[S] _)=_ ⊗ₜ[S] _
 rw [mul_smul, ← tmul_smul,smul_tmul',coord_smul_val,coord_smul_val]
@[simp] theorem smul_mul (e:M.Frame) (e':M'.Frame) (a:Sˣ):
  (a•e).mul e'=a•e.mul e':=
 Frame.ext (smul_tmul' (a:S) _ _).symm
@[simp] theorem mul_smul (e:M.Frame) (e':M'.Frame) (a:Sˣ):
  e.mul (a•e')=a•e.mul e':=Frame.ext (tmul_smul (a:S) _ _)
def pow (e:M.Frame) (n:ℕ):(M^n).Frame:=
 Nat.rec (motive:=fun n => (M^n).Frame) o (fun _ f => f.mul e) n
lemma pow_zero (e:M.Frame):e.pow 0=o:=rfl
lemma pow_succ (e:M.Frame) (n:ℕ):e.pow (n+1)=(e.pow n).mul e:=rfl
@[simp] theorem smul_pow (e:M.Frame) (a:Sˣ) (n:ℕ):
  (a•e).pow n=a^n•e.pow n:=by
 induction n <;> simp [pow_zero,pow_succ, *, pow_succ', ← smul_assoc]
@[simp] theorem coord_o (a:S):(o (R:=S)).coord a=a:=by
 symm
 rw [eq_coord_iff]
 exact mul_one _
end Frame
namespace Trans
@[simp] theorem frame_one:
  (one i).frame .o = .o:=Frame.ext (map_one i)
@[simp] theorem frame_tensor (f:Trans i M N) (g:Trans i M' N')
  (e:M.Frame) (e':M'.Frame):
  (f.tensor g).frame (e.mul e')=(f.frame e).mul (g.frame e'):=
 Frame.ext (f.tensor_tmul g _ _)
@[simp] theorem frame_pow (f:Trans i M N) (e:M.Frame) (n:ℕ):
  (f.pow n).frame (e.pow n)=(f.frame e).pow n:=by
 induction n with
 | zero => exact frame_one
 | succ n ih =>
   exact (frame_tensor (f.pow n) f (e.pow n) e).trans (congrArg (Frame.mul · _) ih)
end Trans
end LineMod
namespace LineBundle
variable {X Y:Sch R} {L L' M M' N:LineBundle X}
variable {f:R →+* S}
namespace Iso
lemma ext {e e':Iso L M}
  (h : ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f) a,
   e.app x a=e'.app x a):e=e':=by
 cases e; cases e'
 congr; funext S _ f x; ext a; exact h x a
def refl (L:LineBundle X):Iso L L where
 app _ := .refl _ _
 naturality _ _ _ _:=rfl
def trans (e:Iso L M) (g:Iso M N):Iso L N where
 app x:=(e.app x).trans (g.app x)
 naturality _ _ _ _:=by simp [naturality]
def symm (e:Iso L M):Iso M L where
 app x:=(e.app x).symm
 naturality _ _ _ _:=by
  apply (e.app _).injective
  rw [← e.naturality]
  simp
def pull (e:Iso L M) (u:Y ⟶ X):Iso (L.pull u) (M.pull u) where
 app x:=e.app (u.app _ x)
 naturality i h g _:=e.naturality i h (point_naturality u g) _
def bc (e:Iso L M) (a:R →+* S):Iso (L.bc a) (M.bc a) where
 app:=e.app
 naturality i h g _:=e.naturality i (right_whisker a h) g _
@[simp] theorem refl_app (x:X.pt f):(refl L).app x = .refl _ _:=rfl
@[simp] theorem trans_app (e:Iso L M) (g:Iso M N) (x:X.pt f):
  (e.trans g).app x=(e.app x).trans (g.app x):=rfl
@[simp] theorem symm_app (e:Iso L M) (x:X.pt f):
  e.symm.app x=(e.app x).symm:=rfl
@[simp] theorem refl_trans (e:Iso L M):(refl L).trans e=e:=rfl
@[simp] theorem trans_refl (e:Iso L M):e.trans (refl M)=e:=rfl
@[simp] theorem symm_symm (e:Iso L M):e.symm.symm=e:=rfl
@[simp] theorem trans_symm (e:Iso L M):e.trans e.symm=refl L:=by apply LineBundle.Iso.ext; intro S _ f x a; simp
@[simp] theorem symm_trans (e:Iso L M):e.symm.trans e=refl M:=by apply LineBundle.Iso.ext; intro S _ f x a; simp
def total (e:Iso L M):L.Total f ≃ M.Total f where
 toFun u:=⟨u.point,u.frame.map (e.app u.point)⟩
 invFun u:=⟨u.point,u.frame.map (e.app u.point).symm⟩
 left_inv _:=congrArg (TotalRaw.mk _) (LineMod.Frame.map_symm_map ..)
 right_inv _:=congrArg (TotalRaw.mk _) (LineMod.Frame.map_map_symm ..)
@[simp] theorem point_total (e:Iso L M) (u:L.Total f):(e.total u).point=u.point:=rfl
@[simp] theorem total_smul (e:Iso L M) (u:L.Total f) (a:Sˣ):
  e.total (a•u)=a•e.total u:=
 congrArg (TotalRaw.mk _) (LineMod.Frame.smul_map ..)
@[simp] theorem total_map (e:Iso L M) (u:L.Total f)
  {g:R →+* T} (i:S →+* T) (h:i.comp f=g):
  e.total (L.mapTotal i h u)=M.mapTotal i h (e.total u):=
 congrArg (TotalRaw.mk _) (LineMod.Frame.ext (e.naturality i h rfl _).symm)
@[simp] theorem refl_total (u:L.Total f):(refl L).total u=u:=rfl
@[simp] theorem trans_total (e:Iso L M) (g:Iso M N) (u:L.Total f):
  (e.trans g).total u=g.total (e.total u):=rfl
@[simp] theorem symm_total (e:Iso L M):e.symm.total (f:=f)=e.total.symm:=rfl
def sectionMap (e:Iso L M) (s:L.Section):M.Section where
 app x:=e.app x (s.app x)
 naturality _ _ _:=by simp [naturality]
def sections (e:Iso L M):L.Section ≃ₗ[R] M.Section where
 toFun:=e.sectionMap
 invFun:=e.symm.sectionMap
 left_inv _:=Section.ext fun x => (e.app x).symm_apply_apply _
 right_inv _:=Section.ext fun x => (e.app x).apply_symm_apply _
 map_add' _ _:=Section.ext fun x => map_add (e.app x) _ _
 map_smul' _ _:=Section.ext fun x => map_smul (e.app x) _ _
@[simp] theorem sections_app (e:Iso L M) (s:L.Section) (x:X.pt f):
  (e.sections s).app x=e.app x (s.app x):=rfl
@[simp] theorem total_coord (e:Iso L M) (u:L.Total f) (s:L.Section):
  (e.total u).coord (e.sections s)=u.coord s:=
 u.frame.coord_map (e.app u.point) _
@[simp] theorem refl_sections:(refl L).sections = .refl .. := rfl
@[simp] theorem trans_sections (e:Iso L M) (g:Iso M N):
  (e.trans g).sections=e.sections.trans g.sections:=rfl
@[simp] theorem symm_sections (e:Iso L M):e.symm.sections=e.sections.symm:=rfl
end Iso
end LineBundle
namespace LineMod
variable {L M N P:LineMod S}
abbrev LEq (L M:LineMod S):=L ≃ₗ[S] M
def tcongr (f:L.LEq N) (g:M.LEq P):(L*M).LEq (N*P):=
 TensorProduct.congr f g
def assoc (L M N:LineMod S):(L*M*N).LEq (L*(M*N)):=
 TensorProduct.assoc ..
def comm (L M:LineMod S):(L*M).LEq (M*L):=
 TensorProduct.comm ..
def lid (L:LineMod S):(1*L).LEq L:=TensorProduct.lid ..
def rid (L:LineMod S):(L*1).LEq L:=TensorProduct.rid ..
@[simp] theorem tcongr_tmul (f:L.LEq N) (g:M.LEq P) (x:L) (y:M):
  tcongr f g (tmul x y)=tmul (f x) (g y):=
 TensorProduct.congr_tmul ..
@[simp] theorem assoc_tmul (x:L) (y:M) (z:N):
  assoc L M N (tmul (tmul x y) z)=tmul x (tmul y z):=
 TensorProduct.assoc_tmul ..
@[simp] theorem comm_tmul (x:L) (y:M):
  comm L M (tmul x y)=tmul y x:=TensorProduct.comm_tmul ..
@[simp] theorem lid_tmul (a:S) (x:L):
  lid L (tmul (M:=1) a x)=a•x:=TensorProduct.lid_tmul ..
@[simp] theorem rid_tmul (x:L) (a:S):
  rid L (tmul x (M':=1) a)=a•x:=TensorProduct.rid_tmul ..
def powCongr (f:L.LEq M) (n:ℕ):(L^n).LEq (M^n):=
 Nat.rec (motive:=fun n => (L^n).LEq (M^n)) (.refl _ _) (fun _ g => tcongr g f) n
def powAdd (L:LineMod S) (m n:ℕ):(L^m*L^n).LEq (L^(m+n)):=
 Nat.rec (motive:=fun n => (L^m*L^n).LEq (L^(m+n))) (rid _)
  (fun n f => (assoc _ (L^n) L).symm.trans (tcongr f (.refl _ _))) n
namespace Frame
@[simp] theorem map_tcongr (f:L.LEq N) (g:M.LEq P) (e:L.Frame) (d:M.Frame):
  (e.mul d).map (tcongr f g)=(e.map f).mul (d.map g):=
 Frame.ext (tcongr_tmul ..)
@[simp] theorem map_assoc (e:L.Frame) (d:M.Frame) (c:N.Frame):
  ((e.mul d).mul c).map (assoc ..)=e.mul (d.mul c):=
 Frame.ext (assoc_tmul ..)
@[simp] theorem map_comm (e:L.Frame) (d:M.Frame):
  (e.mul d).map (comm ..)=d.mul e:=Frame.ext (comm_tmul ..)
@[simp] theorem map_lid (e:L.Frame):
  (o.mul e).map (lid ..)=e:=Frame.ext ((lid_tmul (1:S) _).trans (one_smul ..))
@[simp] theorem map_rid (e:L.Frame):
  (e.mul o).map (rid ..)=e:=Frame.ext ((rid_tmul _ (1:S)).trans (one_smul ..))
@[simp] theorem map_powCongr (f:L.LEq M) (e:L.Frame) (n:ℕ):
  (e.pow n).map (powCongr f n)=(e.map f).pow n:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   exact (map_tcongr (powCongr f n) f (e.pow n) e).trans (congrArg (mul · _) ih)
@[simp] theorem map_powAdd (e:L.Frame) (m n:ℕ):
  ((e.pow m).mul (e.pow n)).map (powAdd L m n)=e.pow (m+n):=by
 induction n with
 | zero => exact map_rid _
 | succ n ih =>
   change (((e.pow m).mul ((e.pow n).mul e)).map (assoc ..).symm).map
    (tcongr (powAdd ..) (.refl _ _))=(e.pow (m+n)).mul e
   rw [← map_assoc,map_symm_map,map_tcongr,map_refl,ih]
end Frame
variable {L' M' N' P':LineMod T} {i:S →+* T}
variable {l:Trans i L L'} {m:Trans i M M'} {n:Trans i N N'} {p:Trans i P P'}
def Sq (l:Trans i L L') (m:Trans i M M') (f:L.LEq M) (f':L'.LEq M'):Prop:=
 ∀ x,m (f x)=f' (l x)
namespace Sq
lemma refl:Sq l l (.refl _ _) (.refl _ _):=fun _ => rfl
variable {f:L.LEq M} {f':L'.LEq M'}
lemma trans (h:Sq l m f f') {g:M.LEq N} {g':M'.LEq N'} (h':Sq m n g g'):
  Sq l n (f.trans g) (f'.trans g'):=by intro; simp [h' _,h _]
lemma symm (h:Sq l m f f'):Sq m l f.symm f'.symm:=by
 intro
 apply f'.injective
 rw [← h _]
 simp
lemma tensor (h:Sq l m f f') {g:N.LEq P} {g':N'.LEq P'} (h':Sq n p g g'):
  Sq (l.tensor n) (m.tensor p) (tcongr f g) (tcongr f' g'):=by
 intro x
 induction x using tensor_ind <;> simp [*, h _,h' _]
lemma comm:Sq (l.tensor m) (m.tensor l) (comm ..) (comm ..):=by
 intro x
 induction x using tensor_ind <;> simp [*]
lemma lid:Sq ((Trans.one i).tensor l) l (lid ..) (lid ..):=by
 intro x
 induction x using tensor_ind <;> simp [*]
 rfl
lemma rid:Sq (l.tensor (.one i)) l (rid ..) (rid ..):=by
 intro x
 induction x using tensor_ind <;> simp [*]
 rfl
lemma add_tmul (x y:L) (z:M):tmul (x+y) z=tmul x z+tmul y z:=
 TensorProduct.add_tmul ..
lemma zero_tmul (z:M):tmul (0:L) z=0:=TensorProduct.zero_tmul ..
lemma assoc:
  Sq ((l.tensor m).tensor n) (l.tensor (m.tensor n)) (assoc ..) (assoc ..):=by
 intro x
 induction x using tensor_ind with
 | zero => simp
 | add => simp [*]
 | tmul x y => induction x using tensor_ind <;> simp [add_tmul,zero_tmul, *]
lemma pow (h:Sq l m f f') (a:ℕ):
  Sq (l.pow a) (m.pow a) (powCongr f a) (powCongr f' a):=by
 induction a with
 | zero => intro; rfl
 | succ a ih => exact ih.tensor h
lemma powAdd (a b:ℕ):
  Sq ((l.pow a).tensor (l.pow b)) (l.pow (a+b)) (powAdd ..) (powAdd ..):=by
 induction b with
 | zero => exact rid (l:=l.pow a)
 | succ b ih => exact (assoc (n:=l)).symm.trans (ih.tensor refl)
end Sq
end LineMod
namespace LineBundle.Iso
variable {X:Sch R} {L L' M M' N:LineBundle X}
def tensor (e:Iso L M) (g:Iso L' M'):Iso (L*L') (M*M') where
 app x:=LineMod.tcongr (e.app x) (g.app x)
 naturality i h c a:=
  LineMod.Sq.tensor (e.naturality i h c) (g.naturality i h c) a
def assoc (L M N:LineBundle X):Iso (L*M*N) (L*(M*N)) where
 app x:=LineMod.assoc (L.fiber x) (M.fiber x) (N.fiber x)
 naturality i h c a:=
  LineMod.Sq.assoc (l:=L.map i h c) (m:=M.map i h c) (n:=N.map i h c) a
def comm (L M:LineBundle X):Iso (L*M) (M*L) where
 app x:=LineMod.comm (L.fiber x) (M.fiber x)
 naturality i h c a:=
  LineMod.Sq.comm (l:=L.map i h c) (m:=M.map i h c) a
def lid (L:LineBundle X):Iso (1*L) L where
 app x:=LineMod.lid (L.fiber x)
 naturality i h c a:=LineMod.Sq.lid (l:=L.map i h c) a
def rid (L:LineBundle X):Iso (L*1) L where
 app x:=LineMod.rid (L.fiber x)
 naturality i h c a:=LineMod.Sq.rid (l:=L.map i h c) a
def pow (e:Iso L M) (n:ℕ):Iso (L^n) (M^n) where
 app x:=LineMod.powCongr (e.app x) n
 naturality i h c a:=LineMod.Sq.pow (e.naturality i h c) n a
def powAdd (L:LineBundle X) (m n:ℕ):Iso (L^m*L^n) (L^(m+n)) where
 app x:=LineMod.powAdd (L.fiber x) m n
 naturality i h c a:=LineMod.Sq.powAdd (l:=L.map i h c) m n a
variable {f:R →+* S}
@[simp] theorem tensor_app (e:Iso L M) (g:Iso L' M') (x:X.pt f):
  (e.tensor g).app x=LineMod.tcongr (e.app x) (g.app x):=rfl
@[simp] theorem assoc_app (x:X.pt f):
  (assoc L M N).app x=LineMod.assoc (L.fiber x) (M.fiber x) (N.fiber x):=rfl
@[simp] theorem comm_app (x:X.pt f):
  (comm L M).app x=LineMod.comm (L.fiber x) (M.fiber x):=rfl
@[simp] theorem lid_app (x:X.pt f):
  (lid L).app x=LineMod.lid (L.fiber x):=rfl
@[simp] theorem rid_app (x:X.pt f):
  (rid L).app x=LineMod.rid (L.fiber x):=rfl
@[simp] theorem pow_app (e:Iso L M) (n:ℕ) (x:X.pt f):
  (e.pow n).app x=LineMod.powCongr (e.app x) n:=rfl
@[simp] theorem powAdd_app (m n:ℕ) (x:X.pt f):
  (powAdd L m n).app x=LineMod.powAdd (L.fiber x) m n:=rfl
end LineBundle.Iso
end BSD.Common
end CurveBSD
end
namespace CurveBSD
open TensorProduct
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace LineMod.Trans
variable [Algebra R S] {M:LineMod R} {N:LineMod S} (f:Trans (algebraMap R S) M N)
section WithTower
variable [Module R N] [IsScalarTower R S N]
def restrict:M →ₗ[R] N where
 toFun:=f
 map_add':=map_add f
 map_smul' r x:=(f.map_smul r x).trans (algebraMap_smul S r _)
lemma isBaseChange:IsBaseChange S f.restrict:=by
 change Function.Bijective (f.restrict.liftBaseChange S)
 apply Module.Invertible.bijective_of_surjective
 intro y
 change y∈(f.restrict.liftBaseChange S).range
 refine f.ind y ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  (fun s _ => Submodule.smul_mem _ s)
 intro x
 exact ⟨1 ⊗ₜ[R] x,by rw [LinearMap.liftBaseChange_tmul,one_smul]; rfl⟩
end WithTower
lemma exists_baseEquiv:
  ∃ e:S ⊗[R] M ≃ₗ[S] N, ∀ s x,e (s ⊗ₜ[R] x)=s•f x:=by
 let:=Module.compHom N (algebraMap R S)
 let:IsScalarTower R S N:=⟨fun r s y =>
  (congrArg (· • y) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
 exact ⟨f.isBaseChange.equiv,f.isBaseChange.equiv_tmul⟩
def baseEquiv:S ⊗[R] M ≃ₗ[S] N:=f.exists_baseEquiv.choose
@[simp] theorem baseEquiv_tmul (s:S) (x:M):
  f.baseEquiv (s ⊗ₜ[R] x)=s•f x:=f.exists_baseEquiv.choose_spec _ _
end LineMod.Trans
namespace LineBundle
variable {X:Sch R} {f:R →+* S} {L M:LineBundle X}
lemma fiber_ext_local {x:X.pt f} {a b:L.fiber x}
  (h : ∀ {T:Type} [CommRing T] [IsLocalRing T] (i:S →+* T),
   L.map i rfl rfl a=L.map i rfl rfl b):
  a=b:=by
 refine Module.eq_of_localization_maximal _
  (fun P _ => TensorProduct.mk S (Localization.AtPrime P) (L.fiber x) 1) a b ?_
 intro P _
 apply (L.map (algebraMap S (Localization.AtPrime P)) rfl rfl).baseEquiv.injective
 simpa using h (algebraMap S (Localization.AtPrime P))
lemma Section.ext_local {s t:L.Section}
  (h : ∀ {S:Type} [CommRing S] [IsLocalRing S] {f:R →+* S}
   (x:X.pt f),s.app x=t.app x):
  s=t:=
 Section.ext fun _ => fiber_ext_local fun _ => by rw [s.naturality,t.naturality,h]
end LineBundle
end BSD.Common
end CurveBSD
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace LineMod
variable (M:LineMod R) {N:LineMod S}
def pair:(M⁻¹).carrier →ₗ[R] M →ₗ[R] R:=LinearMap.id
def pair':M →ₗ[R] (M⁻¹).carrier →ₗ[R] R:=M.pair.flip
@[simp] lemma pair'_apply (x:M) (d):M.pair' x d=M.pair d x:=rfl
lemma pair_ext {d d'} (h : ∀ x,M.pair d x=M.pair d' x):d=d':=LinearMap.ext h
def invMul:(M⁻¹*M).LEq 1:=
 Module.Invertible.linearEquiv R M
def mulInv:(M*M⁻¹).LEq 1:=
 (comm ..).trans M.invMul
@[simp] lemma invMul_tmul (d x):M.invMul (tmul d x)=M.pair d x:=rfl
@[simp] lemma mulInv_tmul (x d):M.mulInv (tmul x d)=M.pair d x:=rfl
def doubleDual:M.LEq (M⁻¹)⁻¹:=
 Module.evalEquiv R M
@[simp] lemma pair_doubleDual (x d):(M⁻¹).pair (M.doubleDual x) d=M.pair d x:=rfl
lemma ext_pair {x y} (h : ∀ d,M.pair d x=M.pair d y):x=y:=
 M.doubleDual.injective ((M⁻¹).pair_ext h)
lemma pair_ind {P:R → Prop} (r:R) (pair : ∀ d x,P (M.pair d x))
  (zero:P 0) (add : ∀ a b,P a → P b → P (a+b)):P r:=by
 obtain ⟨z,rfl⟩:=M.invMul.surjective r
 induction z using tensor_ind with
 | tmul _ _ => exact pair _ _
 | zero => rw [map_zero]; exact zero
 | add _ _ a b => rw [map_add]; exact add _ _ a b
lemma eq_top_of_dual {D:Submodule R (M⁻¹).carrier}
  (h : ∀ I:Ideal R,(∀ d∈D, ∀ x,M.pair d x∈I) → I=⊤):D=⊤:=by
 let f:=D.subtype.rTensor M
 have:Function.Surjective (M.invMul.toLinearMap.comp f):=by
  apply LinearMap.range_eq_top.mp
  refine h _ (fun d hd x => ⟨?_, ?_⟩)
  · exact TensorProduct.tmul R (⟨d,hd⟩:D) x
  · rfl
 have surj:Function.Surjective f:=fun z => by
  obtain ⟨a,e⟩:=this (M.invMul z)
  exact ⟨a,M.invMul.injective e⟩
 have:=(Module.Invertible.rTensor_surjective_iff M).mp surj
 simpa using LinearMap.range_eq_top.mpr this
variable {M} {i:R →+* S}
namespace Trans
variable (t:Trans i M N)
lemma ext_pair {d d'} (h : ∀ x,N.pair d (t x)=N.pair d' (t x)):d=d':=by
 apply pair_ext
 intro y
 induction y using t.ind <;> simp [*]
lemma exists_pair (p:M →ₛₗ[i] S) : ∃ d, ∀ x,N.pair d (t x)=p x:=by
 let:=i.toAlgebra
 let g:M →ₗ[R] S:={
  toFun:=p
  map_add':=map_add p
  map_smul':=p.map_smul' }
 refine ⟨(g.liftBaseChange S).comp t.baseEquiv.symm.toLinearMap,fun x => ?_⟩
 change g.liftBaseChange S (t.baseEquiv.symm (t x))=g x
 have eq:t.baseEquiv.symm (t x)=TensorProduct.tmul R 1 x:=by
  apply t.baseEquiv.injective; simp
 rw [eq,LinearMap.liftBaseChange_tmul,one_smul]
lemma exists_dual : ∃ u:Trans i M⁻¹ N⁻¹, ∀ d x,N.pair (u d) (t x)=i (M.pair d x):=by
 have ex (d) : ∃ e, ∀ x,N.pair e (t x)=i (M.pair d x):=
  t.exists_pair {
   toFun:=fun x => i (M.pair d x)
   map_add':=by intros; simp
   map_smul':=by intros; simp }
 choose f hf using ex
 refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_⟩,hf⟩
 · intro d e
   exact t.ext_pair fun x => by simp [hf]
 · intro r d
   change f (r•d)=_•f d
   exact t.ext_pair fun x => by simp [hf]
 · apply N.eq_top_of_dual
   intro I h
   rw [Ideal.eq_top_iff_one]
   rw [← i.map_one]
   apply M.pair_ind 1 (P:=fun r => i r∈I)
   · intro d x; rw [← hf]
     exact h _ (Submodule.subset_span ⟨d,rfl⟩) _
   · simp
   · intro _ _ a b; rw [map_add]; exact I.add_mem a b
def dual:Trans i M⁻¹ N⁻¹:=t.exists_dual.choose
@[simp] lemma pair_dual (d x):N.pair (t.dual d) (t x)=i (M.pair d x):=
 t.exists_dual.choose_spec d x
lemma ext_pair' {x y} (h : ∀ d,N.pair (t.dual d) x=N.pair (t.dual d) y):x=y:=by
 refine LineMod.ext_pair N fun e => ?_
 induction e using t.dual.ind <;> simp [*]
lemma exists_pair' (p:(M⁻¹).carrier →ₛₗ[i] S):
  ∃ y, ∀ d,N.pair (t.dual d) y=p d:=by
 obtain ⟨x,h⟩:=t.dual.exists_pair p
 obtain ⟨y,rfl⟩:=N.doubleDual.surjective x
 exact ⟨y,h⟩
end Trans
lemma Sq.invMul (t:Trans i M N):
  Sq (t.dual.tensor t) (.one i) M.invMul N.invMul:=by
 intro z
 induction z using tensor_ind <;> simp [*]
 rfl
lemma Sq.doubleDual (t:Trans i M N):
  Sq t t.dual.dual M.doubleDual N.doubleDual:=by
 intro x
 exact t.dual.ext_pair fun d => by simp
variable {M':LineMod R} {N':LineMod S}
def dualCongr (f:M.LEq M'):(M⁻¹).LEq (M'⁻¹):=
 f.symm.dualMap
@[simp] lemma pair_dualCongr (f:M.LEq M') (d x):
  M'.pair (dualCongr f d) x=M.pair d (f.symm x):=rfl
lemma Sq.dual {t:Trans i M N} {t':Trans i M' N'}
  {f:M.LEq M'} {g:N.LEq N'} (h:Sq t t' f g):
  Sq t.dual t'.dual (dualCongr f) (dualCongr g):=by
 intro d
 refine t'.ext_pair fun x => ?_
 rw [t'.pair_dual,pair_dualCongr,pair_dualCongr, ← h.symm _,t.pair_dual]
namespace Frame
lemma of_pair {d x} (h:M.pair d x=1) : ∃ e:M.Frame,e.val=x:=by
 refine ⟨⟨x,?_⟩,rfl⟩
 have surj:Function.Surjective (M.pair d):=fun r => ⟨r•x,by simp [h]⟩
 exact fun y => ⟨M.pair d y,(Module.Invertible.bijective_of_surjective surj).1 (by simp [h])⟩
lemma dual_spans (e:M.Frame) : ∃ u:(M⁻¹).Frame,u.val=e.coord.toLinearMap:=
 of_pair (d:=M.doubleDual e.val) e.coord_val
def dual (e:M.Frame):(M⁻¹).Frame:=
 ⟨e.coord.toLinearMap,by obtain ⟨u,hu⟩:=e.dual_spans; rw [← hu]; exact u.spans⟩
@[simp] lemma pair_dual (e:M.Frame) (x):M.pair e.dual.val x=e.coord x:=rfl
@[simp] lemma map_invMul (e:M.Frame):(e.dual.mul e).map M.invMul=o:=
 Frame.ext e.coord_val
@[simp] lemma dual_coord (e:M.Frame) (d):e.dual.coord d=M.pair d e.val:=by
 obtain ⟨r,rfl⟩:=e.dual.spans d
 simp
lemma dual_of_pair (e:M.Frame) {u:(M⁻¹).Frame} (h:M.pair u.val e.val=1):
  u=e.dual:=
 Frame.ext (e.dual.coord.injective (by rw [coord_val,dual_coord,h]))
@[simp] lemma map_doubleDual (e:M.Frame):e.map M.doubleDual=e.dual.dual:=
 dual_of_pair _ e.coord_val
@[simp] lemma map_dualCongr (f:M.LEq M') (e:M.Frame):
  e.dual.map (dualCongr f)=(e.map f).dual:=
 dual_of_pair _ (by simp)
@[simp] lemma smul_dual (r:Rˣ) (e:M.Frame):
  (r•e).dual=r⁻¹•e.dual:=by
 symm
 exact dual_of_pair _ (by simp)
end Frame
@[simp] lemma Trans.dual_frame (t:Trans i M N) (e:M.Frame):
  t.dual.frame e.dual=(t.frame e).dual:=by
 apply Frame.dual_of_pair
 change N.pair (t.dual _) (t _)=1
 simp
end LineMod
namespace LineBundle
variable {X Y:Sch R} {f:R →+* S} {g:R →+* T}
abbrev dual (L:LineBundle X):LineBundle X where
 fiber x:=(L.fiber x)⁻¹
 map i h e:=(L.map i h e).dual
 map_id x d:=(L.map _ _ (X.map_id x)).ext_pair fun a => by
  rw [LineMod.Trans.pair_dual,L.map_id]
  rfl
 map_map i h e j h' e' d:=by
  refine (L.map _ _ (point_triangle e e')).ext_pair fun a => ?_
  rw [LineMod.Trans.pair_dual, ← L.map_map i h e j h' e',
   LineMod.Trans.pair_dual,LineMod.Trans.pair_dual]
  rfl
instance:Inv (LineBundle X):=⟨dual⟩
variable (L:LineBundle X)
def pair (x:X.pt f):((L⁻¹).fiber x) →ₗ[S] (L.fiber x) →ₗ[S] S:=
 (L.fiber x).pair
lemma pair_map {x:X.pt f} {y:X.pt g} (i:S →+* T)
  (h:i.comp f=g) (e:X.map i h x=y) (d a):
  L.pair y ((L⁻¹).map i h e d) (L.map i h e a)=i (L.pair x d a):=
 (L.map i h e).pair_dual d a
namespace Iso
def invMul:Iso (L⁻¹*L) 1 where
 app x:=(L.fiber x).invMul
 naturality i h e:=LineMod.Sq.invMul (L.map i h e)
def mulInv:Iso (L*L⁻¹) 1:=
 (comm ..).trans (invMul L)
def doubleDual:Iso L (L⁻¹)⁻¹ where
 app x:=(L.fiber x).doubleDual
 naturality i h e:=LineMod.Sq.doubleDual (L.map i h e)
@[simp] lemma invMul_app (x:X.pt f):(invMul L).app x=(L.fiber x).invMul:=rfl
@[simp] lemma mulInv_app (x:X.pt f):(mulInv L).app x=(L.fiber x).mulInv:=rfl
@[simp] lemma doubleDual_app (x:X.pt f):(doubleDual L).app x=(L.fiber x).doubleDual:=rfl
variable {L} {M:LineBundle X}
def dual (e:Iso L M):Iso L⁻¹ M⁻¹ where
 app x:=LineMod.dualCongr (e.app x)
 naturality i h a:=LineMod.Sq.dual (e.naturality i h a)
@[simp] lemma dual_app (e:Iso L M) (x:X.pt f):
  e.dual.app x=LineMod.dualCongr (e.app x):=rfl
end Iso
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T K:Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
namespace LineMod
variable (M:LineMod R)
def coeff (x:M):Ideal R:=(M.pair' x).range
lemma mem_coeff {x:M} {a:R}:a∈M.coeff x ↔ ∃ d,M.pair d x=a := .rfl
lemma pair_mem_coeff (d x):M.pair d x∈M.coeff x:=⟨_,rfl⟩
lemma coeff_bot (x):M.coeff x=⊥ ↔ x=0:=by
 constructor
 · intro h; refine M.ext_pair fun d => ?_
   rw [map_zero]; exact show M.pair d x∈(⊥:Ideal R) from h ▸ M.pair_mem_coeff d x
 · rintro rfl; simp [coeff]
def IsFrame (x:M):Prop := ∀ y:M, ∃ a:R,a•x=y
lemma isFrame_iff_exists (x):M.IsFrame x ↔ ∃ e:M.Frame,e.val=x:=
 ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨e,rfl⟩; exact e.spans⟩
lemma isFrame_iff_coeff (x):M.IsFrame x ↔ M.coeff x=⊤:=by
 rw [isFrame_iff_exists,Ideal.eq_top_iff_one,mem_coeff]
 exact ⟨by rintro ⟨e,rfl⟩; exact ⟨e.dual.val,e.coord_val⟩,
  fun ⟨_,h⟩ => Frame.of_pair h⟩
lemma isFrame_field (M:LineMod K) (x):M.IsFrame x ↔ x≠0:=by
 rw [isFrame_iff_coeff,ne_eq, ← M.coeff_bot]
 rcases eq_bot_or_eq_top (M.coeff x) with h|h <;> simp [h]
lemma isFrame_one (x:R):(1:LineMod R).IsFrame x ↔ IsUnit x:=by
 change (∀ y:R, ∃ a:R,a*x=y) ↔ _
 constructor
 · intro h; obtain ⟨a,e⟩:=h 1
   exact isUnit_iff_exists_inv.mpr ⟨a,(mul_comm ..).trans e⟩
 · rintro ⟨u,rfl⟩ y
   exact ⟨y * ↑(u⁻¹),by simp⟩
variable {M} {N:LineMod S} {i:R →+* S}
lemma Trans.coeff (t:Trans i M N) (x:M):
  N.coeff (t x)=(M.coeff x).map i:=by
 apply le_antisymm
 · rintro _ ⟨d,rfl⟩
   induction d using t.dual.ind with
   | map d =>
     rw [pair'_apply,t.pair_dual]
     exact Ideal.mem_map_of_mem _ (M.pair_mem_coeff ..)
   | zero => simp
   | add _ _ a b => rw [map_add]; exact Ideal.add_mem _ a b
   | smul _ _ a => erw [(N.pair' (t x)).map_smul]; exact Ideal.mul_mem_left _ _ a
 · rw [Ideal.map_le_iff_le_comap]
   rintro _ ⟨d,rfl⟩
   exact ⟨t.dual d,t.pair_dual d x⟩
lemma Trans.isFrame (t:Trans i M N) {x:M} (h:M.IsFrame x):
  N.IsFrame (t x):=(t.frame ⟨x,h⟩).spans
lemma isFrame_equiv {P:LineMod R} (f:M.LEq P) (x:M):
  P.IsFrame (f x) ↔ M.IsFrame x:=
 ⟨fun h => (f.symm_apply_apply x) ▸ (Trans.ofEquiv f.symm).isFrame h,
  (Trans.ofEquiv f).isFrame⟩
lemma ne_zero_tmul {M N:LineMod K} (x:M) (y:N):
  tmul x y≠0 ↔ x≠0∧y≠0:=by
 constructor
 · intro h
   exact ⟨fun e => h (e.symm ▸ TensorProduct.zero_tmul ..),
    fun e => h (e.symm ▸ TensorProduct.tmul_zero ..)⟩
 · rintro ⟨hx,hy⟩
   rw [← isFrame_field] at *
   exact (Frame.mul ⟨x,hx⟩ ⟨y,hy⟩).spans
end LineMod
namespace LineBundle
variable {X Y:Sch R} {L M:LineBundle X}
variable {f:R →+* S} {g:R →+* T}
namespace Section
open PrimeSpectrum in
lemma range_spMap_iff (I:Ideal S) (i:S →+* T):
  Set.range (spMap i)⊆(zeroLocus I)ᶜ ↔ I.map i=⊤:=by
 rw [← zeroLocus_empty_iff_eq_top,Ideal.map,zeroLocus_span,← preimage_comap_zeroLocus,
  Set.eq_empty_iff_forall_notMem]
 exact Set.range_subset_iff
def basicOpen (s:L.Section):X.OpenSub where
 contains x:=(L.fiber x).IsFrame (s.app x)
 definesOpen:=by
  refine Sch.DefinesOpen.of_affine _ ?_
  intro S _ a x
  let I:=(L.fiber x).coeff (s.app x)
  refine ⟨⟨(PrimeSpectrum.zeroLocus I)ᶜ,(PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩,?_⟩
  intro T _ i
  rw [LineMod.isFrame_iff_coeff,← s.naturality i rfl rfl,LineMod.Trans.coeff]
  exact (range_spMap_iff I i).symm
lemma mem_basicOpen (s:L.Section) (x:X.pt f):
  s.basicOpen.contains x ↔ (L.fiber x).IsFrame (s.app x) := .rfl
lemma mem_basicOpen_field (s:L.Section) {a:R →+* K} (x:X.pt a):
  s.basicOpen.contains x ↔ s.app x≠0:=
 LineMod.isFrame_field ..
lemma mem_basicOpen_one (s:(1:LineBundle X).Section) (x:X.pt f):
  s.basicOpen.contains x ↔ IsUnit (s.app x:S):=LineMod.isFrame_one _
lemma basicOpen_pull (s:L.Section) (u:Y ⟶ X):
  (s.pull u).basicOpen=s.basicOpen.pull u:=rfl
lemma basicOpen_bc (s:L.Section) (a:R →+* S):
  (s.bc a).basicOpen=s.basicOpen.bc a:=rfl
@[simp] lemma basicOpen_sections (e:L.Iso M) (s:L.Section):
  (e.sections s).basicOpen=s.basicOpen:=
 Sch.OpenSub.ext fun x => LineMod.isFrame_equiv (e.app x) _
@[simp] lemma basicOpen_zero:(0:L.Section).basicOpen=⊥:=by
 refine le_bot_iff.mp (Sch.OpenSub.le_of_field ?_)
 intro _ _ _ x h
 exact ((mem_basicOpen_field _ _).mp h rfl).elim
lemma basicOpen_mul (s:L.Section) (t:M.Section):
  (s.mul t).basicOpen=s.basicOpen⊓t.basicOpen:=by
 have e {K} [Field K] {a:R →+* K} (x:X.pt a):
   (s.mul t).basicOpen.contains x ↔ (s.basicOpen⊓t.basicOpen).contains x:=by
  rw [Sch.OpenSub.contains_inf]
  simp only [mem_basicOpen_field]
  exact LineMod.ne_zero_tmul ..
 exact le_antisymm
  (Sch.OpenSub.le_of_field fun h => (e _).mp h)
  (Sch.OpenSub.le_of_field fun h => (e _).mpr h)
variable (s:L.Section)
def IsFrame:Prop:=s.basicOpen=⊤
lemma IsFrame.app {s:L.Section} (h:s.IsFrame) (x:X.pt f):
  (L.fiber x).IsFrame (s.app x):=
 show s.basicOpen.contains x from h.symm ▸ Sch.OpenSub.contains_top x
lemma isFrame_iff:
  s.IsFrame ↔ ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f),
   (L.fiber x).IsFrame (s.app x):=
 ⟨fun h => fun x => h.app x,
  fun e => top_unique (Sch.OpenSub.le_of_field fun _ => e _)⟩
lemma isFrame_basicOpen:(s.pull s.basicOpen.ι).IsFrame:=
 (isFrame_iff _).mpr fun x => x.property
variable {s}
def IsFrame.frame (h:s.IsFrame) (x:X.pt f):(L.fiber x).Frame:=⟨_,h.app x⟩
lemma IsFrame.frame_map (h:s.IsFrame) {x:X.pt f} {y:X.pt g}
  (i:S →+* T) (w:i.comp f=g) (e:X.map i w x=y):
  (L.map i w e).frame (h.frame x)=h.frame y:=
 LineMod.Frame.ext (s.naturality i w e)
def IsFrame.trivialize (h:s.IsFrame):L.Iso 1 where
 app x:=(h.frame x).coord
 naturality i w e a:=
  ((L.map i w e).coord (h.frame _) a).trans (by rw [h.frame_map])
lemma IsFrame.trivialize_val (h:s.IsFrame) (x:X.pt f):
  h.trivialize.app x (s.app x)=(1:S):=
 (h.frame x).coord_val
end Section
namespace Iso
def frameSection (e:L.Iso 1):L.Section where
 app x:=(e.app x).symm (1:_)
 naturality:=by intro S T _ _ f g x y i w a; apply (e.app y).injective; rw [← e.naturality]; simp; exact map_one i
lemma frameSection_val (e:L.Iso 1) (x:X.pt f):
  e.app x (e.frameSection.app x)=(1:S):=
 (e.app x).apply_symm_apply _
lemma frameSection_isFrame (e:L.Iso 1):
  e.frameSection.IsFrame:=
 (Section.isFrame_iff _).mpr fun x => (LineMod.Frame.ofEquiv (e.app x).symm).spans
@[simp] lemma frameSection_trivialize (s:L.Section) (h:s.IsFrame):
  h.trivialize.frameSection=s:=
 Section.ext fun x => (h.trivialize.app x).injective
  ((frameSection_val _ x).trans (h.trivialize_val x).symm)
@[simp] lemma trivialize_frameSection (e:L.Iso 1):
  e.frameSection_isFrame.trivialize=e:=by
 apply LineBundle.Iso.ext; intro S _ f x a
 obtain ⟨r,rfl⟩:=e.frameSection_isFrame.app x a
 rw [map_smul,map_smul,Section.IsFrame.trivialize_val,frameSection_val]
end Iso
open PrimeSpectrum in
lemma LineMod_exists_coeff (M:LineMod S) (q:PrimeSpectrum S):
  ∃ x,q∉zeroLocus (M.coeff x):=by
 by_contra! h
 exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (M.pair_ind 1
  (P:=fun a => a∈q.asIdeal)
  (fun d x => h x (M.pair_mem_coeff d x)) (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _)))
lemma exists_frame_neighborhood (L:LineBundle X) (x:X.pt f) (q:Spec (.of S)):
  ∃ (T:Type) (_:CommRing T) (i:S →+* T),
   IsOpenImmersion (spMap i)∧q∈Set.range (spMap i) ∧
   Nonempty ((L.fiber (X.map (g:=i.comp f) i rfl x)).Frame):=by
 obtain ⟨a,ha⟩:=LineMod_exists_coeff (L.fiber x) q
 let V:(Spec (.of S)).Opens:=
  ⟨_,(PrimeSpectrum.isClosed_zeroLocus ((L.fiber x).coeff a)).isOpen_compl⟩
 obtain ⟨W,hW,hq,h⟩:=exists_isAffineOpen_mem_and_subset (show q∈V from ha)
 let i:=spPreimage (S := ↥Γ(Spec (.of S),W)) hW.fromSpec
 have e:spMap i=hW.fromSpec:=spMap_spPreimage (S := ↥Γ(Spec (.of S),W)) hW.fromSpec
 have range:Set.range (spMap i)=W:=by rw [e]; exact hW.range_fromSpec
 refine ⟨_,_,i,?_,range.symm ▸ hq,⟨⟨L.map i rfl rfl a, ?_⟩⟩⟩
 · rw [e]; exact inferInstanceAs (IsOpenImmersion hW.fromSpec)
 · apply ((L.fiber _).isFrame_iff_coeff _).mpr
   rw [LineMod.Trans.coeff, ← Section.range_spMap_iff,range]
   exact h
lemma exists_frame_chart_le (L:LineBundle X) {V:X.scheme.left.Opens}
  {p:X.scheme.left} (hp:p∈V):
  ∃ c:X.AffChart,p∈c.opens∧c.opens≤V∧Nonempty ((L.fiber c.pt).Frame):=by
 obtain ⟨c,hc,hV⟩:=Sch.exists_affChart_le hp
 obtain ⟨q,rfl⟩:=hc
 obtain ⟨T,_,i,hi,⟨q,rfl⟩,e⟩:=L.exists_frame_neighborhood c.pt q
 let d:X.AffChart:=⟨_,_,X.map i rfl c.pt,by rw [Sch.probe_map]; infer_instance⟩
 have hd:X.probe d.pt=spMap i ≫ X.probe c.pt:=Sch.probe_map _ _ _
 refine ⟨d,⟨q,?_⟩, ?_,e⟩
 · rw [hd]; rfl
 · rintro _ ⟨r,rfl⟩
   rw [hd]
   exact hV ⟨_,rfl⟩
def ofPtSection (L:LineBundle X) (x:X.pt f) (a:L.fiber x):
  (L.pull (X.ofPt x)).Section where
 app i:=L.map i.val i.property rfl a
 naturality:=by
  intro T U _ _ g k i z j w hz
  subst z
  exact L.map_map i.val i.property rfl j w _ _
lemma ofPtSection_isFrame (L:LineBundle X) (x:X.pt f) (e:(L.fiber x).Frame):
  (L.ofPtSection x e.val).IsFrame:=
 (Section.isFrame_iff _).mpr fun i => ((L.map i.val i.property rfl).frame e).spans
def trivializeOfPt (L:LineBundle X) (x:X.pt f) (e:(L.fiber x).Frame):
  (L.pull (X.ofPt x)).Iso 1:=
 (L.ofPtSection_isFrame x e).trivialize
lemma exists_frame_atlas (L:LineBundle X):
  ∃ (ι:Type) (c:ι → X.AffChart),Sch.IsAtlas c ∧ ∀ j,Nonempty ((L.fiber (c j).pt).Frame):=by
 choose c hp hV e using fun (p:X.scheme.left) =>
  L.exists_frame_chart_le (p:=p) (V:=⊤) (by trivial)
 exact ⟨_,c,fun p => ⟨p,hp p⟩,e⟩
lemma exists_trivial_atlas (L:LineBundle X):
  ∃ (ι:Type) (c:ι → X.AffChart),Sch.IsAtlas c ∧
   ∀ j,Nonempty ((L.pull (c j).hom).Iso 1):=by
 obtain ⟨ι,c,h,e⟩:=L.exists_frame_atlas
 exact ⟨_,c,h,fun j => ⟨L.trivializeOfPt _ (e j).some⟩⟩
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits AlgebraicGeometry
open scoped PowerSeries
namespace BSD.Common
section Definition
variable {R S:Type} [CommRing R] [CommRing S]
class Sch.IsCurve (X:Sch R):Prop where
 exists_model : ∃ m:X.Model,
  SmoothOfRelativeDimension 1 m.obj.hom∧IsProper m.obj.hom∧GeometricallyIntegral m.obj.hom
noncomputable local instance projection1888L37p1:BsdAux.TypeOf (@smoothOfRelativeDimension_isStableUnderBaseChange) := @smoothOfRelativeDimension_isStableUnderBaseChange
instance (X:Sch R) [h:X.IsCurve] (f:R →+* S):(X.bc f).IsCurve where
 exists_model:=by
  obtain ⟨m,h₁,h₂,h₃⟩:=h.exists_model
  refine ⟨m.bc f, ?_⟩
  change SmoothOfRelativeDimension 1 (pullback.snd m.obj.hom (spMap f)) ∧
   IsProper (pullback.snd m.obj.hom (spMap f)) ∧
   GeometricallyIntegral (pullback.snd m.obj.hom (spMap f))
  exact ⟨inferInstance,inferInstance,inferInstance⟩
structure Curve (R:Type) [CommRing R] extends Sch R where
 isCurve:toSch.IsCurve
noncomputable instance projection1888L51p1:BsdAux.TypeOf (@Curve.isCurve) := @Curve.isCurve
instance:Coe (Curve R) (Sch R) where
 coe:=Curve.toSch
abbrev Curve.bc (X:Curve R) (f:R →+* S):Curve S where
 toSch:=X.toSch.bc f
 isCurve:=inferInstance
end Definition
variable {K:Type} [Field K]
namespace Sch
variable (X:Sch K)
abbrev Arc:=X.pts K⟦X⟧
def center (c:X.Arc):X.pts K:=
 X.map PowerSeries.constantCoeff (by ext; simp) c
def constArc (x:X.pts K):X.Arc:=X.extend K _ x
def ArcEq (c d:X.Arc) (n:ℕ):Prop:=
 let I:=Ideal.span {(PowerSeries.X:K⟦X⟧)^n}
 let i:=Ideal.Quotient.mk I
 X.map i rfl c=X.map i rfl d
structure Param (x:X.pts K) where
 arc:X.Arc
 center:X.center arc=x
 nondeg : ¬ X.ArcEq arc (X.constArc x) 2
end Sch
variable {X:Sch K}
namespace LineBundle
variable {L:LineBundle X}
def taylor (L:LineBundle X) (c:X.Arc) (e:(L.fiber c).Frame):
  L.Section →ₗ[K] K⟦X⟧ where
 toFun s:=e.coord (s.app c)
 map_add' _ _:=map_add _ _ _
 map_smul' a s:=by
  rw [Section.smul_app,map_smul]
  simp only [smul_eq_mul,Algebra.smul_def,RingHom.id_apply]
def Section.order (s:L.Section) (x:X.pts K):ℕ∞ :=
 ⨅ (c:X.Arc) (_:X.center c=x) (e:(L.fiber c).Frame),(L.taylor c e s).order
lemma Section.order_le (s:L.Section) {x:X.pts K} (c:X.Arc) (hc:X.center c=x)
  (e:(L.fiber c).Frame):s.order x≤(L.taylor c e s).order:=
 iInf_le_of_le c (iInf_le_of_le hc (iInf_le _ e))
def Section.zeros (s:L.Section):X.pts K →₀ ℕ:=
 by classical
   exact if h : ∃ D:X.pts K →₀ ℕ, ∀ x,s.order x = ↑(D x) then h.choose else 0
def Section.zeroCount (s:L.Section):ℕ:=s.zeros.sum fun _ n => n
def rationalDegree (L:LineBundle X):ℤ:=
 Classical.epsilon fun d =>
  ∃ (M:LineBundle X) (s:(L*M).Section) (t:M.Section),
   s≠0∧t≠0∧d=(s.zeroCount:ℤ)-t.zeroCount
def degree (L:LineBundle X):ℤ:=
 (L.bc (algebraMap K (AlgebraicClosure K))).rationalDegree
end LineBundle
namespace Sch
def rationalGenus (X:Sch K):ℕ:=
 ⨆ (L:LineBundle X),(L.degree+1-Module.finrank K L.Section:ℤ).toNat
def genus (X:Sch K):ℕ:=
 (X.bc (algebraMap K (AlgebraicClosure K))).rationalGenus
variable {Y:Sch K}
def arcOrder (X:Sch K) (c:X.Arc):ℕ∞ :=
 ⨆ (n:ℕ) (_:X.ArcEq c (X.constArc (X.center c)) n),(n:ℕ∞)
end Sch
end BSD.Common
end CurveBSD
end
end
