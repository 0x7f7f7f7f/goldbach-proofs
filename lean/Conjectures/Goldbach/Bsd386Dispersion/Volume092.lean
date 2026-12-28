import Conjectures.Goldbach.Bsd386Dispersion.Volume091
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Order.Star.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
namespace CurveBSD.BSD.P2.Tape
open H Amplification
lemma savings {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
  {F:Level} {E:Profile → ℝ}
  (cost : ∀ {p:Profile},p.Phase F → T.AffineSlot p (E p)):
  Savings F {l | F.Unram l} E:=by
 have h:Pack.Agreement T F E:=cost
 constructor
 · exact h.mixed
 · intro ι _ J M s t hJ hM hs ht hst htt hw P hP hd
   have a:Pack.Adds F J M s t:=by
    refine ⟨hJ,hM,hs,ht,?_,fun i => ?_⟩
    · refine Filter.Eventually.of_forall fun z i hi => ⟨?_,fun j ne => ?_⟩
      · by_contra hj; exact Set.disjoint_left.mp (hst i) (hs z hj) (ht i z hi)
      · by_contra hj; exact Set.disjoint_left.mp (htt ne) (ht j z hj) (ht i z hi)
    obtain ⟨x,hx⟩:=hw i
    exact ⟨x,hx.trans (Set.Icc_subset_Icc le_rfl (by linarith))⟩
   exact a.extra h (P:=P) Set.Subset.rfl hP hd
end CurveBSD.BSD.P2.Tape
noncomputable section
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp.Boost
open CurveBSD.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit
universe v
variable {A:Arith.{v}} {m:Scale} {U V:Glass A}
structure Pad (A:Arith) (m:Scale) where
 band:ℕ → Glass A
 mass_eq : ∀ n,P2.H.mass (band n).obj=(m n)⁻¹
section
variable (S:Frame m U) (n:ℕ)
abbrev shard:Glass A where
 obj:=(sat (pr (S.d n))).quot
 neutral:=by exact (free_pr.mp (S.free n)).quot
lemma mass_shard:P2.H.mass (shard S n).obj=size (S.d n):=by
 rw [size_pr]
 exact (mass_quot _).trans (congrArg (_ - ·) (S.free n).rat.primal.mass_sat)
def proj:U.obj ⟶ (shard S n).obj:=(sat (pr (S.d n))).proj
instance:Epi (proj S n):=inferInstanceAs (Epi (sat (pr (S.d n))).proj)
lemma kernel_proj:kernelSubobject (A.η.map (proj S n))=pr (S.d n):=by
 rw [← liftCut_kernel]
 exact (congrArg liftCut (Subobject.kernel_proj _)).trans (S.free n).rat.primal.liftCut_sat
def sift (x:Cut U):Cut (shard S n):=
 du _ (pushCut (proj S n) (pr x))
lemma sift_bot:sift S n ⊥=⊥:=by
 change Subobject.push (A.η.map (proj S n)) ⊤=⊤
 rw [Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
lemma sift_top:sift S n ⊤=⊤:=
 Subobject.push_bot (A.η.map (proj S n))
lemma sift_inf (x y:Cut U):sift S n (x⊓y)=sift S n x⊓sift S n y:=
 Subobject.push_sup _ (pr x) (pr y)
lemma size_sift (x:Cut U):
  size (sift S n x)=size (S.d n⊓x):=by
 rw [size_pr,mass_shard]
 change size _-size (pushCut (proj S n) (pr x))=_
 rw [size_pushCut,pullCut,Subobject.pull_bot,kernel_proj,← dirDist,
  ← dirDist_pr,dirDist,sub_sub_cancel]
lemma rat_sift {x:Cut U} (h:Ratl x):Ratl (sift S n x):=
 h.primal.push _
lemma cost_sift {x:Cut U} (h:Ratl x):cost (sift S n x)≤cost x:=
 neg_le_neg (h.primal.cutDeg_le_push _)
lemma sift_onto (T:Frame m V) (f:Drop U V) (h:Onto S T f):
  ∃ g:Drop (shard S n) (shard T n),
   ∀ x,pre g (sift T n x)=sift S n (pre f x):=by
 have he:(sat (pr (S.d n))).pull f.emb=sat (pr (T.d n)):=by
  rw [← (S.free n).rat.primal.sat_pull]
  congr 1
  refine Subobject.push_injective (A.η.map f.emb) ?_
  rw [pullCut,Subobject.push_pull,← Subobject.push_top,inf_comm]
  exact (h n).symm
 let q:=Subobject.quotMap f.emb (Subobject.push_le_iff_le_pull.mpr he.ge)
 have qm:Mono q:=(Subobject.mono_quotMap_iff ..).mpr he
 have eq:proj T n ≫ q=f.emb ≫ proj S n:=Subobject.proj_quotMap ..
 exact ⟨⟨q⟩,fun x =>
  (pushCut_comp (proj T n) q (pr x)).symm.trans
   ((congrArg (pushCut · (pr x)) eq).trans (pushCut_comp ..))⟩
end
namespace Pad
variable (P:Pad A m) (S:Frame m U)
abbrev piece (n:ℕ):Glass A:=(pair (shard S n) (P.band n))
lemma mass_piece (n:ℕ):
  P2.H.mass (P.piece S n).obj=size (S.d n)/m n:=
 (mass_tensor (shard S n).obj _).trans (by rw [mass_shard,mass_eq,div_eq_mul_inv])
abbrev batch:Batch A where
 rep i:=(P.piece S i.down).obj
 bundle _:=inferInstance
 bound:=by
  obtain ⟨a,ha⟩:=S.small
  exact ⟨a+1,(tendsto_uf.mpr (ha.lim.congr fun i => (P.mass_piece S i).symm)).eventually
   (ge_mem_nhds (lt_add_one a))⟩
 h0:=by
  refine Tail.of_zero 0 ?_
  simp [H0_neutral]
 h1:=by
  exact Tail.of_zero 0 (tendsto_const_nhds.congr fun _ => (H1_neutral _ le_rfl).symm)
def sample (n:ℕ) (x:Cut U):Cut (P.piece S n):=
 lc (sift S n x) (P.band n)
variable [FrameCompat A] (r:Stock A)
abbrev box:Glass r.arith where
 obj:=r.F.obj (P.batch S)
 neutral:=r.neutral _ (.of_forall fun i =>
  inferInstanceAs (Neutral (P.piece S i.down).obj))
def keep (x:Series U):Cut (P.box S r):=
 du _ (r.cut (P.batch S) (fun i => pr (P.sample S i.down (x i.down))))
lemma bot:P.keep S r (fun _ => ⊥)=⊥:=
 (r.cut_congr _ (.of_forall fun i => congrArg pr
  (show lc (sift S i.down ⊥) (P.band i.down)=⊥ by simp [sift_bot]))).trans (r.cut_top _)
lemma top:P.keep S r (fun _ => ⊤)=⊤:=
 (r.cut_congr _ (.of_forall fun i => congrArg pr
  (show lc (sift S i.down ⊤) (P.band i.down)=⊤ by simp [sift_top]))).trans (r.cut_bot _)
lemma inf (x y:Series U):
  P.keep S r (fun n => x n⊓y n)=P.keep S r x⊓P.keep S r y:=by
 refine Eq.trans ?_ (r.cut_sup ..)
 refine r.cut_congr _ (.of_forall fun i => ?_)
 exact congrArg pr
  ((congrArg (lc · (P.band _)) (sift_inf S i.down _ _)).trans (lc_inf ..))
lemma size_go (x:Series U):
  m.Goes (fun n => size (S.d n⊓x n)) (size (P.keep S r x)):=by
 rw [size_pr]
 have h:=r.tendsto_size (P.batch S) (fun i => pr (P.sample S i.down (x i.down)))
 refine (tendsto_uf.mp ((r.tendsto_mass (P.batch S)).sub h)).congr fun n =>
  (size_pr (P.sample S n (x n))).symm.trans ?_
 rw [sample,size_lc,size_sift,dim_mass,mass_eq,div_eq_mul_inv]
lemma bill (x:Series U) (c:ℝ)
  (h : ∀ᶠ n in ultra, Ratl (x n) ∧ cost (x n) ≤ m n * c) :
  Ratl (P.keep S r x)∧cost (P.keep S r x)≤c:=by
 rw [cost,neg_le]
 refine r.le_cut _ _ tendsto_const_nhds ?_
 refine eventually_map.mpr (h.mono fun n hn => ⟨?_,neg_le.mp ?_⟩)
 · exact (rat_sift S n hn.1).lc _
 · change cost (lc (sift S n (x n)) (P.band n))≤_
   rw [cost_lc (rat_sift S n hn.1),dim_mass,mass_eq,← div_eq_mul_inv]
   exact (div_le_iff₀' (m.pos n)).mpr ((cost_sift S n hn.1).trans hn.2)
lemma drop (T:Frame m V) (f:Drop U V) (h:Onto S T f):
  ∃ d:Drop (P.box S r) (P.box T r),
   ∀ x,pre d (P.keep T r x)=P.keep S r (fun n => pre f (x n)):=by
 choose g hg using (fun n => sift_onto S n T f h)
 let d n:=(pairDrop (g n) (reflDrop (P.band n)))
 let e:P.batch T ⟶ P.batch S:=⟨fun i => (d i.down).emb⟩
 refine ⟨@Drop.mk _ _ _ _ (r.mono_map e (.of_forall fun i => (d i.down).mono)),fun x => ?_⟩
 refine (r.cut_pushCut e _).symm.trans (r.cut_congr _ (.of_forall fun i => ?_))
 exact congrArg pr (show pre (d i.down) (P.sample T i.down (x i.down))
   = P.sample S i.down (pre f (x i.down)) by
  simp only [d,sample,lc,pre_pair_plus,hg,pre_refl])
end Pad
end BSD.P2.Edges.Opp.Boost
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
open Algebra
def Flux (A:Arith.{u}):=GrothendieckAddGroup (Stride A)
namespace Flux
instance:AddCommGroup (Flux A):=inferInstanceAs (AddCommGroup (GrothendieckAddGroup _))
instance:PartialOrder (Flux A):=inferInstanceAs (PartialOrder (GrothendieckAddGroup _))
instance:IsOrderedAddMonoid (Flux A):=inferInstanceAs (IsOrderedAddMonoid (GrothendieckAddGroup _))
def embed:Stride A →+ Flux A:=GrothendieckAddGroup.of
variable {s t:Stride A} {x y:Flux A}
@[simp] lemma embed_le:embed s≤embed t ↔ s≤t:=
 (AddLocalization.mkOrderEmbedding (s:=(⊤:AddSubmonoid (Stride A))) 0).le_iff_le (a:=s) (b:=t)
lemma embed_inj:Function.Injective (embed (A:=A)):=GrothendieckAddGroup.of_injective
lemma embed_nonneg (s:Stride A):0≤embed s:=
 map_zero embed ▸ embed_le.mpr s.nonneg
lemma present (x:Flux A) : ∃ s t,x+embed t=embed s:=by
 obtain ⟨⟨s,t⟩,e⟩:=(AddLocalization.addMonoidOf (⊤:AddSubmonoid (Stride A))).surj x
 exact ⟨s,t,e⟩
lemma nonneg_present (h:0≤x) : ∃ s,x=embed s:=by
 obtain ⟨s,t,e⟩:=present x
 have le : t ≤ s := by
  rw [← embed_le, ← e]
  exact le_add_of_nonneg_left h
 obtain ⟨r,rfl⟩:=exists_add_of_le le
 rw [map_add,add_comm] at e
 exact ⟨_,add_left_cancel e⟩
lemma embed_sup_le:embed (s⊔t)≤x ↔ embed s≤x∧embed t≤x:=by
 constructor
 · exact fun h => ⟨(embed_le.mpr le_sup_left).trans h,(embed_le.mpr le_sup_right).trans h⟩
 · rintro ⟨hs,ht⟩
   obtain ⟨_,rfl⟩:=nonneg_present ((embed_nonneg s).trans hs)
   simp [embed_le.mp hs,embed_le.mp ht]
lemma hasJoin (x y:Flux A) : ∃ z, ∀ w,z≤w ↔ x≤w∧y≤w:=by
 obtain ⟨s,t,e⟩:=present (x-y)
 have e':x=embed s+(y-embed t):=by rw [← e]; abel
 refine ⟨embed (s⊔t)+(y-embed t),fun w => ?_⟩
 rw [← le_sub_iff_add_le,embed_sup_le,le_sub_iff_add_le,le_sub_iff_add_le, ← e', add_sub_cancel]

instance:SemilatticeSup (Flux A) where
 sup x y:=(hasJoin x y).choose
 le_sup_left x y:=(((hasJoin x y).choose_spec _).mp le_rfl).1
 le_sup_right x y:=(((hasJoin x y).choose_spec _).mp le_rfl).2
 sup_le x y z hx hy:=((hasJoin x y).choose_spec z).mpr ⟨hx,hy⟩
instance:Lattice (Flux A) where
 inf x y := -(-x ⊔ -y)
 inf_le_left _ _:=neg_le.mp le_sup_left
 inf_le_right _ _:=neg_le.mp le_sup_right
 le_inf _ _ _ h k:=le_neg.mpr (sup_le (neg_le_neg h) (neg_le_neg k))
instance:DistribLattice (Flux A):=AddCommGroup.toDistribLattice _
lemma embed_sup (s t:Stride A):embed (s⊔t)=embed s⊔embed t:=
 eq_of_forall_ge_iff fun _ => embed_sup_le.trans sup_le_iff.symm
lemma embed_inf (s t:Stride A):embed (s⊓t)=embed s⊓embed t:=by
 obtain ⟨z,e⟩:=nonneg_present (le_inf (embed_nonneg s) (embed_nonneg t))
 refine le_antisymm (le_inf (embed_le.mpr inf_le_left) (embed_le.mpr inf_le_right)) ?_
 rw [e,embed_le,le_inf_iff, ← embed_le, ← embed_le (s:=z) (t:=t), ← e]
 exact ⟨inf_le_left,inf_le_right⟩
def charge:Flux A →+ ℝ:=
 GrothendieckAddGroup.lift ⟨⟨Stride.charge,Stride.charge_zero⟩,Stride.charge_add⟩
@[simp] lemma charge_embed (s:Stride A):charge (embed s)=s.charge:=
 DFunLike.congr_fun (GrothendieckAddGroup.lift.left_inv _) s
lemma charge_nonneg (h:0≤x):0≤charge x:=by
 obtain ⟨s,rfl⟩:=nonneg_present h
 rw [charge_embed]
 exact s.charge_nonneg
lemma charge_eq_zero (h:0≤x) (k:charge x=0):x=0:=by
 obtain ⟨s,rfl⟩:=nonneg_present h
 rw [charge_embed] at k
 have e:=Stride.eq_of_charge s.nonneg (by rw [k,Stride.charge_zero])
 rw [← e,map_zero]
lemma charge_mono:Monotone (charge (A:=A)):=by
 intro x y h
 rw [← sub_nonneg, ← map_sub]
 exact charge_nonneg (sub_nonneg.mpr h)
def groupNorm:AddGroupNorm (Flux A) :=
 { toFun x:=charge |x|
 , map_zero':=by simp
 , add_le' _ _:=(charge_mono (abs_add_le ..)).trans_eq (map_add ..)
 , neg' _:=by rw [abs_neg]
 , eq_zero_of_map_eq_zero' x h:=by
    have e:=charge_eq_zero (abs_nonneg x) h
    exact le_antisymm ((le_abs_self x).trans_eq e)
     (neg_nonpos.mp ((neg_le_abs x).trans_eq e)) }
instance:NormedAddCommGroup (Flux A):=groupNorm.toNormedAddCommGroup
instance:HasSolidNorm (Flux A) where
 solid _ _ h:=charge_mono h
lemma norm_eq (x:Flux A) : ‖x‖ = charge |x| := rfl
lemma norm_nonneg_eq (h:0≤x) : ‖x‖ = charge x:=by rw [norm_eq,abs_of_nonneg h]
lemma abs_charge_le (x:Flux A) : |charge x| ≤ ‖x‖ := by
 rw [norm_eq,abs_le']
 exact ⟨charge_mono (le_abs_self _),(map_neg ..).symm.le.trans (charge_mono (neg_le_abs _))⟩
lemma pos_gap (s t:Stride A):
  charge (embed t-embed s)⁺ = gap s.sub t.sub:=by
 have e:(embed t-embed s)⁺ = embed t-embed (s⊓t):=by
  rw [embed_inf,sub_inf,sub_self]; rfl
 rw [e,map_sub,charge_embed,charge_embed,gap, ← Stride.sub_inf,
  Stride.charge,Stride.charge,neg_sub_neg]
lemma dist_embed (s t:Stride A):
  dist (embed s) (embed t)=gap s.sub t.sub+gap t.sub s.sub:=by
 rw [dist_comm,dist_eq_norm,norm_eq, ← posPart_add_negPart,map_add,
  pos_gap, ← posPart_neg,neg_sub,pos_gap]
lemma gle_embed (s t:Stride A):GLE s.sub t.sub (dist (embed s) (embed t)):=by
 constructor
 · rw [Stride.full_sup,t.full]
 · rw [dist_embed]
   exact le_add_of_nonneg_right (pos_gap t s ▸ charge_nonneg (posPart_nonneg _))
lemma converges_of_nonneg {f:ℕ → Flux A} (h:CauchySeq f) (p : ∀ i,0≤f i):
  ∃ x,Tendsto f atTop (𝓝 x):=by
 choose g hg using (fun i => nonneg_present (p i))
 obtain ⟨a,ha⟩:=complete (fun i => (g i).sub) <| by
  intro ε he
  obtain ⟨n,hn⟩:=Metric.cauchySeq_iff.mp h ε he
  exact ⟨n,fun i hi j hj => (gle_embed _ _).weaken (by
   rw [← hg, ← hg]; exact (hn i hi j hj).le)⟩
 have wa:wt a=1:=by
  obtain ⟨i,h₁,h₂⟩:=(ha _ one_pos).exists
  rw [← h₁.fin,sup_comm,h₂.fin,(g i).full]
 refine ⟨embed ⟨a,wa⟩,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
 filter_upwards [ha (ε/3) (by positivity)] with i hi
 rw [hg,dist_embed]
 exact (add_le_add hi.1.le hi.2.le).trans_lt (by linarith)
instance:CompleteSpace (Flux A):=by
 apply Metric.complete_of_cauchySeq_tendsto
 intro f h
 obtain ⟨a,ha⟩:=converges_of_nonneg
  (lipschitzWith_posPart.uniformContinuous.comp_cauchySeq h) fun _ => posPart_nonneg _
 obtain ⟨b,hb⟩:=converges_of_nonneg
  (lipschitzWith_negPart.uniformContinuous.comp_cauchySeq h) fun _ => negPart_nonneg _
 exact ⟨a-b,(ha.sub hb).congr fun _ => posPart_sub_negPart _⟩
section General
variable {G:Type*} [Lattice G] [AddCommGroup G] [IsOrderedAddMonoid G]
variable {a b c:G}
omit [IsOrderedAddMonoid G] in
lemma apart_symm (h:a⊓b=0):b⊓a=0:=(inf_comm ..).trans h
lemma apart_add (h:a⊓c=0) (k:b⊓c=0):(a+b)⊓c=0:=by
 have ha:0≤a:=h ▸ inf_le_left
 have hb:0≤b:=k ▸ inf_le_left
 have hc:0≤c:=h ▸ inf_le_right
 apply le_antisymm _ (le_inf (add_nonneg ha hb) hc)
 have u:(a+b)⊓c≤a:=by
  calc
   _≤(a+b)⊓(a+c):=inf_le_inf_left _ (le_add_of_nonneg_left ha)
   _=a:=by rw [← add_inf,k,add_zero]
 exact (le_inf u inf_le_right).trans_eq h
lemma apart_nsmul (h:a⊓b=0) (n:ℕ):n•a⊓b=0:=by
 induction n with
 | zero => rw [zero_smul,inf_eq_left.mpr (h ▸ inf_le_right)]
 | succ n ih => rw [succ_nsmul]; exact apart_add ih h
lemma pos_nsmul (a:G) (n:ℕ):(n•a)⁺ = n•a⁺ := by
 have h:n•a⁺ ⊓ n•a⁻=0:=
  apart_nsmul (apart_symm (apart_nsmul (apart_symm (posPart_inf_negPart_eq_zero _)) n)) n
 rw [posPart_def (n•a),sup_comm]
 simpa only [sub_inf,sub_self, ← smul_sub,posPart_sub_negPart,sub_zero] using
  congrArg (fun t => n•a⁺ - t) h
lemma abs_nsmul (a:G) (n:ℕ) : |n•a| = n • |a| := by
 rw [← posPart_add_negPart, ← posPart_neg, ← smul_neg,pos_nsmul,
  pos_nsmul,posPart_neg, ← smul_add,posPart_add_negPart]
lemma sup_nsmul (a b:G) (n:ℕ):(n•a⊔n•b)=n•(a⊔b):=by
 rw [← sub_left_inj (a:=n•b)]
 rw [sup_sub,sub_self, ← smul_sub, ← smul_sub,sup_sub,sub_self]
 exact pos_nsmul _ n
end General
lemma norm_nat (x:Flux A) (n:ℕ) : ‖n•x‖ = (n:ℝ) * ‖x‖ := by
 rw [norm_eq,abs_nsmul,map_nsmul,norm_eq,nsmul_eq_mul]
lemma n_cancel {n:ℕ} (hn:0<n) (h:n•x=n•y):x=y:=by
 rw [← sub_eq_zero, ← norm_eq_zero]
 apply (mul_eq_zero.mp ?_).resolve_left (Nat.cast_pos.mpr hn).ne'
 rw [← norm_nat,smul_sub,h,sub_self]; simp
end Flux
def Ray (A:Arith.{u}):={f:ℝ →+ Flux A // Continuous f}
namespace Ray
def fn (x:Ray A):ℝ →+ Flux A:=x.1
lemma continuous (x:Ray A):Continuous (fn x):=x.2
def focus (x:Ray A):Flux A:=fn x 1
variable {x y:Ray A}
private lemma rat_rel (q:ℚ):(q.den:ℝ)*(q:ℝ)=q.num:=by
 exact_mod_cast q.den_mul_eq_num
lemma of_homogeneous (f:ℝ → Flux A) (hc:Continuous f)
  (hn : ∀ (n:ℕ) t,f (n•t)=n•f t)
  (ho : ∀ t,f (-t) = -f t):
  ∃ x:Ray A, ∀ t,fn x t=f t:=by
 have hz:f 0=0:=by simpa using hn 0 0
 refine ⟨⟨⟨⟨f,hz⟩,?_⟩,hc⟩,fun _ => rfl⟩
 change ∀ a b,f (a+b)=f a+f b
 intro a b
 rcases eq_or_ne a 0 with rfl|ha
 · rw [zero_add,hz,zero_add]
 rw [show b=b/a*a from (div_mul_cancel₀ b ha).symm]
 generalize b/a=q
 induction q using (Rat.denseRange_cast (𝕜:=ℝ)).induction_on with
 | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
 | ih q =>
   have hi (z:ℤ):f (z•a)=z•f a:=by
    cases z with
    | ofNat n => exact hn n a
    | negSucc n => rw [negSucc_zsmul,negSucc_zsmul,ho,hn]
   apply Flux.n_cancel q.den_pos
   rw [smul_add, ← hn, ← hn q.den ((q:ℝ)*a),smul_add,
    show q.den•((q:ℝ)*a)=q.num•a by
     rw [nsmul_eq_mul, ← mul_assoc,rat_rel,zsmul_eq_mul]]
   rw [← natCast_zsmul a, ← add_smul,hi,hi,add_smul,natCast_zsmul]
lemma of_half (f:ℝ → Flux A)
  (hc:Continuous (fun t => f t⁺))
  (hn : ∀ (n:ℕ) {t:ℝ},0≤t → f (n•t)=n•f t):
  ∃ x:Ray A, ∀ t,0≤t → fn x t=f t:=by
 have hz:f 0=0:=by simpa using hn 0 (le_refl 0)
 obtain ⟨x,hx⟩:=of_homogeneous (fun t => f t⁺ - f (-t)⁺)
  (hc.sub (hc.comp continuous_neg))
  (fun n t => by rw [Flux.pos_nsmul, ← smul_neg,Flux.pos_nsmul,hn n (posPart_nonneg _),
   hn n (posPart_nonneg _),smul_sub])
  (fun _ => by rw [neg_sub,neg_neg])
 exact ⟨x,fun t ht => by rw [hx,posPart_eq_self.mpr ht,posPart_eq_zero.mpr (neg_nonpos.mpr ht),
  hz,sub_zero]⟩
def continuousSubgroup (A:Arith.{u}):AddSubgroup (ℝ →+ Flux A) :=
 { carrier:={f | Continuous f}
 , zero_mem':=continuous_const
 , add_mem':=fun h k => Continuous.add h k
 , neg_mem':=fun h => Continuous.neg h }
instance:AddCommGroup (Ray A):=inferInstanceAs (AddCommGroup (continuousSubgroup A))
def observe (t:ℝ):Ray A →+ Flux A where
 toFun x:=fn x t
 map_zero':=rfl
 map_add' _ _:=rfl
lemma norm_int (z:ℤ) (x:Flux A) : ‖z•x‖ = |(z:ℝ)| * ‖x‖ := by
 rcases z with n | n
 · simpa using Flux.norm_nat x n
 · rw [negSucc_zsmul,norm_neg,Flux.norm_nat,Int.cast_negSucc,abs_neg]
   push_cast
   rw [abs_of_pos (by positivity)]
lemma norm_observe (t:ℝ) (x:Ray A) : ‖observe t x‖ = |t| * ‖observe 1 x‖ := by
 change ‖fn x t‖ = |t| * ‖fn x 1‖
 induction t using (Rat.denseRange_cast (𝕜:=ℝ)).induction_on with
 | hp => exact isClosed_eq (continuous x).norm (by fun_prop)
 | ih q =>
   have p:0<(q.den:ℝ):=Nat.cast_pos.mpr q.den_pos
   apply mul_left_cancel₀ p.ne'
   rw [← Flux.norm_nat, ← map_nsmul,nsmul_eq_mul,rat_rel,
    ← mul_assoc, ← abs_of_pos p, ← abs_mul,rat_rel,
    show (q.num:ℝ)=q.num•(1:ℝ) from (zsmul_one _).symm,map_zsmul,
    norm_int,zsmul_one]
lemma focus_inj:Function.Injective (focus (A:=A)):=by
 intro x y h
 change observe 1 x=observe 1 y at h
 apply Subtype.ext
 ext t
 change observe t x=observe t y
 rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero,norm_observe,map_sub,h]
 simp
instance:NormedAddCommGroup (Ray A):=
 .induced _ _ (observe 1) focus_inj
instance:PartialOrder (Ray A) := .lift focus focus_inj
lemma le_def:x≤y ↔ focus x≤focus y := .rfl
@[simp] lemma focus_zero:focus (0:Ray A)=0:=rfl
@[simp] lemma focus_add (x y:Ray A):focus (x+y)=focus x+focus y:=rfl
@[simp] lemma focus_neg (x:Ray A):focus (-x) = -focus x:=rfl
lemma hasSup (x y:Ray A):
  ∃ z:Ray A, ∀ t:ℝ,0≤t → fn z t=fn x t⊔fn y t:=
 of_half (fun t => fn x t⊔fn y t) (((continuous x).sup (continuous y)).comp (show Continuous (fun t:ℝ => t⁺) by fun_prop)) fun _ _ _ => by rw [map_nsmul,map_nsmul,Flux.sup_nsmul]
instance:Max (Ray A):=⟨fun x y => (hasSup x y).choose⟩
instance:Min (Ray A):=⟨fun x y => -(-x ⊔ -y)⟩
lemma fn_sup (x y:Ray A) {t:ℝ} (ht:0≤t):
  fn (x⊔y) t=fn x t⊔fn y t:=(hasSup x y).choose_spec t ht
@[simp] lemma focus_sup (x y:Ray A):focus (x⊔y)=focus x⊔focus y:=
 fn_sup _ _ zero_le_one
@[simp] lemma focus_inf (x y:Ray A):focus (x⊓y)=focus x⊓focus y:=by
 change focus (-(-x ⊔ -y))=_
 rw [focus_neg,focus_sup,focus_neg,focus_neg,neg_sup,neg_neg,neg_neg]
instance:DistribLattice (Ray A):=
 focus_inj.distribLattice _ .rfl .rfl focus_sup focus_inf
instance:IsOrderedAddMonoid (Ray A) :=
 { add_le_add_left _ _ h _:=le_def.mpr (add_le_add (le_def.mp h) le_rfl) }
lemma norm_eq (x:Ray A) : ‖x‖ = ‖focus x‖ := rfl
@[simp] lemma focus_abs (x:Ray A):focus |x| = |focus x| := by
 rw [abs,focus_sup,focus_neg]; rfl
instance:HasSolidNorm (Ray A) where
 solid _ _ h:=by
  rw [le_def,focus_abs,focus_abs] at h
  rw [norm_eq,norm_eq]
  exact HasSolidNorm.solid h
instance:SMul ℝ (Ray A) where
 smul a x:=
  ⟨(fn x).comp ⟨⟨(· * a),zero_mul _⟩,fun _ _ => add_mul ..⟩,
   (continuous x).comp (continuous_id.mul continuous_const)⟩
lemma fn_smul (a:ℝ) (x:Ray A) (t:ℝ):
  fn (a•x) t=fn x (t*a):=rfl
lemma focus_smul (a:ℝ) (x:Ray A):focus (a•x)=fn x a:=by
 rw [focus,fn_smul,one_mul]
instance:NormedSpace ℝ (Ray A) :=
 { one_smul x:=focus_inj (focus_smul 1 x)
 , mul_smul a b x:=focus_inj (by rw [focus_smul,focus_smul,fn_smul])
 , smul_zero a:=focus_inj (focus_smul a 0)
 , smul_add _ _ _:=focus_inj (by rw [focus_smul,focus_add,focus_smul,focus_smul]; rfl)
 , add_smul _ _ _:=focus_inj (by rw [focus_smul,focus_add,focus_smul,focus_smul,map_add])
 , zero_smul _:=focus_inj (by rw [focus_smul,map_zero,focus_zero])
 , norm_smul_le a x:=by
    rw [norm_eq,focus_smul]
    exact (norm_observe a x).le }
instance:PosSMulMono ℝ (Ray A) where
 smul_le_smul_of_nonneg_left a ha x y h:=by
  rw [le_def,focus_smul,focus_smul, ← sup_eq_right, ← fn_sup _ _ ha,
   sup_eq_right.mpr h]
lemma isometry_focus:Isometry (focus (A:=A)):=fun _ _ => rfl
instance:CompleteSpace (Ray A):=by
 apply Metric.complete_of_cauchySeq_tendsto
 intro u hu
 have hc (t:ℝ):CauchySeq fun i => fn (u i) t:=by
  have h:=isometry_focus.uniformContinuous.comp_cauchySeq
   ((lipschitzWith_smul t).uniformContinuous.comp_cauchySeq hu)
  simpa only [Function.comp_def,focus_smul] using h
 choose f hf using (fun t => cauchySeq_tendsto_of_complete (hc t))
 have hz:f 0=0:=tendsto_nhds_unique (hf 0) (by simp)
 have ha (s t):f (s+t)=f s+f t:=
  tendsto_nhds_unique (hf _) (((hf s).add (hf t)).congr fun _ => (map_add ..).symm)
 let g:ℝ →+ Flux A:=⟨⟨f,hz⟩,ha⟩
 have hn (t) : ‖g t‖ = |t| * ‖g 1‖ :=
  tendsto_nhds_unique (hf t).norm
   (((hf 1).norm.const_mul _).congr fun _ => (norm_observe ..).symm)
 have hl:LipschitzWith (nnnorm (g 1)) g:=LipschitzWith.of_dist_le_mul fun s t => by
  rw [dist_eq_norm, ← map_sub,hn,Real.dist_eq,mul_comm]
  exact le_rfl
 exact ⟨⟨g,hl.continuous⟩,isometry_focus.tendsto_nhds_iff.mpr (hf 1)⟩
instance:CostSpace (Ray A) where
 total:=(Flux.charge.comp (observe 1)).toRealLinearMap (by
  have h:LipschitzWith 1 (Flux.charge.comp (observe 1):Ray A →+ ℝ):=
   LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [Real.dist_eq, ← map_sub,NNReal.coe_one,one_mul,dist_eq_norm,norm_eq]
    exact Flux.abs_charge_le _
  exact h.continuous)
 norm_eq h:=Flux.norm_nonneg_eq (le_def.mp h)
lemma cost_def (x:Ray A):cost x=Flux.charge (focus x):=rfl
end Ray
end Realm
end CurveBSD.BSD.P2.Wild
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
namespace Ray
open Flux (embed)
variable {s t:Ray A}
def step (s:Ray A):Stride A:=
 (Flux.nonneg_present (posPart_nonneg s.focus)).choose
lemma embed_step (s:Ray A):embed s.step=s.focus⁺ :=
 (Flux.nonneg_present (posPart_nonneg _)).choose_spec.symm
lemma embed_step_of_nonneg (hs : 0 ≤ s) : embed s.step = s.focus :=
 (embed_step s).trans (posPart_eq_self.mpr (le_def.mp hs))
lemma step_charge (hs : 0 ≤ s) : s.step.charge = cost s := by
 rw [← Flux.charge_embed,embed_step_of_nonneg hs,cost_def]
lemma step_mono:Monotone (step (A:=A)):=by
 intro s t h
 rw [← Flux.embed_le,embed_step,embed_step]
 exact sup_le_sup (le_def.mp h) le_rfl
lemma step_le_iff (ht:0≤t):s.step≤t.step ↔ s≤t:=by
 rw [← Flux.embed_le,embed_step,embed_step_of_nonneg ht,posPart_def,sup_le_iff,
  and_iff_left (show 0≤t.focus from le_def.mp ht),le_def]
@[simp] lemma step_zero:(0:Ray A).step=0:=
 Flux.embed_inj (by simp [embed_step])
lemma step_add (hs : 0 ≤ s) (ht : 0 ≤ t) : (s+t).step = s.step + t.step := by
 apply Flux.embed_inj
 rw [embed_step_of_nonneg (add_nonneg hs ht),focus_add,map_add,
  embed_step_of_nonneg hs,embed_step_of_nonneg ht]
lemma step_sup (s t:Ray A):(s⊔t).step=s.step⊔t.step:=by
 apply Flux.embed_inj
 simp only [Flux.embed_sup,embed_step,focus_sup,posPart_def]
 rw [sup_sup_sup_comm s.focus 0,sup_idem]
lemma step_inf (s t:Ray A):(s⊓t).step=s.step⊓t.step:=by
 apply Flux.embed_inj
 simp only [Flux.embed_inf,embed_step,focus_inf,posPart_def]
 rw [sup_inf_right]
lemma gap_step (s t:Ray A):
  gap s.step.sub t.step.sub≤dist s t:=
 (Flux.gle_embed _ _).le.trans (by
  rw [embed_step,embed_step, ← isometry_focus.dist_eq s t]
  simpa using lipschitzWith_posPart.dist_le_mul s.focus t.focus)
lemma realize (f:ℝ → Stride A) (c:ℝ)
  (hm : ∀ ⦃x y⦄,0≤x → x≤y → f x≤f y)
  (hc : ∀ x,0≤x → (f x).charge=x*c)
  (hn : ∀ (n:ℕ) ⦃x⦄,0≤x → f (n•x)=n•f x):
  ∃ s : Ray A, 0 ≤ s ∧ cost s = c ∧ ∀ x : ℝ, 0 ≤ x → (x • s).step = f x := by
 have pc:=(f 1).charge_nonneg
 rw [hc _ zero_le_one,one_mul] at pc
 have hl:LipschitzWith ⟨c,pc⟩ (fun t => embed (f t⁺)):=by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change _≤c*_
  wlog h:y≤x generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this _ _ (le_of_not_ge h)
  have he:y⁺ ≤ x⁺ := sup_le_sup h le_rfl
  have he':=Flux.embed_le.mpr (hm (posPart_nonneg _) he)
  rw [dist_eq_norm,Flux.norm_nonneg_eq (sub_nonneg.mpr he'),map_sub,
   Flux.charge_embed,Flux.charge_embed,hc _ (posPart_nonneg _),
   hc _ (posPart_nonneg _), ← sub_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ pc
  rw [← abs_of_nonneg (sub_nonneg.mpr he), ← Real.dist_eq]
  simpa using lipschitzWith_posPart.dist_le_mul x y
 obtain ⟨s,hs⟩:=of_half (fun t => embed (f t)) hl.continuous
  (fun n _ hx => by rw [hn n hx,map_nsmul])
 have p : 0 ≤ s := by
  rw [le_def,focus_zero,focus,hs _ zero_le_one]
  exact Flux.embed_nonneg _
 refine ⟨s,p, ?_,fun _ hx => Flux.embed_inj ?_⟩
 · rw [cost_def,focus,hs _ zero_le_one,Flux.charge_embed,hc _ zero_le_one,one_mul]
 · rw [embed_step_of_nonneg (smul_nonneg hx p),focus_smul,hs _ hx]
end Ray
section Action
variable [Bundle X] {a b c:Realm X}
def Closed (a:Realm X) := ∀ s,act s a=a⊓act s ⊤
lemma closed_orig {p:Subobject X} (hp:Saturated p):Closed (orig p):=act_sat hp
lemma Closed.inf_act (ha:Closed a) (s:Stride A) (b:Realm X):
  a⊓act s b=act s (a⊓b):=by
 rw [act_inf,ha,inf_assoc,inf_eq_right.mpr (act_mono s le_top)]
lemma Closed.inf_act_of_le (ha:Closed a) (s:Stride A) (h:a≤b):
  a⊓act s b=act s a:=by rw [ha.inf_act,inf_eq_left.mpr h]
lemma gle_stride (s t:Stride A) (a:Realm X):
  GLE (act s a) (act t a) (wt a*gap s.sub t.sub):=by
 constructor
 · rw [← inf_act,wt_act,wt_act]
 · rw [gap, ← inf_act,valn_act,valn_act,gap, ← Stride.sub_inf,
    Stride.charge,Stride.charge]
   exact le_of_eq (by ring)
lemma wt_band (h:a≤b) (s:Stride A):wt (a⊔act s b)=wt b:=
 le_antisymm (wt_mono (sup_le h (act_le ..)))
  ((wt_act s b).symm.trans_le (wt_mono le_sup_right))
lemma Closed.valn_band (ha:Closed a) (h:a≤b) (s:Stride A):
  valn (a⊔act s b)=valn b-(wt b-wt a)*s.charge:=by
 have e:=valn_modular a (act s b)
 rw [ha.inf_act_of_le s h,valn_act,valn_act] at e
 linarith
lemma Closed.band_sup (ha:Closed a) (h:a≤b) (s t:Stride A):
  (a⊔act s b)⊓(a⊔act t b)=a⊔act (s⊔t) b:=by
 symm
 have h₁:a⊔act (s⊔t) b≤(a⊔act s b)⊓(a⊔act t b):=by
  rw [sup_act]
  exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
 apply eq_of_valn h₁ (le_antisymm (wt_mono h₁) _) _
 · rw [wt_band h]
   exact (wt_mono inf_le_left).trans_eq (wt_band h _)
 · have e:=valn_modular (a⊔act s b) (a⊔act t b)
   rw [sup_sup_sup_comm,sup_idem, ← Realm.inf_act,ha.valn_band h,
    ha.valn_band h,ha.valn_band h] at e
   rw [ha.valn_band h]
   apply le_of_eq
   linarith only [e,congrArg ((wt b-wt a) * ·) (Stride.charge_modular s t)]
lemma Closed.act_le_band (ha:Closed a) (h:a≤b) (p:wt a<wt b) (s t:Stride A):
  act s b ≤ a ⊔ act t b ↔ t ≤ s := by
 refine ⟨fun k => ?_,fun le => (act_anti b le).trans le_sup_right⟩
 have e:a⊔act (s⊔t) b=a⊔act s b:=by
  rw [← ha.band_sup h,inf_eq_left.mpr (sup_le le_sup_left k)]
 have ee:=congrArg valn e
 rw [ha.valn_band h,ha.valn_band h,sub_right_inj] at ee
 have eq:=Stride.eq_of_charge le_sup_left
  (mul_left_cancel₀ (sub_pos.mpr p).ne' ee).le
 exact sup_eq_left.mp eq.symm
variable {s t:Ray A}
def slide (s:Ray A) (a:Realm X):=act s.step a
lemma slide_mono (s:Ray A):Monotone (slide (X:=X) s):=act_mono _
lemma slide_anti (a : Realm X) (h : s ≤ t) : slide t a ≤ slide s a :=
 act_anti a (Ray.step_mono h)
lemma slide_le (s:Ray A) (a:Realm X):slide s a≤a:=act_le ..
lemma slide_zero (a:Realm X):slide 0 a=a:=by rw [slide,Ray.step_zero,act_zero]
lemma slide_sup (s:Ray A) (a b:Realm X):
  slide s (a⊔b)=slide s a⊔slide s b:=act_sup ..
lemma slide_inf (s:Ray A) (a b:Realm X):
  slide s (a⊓b)=slide s a⊓slide s b:=act_inf ..
lemma add_slide (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Realm X) :
  slide (s+t) a=slide s (slide t a):=by
 rw [slide,add_comm,Ray.step_add ht hs,add_act]
 rfl
lemma inf_slide (s t:Ray A) (a:Realm X):
  slide (s⊓t) a=slide s a⊔slide t a:=by rw [slide,Ray.step_inf,inf_act]; rfl
@[simp] lemma slide_le_slide (s : Ray A) : slide s a ≤ slide s b ↔ a ≤ b := act_le_act _
@[simp] lemma wt_slide (s:Ray A) (a:Realm X):wt (slide s a)=wt a:=wt_act ..
lemma valn_slide (hs : 0 ≤ s) (a : Realm X) :
  valn (slide s a)=valn a-wt a*cost s:=by
 rw [slide,valn_act,Ray.step_charge hs]
lemma gle_slide (s:Ray A) {r:ℝ}:GLE (slide s a) (slide s b) r ↔ GLE a b r:=gle_act _
lemma GLE.slide {r:ℝ} (h:GLE a b r) (s:Ray A):
  GLE (slide s a) (slide s b) r:=(gle_slide s).mpr h
lemma gle_slide_dist (s t:Ray A) (a:Realm X):
  GLE (slide s a) (slide t a) (wt a*dist s t):=
 (gle_stride ..).weaken (mul_le_mul_of_nonneg_left (Ray.gap_step ..) (wt_nonneg a))
lemma Closed.inf_slide_of_le (ha:Closed a) (s:Ray A) (h:a≤b):
  a⊓slide s b=slide s a:=ha.inf_act_of_le _ h
lemma Closed.slide_le_band (ha : Closed a) (h : a ≤ b) (p : wt a < wt b) (hs : 0 ≤ s) :
  slide s b ≤ a ⊔ slide t b ↔ t ≤ s :=
 (ha.act_le_band h p ..).trans (Ray.step_le_iff hs)
omit [Bundle X] in
lemma le_of_gap_lim {ι:Type*} {l:Filter ι} [l.NeBot] {r:ι → ℝ}
  (hr:Tendsto r l (𝓝 0)) (h : ∀ᶠ i in l,GLE a b (r i)):a≤b:=by
 refine le_of_gle fun ε he => ?_
 obtain ⟨_,h₁,h₂⟩:=(h.and (hr.eventually (ge_mem_nhds he))).exists
 exact h₁.weaken h₂
variable {ι:Type*} {l:Filter ι} [l.NeBot] {f:ι → Ray A}
lemma slide_le_of_lim (hf:Tendsto f l (𝓝 s))
  (h : ∀ᶠ i in l,slide (f i) a≤b):
  slide s a≤b:=by
 apply le_of_gap_lim (r:=fun i => wt a*dist s (f i)) (l:=l)
 · simpa using ((tendsto_const_nhds (x:=s)).dist hf).const_mul (wt a)
 · exact h.mono fun _ hi => (gle_slide_dist ..).mono le_rfl hi
lemma le_band_of_lim (hf:Tendsto f l (𝓝 s))
  (h : ∀ᶠ i in l,a≤b⊔slide (f i) c):
  a≤b⊔slide s c:=by
 apply le_of_gap_lim (r:=fun i => wt c*dist (f i) s) (l:=l)
 · simpa using (hf.dist (tendsto_const_nhds (x:=s))).const_mul (wt c)
 · exact h.mono fun _ hi => ((gle_slide_dist ..).sup_left b).mono hi le_rfl
variable {g:ι → Stride A} {u:Stride A}
end Action
end Realm
end CurveBSD.BSD.P2.Wild
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
structure Reader (A:Arith.{u}) where
 B:A.C
 bundled:Bundle B
 p:Subobject B
 q:Subobject B
 sat:Saturated p
 full:liftCut (p⊔q)=⊤
 pos : vol p < P2.H.mass B
namespace Reader
noncomputable instance projection1777L37p1:BsdAux.TypeOf (@bundled) := @bundled
variable (r:Reader A)
def volm:ℝ:=P2.H.mass r.B-vol r.p
def price:ℝ:=(deg r.B-subdeg (r.p⊔r.q))/r.volm
lemma volm_pos:0<r.volm:=sub_pos.mpr r.pos
lemma volm_eq:r.volm=P2.H.mass r.p.quot:=by
 exact (mass_quot r.p).symm
abbrev env:Env A := @Env.mk A r.p.quot r.sat (r.volm_pos.trans_eq r.volm_eq)
def sample:Alter r.env:=r.q.push r.p.proj
def reading:Cell (𝟙_ A.C) r.env:=Cell.front r.sample
lemma push_top:Subobject.push r.p.proj ⊤=⊤:=by
 rw [Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
lemma own:r.p.push r.p.proj=⊥:=by
 rw [← le_bot_iff,Subobject.push_le_iff_le_pull,Subobject.pull_proj_bot]
lemma push_pq:(r.p⊔r.q).push r.p.proj=r.sample:=by
 rw [Subobject.push_sup,r.own,bot_sup_eq]; rfl
lemma sample_full:vol r.sample=P2.H.mass r.env.obj:=by
 rw [vol, ← size_liftCut, ← r.push_pq,liftCut_push,r.full,pushCut_top_of_epi,size_top]
 rfl
lemma μ_reading:Cell.μ r.reading=1:=(Cell.μ_front_one _).mpr r.sample_full
lemma δ_reading:Cell.δ r.reading = - r.price:=by
 have e:=dgap_proj_sup ⊤ r.q r.p
 rw [r.push_top,sup_comm,dgap,dgap,top_sup_eq,top_sup_eq,subdeg_top,subdeg_top] at e
 rw [reading,Cell.δ_front _ r.μ_reading,price, ← e, ← neg_div,neg_sub,r.volm_eq]
 rfl
def Deep (a p q:Subobject X):Prop:=
 (Subobject.tensor a r.q)≤((Subobject.tensor p ⊤))⊔((Subobject.tensor q ⊤))⊔((Subobject.tensor a r.p))
def Shallow (p q:Subobject X):Prop:=
 (Subobject.tensor (⊤:Subobject r.B) q)≤((Subobject.tensor r.p ⊤))⊔((Subobject.tensor r.q ⊤))⊔((Subobject.tensor ⊤ p))
variable {r} {a p q:Subobject X}
lemma Deep.sample (h:r.Deep a p q):
  (Subobject.tensor a r.sample)≤((Subobject.tensor p ⊤))⊔((Subobject.tensor q ⊤)):=by
 have e:=Subobject.push_mono (X ◁ r.p.proj) h
 simp only [Subobject.push_sup,Subobject.push_tensor_whiskerLeft,r.push_top,
  r.own,Subobject.tensor_bot,sup_bot_eq] at e
 exact e
lemma Shallow.sample (h:r.Shallow p q):
  (Subobject.tensor q (⊤:Alter r.env))≤((Subobject.tensor p ⊤))⊔((Subobject.tensor ⊤ r.sample)):=by
 have e:=Subobject.push_mono (r.p.proj ▷ X) h
 simp only [Subobject.push_sup,Subobject.push_tensor_whiskerRight,r.push_top,
  r.own,Subobject.bot_tensor,bot_sup_eq] at e
 have e':=Subobject.push_mono (β_ _ _).hom e
 simp only [Subobject.push_sup,Subobject.push_tensor_braiding] at e'
 rw [sup_comm]
 exact e'
lemma Deep.xle {s:Reader A} (h:r.Deep ⊤ s.p s.q):
  XLE r.reading s.reading 0:=by
 have e:=Subobject.push_mono (s.p.proj ▷ r.env.obj) h.sample
 simp only [Subobject.push_sup,Subobject.push_tensor_whiskerRight,s.push_top,
  s.own,Subobject.bot_tensor,bot_sup_eq] at e
 have e':=Subobject.push_mono (β_ _ _).hom e
 simp only [Subobject.push_tensor_braiding] at e'
 rw [reading,reading,xle_front,zero_mul,gapLE_zero_iff]
 exact e'
lemma Deep.xle_rev {s:Reader A} (h:r.Deep ⊤ s.p s.q):
  XLE s.reading r.reading (r.price-s.price):=by
 have e:=h.xle
 rw [XLE,ILE,zero_mul,gapLE_zero_iff] at e
 rw [Realm.xle_rev,ile_iff,sup_eq_left.mpr e]
 simp [Cell.μ_upR,Cell.μ_upL,Cell.δ_upR,Cell.δ_upL,μ_reading,δ_reading]
def Follows (u:ℕ → Reader A) (s:Stride A):Prop:=
 SRep s (fun i => (u i).sample)
variable {u:ℕ → Reader A} {s:Stride A}
lemma Follows.charge (hf:Follows u s) {c:ℝ}
  (hp:Tendsto (fun i => (u i).price) atTop (𝓝 c)):s.charge=c:=by
 have e:Rep s.sub (fun i => (u i).reading):=hf
 apply tendsto_nhds_unique _ hp
 simpa [δ_reading,Stride.charge] using e.tendsto_valn.neg
lemma Follows.upper [Bundle X] (hf:Follows u s)
  (h : ∀ᶠ i in atTop,(u i).Deep a p q):
  act s (orig a)≤orig p⊔orig q:=by
 rw [(SRep.act_orig hf a).le_iff_internal
  ((rep_orig p _).sup (rep_orig q _))]
 intro ε he
 exact h.mono fun _ hi => (ILE.of_le hi.sample).weaken he.le
lemma Follows.lower [Bundle X] (hf:Follows u s)
  (h : ∀ᶠ i in atTop,(u i).Shallow p q):
  orig q≤orig p⊔act s ⊤:=by
 rw [← orig_top,(rep_orig q _).le_iff_internal
  ((rep_orig p _).sup (SRep.act_orig hf ⊤))]
 intro ε he
 exact h.mono fun _ hi => (ILE.of_le hi.sample).weaken he.le
end Reader
variable [Bundle X] [Bundle Y] {p q:Subobject X} {s:Stride A}
open Cell
lemma push_act_le (f:X ⟶ Y) (h:act s (orig p)≤orig q):
  act s (orig (p.push f))≤orig (q.push f):=by
 obtain ⟨E,_,he⟩:=s.exists_srep
 rw [(he.act_orig _).le_iff_internal (rep_orig ..)] at h ⊢
 intro ε he
 filter_upwards [h ε he] with i hi
 have m:=hi.gapLE.push (f ▷ (E i).obj)
 simpa only [ILE,base,box,Subobject.push_tensor_whiskerRight] using m
private lemma smallerGap (Y:A.C) {ε:ℝ} (he:0<ε) : ∃ η>0,P2.H.mass Y*η≤ε:=by
 have h : 0 < P2.H.mass Y + 1 := by linarith [mass_nonneg Y]
 refine ⟨ε/(P2.H.mass Y+1),div_pos he h, ?_⟩
 rw [← mul_div_assoc,div_le_iff₀ h]
 linarith
lemma prepend_act_le (Y:A.C) [Bundle Y] (h:act s (orig p)≤orig q):
  act s (orig ((Subobject.tensor (⊤:Subobject Y) p)))≤orig ((Subobject.tensor ⊤ q)):=by
 obtain ⟨E,_,he⟩:=s.exists_srep
 rw [(he.act_orig _).le_iff_internal (rep_orig ..)] at h ⊢
 intro ε he
 obtain ⟨η,hη,hle⟩:=smallerGap Y he
 filter_upwards [h η hη] with i hi
 rw [ILE, ← gapLE_push_mono_iff (α_ _ _ _).hom]
 simp only [base,box,Subobject.push_tensor_associator]
 refine (hi.gapLE.top_tensor Y).weaken ?_
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right hle (mass_nonneg _)
lemma append_act_le (Y:A.C) [Bundle Y] (h:act s (orig p)≤orig q):
  act s (orig ((Subobject.tensor p (⊤:Subobject Y))))≤orig ((Subobject.tensor q ⊤)):=by
 simpa only [Subobject.push_tensor_braiding] using
  push_act_le (β_ Y X).hom (prepend_act_le Y h)
lemma prepend_le_act (Y:A.C) [Bundle Y] (h:orig q≤orig p⊔act s ⊤):
  orig ((Subobject.tensor (⊤:Subobject Y) q))≤orig ((Subobject.tensor ⊤ p))⊔act s ⊤:=by
 obtain ⟨E,_,he⟩:=s.exists_srep
 rw [← orig_top,
  (rep_orig ..).le_iff_internal ((rep_orig ..).sup (he.act_orig _))] at h
 rw [← orig_top, ← Subobject.tensor_top_top,
  (rep_orig ..).le_iff_internal ((rep_orig ..).sup (he.act_orig _))]
 intro ε he
 obtain ⟨η,hη,hle⟩:=smallerGap Y he
 filter_upwards [h η hη] with i hi
 rw [ILE, ← gapLE_push_mono_iff (α_ _ _ _).hom,Subobject.push_sup]
 simp only [base,box,Subobject.push_tensor_associator, ← Subobject.tensor_sup]
 refine (hi.gapLE.top_tensor Y).weaken ?_
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right hle (mass_nonneg _)
namespace Reader
private lemma cross_of_deep (r:Reader A) {E:ℕ → Env A} {d : ∀ i,Alter (E i)}
  (hs:SRep s d) (h:act s ⊤≤orig r.p⊔orig r.q) {ε:ℝ} (he:0<ε):
  ∀ᶠ i in atTop,XLE (front (d i)) r.reading ε:=by
 rw [← orig_top, ← orig_sup] at h
 have:Bundle r.env.obj:=r.sat
 have k:act s (orig ⊤)≤orig r.sample:=by
  rw [← r.push_top, ← r.push_pq]
  exact push_act_le _ h
 rw [(hs.act_orig ⊤).le_iff_internal (rep_orig ..)] at k
 filter_upwards [k _ (mul_pos he r.env.pos)] with i hi
 have p:=hi.gapLE.push (β_ _ _).hom
 simp only [base,box,Subobject.push_tensor_braiding] at p
 rw [reading,xle_front,mul_comm (P2.H.mass (E i).obj), ← mul_assoc]
 exact p
lemma Follows.detect {t:Stride A} {r:ℕ → Reader A}
  (h:Follows r t) (cov : ∀ᶠ i in atTop,act s ⊤≤orig (r i).p⊔orig (r i).q):
  t ≤ s := by
 have rep:Rep t.sub (fun i => (r i).reading):=h
 obtain ⟨E,d,hs⟩:=s.exists_srep
 rw [Stride.le_def,hs.rep.le_iff rep]
 intro ε he
 obtain ⟨n,hn⟩:=stable_iff.mp hs.rep.stable _ (half_pos he)
 filter_upwards [eventually_ge_atTop n,cov] with i hi ci
 obtain ⟨j,hj,le⟩:=((eventually_ge_atTop n).and
  ((r i).cross_of_deep hs ci (half_pos he))).exists
 simpa using (hn i hi j hj).trans le
end Reader
end Realm
end CurveBSD.BSD.P2.Wild
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
def plain (d:Depth A):Stride A:=⟨orig d.sub,by rw [wt_orig]; exact d.mass_obj⟩
lemma plain_sub (d:Depth A):(plain d).sub=orig d.sub:=rfl
lemma plain_zero:plain (0:Depth A)=0:=rfl
lemma plain_charge (d:Depth A):(plain d).charge=d.cost:=by
 rw [Stride.charge,plain_sub,valn_orig]; rfl
lemma plain_base (d:Depth A) (p:Subobject X):
  Cell.base (d.onSub p) (Env.unit A)=Cell.box p d.sub:=by
 change (Subobject.tensor (d.onSub p) ((⊤:Subobject (𝟙_ A.C))))=_
 apply Subobject.push_injective (ρ_ X).hom
 rw [Subobject.push_tensor_top_rightUnitor,Cell.box,Subobject.tensor_via_right,
  ← Subobject.push_comp,Depth.onSub_eq_push_fmap]
 rfl
open CurveBSD.BSD.P2.Wild.Realm.Cell in
lemma srep_plain (d:Depth A):
  SRep (E:=fun _ => Env.unit A) (plain d) (fun _ => d.sub):=by
 change Rep (orig d.sub) _
 apply (rep_orig d.sub (fun _ => Env.unit A)).congr
 intro _
 have e:=plain_base d (⊤:Subobject (𝟙_ A.C))
 rw [Depth.onSub_top,Depth.down_unit] at e
 exact e
lemma act_plain_orig [Bundle X] (d:Depth A) (p:Subobject X):
  act (plain d) (orig p)=orig (d.onSub p):=
 ((srep_plain d).act_orig p).unique ((rep_orig _ _).congr fun _ => plain_base d p)
lemma plain_add (d c:Depth A):
  plain (d+c)=plain d+plain c:=Stride.sub_inj <| by
 rw [Stride.sub_add,plain_sub,plain_sub,act_plain_orig,Depth.add_sub]
namespace Literal
variable (A) [Shifts A] {p q:Pole}
def base (p:Pole):Flux A:=
 Flux.embed (plain (A.depth p.pin))
lemma base_charge (hp:0≤p):
  Flux.charge (base A p)=p.pin.width:=by
 rw [base,Flux.charge_embed,plain_charge,
  A.depth_cost (Pole.pin_nonneg hp) p.isPin_pin]
lemma base_zero:base A 0=0:=by simp [base,plain_zero]
lemma base_add (hp:0≤p) (hq:0≤q):
  base A (p+q)=base A p+base A q:=by
 rw [base,Pole.pin_add,A.depth_add (Pole.pin_nonneg hp) p.isPin_pin
  (Pole.pin_nonneg hq) q.isPin_pin,plain_add,map_add]
 rfl
def raw (p:Pole):Flux A:=base A p⁺ - base A p⁻
lemma raw_of_nonneg (hp:0≤p):raw A p=base A p:=by
 rw [raw,posPart_eq_self.mpr hp,negPart_eq_zero.mpr hp,base_zero,sub_zero]
def pre:Pole →+ Flux A where
 toFun:=raw A
 map_zero':=by rw [raw_of_nonneg A le_rfl,base_zero]
 map_add' p q:=by
  simp only [raw,sub_add_sub_comm]
  rw [sub_eq_sub_iff_add_eq_add, ← base_add A (negPart_nonneg _) (negPart_nonneg _),
   ← base_add A (posPart_nonneg _) (posPart_nonneg _)]
  rw [← base_add A (posPart_nonneg _) (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
   ← base_add A (add_nonneg (posPart_nonneg _) (posPart_nonneg _)) (negPart_nonneg _)]
  apply congrArg
  rw [← sub_eq_sub_iff_add_eq_add, ← sub_add_sub_comm,posPart_sub_negPart,
   posPart_sub_negPart,posPart_sub_negPart]
lemma pre_of_nonneg (hp:0≤p):pre A p=base A p:=raw_of_nonneg A hp
lemma pre_inf_nonneg (hp:0≤p) (hq:0≤q):
  pre A (p⊓q)=pre A p⊓pre A q:=by
 rw [pre_of_nonneg A (le_inf hp hq),pre_of_nonneg A hp,pre_of_nonneg A hq,
  base,base,base,Pole.pin_inf, ← Flux.embed_inf]
 exact congrArg _ (Stride.sub_inj <| by
  rw [Stride.sub_inf,plain_sub,plain_sub,plain_sub,
   A.depth_inf (Pole.pin_nonneg hp) p.isPin_pin (Pole.pin_nonneg hq) q.isPin_pin,
   orig_sup])
lemma pre_inf (p q:Pole):
  pre A (p⊓q)=pre A p⊓pre A q:=by
 let z:=p⊓q
 have e:=pre_inf_nonneg A (p:=p-z) (q:=q-z) (sub_nonneg.mpr inf_le_left)
  (sub_nonneg.mpr inf_le_right)
 rw [← inf_sub,map_sub,map_sub,map_sub, ← inf_sub,sub_left_inj] at e
 exact e
lemma pre_sup (p q:Pole):
  pre A (p⊔q)=pre A p⊔pre A q:=by
 have e:=pre_inf A (-p) (-q)
 rw [← neg_sup,map_neg,map_neg,map_neg, ← neg_sup,neg_inj] at e
 exact e
lemma pre_norm (p:Pole) : ‖pre A p‖ = |p|.pin.width:=by
 rw [Flux.norm_eq,abs, ← map_neg, ← pre_sup]
 rw [show p ⊔ -p = |p| from rfl,pre_of_nonneg A (abs_nonneg _),base_charge A (abs_nonneg _)]
lemma pre_cont (p:Pole):Continuous fun t:ℝ => pre A (t•p):=by
 suffices LipschitzWith (nnnorm (pre A p)) (fun t:ℝ => pre A (t•p)) from this.continuous
 refine LipschitzWith.of_dist_le_mul fun s t => ?_
 have h : |(s-t)•p| = |s-t| • |p| := by
  apply Pole.ext; intro x
  change |(s-t)*p x| = |s-t| * |p x|
  exact abs_mul ..
 rw [dist_eq_norm, ← map_sub, ← sub_smul,pre_norm,h,Pole.pin_smul,
  Pole.width_smul,Real.dist_eq]
 change |s-t| * |p|.pin.width ≤ ‖pre A p‖ * |s-t|
 rw [pre_norm,mul_comm]
def read (p:Pole):Ray A:=
 ⟨⟨⟨fun t => pre A (t•p),by simp⟩,fun _ _ => by dsimp; rw [add_smul,map_add]⟩,pre_cont A p⟩
lemma read_focus (p:Pole):(read A p).focus=pre A p:=
 congrArg (pre A) (one_smul ℝ p)
end Literal
variable (A) [Shifts A]
def paper:Pole →ₗ[ℝ] Ray A where
 toFun:=Literal.read A
 map_add' _ _:=Ray.focus_inj (by simp [Literal.read_focus])
 map_smul' _ _:=Ray.focus_inj (by rw [Ray.focus_smul,Literal.read_focus]; rfl)
lemma paper_focus (p:Pole):(paper A p).focus=Literal.pre A p:=
 Literal.read_focus A p
variable {p:Pole}
lemma paper_inf (p q:Pole):paper A (p⊓q)=paper A p⊓paper A q:=
 Ray.focus_inj (by simp [paper_focus,Literal.pre_inf])
lemma paper_mono:Monotone (paper A):=Monotone.of_map_inf (paper_inf A)
lemma paper_nonneg (h:0≤p):0≤paper A p:=
 (map_zero _).symm.trans_le (paper_mono A h)
lemma paper_cost (h:0≤p) (k:p.IsPin):cost (paper A p)=p.width:=by
 rw [Ray.cost_def,paper_focus,Literal.pre_of_nonneg A h,
  Literal.base_charge A h,k.pin_eq]
lemma paper_step (h:0≤p) (k:p.IsPin):(paper A p).step=plain (A.depth p):=
 Flux.embed_inj (by
  rw [Ray.embed_step_of_nonneg (paper_nonneg A h),paper_focus,
   Literal.pre_of_nonneg A h,Literal.base,k.pin_eq])
variable {A} in
lemma paper_orig [Bundle X] (h:0≤p) (k:p.IsPin) (U:Subobject X):
  slide (paper A p) (orig U)=orig ((A.depth p).onSub U):=by
 rw [slide,paper_step A h k,act_plain_orig]
def coin (F:Level) (w:Place F):Ray A:=
 paper A (Cell.place F w).pole
lemma coin_nonneg (F:Level) (w:Place F):0≤coin A F w:=
 paper_nonneg A (Cell.pole_nonneg _)
lemma cost_coin (F:Level) (w:Place F):cost (coin A F w)=F.mass w:=by
 rw [coin,paper_cost A (Cell.pole_nonneg _) (Cell.isPin_place _ _)]
 simp
variable {F L:Level} {v w:Place F}
lemma coin_inf (h:v≠w):coin A F v⊓coin A F w=0:=by
 classical
 rw [coin,coin, ← paper_inf, ← map_zero (paper A)]
 congr 1
 apply Pole.ext'
 · intro x
   by_cases e:x.res F=v
   · simp [e,h]
   · simp [Cell.place_pole_inl,e]
     split <;> simp
 · simp
lemma coin_below (h:F≤L) (w:Place F):
  coin A F w = ∑ᶠ v∈{v | Level.below h v=w},coin A L v:=by
 classical
 rw [finsum_mem_eq_finite_toFinset_sum _ (Level.finite_below h w)]
 simp only [coin, ← map_sum]
 apply congrArg
 apply Pole.ext'
 · intro x; simp [Pole.sum_apply,Cell.place_pole_inl]
 · simp [Pole.sum_apply]
variable {A} in
lemma coin_slide [Bundle X] (w:Place F) {t:ℝ} (ht:0≤t) (U:Subobject X):
  slide (t•coin A F w) (orig U)=orig ((A.shiftAt F w t).onSub U):=by
 rw [coin, ← map_smul,paper_orig (smul_nonneg ht (Cell.pole_nonneg _))
  ((Cell.isPin_place _ _).smul _),A.depth_place _ _ ht]
lemma sum_coin_le_paper (s:Finset (Place F)) (f:Place F → ℝ)
  (hp:0≤p) (hl:p.AtLevel F) (hf : ∀ w∈s,f w≤p.down F w):
  ∑ w∈s,f w•coin A F w≤paper A p:=by
 classical
 simp only [coin, ← map_smul, ← map_sum]
 apply paper_mono
 intro x
 cases x with
 | inl x =>
   simp [Pole.sum_apply,Cell.place_pole_inl, ← hl.down_res x]
   split
   · exact hf _ ‹_›
   · exact Pole.down_nonneg hp _
 | inr z => simpa [Pole.sum_apply] using hp (.inr z)
end Realm
end CurveBSD.BSD.P2.Wild
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
variable {x y z B L U V K:Realm X}
lemma gle_inf {r:ℝ}:GLE x y r ↔ GLE x (x⊓y) r:=by
 refine ⟨fun h => ?_,fun h => h.mono le_rfl inf_le_right⟩
 simpa using h.inf_left x
lemma gap_eq_inf (x y:Realm X):gap x y=valn x-valn (x⊓y):=by
 rw [gap]; linarith [valn_modular x y]
variable [Bundle X] {s t e:Ray A}
omit [Bundle X] in lemma gle_below (hx:x≤B) (hy:y≤B) (hw:wt y=wt B):GLE x y (gap x y):=
 ⟨le_antisymm ((wt_mono (sup_le hx hy)).trans_eq hw.symm)
  (wt_mono le_sup_right),le_rfl⟩
omit [Bundle X] in
lemma gle_inf_finset {ι:Type*} {S:Finset ι} {Y:ι → Realm X} {r:ι → ℝ}
  (h : ∀ i∈S,GLE x (Y i) (r i)):GLE x (S.inf Y) (∑ i∈S,r i):=by
 classical
 induction S using Finset.induction with
 | empty => simp
 | @insert i S hi ih =>
   rw [Finset.inf_insert,Finset.sum_insert hi]
   simpa using (h i (by simp)).inf (ih (fun j hj => h j (by simp [hj])))
lemma Closed.valn_cover (cl:Closed L) (hL:L≤B) (he:0≤e):
  valn B-valn (L⊔slide e B)=(wt B-wt L)*cost e:=by
 rw [slide,cl.valn_band hL,Ray.step_charge he]; ring
lemma rank (he:0≤e) (hL:L≤B) (cl:Closed L) (hU:U≤B)
  (hv:V≤U) (sh:slide e U≤V)
  {r:ℝ} (leak:GLE (L⊓U) V r):
  valn U-valn V≤(wt B-wt L)*cost e+r:=by
 have y:=leak.le
 rw [gap_eq_inf,inf_assoc,inf_eq_right.mpr hv] at y
 suffices z:valn (L⊔U)-valn (L⊔V)≤(wt B-wt L)*cost e by
  linarith only [z,y,valn_modular L U,valn_modular L V]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right
  (sub_le_sub (wt_mono (sup_le hL hU)) le_rfl) (cost_nonneg he))
 rw [← cl.valn_cover le_sup_left he]
 apply sub_le_sub le_rfl
 have lo:L⊔slide e (L⊔U)≤L⊔V:=by
  rw [slide_sup,← sup_assoc,sup_eq_left.mpr (slide_le ..)]
  exact sup_le_sup le_rfl sh
 exact valn_mono lo ((wt_mono lo).antisymm
  ((wt_mono (sup_le_sup le_rfl hv)).trans_eq (wt_band le_sup_left _).symm))
lemma kernel_cost (he:0≤e) (hL:L≤B) (hU:U≤B)
  (hv:V≤U) (sh:slide e B⊓V=slide e U) (wu:wt U=wt B):
  gap L (V⊔slide e L)=gap (L⊓U) V:=by
 have wx:wt (L⊓U)=wt L:=(wt_mono inf_le_left).antisymm (by
  linarith [wt_modular L U,wt_mono (sup_le hL hU)])
 have x:slide e L⊓V=slide e (L⊓U):=by
  rw [slide_inf, ← sh, ← inf_assoc,inf_eq_left.mpr (slide_mono e hL)]
 have d:=valn_modular (slide e L) V
 rw [x,valn_slide he,valn_slide he,wx] at d
 rw [gap_eq_inf (L⊓U),inf_assoc,inf_eq_right.mpr hv,gap,sup_comm V,
  ← sup_assoc,sup_eq_left.mpr (slide_le ..)]
 linarith only [d,valn_modular L V]
lemma capture (he:0≤e) (hL:L≤B) (hU:U≤B)
  (hv:V≤U) (sh:slide e B⊓V=slide e U) (wu:wt U=wt B)
  {r:ℝ} (leak:GLE (L⊓U) V r)
  (k:K≤V) (ck:Closed K) (fills:valn U-valn V=(wt B-wt K)*cost e):
  GLE L (K⊔slide e B) r:=by
 have vb:=hv.trans hU
 have kb:=k.trans vb
 have eq:K⊔slide e B=V⊔slide e B:=by
  have z:=kernel_cost he le_rfl hU hv sh wu
  rw [inf_eq_right.mpr hU,gap,sup_eq_left.mpr (sup_le vb (slide_le ..)),
   gap,sup_eq_left.mpr hv,fills, ← ck.valn_cover kb he] at z
  exact eq_of_valn (sup_le_sup k le_rfl) ((wt_band kb _).trans (wt_band vb _).symm)
   (sub_right_injective z).le
 have red:GLE L (V⊔slide e L) r:=by
  have g:=gle_below le_rfl (slide_le e L) (wt_slide e L)
  exact ⟨(g.mono le_rfl le_sup_right).fin,
   (kernel_cost he hL hU hv sh wu).trans_le leak.le⟩
 rw [eq]
 exact red.mono le_rfl (sup_le_sup le_rfl (slide_mono e hL))
structure Window (B:Realm X) where
 K:Realm X
 le:K≤B
 cl:Closed K
namespace Window
variable (w:Window B)
def band (s:Ray A):=w.K⊔slide s B
lemma kb (s):w.K≤w.band s:=le_sup_left
lemma band_le (s):w.band s≤B:=sup_le w.le (slide_le ..)
lemma mono (h:s≤t):w.band t≤w.band s:=sup_le_sup le_rfl (slide_anti _ h)
lemma wt_band (s):wt (w.band s)=wt B:=Realm.wt_band w.le _
lemma wt_inter (hL:L≤B) (s):wt (L⊓w.band s)=wt L:=by
 have h:=wt_modular L (w.band s)
 rw [w.wt_band] at h
 refine le_antisymm (wt_mono inf_le_left) ?_
 linarith [wt_mono (sup_le hL (w.band_le s))]
lemma val (hs : 0 ≤ s) : valn (w.band s) = valn B - (wt B - wt w.K) * cost s := by
 rw [band,slide,w.cl.valn_band w.le,Ray.step_charge hs]
lemma send (hs : 0 ≤ s) (ht : 0 ≤ t) : slide t (w.band s) ≤ w.band (s+t) := by
 rw [band,band,slide_sup,add_comm,add_slide ht hs]
 exact sup_le_sup (slide_le ..) le_rfl
lemma shift_inter (hs : 0 ≤ s) (ht : 0 ≤ t) :
  w.band (s+t)⊓slide t B=slide t (w.band s):=by
 rw [band,band,add_comm,add_slide ht hs,slide_sup,sup_comm,
  sup_inf_assoc_of_le _ (slide_mono t (slide_le ..)),w.cl.inf_slide_of_le _ w.le,sup_comm]
def drop (L:Realm X) (s t:Ray A):=valn (L⊓w.band s)-valn (L⊓w.band t)
lemma leak_iff (hL:L≤B) (h:s≤t) {r:ℝ}:
  GLE (L⊓w.band s) (w.band t) r ↔ w.drop L s t≤r:=by
 rw [gle_inf,inf_assoc,inf_eq_right.mpr (w.mono h),
  gle_nested (inf_le_inf le_rfl (w.mono h)),w.wt_inter hL,w.wt_inter hL]
 simp [drop]
lemma drop_mono (hL : L ≤ B) (hs : 0 ≤ s) (le : s ≤ t) (he : 0 ≤ e) :
  w.drop L s t≤w.drop L (s+e) (t+e):=by
 rw [← w.leak_iff hL le,← gle_slide e]
 have k:=((w.leak_iff hL (add_le_add_left le e)).mpr le_rfl).inf_right (slide e B)
 rw [w.shift_inter (hs.trans le) he] at k
 refine k.mono (le_inf (le_inf ?_ ?_) (slide_mono _ (inf_le_left.trans hL))) le_rfl
 · exact (slide_le ..).trans inf_le_left
 · exact (slide_mono _ inf_le_right).trans (w.send hs he)
lemma drop_nat (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e) (n : ℕ) :
  n*w.drop L s (s+e)≤w.drop L s (s+n•e):=by
 induction n with
 | zero => simp [drop]
 | succ n ih =>
   have h:=w.drop_mono hL hs (le_add_of_nonneg_right he) (nsmul_nonneg he n)
   unfold drop at *
   rw [succ_nsmul',← add_assoc]
   push_cast
   linarith
lemma band_sup (s t):w.band (s⊔t)=w.band s⊓w.band t:=by
 rw [band,slide,Ray.step_sup]
 exact (w.cl.band_sup w.le _ _).symm
lemma dilute (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e)
  {n : ℕ} (hn : 0 < n) (fit : s + n • e ≤ s ⊔ t)
  {r:ℝ} (leak:GLE L (w.band t) (n*r)):
  GLE (L⊓w.band s) (w.band (s+e)) r:=by
 rw [w.leak_iff hL (le_add_of_nonneg_right he)]
 apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn)
 refine (w.drop_nat hL hs he n).trans ?_
 rw [← w.leak_iff hL (le_add_of_nonneg_right (nsmul_nonneg he n))]
 exact (leak.inf_right _).mono le_rfl (by rw [inf_comm,← w.band_sup]; exact w.mono fit)
end Window
variable {ι:Type*} [Fintype ι]
omit [Bundle X] [Fintype ι] in
private lemma slots (u v:ι → Realm X) (U:Realm X)
  (hu : ∀ i,U≤u i) (hv : ∀ i,v i≤u i)
  (sep : ∀ i, ∃ r:Realm X,r≤U∧(∀ j,j≠i → r≤v j)∧u i≤v i⊔r)
  (S:Finset ι):
  valn U-valn (U⊓S.inf v) = ∑ i∈S,(valn (u i)-valn (v i)):=by
 classical
 induction S using Finset.induction with
 | empty => simp
 | @insert i S hi ih =>
   obtain ⟨r,le,low,b⟩:=sep i
   have eq:v i⊔(U⊓S.inf v)=u i:=
    le_antisymm (sup_le (hv i) (inf_le_left.trans (hu i)))
     (b.trans (sup_le_sup le_rfl (le_inf le
      (Finset.le_inf fun j hj => low j (by rintro rfl; contradiction)))))
   rw [Finset.inf_insert,Finset.sum_insert hi,inf_left_comm U]
   have:=valn_modular (v i) (U⊓S.inf v)
   rw [eq] at this
   linarith
def Window.Fits (w:ι → Window B) (i:ι) (L:Realm X) (e:Ray A) (r:ℝ):=
 ∃ s, 0 ≤ s ∧
  (∃ j:Realm X,(∀ k,k≠i → j≤(w k).K)∧slide s B≤(w i).K⊔j) ∧
  GLE (L⊓(w i).band s) ((w i).band (s+e)) r
omit [Fintype ι] in
private lemma refresh (he:0≤e) (w:ι → Window B)
  (s : ι → Ray A) (pos : ∀ i, 0 ≤ s i) (S : Finset ι) :
  slide e B⊓S.inf (fun i => (w i).band (s i+e)) =
   slide e (B⊓S.inf (fun i => (w i).band (s i))):=by
 classical
 induction S using Finset.induction with
 | empty => simp
 | insert i S hi ih =>
   rw [Finset.inf_insert,Finset.inf_insert,inf_left_comm B,slide_inf,← ih,
    ← (w i).shift_inter (pos i) he]
   ac_rfl
lemma press (w:ι → Window B) (he:0≤e) (hL:L≤B) (cl:Closed L)
  {r:ι → ℝ} (fits : ∀ i,Window.Fits w i L e (r i)):
  (∑ i,(wt B-wt (w i).K))*cost e≤(wt B-wt L)*cost e + ∑ i,r i ∧
  ∀ K,K≤B → Closed K → (∀ i,K≤(w i).K) →
   wt B-wt K = ∑ i,(wt B-wt (w i).K) →
   GLE L (K⊔slide e B) (∑ i,r i):=by
 choose s pos sep leak using fits
 let u i:=(w i).band (s i)
 let v i:=(w i).band (s i+e)
 let U:=B⊓Finset.univ.inf u
 let V:=U⊓Finset.univ.inf v
 have ub:U≤B:=inf_le_left
 have vu:V≤U:=inf_le_left
 have ui (i):U≤u i:=inf_le_right.trans (Finset.inf_le (Finset.mem_univ _))
 have vi (i):v i≤u i:=(w i).mono (le_add_of_nonneg_right he)
 have ind (i) : ∃ y,y≤U∧(∀ j,j≠i → y≤v j)∧u i≤v i⊔y:=by
  obtain ⟨z,l,b⟩:=sep i
  let y:=z⊓u i
  have yi:y≤u i:=inf_le_right
  have yj (j) (hj:j≠i):y≤v j:=inf_le_left.trans ((l j hj).trans ((w j).kb _))
  refine ⟨y,le_inf (yi.trans ((w i).band_le _)) (Finset.le_inf ?_),yj,?_⟩
  · intro j _
    by_cases h:j=i
    · rwa [h]
    · exact (yj j h).trans (vi j)
  · unfold y
    rw [←sup_inf_assoc_of_le _ (vi i)]
    exact le_inf ((sup_le le_sup_left b).trans (sup_le_sup ((w i).kb _) le_rfl)) le_rfl
 have eq:valn U-valn V=(∑ i,(wt B-wt (w i).K))*cost e:=by
  rw [show V=_ from rfl,slots u v U ui vi ind,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(w i).val (pos i),(w i).val (add_nonneg (pos i) he),map_add]
  ring
 have sh:slide e U≤V:=
  le_inf (slide_le ..) (Finset.le_inf fun i _ =>
   (slide_mono _ (ui i)).trans ((w i).send (pos i) he))
 have g:GLE (L⊓U) V (∑ i,r i):=by
  have j:GLE (L⊓U) (Finset.univ.inf v) (∑ i,r i):=
   gle_inf_finset (fun i _ => (leak i).mono (inf_le_inf le_rfl (ui i)) le_rfl)
  simpa [inf_left_comm U L] using j.inf_left U
 refine ⟨eq ▸ rank he hL cl ub vu sh g,?_⟩
 intro K k ck ki fills
 apply capture he hL ub vu _ _ g _ ck (by rw [eq,fills])
 · exact le_antisymm ((inf_le_inf le_rfl inf_le_right).trans_eq
    (refresh he w s pos Finset.univ)) (le_inf (slide_mono e ub) sh)
 · have h:GLE B U (∑ i,gap B (u i)):=
    gle_inf.mp (gle_inf_finset fun i _ =>
     gle_below le_rfl ((w i).band_le _) ((w i).wt_band _))
   exact ((gle_nested ub).mp h).1
 · exact le_inf (le_inf k (Finset.le_inf fun i _ => (ki i).trans ((w i).kb _)))
    (Finset.le_inf fun i _ => (ki i).trans ((w i).kb _))
lemma Window.quantify (w : Window B) (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e)
  {R d:ℝ} (hd:0<d) (big:1≤d*R)
  (fit:(2*d*R)•e≤(t-s)⁺)
  {r:ℝ} (hr:0≤r) (leak:GLE L (w.band t) (R*r)):
  GLE (L⊓w.band s) (w.band (s+e)) (r/d):=by
 let n := ⌈d*R⌉₊
 have pos:0<d*R:=lt_of_lt_of_le zero_lt_one big
 refine w.dilute hL hs he (n:=n) (Nat.ceil_pos.mpr pos) (t:=t) ?_ (leak.weaken ?_)
 · rw [← Nat.cast_smul_eq_nsmul ℝ]
   rw [sup_comm,←le_sub_iff_add_le']
   rw [sup_sub,sub_self]
   exact (smul_le_smul_of_nonneg_right (by
    linarith [Nat.ceil_lt_add_one pos.le]) he).trans fit
 · rw [←mul_div_assoc,le_div_iff₀ hd,mul_right_comm,mul_comm R]
   exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hr
end Realm
end CurveBSD.BSD.P2.Wild
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
namespace BSD.H
lemma IsProfile.exists_blot {p:Nat.Primes} {D:Type} {f:Plane → ℝ}
  (hf:IsProfile f) (x:D → Ink p) (k:ℕ):
  ∃ B:Reel Temp (CPlus p) D,
   (∃ s:Set Base,s.Finite ∧ ∀ t,(B t).On (Base.place '' s)) ∧
   ∀ (R:Base ≃ₗᵢ[ℝ] Base) (P:Page),
    Detector (fun A m => ∀ᵐ q ∂Lam,
     A.GDepth P q k (f (Span.map R.symm.toLinearIsometry q)) (m.font x))
     (Reel.map (fun _ => Space.map R) B):=by
 exact Blot.realize hf x k
end BSD.H
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open Filter Filter Topology CAT CategoryTheory MonoidalCategory H2
variable {R:Rig} {A B C:R}
section
variable {X Y:Raw R} [X.Geo] [Y.Geo]
def Match (f:X.FilterMap Y) (x:X.pt A):Prop:=
 ∀ m:Test A,pair (f.map x) (m.eval Y)=pair x (m.eval X)
namespace Match
variable {f:X.FilterMap Y} {x:X.pt A}
lemma volume (hx:Match f x):vol (f.map x)=vol x:=by
 simpa [pair_shift_right] using hx (.shift 1 (.zero A))
lemma closed:IsClosed {x:X.pt A | Match f x}:=by
 unfold Match
 simp only [Set.ofPred_forall]
 exact isClosed_iInter fun _ => isClosed_eq
  (CurveBSD.Continuous.catPair (f.continuous A) continuous_const)
  (CurveBSD.Continuous.catPair continuous_id' continuous_const)
lemma act (hx:Match f x) (e:A ≅ B):Match f ((BSD.H2.Device.act _ e x)):=by
 intro m
 rw [f.map_act, ← pair_act e.symm, ← pair_act (X:=X) e.symm,
  Device.symm_act_act,Device.symm_act_act]
 exact hx (.act e.symm m)
private lemma pair_power {y:X.pt A} (hy:Centered y) (n:ℕ):
  pair (tenPow x n) (tenPow y n)=n*pair x y:=by
 rw [pair_tenPow,cross_comm,hy.cross_zero,mul_zero,add_zero]
private lemma pow_norm (hx:Centered x) (n:ℕ):
  dist 0 (tenPow x n) = √n*dist 0 x:=by
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _), ← pair_self, ← pair_self,pair_power hx]
omit [X.Geo] [Y.Geo] in
private lemma vol_test (m:Test A):vol (m.eval X)=vol (m.eval Y):=by
 induction m <;> simp [*]
private lemma test_pure (m:Test A):PureMean (m.eval X):=by
 induction m with
 | zero => exact centered_zero.pureMean
 | act _ _ ih => exact ih.act _
 | shift _ _ ih => exact (pureMean_shift ..).2 ih
 | blk _ _ _ ih k => exact ih.blk k _
 | ten _ _ ih k => exact ih.ten k
private lemma pennies_aux {m:Test A} (hm:Centered (m.eval X)) (hk:Centered (m.eval Y))
  {c:ℝ} (app : ∀ n:ℕ, ∃ z,Match f z ∧
   dist (tenPow x (2*n)) z^2≤c * √(2*n:ℝ)):
  pair (f.map x) (m.eval Y)=pair x (m.eval X):=by
 obtain ⟨b,hb⟩:=f.bound
 rw [← sub_eq_zero, ← abs_nonpos_iff]
 refine Raw.balance_gap (L:=dist 0 (m.eval X)+b*dist 0 (m.eval Y))
  (C:=c) (fun n => ?_)
 obtain ⟨z,hz,r⟩:=app n
 refine ⟨_,r,?_⟩
 have e:=hz (m.pow (2*n))
 rw [Test.eval_pow,Test.eval_pow] at e
 rw [← show ↑(2*n:ℕ)=(2*n:ℝ) by push_cast; rfl]
 conv_lhs =>
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n)), ← abs_mul,mul_sub, ← pair_power hk,
   ← pair_power hm, ← map_tenPow _ (f.map_zero _) f.map_ten]
 apply (abs_sub_le _ (pair (f.map z) (tenPow (m.eval Y) (2*n))) _).trans
 rw [pair_comm,pair_comm (f.map z)]
 apply (add_le_add ((pair_lipschitz ..).trans
  (mul_le_mul_of_nonneg_left (hb ..) dist_nonneg)) le_rfl).trans
 rw [pair_comm _ (f.map z),e,abs_sub_comm,pair_comm,pair_comm z]
 apply (add_le_add le_rfl (pair_lipschitz ..)).trans
 rw [pow_norm hm,pow_norm hk]
 exact le_of_eq (by ring)
private lemma pennies (hv:vol (f.map x)=vol x)
  {c:ℝ} (app : ∀ n:ℕ, ∃ z,Match f z ∧
   dist (tenPow x (2*n)) z^2≤c * √(2*n:ℝ)):
  Match f x:=by
 intro m
 have e:=pennies_aux (m:=m.shift (-vol (m.eval X))) (test_pure m)
  (by rw [vol_test (X:=X) (Y:=Y)]; exact test_pure m) app
 rwa [Test.eval_shift,Test.eval_shift,pair_shift_right,pair_shift_right,hv, add_left_inj] at e

variable [X.AllTight] [Y.AllTight] [X.Conical] [Y.Conical]
private lemma split {z:X.pt C} (h:Match f z) (s:SumFrame A B C)
  (a:Test A) (b:Test B):
  share A B*pair (f.map ((BSD.H2.Raw.proj _) s z)) (a.eval Y) +
   share B A*pair (f.map ((BSD.H2.Raw.restr _) s z)) (b.eval Y) =
  share A B*pair ((BSD.H2.Raw.proj _) s z) (a.eval X)+share B A*pair ((BSD.H2.Raw.restr _) s z) (b.eval X):=by
 rw [f.map_prj,f.map_rst]
 refine tendsto_nhds_unique_of_eventuallyEq (Raw.pair_grade_limit ..) (Raw.pair_grade_limit ..)
  (.of_forall fun t => ?_)
 exact congrArg₂ (·-·) (h (.blk s a (.shift t b)))
  (h (.blk s (.zero _) (.shift t (.zero _))))
lemma project {z:X.pt C} (h:Match f z) (s:SumFrame A B C):
  Match f ((BSD.H2.Raw.proj _) s z):=fun m =>
 mul_left_cancel₀ (share_pos A B).ne' (by simpa using h.split s m (.zero _))
lemma restrict {z:X.pt C} (h:Match f z) (s:SumFrame A B C):
  Match f ((BSD.H2.Raw.restr _) s z):=fun m =>
 mul_left_cancel₀ (share_pos B A).ne' (by simpa using h.split s (.zero _) m)
end Match
end
abbrev Pool (X:Raw R) := ∀ A,Set (X.pt A)
variable {I:Type*} {X:Raw R} {Y:I → Raw R}
 [X.Geo] [∀ i,(Y i).Geo]
 (f : ∀ i,X.FilterMap (Y i))
 {s:Pool X} {x:X.pt A} {y:X.pt B}
def Strong:Prop:=
 ∀ {A:R} (x:X.pt A),vol x=0 → (∀ i,vol ((f i).map x)=0) → Centered x
variable [X.Conical]
structure Star (s:Pool X):Prop where
 test {A:R} (m:Test A):m.eval X∈s A
 ten {A B:R} {x:X.pt A} {y:X.pt B}:
  x∈s A → y∈s B → (BSD.H2.Device.ten _ x y)∈s _
 scale {A:R} {x:X.pt A}:x∈s A → ∀ t:ℝ,scale t x∈s A
 flashed {A:R} {x:X.pt A}:x∈s A → ∀ i,Match (f i) x
structure Full (s:Pool X):Prop extends Star f s where
 max : ∀ ⦃t : Pool X⦄, Star f t → s ≤ t → t ≤ s
variable {f}
lemma Star.expand (h:Star f s) : ∃ t≥s,Full f t:=by
 refine (zorn_le_nonempty₀ {s | Star f s} ?_ s h).imp fun _ ⟨hst,ht,ht'⟩ => ⟨hst,ht,ht'⟩
 intro c hc l z hz
 change ∀ {_},_ → Star f _ at hc
 refine ⟨fun A => {x | ∃ t∈c,x∈t A},
  ⟨fun m => ⟨z,hz,(hc hz).test m⟩,?_,?_,?_⟩,fun t ht _ _ hx => ⟨t,ht,hx⟩⟩
 · rintro A B x y ⟨r,hr,hx⟩ ⟨t,ht,hy⟩
   obtain ⟨u,hu,ru,tu⟩:=l.directedOn r hr t ht
   exact ⟨u,hu,(hc hu).ten (ru _ hx) (tu _ hy)⟩
 · rintro A x ⟨r,hr,hx⟩ t
   exact ⟨r,hr,(hc hr).scale hx t⟩
 · rintro A x ⟨r,hr,hx⟩
   exact (hc hr).flashed hx
namespace Full
variable (h:Full f s)
include h
lemma zero (A:R):(0:X.pt A)∈s A:=h.test (.zero A)
private lemma hull (t:Pool X) (incl:s≤t)
  (flash : ∀ {A} {x},x∈t A → ∀ i,Match (f i) x)
  (hom : ∀ {A} {x},x∈t A → ∀ c,scale c x∈t A)
  (prod : ∀ {A B} {x} {y}, x ∈ t A → y ∈ t B → (BSD.H2.Device.ten _ x y) ∈ t _) : t ≤ s :=
 h.max ⟨fun m => incl _ (h.test m),prod,hom,flash⟩ incl
lemma act (hx:x∈s A) (e:A ≅ B):(BSD.H2.Device.act _ e x)∈s B:=by
 refine h.hull (fun A => {x | ∃ (B:R) (e:B ≅ A), ∃ y∈s B,(BSD.H2.Device.act _ e y)=x})
  (fun _ _ hx => ⟨_,.refl _,_,hx,Device.act_refl ..⟩) ?_ ?_ ?_ _ ⟨_,e,x,hx,rfl⟩
 · rintro _ _ ⟨_,e,_,hx,rfl⟩ i
   exact (h.flashed hx i).act e
 · rintro _ _ ⟨_,e,_,hx,rfl⟩ c
   exact ⟨_,e,_,h.scale hx c,Raw.act_scale ..⟩
 · rintro _ _ _ _ ⟨_,e,_,hx,rfl⟩ ⟨_,g,_,hy,rfl⟩
   exact ⟨_,e ⊗ᵢ g,_,h.ten hx hy,Device.act_tensor ..⟩
lemma shifts (hx:x∈s A) (c:ℝ):shift c x∈s A:=by
 simpa [Raw.shift_ten,Raw.act_shift,Raw.act_leftUnitor] using h.act (h.ten (h.test (.shift c (.zero (𝟙_ R)))) hx) (λ_ A)
lemma closed (A:R):IsClosed (s A):=by
 rw [← closure_subset_iff_isClosed]
 refine h.hull (fun B => closure (s B)) (fun _ => subset_closure) ?_ ?_ ?_ _
 · intro B x hx i
   exact closure_minimal (fun _ h' => h.flashed h' i) Match.closed hx
 · intro B x hx c
   exact (show Set.MapsTo (scale c) (s B) (s B) from fun _ h' => h.scale h' c).closure
    (Continuous.catScale (continuous_const (y:=c)) continuous_id') hx
 · intro A B x y hx hy
   apply map_mem_closure₂ (f:=X.ten) (X.continuous_ten ..) hx hy
   exact fun _ hh _ kk => h.ten hh kk
private inductive Graded (s:Pool X):{A:R} → X.pt A → Prop
| old {A:R} {x:X.pt A}:x∈s A → Graded s x
| left {A B C:R} (p:SumFrame A B C) {z:X.pt C}:Graded s z → Graded s ((BSD.H2.Raw.proj _) p z)
| right {A B C:R} (p:SumFrame A B C) {z:X.pt C}:Graded s z → Graded s ((BSD.H2.Raw.restr _) p z)
private lemma graded_ten (hx:Graded s x) (hy:Graded s y):
  Graded s ((BSD.H2.Device.ten _ x y)):=by
 induction hx with
 | old hx =>
   induction hy with
   | old hy => exact .old (h.ten hx hy)
   | left p _ ih => simpa using Graded.left (p.left _) ih
   | right p _ ih => simpa using Graded.right (p.left _) ih
 | left p _ ih => simpa using Graded.left (p.right _) ih
 | right p _ ih => simpa using Graded.right (p.right _) ih
section
variable [X.AllTight] [∀ i,(Y i).AllTight] [∀ i,(Y i).Conical]
private lemma graded (hx:Graded s x):x∈s A:=by
 refine h.hull (fun _ => {x | Graded s x}) (fun _ _ => Graded.old) ?_ ?_
  (fun hx hy => h.graded_ten hx hy) _ hx
 · intro A x hx i
   induction hx with
   | old hx => exact h.flashed hx i
   | left p _ ih => exact ih.project _
   | right p _ ih => exact ih.restrict _
 · intro A x hx c
   have grade {A B C:R} (p:SumFrame A B C):=
    Raw.grade_map (X:=X) p p _ _ _ (scale_sup c) (scale_inf c)
     (fun _ _ => (Raw.blk_scale ..).symm)
   induction hx with
   | old hx => exact Graded.old (h.scale hx c)
   | left p _ ih =>
     rw [← (grade p _).1]
     exact Graded.left p ih
   | right p _ ih =>
     rw [← (grade p _).2]
     exact Graded.right p ih
lemma project (p:SumFrame A B C) {z} (hz:z∈s C):(BSD.H2.Raw.proj _) p z∈s A:=
 h.graded (.left p (.old hz))
lemma restrict (p:SumFrame A B C) {z} (hz:z∈s C):(BSD.H2.Raw.restr _) p z∈s B:=
 h.graded (.right p (.old hz))
end
private def Penny (f : ∀ i,X.FilterMap (Y i)) (s:Pool X) (x:X.pt A):Prop:=
 (∀ i,vol ((f i).map x)=vol x) ∧
 ∃ c:ℝ, ∀ n:ℕ, ∃ z∈s _,dist (tenPow x (2*n)) z^2≤c * √(2*n:ℝ)
private lemma penny_ten (hx:Penny f s x) (hy:Penny f s y):
  Penny f s ((BSD.H2.Device.ten _ x y)):=by
 obtain ⟨vx,c,px⟩:=hx
 obtain ⟨vy,d,py⟩:=hy
 refine ⟨by simp [vx,vy],2*(c+d),fun n => ?_⟩
 obtain ⟨z,hz,b⟩:=px n
 obtain ⟨w,hw,g⟩:=py n
 refine ⟨_,h.act (h.ten hz hw) (tPowMul A B _).symm, ?_⟩
 rw [← X.dist_act (tPowMul A B _),Device.act_symm_act,act_tPowMul]
 apply (pow_le_pow_left₀ dist_nonneg (Device.dist_ten_le ..) 2).trans
 linarith only [b,g,sq_nonneg (dist (tenPow x (2*n)) z-dist (tenPow y (2*n)) w)]
private lemma power (hx:x∈s A) (n:ℕ):tenPow x n∈s _:=by
 induction n with
 | zero => exact h.zero _
 | succ n ih => exact h.ten ih hx
variable [∀ i,(Y i).Conical]
private lemma penny_nonneg (hx:Penny f s x) {r:ℝ} (hr:0≤r):
  Penny f s (scale r x):=by
 obtain ⟨vx,c,px⟩:=hx
 refine ⟨by simp [vol_scale hr,vx],r^2*c,fun n => ?_⟩
 obtain ⟨z,hz,e⟩:=px n
 refine ⟨_,h.scale hz r, ?_⟩
 rw [← map_tenPow (scale r) (by simp) (fun _ _ => (Raw.ten_scale ..).symm),
  dist_scale_scale hr,mul_pow,mul_assoc]
 exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
private lemma penny (hx:Penny f s x):x∈s A:=by
 refine h.hull (fun _ => {x | Penny f s x}) ?_ ?_
  (fun hx c => by rw [← scale_max]; exact h.penny_nonneg hx (le_max_right ..))
  (fun hx hy => h.penny_ten hx hy) _ hx
 · exact fun _ _ hx => ⟨fun i => (h.flashed hx i).volume,0,fun n =>
    ⟨_,h.power hx _,by simp⟩⟩
 rintro _ _ ⟨vx,c,px⟩ i
 exact Match.pennies (vx i) (c:=c) fun n =>
  (px n).imp fun _ ⟨hz,e⟩ => ⟨h.flashed hz i,e⟩
variable (hf:Strong f)
include hf
omit [∀ i,(Y i).Conical] in
private lemma pure_point (hx:x∈s A):Centered (shift (-vol x) x):=
 hf _ (by simp) fun i => by simp [(h.flashed hx i).volume]
omit [∀ i,(Y i).Conical] in
private lemma thin {y:X.pt A} (hx:x∈s A) (hy:y∈s A):
  ∃ c:ℝ,0≤c ∧ ∀ k:ℕ, ∃ t,dist (tenPow x k) (shift t (tenPow y k))^2≤c*k:=by
 refine ⟨(dist 0 (shift (-vol x) x)+dist 0 (shift (-vol y) y))^2,sq_nonneg _,
  fun k => ⟨k*(-vol y)-k*(-vol x), ?_⟩⟩
 rw [← dist_shift_shift (k*(-vol x)),shift_shift,add_sub_cancel, ← tenPow_shift,
  ← tenPow_shift]
 apply (pow_le_pow_left₀ dist_nonneg (dist_triangle _ 0 _) 2).trans
 rw [dist_comm,Match.pow_norm (h.pure_point hf hx),Match.pow_norm (h.pure_point hf hy),
  ← mul_add,mul_pow,Real.sq_sqrt (by positivity),mul_comm]
private lemma double {y:X.pt A} (p:SumFrame A A B) (hx:x∈s A) (hy:y∈s A):
  (BSD.H2.Raw.blk _ p x y)∈s B:=by
 obtain ⟨c,b,k⟩:=h.thin hf hx hy
 apply h.penny
 refine ⟨fun i => by simp [(h.flashed hx i).volume,(h.flashed hy i).volume],c,fun n => ?_⟩
 obtain ⟨_,_,m,e,d⟩:=Raw.balance p b k n
 exact ⟨_,h.act (h.ten (h.ten (h.power hx _) (h.power hy _)) (h.test m)) e,d⟩
variable [X.AllTight] [∀ i,(Y i).AllTight]
lemma blk (p:SumFrame A B C) (hx:x∈s A) (hy:y∈s B):(BSD.H2.Raw.blk _ p x y)∈s C:=
 Raw.padding_closure (fun x => x∈s _) h.zero (fun _ _ hx => h.act hx _)
  (fun p _ hx => by simpa using h.restrict p hx) (fun p _ _ hx hy => h.double hf p hx hy) p hx hy
lemma lattice {y:X.pt A} (hx:x∈s A) (hy:y∈s A):
  x⊔y∈s A∧x⊓y∈s A:=by
 obtain ⟨_,⟨p⟩⟩:=(Gd.refl A).sum
 have hz:=h.act (h.blk hf p hx hy) (p.shearIso (𝟙 A))
 obtain ⟨u,v⟩:=Raw.shear_id_grade p x y
 rw [← u, ← v]
 exact ⟨h.project _ hz,h.restrict _ hz⟩
private lemma gap_map (i:I) {y:X.pt A} (hx:x∈s A) (hy:y∈s A) (t):
  gap ((f i).map x) (shift t ((f i).map y))=gap x (shift t y):=by
 have hz:=h.shifts hy t
 rw [← (f i).map_shift,gap,gap, ← (f i).map_sup,(h.flashed (h.lattice hf hx hz).1 i).volume,
  (h.flashed hz i).volume]
lemma isometry_on (i:I) {y:X.pt A} (hx:x∈s A) (hy:y∈s A):
  dist ((f i).map x) ((f i).map y)=dist x y:=
 le_antisymm
  (dist_le_of_gap (near _ _) (fun _ _ => (h.gap_map hf i hx hy _).le)
   (fun _ _ => (h.gap_map hf i hy hx _).le))
  (dist_le_of_gap (near _ _) (fun _ _ => (h.gap_map hf i hx hy _).ge)
   (fun _ _ => (h.gap_map hf i hy hx _).ge))
end Full
end CurveBSD.BSD.H.Sync
end
namespace CurveBSD.BSD.H.Restrict.Prob
section
open SharedCat P2 ProbabilityTheory MeasureTheory Real Set
open scoped BigOperators
variable {K:Type} [Fintype K]
lemma exists_normal (m:K → ℝ) {S:Matrix K K ℝ} (h:S.PosSemidef):
  ∃ μ:Measure (K → ℝ),IsGaussian μ ∧
   (∀ i,avg μ (coord i)=m i)∧(∀ i j,cvs μ (coord i) (coord j)=S i j):=by
 classical
 let ν:=multivariateGaussian (WithLp.toLp 2 m) S
 let Z:K → StrongDual ℝ (EuclideanSpace ℝ K):=fun i => EuclideanSpace.proj i
 refine ⟨ν.map (listen Z),inferInstance,fun i => ?_,fun i j => ?_⟩
 · rw [avg_listen]
   change (∫ x,x ∂ν) i=_
   rw [integral_id_multivariateGaussian]
 · rw [cvs_listen,cvs_eq]
   exact covariance_eval_multivariateGaussian h i j
structure Take (Y K:Type) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K] where
 mic:K → Score Y
 law:Measure (K → ℝ)
 [gaussian:IsGaussian law]
 centered : ∀ i,avg law (coord i)=0
 plays:Score.Coherent mic (fun i x => x i) law
noncomputable instance projection2666L50p1:BsdAux.TypeOf (@Take.gaussian) := @Take.gaussian
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
namespace Take
variable (u:Take Y K)
lemma avg_zero (X:StrongDual ℝ (K → ℝ)):avg u.law X=0:=by
 obtain ⟨a,rfl⟩:=linear_coord X
 simp [u.centered]
lemma level (i:K) (a:ℝ):size ((u.mic i).level a)=u.law.real {x | a≤coord i x}:=
 u.plays.level ..
lemma level_inf (i j:K) (a b:ℝ):
  size ((u.mic i).level a⊓(u.mic j).level b) =
   u.law.real ({x | a≤coord i x}∩{x | b≤coord j x}):=
 u.plays.level_inf ..
lemma gap (i j:K) (a b:ℝ):
  dirDist ((u.mic i).level a) ((u.mic j).level b) =
   u.law.real ({x | a≤coord i x}∩{x | coord j x<b}):=by
 rw [dirDist,level,level_inf,sub_eq_iff_eq_add']
 have hc:{x:K → ℝ | coord j x<b}={x | b≤coord j x}ᶜ:=
  by ext; simp
 rw [hc]
 exact (measureReal_inter_add_sdiff
  (measurableSet_le measurable_const (measurable_pi_apply j))).symm
variable [CompleteSpace Y]
lemma pair (i j:K):
  (u.mic i).pair (u.mic j)=u.law.map (fun x => (coord i x,coord j x)):=by
 apply Score.ext_real_rect
 intro a b
 rw [Score.pair_rect,level_inf,map_measureReal_apply (by fun_prop)
  (measurableSet_Ici.prod measurableSet_Ici)]
 rfl
lemma cvs_mic (i j:K):
  cvs u.law (coord i) (coord j)=(u.mic i).inner (u.mic j):=by
 rw [Score.inner,pair,integral_map,cvs_eq,covariance]
 · simp only [←avg_eq,avg_zero,sub_zero]
 all_goals fun_prop
lemma share (v:Take Y K) {S:Set K} (h : ∀ i∈S,u.mic i=v.mic i):
  Share u.law v.law S where
 mean i _:=by rw [avg_zero,avg_zero]
 cov i hi j hj:=by rw [cvs_mic,cvs_mic,h i hi,h j hj]
end Take
variable [CompleteSpace Y]
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {I:Type} [Fintype I] {F:(I → Score X) → Score Y}
lemma Spreads.take (h:Spreads F) (f:K → I → Score X)
  (hL : ∀ k i,(f k i).L2) (hf : ∀ i,Score.Flat (fun k => f k i))
  {c:K → ℝ} (hc : ∀ k,0≤c k):
  ∃ u:Take Y K,(∀ k,u.mic k=(F (f k)).scale (c k)) ∧
   ∀ j k,cvs u.law (coord j) (coord k) =
    c j*c k*𝔼 i,(f j i).inner (f k i):=by
 let z:=fun k i => (f k i).scale (c k)
 have hzf:=fun i => (hf i).scale c
 have hzL:=fun k i => (hL k i).scale (c k)
 obtain ⟨μ,hμ,m,v⟩:=exists_normal (fun _ => 0)
  (Score.posSemidef_expect z hzf hzL)
 let u:Take Y K:={
  mic:=fun k => F (z k)
  law:=μ
  centered:=m
  plays:=h.coherent z hzL hzf _ IsGaussian.hasGaussianLaw_id
   (fun k => (avg_eq μ (coord k)).symm.trans (m k))
   (fun j k => (cvs_eq μ (coord j) (coord k)).symm.trans (v j k))
 }
 refine ⟨u,fun k => h.map_scale _ _ (hL k) (hc k),fun j k => (v j k).trans ?_⟩
 simp only [Matrix.of_apply,z,Score.scale_inner _ _ (hc j),Score.inner_scale _ _ (hc k),
  ← Finset.mul_expect,mul_assoc]
variable {G:Score X → Score Y}
lemma Broad.take (h:Broad G) (f:K → Score X)
  (hL : ∀ k,(f k).L2) (hf:Score.Flat f)
  {c:K → ℝ} (hc : ∀ k,0≤c k):
  ∃ u:Take Y K,(∀ k,u.mic k=(G (f k)).scale (c k)) ∧
   ∀ j k,cvs u.law (coord j) (coord k) =
    c j*c k*(f j).inner (f k):=by
 obtain ⟨_,e,h⟩:=h 0
 obtain ⟨u,m,v⟩:=h.take (fun k _ => f k) (fun k _ => hL k) (fun _ => hf) hc
 refine ⟨u,fun k => ?_,fun j k => by simpa using v j k⟩
 rw [m,e _ (hL k)]
lemma Broad.duet (h:Broad G) {f g:Score X} (hf:f.L2) (hg:g.L2)
  {a b:ℝ} (ha:0≤a) (hb:0≤b):
  ∃ u:Take Y Bool,u.mic false=(G f).scale a∧u.mic true=(G g).scale b ∧
   cvs u.law (coord false) (coord false)=a^2*f.inner f ∧
   cvs u.law (coord true) (coord true)=b^2*g.inner g ∧
   cvs u.law (coord false) (coord true)=a*b*f.inner g:=by
 let p:Bool → Score X:=(cond · g f)
 let c:Bool → ℝ:=(cond · b a)
 obtain ⟨u,m,v⟩:=h.take p (Bool.forall_bool.mpr ⟨hf,hg⟩) (Score.flat_pair _)
  (c:=c) (Bool.forall_bool.mpr ⟨ha,hb⟩)
 simp only [sq]
 exact ⟨u,m _,m _,v _ _,v _ _,v _ _⟩
lemma Take.restrict_law (u:Take Y K) (i j:K) (a:ℝ):
  ((u.mic j).restrict ((u.mic i).level a)).law =
   (u.law.restrict {x | a≤coord i x}).map (coord j):=by
 apply Score.ext_real_Ici
 intro t
 rw [Score.law_Ici,size_Iic,Score.level_restrict,Score.coe_restrictMap,
  level_inf,map_measureReal_apply (by fun_prop) measurableSet_Ici,
  measureReal_restrict_apply ((coord j).continuous.measurable measurableSet_Ici)]
 rfl
end
namespace Drum
open ProbabilityTheory MeasureTheory Real Set
variable {n m:ℕ}
variable (d:Drum n m)
lemma noise_exists:
  ∃ μ:Measure (Room n),IsGaussian μ ∧
   (∀ i,avg μ (coord i)=0) ∧
   (0≤d.info → ∀ i j,cvs μ (coord i) (coord j) =
    if i=j then 2*d.drift else 0):=by
 let v:=max 0 (2*d.drift)
 obtain ⟨μ,g,a,c⟩:=exists_normal (K:=Fin n) (fun _ => 0)
  (S:=Matrix.diagonal fun _ => v) (.diagonal (fun _ => le_max_left ..))
 refine ⟨μ,g,a,fun h i j => ?_⟩
 have hv:0≤2*d.drift:=by unfold drift; positivity
 rw [c,Matrix.diagonal_apply]
 simp [v,hv]
def base:=d.noise_exists.choose
instance:IsGaussian d.base:=d.noise_exists.choose_spec.1
lemma base_avg (i):avg d.base (coord i)=0:=
 d.noise_exists.choose_spec.2.1 i
lemma base_cov (h:0≤d.info) (i j):
  cvs d.base (coord i) (coord j)=if i=j then 2*d.drift else 0:=
 d.noise_exists.choose_spec.2.2 h i j
def solo (s:Finset (Fin n)):StrongDual ℝ (Room n) := ∑ i∈s,coord i
lemma solo_avg (s):avg d.base (solo s)=0:=by simp [solo,base_avg]
lemma solo_cov (h:0≤d.info) (s) (i):
  cvs d.base (solo s) (coord i)=if i∈s then 2*d.drift else 0:=by
 rw [cvs_comm]
 simp [solo,d.base_cov h]
lemma solo_var (h:0≤d.info) (s):
  cvs d.base (solo s) (solo s)=s.card*(2*d.drift):=by
 nth_rw 2 [solo]
 rw [map_sum]
 simpa using Finset.sum_congr (s₁:=s) rfl
  (fun i hi => (d.solo_cov h s i).trans (ite_eq_left hi))
def cost (s:Finset (Fin n)):=s.card*d.drift
lemma variance (h:0≤d.info) (s):
  cvs d.base (solo s) (solo s)=2*d.cost s:=by rw [d.solo_var h,cost]; ring
lemma gain_eq (s x):d.gain s x=solo s x-d.cost s:=by
 simp [solo,gain,cost]
lemma expense (h:0≤d.info) (s x):
  solo s x-cg d.base (solo s)=d.gain s x:=by
 rw [cg,d.solo_avg,d.variance h,d.gain_eq]; ring
def loud (s):=shift d.base (solo s)
instance (s):IsGaussian (d.loud s):=
 inferInstanceAs (IsGaussian (shift _ _))
lemma loud_avg (h:0≤d.info) (s) (i):
  avg (d.loud s) (coord i)=if i∈s then 2*d.drift else 0:=by
 rw [loud,avg_shift,d.base_avg,zero_add,d.solo_cov h]
lemma loud_cov (s) (i j):
  cvs (d.loud s) (coord i) (coord j)=cvs d.base (coord i) (coord j):=
 cvs_shift ..
lemma loud_empty (h:0≤d.info):d.loud ∅ = d.base:=by
 apply gaussian_ext_coord _ (d.loud_cov _)
 simp [d.loud_avg h,d.base_avg]
variable {ι:Type} [Fintype ι] {r:Round ι}
structure Ready (s:Stage r):Prop where
 ok:r.Ok
 large:s.T^10≤(n:ℝ)
 small:(n:ℝ)≤2*s.T^10
 step:d.step=r.ε
 target:d.target=(r.N:ℝ)^3
 quota:d.quota = ⌈(r.N:ℝ)^4/d.drift⌉₊
 low:s.T≤d.info
 high : d.info ≤ s.T^2
 cap:m*r.ε≤(1-r.ε)*d.info
namespace Ready
variable {d} {s:Stage r} (h:d.Ready s)
include h
lemma nonneg:0≤d.info:=(h.ok.T_pos s).le.trans h.low
lemma info_pos:0<d.info:=(h.ok.T_pos s).trans_le h.low
lemma n_pos:(0:ℝ)<n:=(pow_pos (h.ok.T_pos s) _).trans_le h.large
lemma drift_pos:0<d.drift:=div_pos h.info_pos h.n_pos
lemma drift_small:s.T*d.drift≤1/s.T:=by
 rw [drift]
 have a:=h.large
 have b:=h.high
 have:=h.n_pos
 have:=h.info_pos
 have:=h.ok.T_pos s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linarith only [a,b,h.ok.climb s,h.ok.steps]
lemma drift_le:d.drift≤1/s.T:=
 (le_mul_of_one_le_left h.drift_pos.le (h.ok.T_one s)).trans h.drift_small
lemma quota_low:(r.N:ℝ)^4≤d.quota*d.drift:=
 (div_le_iff₀ h.drift_pos).mp (by rw [h.quota]; exact Nat.le_ceil _)
lemma quota_high:d.quota*d.drift≤(r.N:ℝ)^4+1:=by
 have:=h.drift_pos
 calc
  _≤((r.N:ℝ)^4/d.drift+1)*d.drift:=by rw [h.quota]; gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
  _≤_:=by
   rw [add_mul,div_mul_cancel₀ _ h.drift_pos.ne',one_mul]
   gcongr
   exact h.drift_le.trans (div_le_self (by norm_num) (h.ok.T_one s))
private lemma margin:4*(r.N:ℝ)/(r.ε/4)≤(r.N:ℝ)^2:=by
 have:=r.ε_pos
 have:=h.ok.N_pos
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [h.ok.steps,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
private lemma big:
  (r.N:ℝ)^2<d.target∧1≤d.target ∧
   2*d.target≤(r.N:ℝ)^4/2:=by
 rw [h.target]
 have:=h.ok.N_pos
 refine ⟨?_,?_,?_⟩ <;> ((first | refine (Real.log_lt_log_iff ?_ ?_).mp ?_ | refine (Real.log_le_log_iff ?_ ?_).mp ?_); with_reducible_and_instances positivity; with_reducible_and_instances positivity; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]) <;> linarith only [h.ok.steps]
private lemma spare:
  (r.N:ℝ)^2+d.quota*d.drift≤r.ε*d.info/4:=by
 calc
  _≤4*(r.N:ℝ)^4:=by
   have:=pow_le_pow_right₀ h.ok.one_le_N (by decide:2≤4)
   linarith only [this,h.quota_high,one_le_pow₀ (n:=2) h.ok.one_le_N]
  _≤_:=by
   have:=h.info_pos
   have:=h.ok.N_pos
   have:=h.ok.T_pos s
   have:=r.ε_pos
   have a:=h.low
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a ⊢
   linarith only [a,h.ok.steps,h.ok.climb s,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
private def tight (d:Drum n m) (μ:Measure (Room n)) (B t:ℝ):=
 {x | ∀ a b, |solo (run a b) x-avg μ (solo (run a b))| ≤ B/t+t*d.cost (run a b)}
private def quiet (d:Drum n m) (s:Stage r) μ:=
 tight d μ (4*r.N) (r.ε/4)∩tight d μ (4*r.N) s.T
private lemma tight_mass (A) (B) {t:ℝ} (ht:0<t):
  (d.loud A).real (tight d (d.loud A) B t)ᶜ≤((n:ℝ)+1)^2*(2*exp (-B)):=by
 let μ:=d.loud A
 let M (S):=avg μ (solo S)
 let R (S):=B/t+t*d.cost S
 have pair (S):
   μ.real {x | R S < |solo S x-M S|}≤2*exp (-B):=by
  have var:cvs μ (solo S) (solo S)=2*d.cost S:=
   (cvs_shift ..).trans (d.variance h.nonneg S)
  have e:t*R S=B+t^2*d.cost S:=by dsimp [R]; field_simp
  simp only [lt_abs,Set.ofPred_or,two_mul]
  refine (measureReal_union_le ..).trans (add_le_add
   (chernoff μ (t•solo S) (measurableSet_lt measurable_const (by fun_prop)) ?_)
   (chernoff μ ((-t)•solo S) (measurableSet_lt measurable_const (by fun_prop)) ?_))
  · intro x hx
    have g:R S<solo S x-avg μ (solo S):=hx
    simp [cg,var]
    linear_combination t*g-e
  · intro x hx
    have g:R S < -(solo S x-avg μ (solo S)):=hx
    simp [cg,var]
    linear_combination t*g-e
 calc
  _=μ.real (⋃ a, ⋃ b,{x | R (run a b) < |solo (run a b) x-M (run a b)|}):=by
   refine congrArg μ.real ?_
   ext
   simp [tight,R,M,μ]
  _ ≤ ∑ _:Time n, ∑ _:Time n,2*exp (-B):=
   (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ =>
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ => pair _))
  _=_:=by simp [Time,sq,mul_assoc]
lemma logn:log ((n:ℝ)+1)≤1100*r.L^2:=calc
 _≤log (4*s.T^10):=log_le_log (by positivity) (by
   linarith only [h.small,one_le_pow₀ (n:=10) (h.ok.T_one s)])
 _≤_:=by
  have:=h.ok.T_pos s
  simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
  linarith only [h.ok.steps,h.ok.cliff,h.ok.T_log s,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
private lemma quiet_mass (A):
  (d.loud A).real (quiet d s (d.loud A))ᶜ≤exp (-(r.N:ℝ)):=by
 rw [quiet,compl_inter]
 refine (measureReal_union_le ..).trans
  ((add_le_add (h.tight_mass A _ (div_pos r.ε_pos (by norm_num)))
   (h.tight_mass A _ (h.ok.T_pos s))).trans ?_)
 rw [← two_mul]
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [h.ok.steps,h.ok.cliff,h.logn]
variable {A:Finset (Fin n)} {x:Room n}
private lemma jump (q:x∈quiet d s (d.loud A)) (i) : |x i-d.drift| ≤ d.step^3:=by
 have u:=q.2 i.castSucc i.succ
 rw [run_succ le_rfl,run,Finset.sdiff_self] at u
 simp [solo,d.loud_avg h.nonneg,cost] at u
 rw [h.step]
 have:=h.ok.T_pos s
 have:=h.ok.N_pos
 have:=r.ε_pos
 have hi:(4*r.N+1+1)/s.T≤r.ε^3:=by
  refine le_trans (b:=100*r.N/s.T) ?_ ?_
  · gcongr; linarith only [h.ok.big_N]
  · (refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]); linarith only [h.ok.steps,h.ok.climb s]
 rw [add_div,add_div] at hi
 rw [abs_le]
 split at u <;> constructor <;>
  linarith only [abs_le.mp u,h.drift_small,h.drift_le,h.drift_pos,hi]
private lemma null_bound (q:x∈quiet d s (d.loud ∅)) (a b):
  d.gain (run a b) x≤(r.N:ℝ)^2-(1-r.ε/4)*d.cost (run a b):=by
 have u:=q.1 a b
 rw [d.loud_empty h.nonneg,solo_avg] at u
 rw [gain_eq]
 linarith only [abs_le.mp u,h.margin]
private lemma loud_bound {a} (q:x∈quiet d s (d.loud (span a)ᶜ)) (b):
  (1-r.ε/4)*d.cost (run a b)-(r.N:ℝ)^2≤d.gain (run a b) x:=by
 have u:=q.1 a b
 have e:avg (d.loud (span a)ᶜ) (solo (run a b))=2*d.cost (run a b):=by
  rw [solo,map_sum]
  calc
   _ = ∑ _∈run a b,2*d.drift:=
    Finset.sum_congr rfl fun i hi =>
     (d.loud_avg h.nonneg ..).trans (ite_eq_left (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2))
   _=_:=by rw [Finset.sum_const,nsmul_eq_mul,cost]; ring
 rw [e] at u
 rw [gain_eq]
 linarith only [abs_le.mp u,h.margin]
private lemma endpoint {a} (ha:d.Fits a):
  ∃ b,a≤b∧b.val≤a.val+d.quota ∧
   2*d.target≤(1-r.ε/4)*d.cost (run a b):=by
 let b:Time n:=⟨a.val+d.quota,Nat.lt_succ_of_le ha⟩
 have e:b.val=a.val+d.quota:=rfl
 have ab:a≤b:=Fin.le_def.mpr (Nat.le_add_right ..)
 refine ⟨b,ab,e.le,?_⟩
 rw [cost,card_run ab,e,Nat.add_sub_cancel_left]
 refine h.big.2.2.trans ?_
 rw [div_eq_inv_mul]
 have lo:2⁻¹≤1-r.ε/4:=by linarith only [r.ε_lt]
 exact mul_le_mul lo h.quota_low (by positivity) ((by norm_num:(0:ℝ)≤2⁻¹).trans lo)
private lemma takeover {a} (ha:d.Fits a) (q:x∈quiet d s (d.loud (span a)ᶜ)):
  ∃ k b,x∈d.beat k a b:=by
 obtain ⟨b,lo,hi,e⟩:=h.endpoint ha
 refine d.beat_exists (by linarith only [h.big]) lo hi (fun g => ?_) (h.jump q)
 linarith only [g.2,h.loud_bound q b,h.big,e]
private lemma reject {a} (ha:d.Fits a) (q:x∈quiet d s (d.loud ∅)):
  ∃ b,x∈d.beat false a b:=by
 obtain ⟨b,lo,hi,e⟩:=h.endpoint ha
 have far:d.gain (run a b) x∉d.inside:=by
  intro g; linarith only [g.1,h.null_bound q a b,h.big,h.step,r.ε_lt,e]
 obtain ⟨k,c,hc⟩:=d.beat_exists (by linarith only [h.big]) lo hi far (h.jump q)
 cases k
 · exact ⟨_,hc⟩
 · have nonneg:0≤(1-r.ε/4)*d.cost (run a c):=
    mul_nonneg (by linarith only [r.ε_lt]) (mul_nonneg (by positivity) h.drift_pos.le)
   linarith only [hc.2.2.1,h.null_bound q a c,h.big,nonneg]
private lemma cap_spare (j : ℕ) (hj : j ≤ m) :
  j*(d.step+d.step^3)≤(1-r.ε/2)*d.info:=by
 rw [h.step]
 have e:=r.ε_pos
 calc
  _ ≤ m * (r.ε+r.ε^3) := by gcongr
  _=(1+r.ε^2)*(m*r.ε):=by ring
  _≤(1+r.ε^2)*((1-r.ε)*d.info):=mul_le_mul_of_nonneg_left h.cap (by positivity)
  _≤_:=by
   rw [← mul_assoc]
   refine mul_le_mul_of_nonneg_right ?_ h.nonneg
   nlinarith only [r.ε_pos,r.ε_le,pow_nonneg e.le 3]
private lemma fits (q : x ∈ quiet d s (d.loud ∅)) {j : ℕ} (hj : j ≤ m) {a}
  (g : -(j*(d.step+d.step^3))≤d.gain (span a) x):d.Fits a:=by
 have eq:n*d.drift=d.info:=by rw [drift]; field_simp [h.n_pos.ne']
 suffices (a.val:ℝ)*d.drift+d.quota*d.drift≤d.info by
  rw [←add_mul, ←eq,mul_le_mul_iff_left₀ h.drift_pos] at this
  exact_mod_cast this
 have w:=h.null_bound q 0 a
 rw [run,span_zero,Finset.sdiff_empty,cost,card_span] at w
 have u:a.val*d.drift≤d.info:=by
  rw [← eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ a.isLt) h.drift_pos.le
 have:=mul_le_mul_of_nonneg_left u r.ε_pos.le
 linarith only [w,g,h.spare,h.cap_spare j hj,this]
private lemma queue (q : x ∈ quiet d s (d.loud ∅)) {j : ℕ} (hj : j ≤ m) :
  ∃ a,x∈d.offer j a ∧ -(j*(d.step+d.step^3))≤d.gain (span a) x:=by
 induction j with
 | zero =>
   refine ⟨0,?_,by simp [gain]⟩
   rw [offer]
   exact ⟨h.fits q hj (by simp [gain]),rfl⟩
 | succ j ih =>
   obtain ⟨a,hx,g⟩:=ih (Nat.le_of_succ_le hj)
   obtain ⟨b,hb⟩:=h.reject (fit hx) q
   have gb : -((j.succ:ℝ)*(d.step+d.step^3))≤d.gain (span b) x:=by
    have hd : -(d.step+d.step^3)≤d.gain (run a b) x:=hb.2.2.1
    rw [d.gain_run hb.1.1.le] at hd
    push_cast
    linarith only [hd,g]
   refine ⟨_,?_,gb⟩
   rw [offer]
   exact ⟨h.fits q hj gb,a,hb.1.1,hx,hb⟩
lemma offer_rate (j : ℕ) (hj : j ≤ m) :
  1-exp (-(r.N:ℝ))≤d.base.real (⋃ a,d.offer j a):=by
 rw [← d.loud_empty h.nonneg,sub_le_comm,
  ← probReal_univ (μ:=d.loud ∅),
  ← measureReal_compl (MeasurableSet.iUnion fun _ => (d.heard_offer ..).meas)]
 refine le_trans (measureReal_mono (compl_subset_compl.mpr ?_)) (h.quiet_mass ∅)
 intro x q
 obtain ⟨a,hx,_⟩:=h.queue q hj
 exact mem_iUnion.mpr ⟨a,hx⟩
lemma result_cover (j:ℕ) (a):
  let μ:=d.loud (span a)ᶜ
  μ.real (d.offer j a) ≤
   μ.real (⋃ b,d.result j false a b)+μ.real (⋃ b,d.result j true a b)+exp (-(r.N:ℝ)):=by
 intro μ
 refine le_trans ?_ (add_le_add (measureReal_union_le ..) (h.quiet_mass (span a)ᶜ))
 refine (measureReal_mono ?_).trans (measureReal_union_le ..)
 intro x hx
 by_cases q:x∈quiet d s (d.loud (span a)ᶜ)
 · obtain ⟨k,b,hb⟩:=h.takeover (fit hx) q
   left; cases k
   · exact Or.inl (mem_iUnion.mpr ⟨b,hx,hb⟩)
   · exact Or.inr (mem_iUnion.mpr ⟨b,hx,hb⟩)
 · exact Or.inr q
end Ready
end Drum
section
open SharedCat P2 Geo MeasureTheory Real Set
open scoped BigOperators
abbrev Form (K:Type):=StrongDual ℝ (K → ℝ)
structure Deck (X K:Type) (n:ℕ) where
 patch:(Fin n → Finset X) → Set K
 tap:Fin n → Geo.Signal X → Form K
 dep : ∀ (A:Fin n → Finset X) i u,u.support⊆A i →
  DependsOn (tap i u) (patch A)
variable {n:ℕ} {X K:Type} [Fintype K]
def Deck.mix (d:Deck X K n) (u:Fin n → Geo.Signal X):Form K:=
 ∑ i,d.tap i (u i)
omit [Fintype K] in
lemma Deck.mix_dep (d:Deck X K n) (A) {u:Fin n → Geo.Signal X}
  (h : ∀ i,(u i).support⊆A i):DependsOn (d.mix u) (d.patch A):=by
 intro x y e
 simp only [Deck.mix,sum_apply]
 exact Finset.sum_congr rfl (fun i _ => d.dep A i _ (h i) e)
structure Studio (X Y K:Type) [CompleteLattice Y] (n:ℕ)
  extends Deck X K n where
 port:K
 mic:K → Score Y
variable {Y:Type}
 [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
namespace Studio
structure Heard (d:Studio X Y K n) (G:Score X → Score Y) (W:ℝ)
  (A:Fin n → Finset X) (f:Score X) (t:Take Y K):Prop where
 sync : ∀ k∈d.patch A,t.mic k=d.mic k
 query:t.mic d.port=(G f).scale (√W)⁻¹
 variance:cvs t.law (coord d.port) (coord d.port)=f.inner f/W
 tap_port : ∀ i u,u.support⊆A i →
  cvs t.law (d.tap i u) (coord d.port)=against u f/n
 tap : ∀ i u j v,u.support⊆A i → v.support⊆A j →
  cvs t.law (d.tap i u) (d.tap j v)=if i=j then cov u v/n else 0
def Can (d:Studio X Y K n) (G:Score X → Score Y) (W:ℝ)
  (A:Fin n → Finset X):=
 ∀ f:Score X,f.Bounded → ∃ t,d.Heard G W A f t
namespace Heard
variable {d:Studio X Y K n} {G:Score X → Score Y} {W:ℝ}
 {A:Fin n → Finset X} {f:Score X} {t:Take Y K}
lemma tap_mix (h:d.Heard G W A f t)
  (i) {u:Geo.Signal X} (hu:u.support⊆A i)
  {v:Fin n → Geo.Signal X} (hv : ∀ j,(v j).support⊆A j):
  cvs t.law (d.tap i u) (d.mix v)=cov u (v i)/n:=by
 simp [Deck.mix,h.tap i u _ _ hu (hv _)]
lemma mix (h:d.Heard G W A f t) {u v:Fin n → Geo.Signal X}
  (hu : ∀ i,(u i).support⊆A i)
  (hv : ∀ i,(v i).support⊆A i):
  cvs t.law (d.mix u) (d.mix v)=𝔼 i,cov (u i) (v i):=by
 rw [Deck.mix,map_sum,sum_apply]
 simp [h.tap_mix _ (hu _) hv,← Finset.sum_div,Finset.expect_eq_sum_div_card]
lemma mix_port (h:d.Heard G W A f t) {u:Fin n → Geo.Signal X}
  (hu : ∀ i,(u i).support⊆A i):
  cvs t.law (d.mix u) (coord d.port)=𝔼 i,against (u i) f:=by
 rw [Deck.mix,map_sum,sum_apply]
 simp [h.tap_port _ _ (hu _),← Finset.sum_div,Finset.expect_eq_sum_div_card]
end Heard
namespace Build
open scoped Classical
abbrev Keys (n:ℕ) {X:Type} (D:Finset X):=Option (Fin n × ↥D)
omit [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private def atom (D:Finset X) (i:Fin n) (x:X):Form (Keys n D):=
 if h:x∈D then coord (some (i,⟨x,h⟩)) else 0
private def deck (D:Finset X):Deck X (Keys n D) n where
 patch A:={k | ∃ (i:Fin n) (x : ↥D),k=some (i,x)∧x.val∈A i}
 tap i u:=u.sum fun x c => c•atom D i x
 dep A i u h:=by
  intro a b e
  simp only [Finsupp.sum,sum_apply,smul_apply]
  refine Finset.sum_congr rfl fun x hx => congrArg (u x • ·) ?_
  rw [atom]
  split
  · exact e _ ⟨_,_,rfl,h hx⟩
  · rfl
private def lamp (i:Fin n) (x:X) (j:Fin n):Score X:=
 if i=j then Score.ind x else 0
private def studio (D:Finset X) (F:(Fin n → Score X) → Score Y)
  (W:ℝ):Studio X Y (Keys n D) n where
 toDeck:=deck D
 port:=none
 mic
  | none => 0
  | some (i,x) => (F (lamp i x.val)).scale (√W)⁻¹
private def castList (D:Finset X) (A:Fin n → Finset X) (f:Score X):
  Keys n D → Fin n → Score X
 | none => fun _ => f
 | some (i,x) => if x.val∈A i then lamp i x.val else 0
variable (D:Finset X) (A:Fin n → Finset X) (f:Score X)
private lemma castL2 (hf:f.Bounded) : ∀ k j,(castList D A f k j).L2:=by
 rintro (_|⟨i,x⟩) j
 · exact hf.l2
 rw [castList]
 split
 · rw [lamp]
   split
   · exact Score.ind_L2 _
   · exact .zero
 · exact Score.L2.zero
private lemma castFlat (hc : ∀ i,IsChain (· ≤ ·) (A i:Set X)) (j:Fin n):
  Score.Flat (fun k => castList D A f k j):=by
 obtain ⟨S,h,sub,hf⟩:=Score.exists_flatChain (hc j) f
 refine ⟨_,h,?_⟩
 rintro (_|⟨i,x⟩)
 · exact hf
 dsimp only
 rw [castList]
 split
 next hx =>
  rw [lamp]
  split
  next e =>
   subst i
   intro t
   rw [Score.level_ind]
   split_ifs
   · exact h.top_mem
   · exact sub hx
   · exact h.bot_mem
  · exact h.zero
 · exact h.zero
variable {D A f} {μ:Measure (Keys n D → ℝ)}
private def Pulse (A:Fin n → Finset X) (f:Score X) (μ:Measure (Keys n D → ℝ)):=
 ∀ k l,cvs μ (coord k) (coord l) =
  (𝔼 j,(castList D A f k j).inner (castList D A f l j))/size (⊤:X)
private lemma port_atom (sub : ∀ i,A i⊆D) (hf:f.Bounded) (h:Pulse A f μ)
  {i x} (hx:x∈A i):
  cvs μ (atom D i x) (coord none)=((f.restrict x).trace/size (⊤:X))/n:=by
 rw [atom,dite_eq_left (sub i hx),h]
 rw [Finset.expect_eq_sum_div_card,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
 · simp [castList,hx,lamp,Score.ind_inner hf.l2,Score.deg]
   ring
 · intro j _ hji
   simp [castList,hx,lamp,hji.symm]
private lemma pair_atom (sub : ∀ i,A i⊆D) (h:Pulse A f μ)
  {i x j y} (hx:x∈A i) (hy:y∈A j):
  cvs μ (atom D i x) (atom D j y) =
   if i=j then size (x⊓y)/size (⊤:X)/n else 0:=by
 rw [atom,dite_eq_left (sub i hx),atom,dite_eq_left (sub j hy),h]
 rw [Finset.expect_eq_sum_div_card,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
 · by_cases e:i=j
   · subst j; simp [castList,hx,hy,lamp]; ring
   · simp [castList,hx,hy,lamp,e,Ne.symm e]
 · intro j' _ hji
   simp [castList,hx,lamp,hji.symm]
private lemma channel_port (sub : ∀ i,A i⊆D) (hf:f.Bounded) (h:Pulse A f μ)
  (i:Fin n) (u:Geo.Signal X) (hu:u.support⊆A i):
  cvs μ ((deck D).tap i u) (coord none)=against u f/n:=by
 simp only [deck,Finsupp.sum,map_sum,sum_apply,against,Finset.sum_div]
 refine Finset.sum_congr rfl fun x hx => ?_
 rw [map_smul,smul_apply,port_atom sub hf h (hu hx),smul_eq_mul,mul_div_assoc]
private lemma channels (sub : ∀ i,A i⊆D) (h:Pulse A f μ)
  (i:Fin n) (u:Geo.Signal X) (j:Fin n) (v:Geo.Signal X)
  (hu:u.support⊆A i) (hv:v.support⊆A j):
  cvs μ ((deck D).tap i u) ((deck D).tap j v) =
   if i=j then cov u v/n else 0:=by
 simp only [deck,Finsupp.sum,cov]
 rw [map_sum (cvs μ),sum_apply]
 split
 next e =>
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul,smul_apply,smul_eq_mul,mul_div_assoc,Finset.sum_div,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [map_smul,pair_atom sub h (hu hx) (hv hy),ite_eq_left e,smul_eq_mul,mul_div_assoc]
 next e =>
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [map_smul (cvs μ),smul_apply,map_smul,pair_atom sub h (hu hx) (hv hy),ite_eq_right e]
  simp
private lemma can [CompleteSpace Y] [NeZero n] (sub : ∀ i,A i⊆D)
  (hc : ∀ i,IsChain (· ≤ ·) (A i:Set X)) {W:ℝ} (hw:size (⊤:X)=W)
  {F:(Fin n → Score X) → Score Y} {G:Score X → Score Y}
  (sp:Spreads F) (diag : ∀ f:Score X,f.L2 → F (fun _ => f)=G f):
  (studio D F W).Can G W A:=by
 intro f hf
 obtain ⟨t,m,v⟩:=sp.take _ (castL2 D A f hf) (castFlat D A f hc)
  (c:=fun _ => (√W)⁻¹) (fun _ => by positivity)
 have pulse:Pulse A f t.law:=fun k l => by
  have nn:0≤W:=hw ▸ size_nonneg _
  rw [v,← sq,inv_pow,sq_sqrt nn,hw,div_eq_inv_mul]
 refine ⟨t,?_,?_,?_,channel_port sub hf pulse,channels sub pulse⟩
 · rintro k ⟨i,x,rfl,hx⟩
   rw [m,castList,ite_eq_left hx]
   rfl
 · change t.mic none=_
   rw [m,castList,diag _ hf.l2]
 · change cvs t.law (coord none) (coord none)=_
   rw [pulse,hw]
   simp [castList]
end Build
lemma exists_can [CompleteSpace Y] {G:Score X → Score Y}
  (h:Broad G) {W:ℝ} (hw:size (⊤:X)=W) (k:ℕ)
  {L:Type} [Fintype L] (A:L → Fin (2^k) → Finset X)
  (hc : ∀ l i,IsChain (· ≤ ·) (A l i:Set X)):
  ∃ (K:Type) (_:Fintype K) (d:Studio X Y K (2^k)), ∀ l,d.Can G W (A l):=by
 classical
 let D:=Finset.univ.biUnion (fun l => Finset.univ.biUnion (A l))
 have sub l i:A l i⊆D:=fun _ hx =>
  Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_biUnion.mpr
   ⟨i,Finset.mem_univ _,hx⟩⟩
 obtain ⟨F,diag,sp⟩:=h k
 exact ⟨_,inferInstance,Build.studio D F W,fun l => Build.can (sub l) (hc l) hw sp diag⟩
end Studio
end
section
open SharedCat P2 ProbabilityTheory MeasureTheory Real Set History
section Debt
variable {Y K:Type} [CompleteLattice Y]
private def span (mic:K → Score Y):History K → Y×Y
 | [] => (⊥,⊤)
 | (i,t,true) :: h =>
   let (a,b):=span mic h
   (a,((mic i).level t⊓b)⊔a)
 | (i,t,false) :: h =>
   let (a,b):=span mic h
   (((mic i).level t⊓b)⊔a,b)
private lemma span_node (mic:K → Score Y) (f:K → Score Y) {s:Set K}
  (e : ∀ i∈s,f i=mic i) {h:History K} (on:On h s):
  Score.Node f (fun i (x:K → ℝ) => x i) (span mic h).1 (span mic h).2 (box h):=by
 induction h with
 | nil => exact .root
 | cons q h ih =>
   obtain ⟨i,t,b⟩:=q
   obtain ⟨hi,h'⟩:=on_cons.mp on
   cases b
   · have hc:{x:K → ℝ | t≤x i}ᶜ={x | x i<t}:=by ext; simp
     simpa [span,box,e i hi,hc] using (ih h').miss i t
   · simpa [span,box,e i hi] using (ih h').hit i t
variable [MetricSpace Y] [LengthLattice Y]
private def debit (mic:K → Score Y) (a b:Y) (h:History K):ℝ:=
 size ((a⊓(span mic h).2)⊔(span mic h).1) -
  size (((a⊓b)⊓(span mic h).2)⊔(span mic h).1)
private lemma budget_debit (mic:K → Score Y) (a b:Y):Budget (debit mic a b):=by
 constructor
 · exact fun _ => sub_nonneg.mpr (size_mono (sup_le_sup_right (inf_le_inf_right _ inf_le_left) _))
 intro h i t
 have rewrite (z u v:Y) (uv:u≤v):
   size ((z⊓v)⊔u)=size (z⊓v)-size (z⊓u)+size u:=by
  rw [← sub_eq_iff_eq_add, ← dirDist_eq_size_sup_sub,dirDist,
   inf_assoc,inf_eq_right.mpr uv]
 have e (l:History K):(span mic l).1≤(span mic l).2:=
  (span_node mic mic (s:=univ) (fun _ _ => rfl) (fun _ _ => trivial)).le
 simp only [debit,rewrite _ _ _ (e _)]
 simp only [span]
 exact le_of_eq (by ring)
end Debt
structure Show (Y K L:Type) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K] where
 port:K
 mic:K → Score Y
 feet:L → Set K
 scene:L → Set (K → ℝ)
 read:L → StrongDual ℝ (K → ℝ)
 back:L → Take Y K
 fork:Forkable feet scene
 meas : ∀ l,MeasurableSet (scene l)
 visible : ∀ l,DependsOn (· ∈ scene l) (feet l)
 audible : ∀ l,DependsOn (read l) (feet l)
 sync : ∀ l i,i∈feet l → (back l).mic i=mic i
 std : ∀ l,cvs (back l).law (read l) (read l)=1
 ae_exact : ∀ l, ∀ᵐ x ∂(back l).law,read l x=coord port x
variable {Y K L:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K]
namespace Show
variable (d:Show Y K L)
def witness (l:L):Score Y:=(d.back l).mic d.port
structure Loan (q:Score Y) (v:L → Take Y K):Prop where
 sync : ∀ l i,i∈d.feet l → (v l).mic i=d.mic i
 port : ∀ l,(v l).mic d.port=q
variable {d} {q:Score Y} {v:L → Take Y K}
lemma Loan.debt [Fintype L] (h:d.Loan q v) (a:Y) (s t:ℝ)
  (high : ∀ l,(d.witness l).level s≤a):
  ∑ l,(v l).law.real
   ((d.scene l∩{x | coord d.port x<t})∩{x | s≤d.read l x}) ≤
   dirDist a (q.level t):=by
 let b:=q.level t
 let A (l):={x | s≤d.read l x}
 let P:={x | coord d.port x<t}
 let Q:={x | coord d.port x<s}
 have ma (l):MeasurableSet (A l):=
  (d.read l).continuous.measurable measurableSet_Ici
 have mp:MeasurableSet P:=measurable_pi_apply _ measurableSet_Iio
 have mq:MeasurableSet Q:=measurable_pi_apply _ measurableSet_Iio
 have bg:=budget_debit d.mic a b
 rw [show dirDist a (q.level t)=debit d.mic a b [] by simp [b,debit,span,dirDist]]
 have hf:Forkable d.feet (fun l => d.scene l∩P∩A l):=
  d.fork.mono fun _ _ hx => hx.1.1
 refine hf.spend bg (fun l => (v l).law) (fun l => ((d.meas l).inter mp).inter (ma l)) _ ?_
 intro l _
 let u:=d.back l
 have fit:Fits (debit d.mic a b) (d.feet l)
   (fun B => (v l).law.real (B∩P)-u.law.real (B∩Q)):=by
  intro g on
  have vp:=span_node d.mic _ (h.sync l) on
  have up:=span_node d.mic _ (d.sync l) on
  dsimp only
  change (v l).law.real (_∩{x | x d.port<t})-u.law.real (_∩{x | x d.port<s})≤_
  rw [← (v l).plays (vp.miss d.port t), ← u.plays (up.miss d.port s),
   sub_sub_sub_cancel_left,h.port]
  exact sub_le_sub (size_mono (sup_le_sup_right (inf_le_inf_right _ (high l)) _))
   (size_mono (sup_le_sup_right (inf_le_inf_right _ inf_le_right) _))
 have dep:DependsOn (· ∈ A l) (d.feet l):=by
  intro x y e
  simp [A,d.audible l e]
 intro g on
 refine le_trans ?_ (fit.localize bg mp mq (ma l) dep g on)
 have hz:u.law.real (box g∩A l∩Q)=0:=by
  rw [measureReal_eq_zero_iff, ← compl_mem_ae_iff]
  filter_upwards [d.ae_exact l] with x hx
  rintro ⟨⟨_,ha⟩,hq⟩
  change s≤d.read l x at ha
  change coord d.port x<s at hq
  exact hq.not_ge (ha.trans hx.le)
 dsimp only
 rw [hz,sub_zero]
 exact measureReal_mono fun _ hx => ⟨⟨hx.1,hx.2.2⟩,hx.2.1.2⟩
def Covers (d:Show Y K L) {W:Type} (w:W → Score Y):=
 ∀ l,d.witness l∈Set.range w
def dividend (d:Show Y K L) (t:ℝ) (l:L):ℝ:=
 (d.back l).law.real (d.scene l∩{x | t≤d.read l x})
lemma dividend_nonneg (d:Show Y K L) (T:ℝ) (l:L):0≤d.dividend T l:=
 measureReal_nonneg
namespace Loan
variable [CompleteSpace Y]
lemma share (h:d.Loan q v) (l):Share (v l).law (d.back l).law (d.feet l):=
 (v l).share _ (fun i hi => by rw [h.sync l i hi,d.sync l i hi])
lemma std (h:d.Loan q v) (l):cvs (v l).law (d.read l) (d.read l)=1:=by
 rw [(h.share l).cvs_eq (d.audible l) (d.audible l),d.std]
lemma against (h:d.Loan q v) (l) {i} (hi:i∈d.feet l):
  cvs (v l).law (d.read l) (coord i)=(d.witness l).inner (d.mic i):=by
 rw [(h.share l).cvs_eq (d.audible l) (show DependsOn (coord i) (d.feet l) from
   fun _ _ e => e i hi),
  witness, ← d.sync _ _ hi, ← Take.cvs_mic,cvs_eq,cvs_eq]
 simp only [covariance, ←avg_eq,Take.avg_zero]
 refine integral_congr_ae ?_
 filter_upwards [d.ae_exact l] with x hx
 rw [hx]
lemma dividend_eq (h:d.Loan q v) (t l):
  d.dividend t l=(v l).law.real (d.scene l∩{x | t≤d.read l x}):=by
 symm
 refine congrArg ENNReal.toReal ((h.share l).measure_eq
  ((d.meas l).inter ((d.read l).continuous.measurable measurableSet_Ici)) ?_)
 intro x y e
 simp only [mem_inter_iff,d.visible l e]
 show (_∧t≤d.read l x)=(_∧t≤d.read l y)
 rw [d.audible l e]
variable {W:Type} [Fintype W] {w:W → Score Y} [Fintype L]
lemma tail (h:d.Loan q v) (cover:d.Covers w) (z:ℝ)
  (H:L → StrongDual ℝ (K → ℝ))
  (span : ∃ a b:ℝ, ∀ l,H l=a•d.read l+b•coord d.port)
  (A:L → Set (K → ℝ)) (ma : ∀ l,MeasurableSet (A l))
  (hz : ∀ l x,x∈A l → z≤H l x-cg (v l).law (H l)):
  ∑ l,(v l).law.real (d.scene l∩A l)≤exp (-z)*Fintype.card W:=by
 classical
 obtain ⟨a,b,hH⟩:=span
 let μ l:=(v l).law
 let ν:=fun l => shift (μ l) (H l)
 calc
  _≤exp (-z) * ∑ l,(ν l).real (d.scene l):=by
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun l _ => le_trans
    (real_le_shift (μ l) (H l) ((d.meas l).inter (ma l)) (fun x hx => hz l x hx.2)) ?_
   exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos _).le
  _≤_:=by
   refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
   choose tag ht using cover
   rw [←Finset.sum_fiberwise _ tag]
   refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => ?_) (by simp)
   refine d.fork.kraft ν d.meas _ ?_
   intro l hl l' hl' B mb dep
   refine Share.measure_eq ?_ mb dep
   have e:d.witness l=d.witness l':=by
    rw [← ht,← ht,(Finset.mem_filter.mp hl).2,(Finset.mem_filter.mp hl').2]
   have hs:Share (v l).law (v l').law (d.feet l∩d.feet l'):=
    (v l).share _ (fun i hi => by rw [h.sync _ _ hi.1,h.sync _ _ hi.2])
   refine hs.tilted fun i hi => ?_
   rw [hH,hH]
   simp only [map_add,add_apply,map_smul,smul_apply,h.against l hi.1,h.against l' hi.2,e,
    Take.cvs_mic,h.port,h.sync _ _ hi.1,h.sync _ _ hi.2]
end Loan
end Show
end
end Prob
section
open P2 SharedCat ProbabilityTheory MeasureTheory Real Set
open scoped BigOperators
variable {ι:Type} [Fintype ι] {r:Round ι} {s:Stage r}
variable {X:Type} [CompleteLattice X]
namespace Geo.Issue
variable (u:Issue s.race X)
abbrev Field:=(i:WithBot ι) → (u.g i).Candidate
abbrev Tag:=r.Bin×r.Cell×u.Field
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [LinearOrder ι]
def Active := ∃ Accept δ,u.OK Accept δ r.slack
end Geo.Issue
namespace Prob
open Geo
structure Queue (u:Issue s.race X) (n:ℕ) where
 tag:u.Tag
 play:Fin n → (i:WithBot ι) → (p:(u.g i).Seat) → Option ((u.g i).Bid p)
variable {u:Issue s.race X} {n:ℕ} {K:Type}
namespace Queue
variable (q:Queue u n) (e:u.Seed)
abbrev bin:r.Bin:=q.tag.1
abbrev cell:r.Cell:=q.tag.2.1
abbrev won:u.Field:=q.tag.2.2
abbrev page (j:Fin n):Geo.Page u.g:=
 ⟨q.bin,fun i => ⟨q.won i,q.play j i⟩⟩
def score:Score X:=u.sample e q.won q.bin q.cell
abbrev script (j:Fin n):=u.script e (q.page j)
def cuts (j:Fin n):=(q.script e j).cuts
variable (d:Deck X K n)
def feet:=d.patch (q.cuts e)
def read (c:r.Cell):=d.mix (fun j => (q.script e j).read c)
def key:=q.read e d q.cell
def pilot:=d.mix (fun j => (q.script e j).pilot)
def probe (i:WithBot ι) (p:(u.g i).Seat) (j:Fin n):=
 d.tap j ((q.script e j).probe i p)
variable [Fintype K]
open scoped Classical in
structure Portrait (μ:Measure (K → ℝ)):Prop where
 centered (Z):avg μ Z=0
 across (c c'):cvs μ (q.read e d c) (q.read e d c')=r.corr c c'
 pilot_var:cvs μ (q.pilot e d) (q.pilot e d)≤1
 pilot_key:
  s.T*cvs μ (q.pilot e d) (q.key e d)=u.intercept+u.gain*r.center q.bin q.cell
 probe_diag (i p) (hp:p≤(q.won i).1) (j j'):
  cvs μ (q.probe e d i p j) (q.probe e d i p j') =
   if j=j' then 2*(u.g i).info p/n else 0
 probe_pair {i i':WithBot ι} {p p'}
   (hne:(⟨i,p⟩:Σ i,(u.g i).Seat)≠⟨i',p'⟩) (j j'):
  cvs μ (q.probe e d i p j) (q.probe e d i' p' j')=0
 probe_pilot (i p j):cvs μ (q.probe e d i p j) (q.pilot e d)=0
 probe_read (i p j c):
  s.T*cvs μ (q.probe e d i p j) (q.read e d c) =
   if ((q.page j).slip i).active p then 2*(u.g i).info p/n else 0
end Queue
structure Playlist (u:Issue s.race X) (n:ℕ) (L:Type) where
 queue:L → Queue u n
 price:L → ℝ
 nonneg : ∀ l,0≤price l
namespace Playlist
variable {L:Type} (p:Playlist u n L)
def Playable:Prop:=
 ∀ (e:u.Seed) (K:Type) [Fintype K] (d:Deck X K n),
  ∃ scene:L → Set (K → ℝ),
   Forkable (fun l => (p.queue l).feet e d) scene ∧
   (∀ l,MeasurableSet (scene l)) ∧
   (∀ l,DependsOn (· ∈ scene l) ((p.queue l).feet e d)) ∧
   ∀ l μ [IsGaussian μ],(p.queue l).Portrait e d μ →
    ∀ {z:ℝ}, |z| ≤ log r.L →
     exp (-z)*p.price l≤μ.real (scene l∩{x | s.cut z≤(p.queue l).key e d x})
open scoped Classical in
def Rich [Fintype L]:Prop:=
 ∀ tag:u.Tag,((1-r.slack)*r.ε)^r.D*s.net tag.2.1 ≤
  ∑ l with (p.queue l).tag=tag,p.price l
end Playlist
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X]
namespace Queue
variable (q:Queue u n) (e:u.Seed)
def Q (f:Score X):=𝔼 j,(q.script e j).Q u.slope q.cell f
variable [LinearOrder ι]
lemma ok (h:u.Active) (j):
  (q.script e j).OK (q.page j) (u.sample e q.won q.bin) u.slope u.gain u.intercept:=
 let ⟨_,_,h⟩:=h
 h.script e (q.page j)
lemma chain (h:u.Active) (j):IsChain (· ≤ ·) (q.cuts e j:Set X):=
 (q.ok e h j).chain
lemma good (h:u.Active):
  (q.score e).Bounded∧(q.score e).inner (q.score e)=size (⊤:X):=
 let ⟨_,_,h⟩:=h
 let t:=h.sample e q.won q.bin q.cell
 ⟨t.bounded,t.norm⟩
private lemma rs (h:u.Active) (c:r.Cell) (j):
  ((q.script e j).read c).support⊆q.cuts e j:=
 (q.ok e h j).read_support c
private lemma ps (h:u.Active) (j):
  ((q.script e j).pilot).support⊆q.cuts e j:=
 (q.ok e h j).pilot_support
private lemma zs (h:u.Active) (i p j):
  ((q.script e j).probe i p).support⊆q.cuts e j:=
 (q.ok e h j).probe_support _ _
lemma read_dep (d:Deck X K n) (h:u.Active) (c):
  DependsOn (q.read e d c) (q.feet e d):=
 d.mix_dep _ (q.rs e h c)
lemma key_dep (d:Deck X K n) (h:u.Active):
  DependsOn (q.key e d) (q.feet e d):=q.read_dep e d h _
lemma pilot_dep (d:Deck X K n) (h:u.Active):
  DependsOn (q.pilot e d) (q.feet e d):=
 d.mix_dep _ (q.ps e h)
lemma probe_dep (d:Deck X K n) (h:u.Active) (i p j):
  DependsOn (q.probe e d i p j) (q.feet e d):=
 d.dep _ _ _ (q.zs e h i p j)
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
 [Fintype K] [NeZero n] {G:Score X → Score Y} {W:ℝ} {f:Score X}
 {d:Studio X Y K n} {t:Take Y K}
lemma portrait (h:u.Active) (ht:d.Heard G W (q.cuts e) f t):
  q.Portrait e d.toDeck t.law where
 centered:=t.avg_zero
 across c c':=by
  rw [read,read,ht.mix (q.rs e h _) (q.rs e h _),r.corr_def q.bin]
  refine Eq.trans ?_ (Fintype.expect_const (ι:=Fin n) _)
  exact Finset.expect_congr rfl fun j _ => (q.ok e h j).read_pair c c'
 pilot_var:=by
  rw [pilot,ht.mix (q.ps e h) (q.ps e h)]
  exact Finset.expect_le (Finset.univ_nonempty) fun j _ => (q.ok e h j).pilot_var
 pilot_key:=by
  rw [pilot,key,read,ht.mix (q.ps e h) (q.rs e h _),Finset.mul_expect]
  refine Eq.trans ?_ (Fintype.expect_const (ι:=Fin n) _)
  exact Finset.expect_congr rfl fun j _ => (q.ok e h j).pilot_read q.cell
 probe_diag i p hp j j':=by
  rw [probe,probe,ht.tap _ _ _ _ (q.zs e h _ _ _) (q.zs e h _ _ _)]
  split
  · subst j'; rw [(q.ok e h j).probe_var i p hp]
  · rfl
 probe_pair hne j j':=by
  rw [probe,probe,ht.tap _ _ _ _ (q.zs e h _ _ _) (q.zs e h _ _ _)]
  split
  · subst j'; rw [(q.ok e h j).probe_pair hne,zero_div]
  · rfl
 probe_pilot i p j:=by
  rw [probe,pilot,ht.tap_mix _ (q.zs e h _ _ _) (q.ps e h),
   (q.ok e h j).probe_pilot,zero_div]
 probe_read i p j c:=by
  erw [probe,read,ht.tap_mix _ (q.zs e h _ _ _) (q.rs e h _),← mul_div_assoc,
   show s.T=s.race.T from rfl,(q.ok e h j).probe_read]
  split <;> simp
lemma key_std (h:u.Active) (ht:d.Heard G W (q.cuts e) f t):
  cvs t.law (q.key e d.toDeck) (q.key e d.toDeck)=1:=by
 rw [key,(q.portrait e h ht).across,r.corr_self]
lemma key_exact (h:u.Active) (hw:0<W) (hX:size (⊤:X)=W)
  (ht:d.Heard G W (q.cuts e) (q.score e) t):
  ∀ᵐ x ∂t.law,q.key e d.toDeck x=coord d.port x:=by
 let U:=q.key e d.toDeck
 let V:=coord d.port
 have vv:cvs t.law V V=1:=by
  rw [show V=_ from rfl,ht.variance,(q.good e h).2,hX,div_self hw.ne']
 have uv:1≤cvs t.law U V:=by
  unfold U V
  rw [key,read,ht.mix_port (q.rs e h _)]
  exact Finset.le_expect Finset.univ_nonempty fun j _ => (q.ok e h j).witness_le q.cell
 have uu:=q.key_std e h ht
 have var:cvs t.law (U-V) (U-V)≤0:=by
  simp only [map_sub,sub_apply]
  rw [cvs_comm _ V U]
  change cvs t.law U U=_ at uu
  linarith only [uu,vv,uv]
 filter_upwards [ae_zero_of_sq _ _ (t.avg_zero _) var] with x hx
 exact sub_eq_zero.mp hx
omit [NeZero n] in
lemma key_query (h:u.Active) (ht:d.Heard G W (q.cuts e) f t):
  cvs t.law (q.key e d.toDeck) (coord d.port)=u.slope*q.Q e f:=by
 have hp:0<u.slope:=by obtain ⟨_,_,h⟩:=h; exact h.slope_pos
 rw [key,read,ht.mix_port (q.rs e h _),Q,Finset.mul_expect]
 exact Finset.expect_congr rfl fun j _ => (mul_div_cancel₀ _ hp.ne').symm
omit [NeZero n] in
lemma Q_mono (h:u.Active) {f g:Score X} (hf:f.Bounded) (hg:g.Bounded) (le:f≤g):
  q.Q e f≤q.Q e g:=
 Finset.expect_le_expect fun j _ => (q.ok e h j).q_mono _ hf hg le
lemma Q_shift (h:u.Active) {f:Score X} (hf:f.Bounded) (a:ℝ):
  q.Q e (f.shift a)=q.Q e f+a:=by
 unfold Q
 calc
  _=𝔼 j,((q.script e j).Q u.slope q.cell f+a):=
   Finset.expect_congr rfl fun j _ => (q.ok e h j).q_shift q.cell hf a
  _=_:=by simp [Finset.expect_add_distrib]
omit [NeZero n] in
lemma Q_scale (h:u.Active) (f:Score X) {a:ℝ} (ha:0≤a):
  q.Q e (f.scale a)=a*q.Q e f:=by
 unfold Q
 rw [Finset.mul_expect]
 exact Finset.expect_congr rfl fun j _ => (q.ok e h j).q_scale q.cell (u:=f) ha
omit [NeZero n] in
lemma Q_zero (h:u.Active):q.Q e 0=0:=by simpa using q.Q_scale e h 0 le_rfl
lemma Q_const (h:u.Active) (a:ℝ):q.Q e (Score.const a)=a:=by
 simpa [q.Q_zero e h] using q.Q_shift e h (f:=0) .zero a
omit [LinearOrder ι] in
lemma Q_credit {f:Score X} {b:r.Bin → (WithBot ι → r.Bin) → ℝ} (h:u.Credit f b):
  (𝔼 e,q.Q e f)≤b q.bin (fun i => (q.won i).1.1):=by
 unfold Q
 rw [Finset.expect_comm]
 exact Finset.expect_le Finset.univ_nonempty fun j _ => h.le (q.page j) q.cell
end Queue
end Prob
namespace Geo.Issue
variable (u:Issue s.race X)
def Full (n:ℕ):Prop:=
 ∃ (L:Type) (_:Fintype L) (p:Prob.Playlist u n L),p.Playable∧p.Rich
end Geo.Issue
end
end CurveBSD.BSD.H.Restrict
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Prob P2 SharedCat ProbabilityTheory MeasureTheory Real Set
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
namespace Stage
variable (s:Stage r)
def lacking (P:ℝ → Y) (z) (g:Score Y) (u:ℝ):=
 dirDist (P z) ((g.scale s.Δ⁻¹).level u)
lemma lacking_mono (P:ℝ → Y) (z) (g:Score Y):
  Monotone (s.lacking P z g):=fun _ _ h =>
 dirDist_mono le_rfl (Score.antitone _ h)
variable [CompleteSpace Y] {a t b:ℝ}
private lemma clip (hab:a≤b) (p:Y) (g:Score Y):
  ((g.restrict p⊔Score.const a)⊓Score.const b).L1 ∧
   (∫ u in a..b,dirDist p (g.level u)) =
    b*size p-((g.restrict p⊔Score.const a)⊓Score.const b).trace:=by
 let f:=(g.restrict p⊔Score.const a)⊓Score.const b
 have ha:Score.const a≤f:=le_inf le_sup_right (Score.const_mono hab)
 have hb:f≤Score.const b:=inf_le_right
 refine ⟨Score.Bounded.l1 ⟨_,_,ha,hb⟩,?_⟩
 have e:(∫ u in a..b,size (f.level u)) = ∫ u in a..b,size (p⊓g.level u):=by
  apply intervalIntegral.integral_congr_ae
  filter_upwards with u hu
  rw [uIoc_of_le hab] at hu
  simp [f,hu.1.not_ge,hu.2,size_Iic,inf_comm]
 change _=_-f.trace
 unfold dirDist
 rw [intervalIntegral.integral_sub intervalIntegrable_const
  (Antitone.intervalIntegrable (fun _ _ h => size_mono (inf_le_inf_left _ (g.antitone h)))),
  intervalIntegral.integral_const,Score.trace_interval hab ha hb,e,smul_eq_mul,
  show size (⊤:Iic p)=size p from size_Iic _]
 ring
private lemma cross_gap (hat:a≤t) (htb:t≤b) (p:Y) (g g':Score Y):
  b*size p-crossAt p g g' a t b =
   (∫ u in a..t,dirDist p (g.level u)) + ∫ u in t..b,dirDist p (g'.level u):=by
 rw [crossAt,Score.trace_shift (clip htb p g').1,(clip hat p g).2,(clip htb p g').2,
  show size (⊤:Iic p)=size p from size_Iic _]
 ring
lemma deficit_eq (hr:r.Ok) (P:ℝ → Y) (z) (g g':Score Y)
  (hat:a≤t) (htb:t≤b):
  s.deficit P g g' a t b z*(exp (-z)*s.advance) =
   (∫ u in a..t,s.lacking P z g u) + ∫ u in t..b,s.lacking P z g' u:=by
 rw [deficit,div_mul_cancel₀ _ (mul_pos (exp_pos _) (hr.advance_pos s)).ne',
  cross_gap hat htb]; rfl
lemma deficit_unit_le (hr:r.Ok) (P:ℝ → Y) (z) (g:Score Y):
  s.deficit P g g 0 0 1 z ≤ size (P z) / (exp (-z)*s.advance) := by
 rw [le_div_iff₀ (mul_pos (exp_pos _) (hr.advance_pos s)),
  deficit_eq s hr P z g g le_rfl zero_le_one,
  intervalIntegral.integral_same,zero_add]
 refine le_trans (intervalIntegral.integral_mono zero_le_one
  (s.lacking_mono P z g).intervalIntegrable intervalIntegrable_const
   (fun _ => dirDist_le_size ..)) (by simp)
private lemma deficit_lb (hr:r.Ok) (P:ℝ → Y) (z) (g g':Score Y)
  (hat:a≤t) (htb:t≤b)
  {L:Type} [Fintype L] (amt pred:L → ℝ) (err:ℝ)
  (hn : ∀ l,0≤amt l) (ha : ∀ l,a≤pred l)
  (h : ∀ u, (∑ l, (Ioi (pred l)).indicator (fun _ => amt l) u) ≤ s.lacking P z g u + err)
  (h' : ∀ u, (∑ l, (Ioi (pred l)).indicator (fun _ => amt l) u) ≤ s.lacking P z g' u + err) :
  ∑ l,amt l*max 0 (b-pred l) ≤
   s.deficit P g g' a t b z*(exp (-z)*s.advance)+(b-a)*err:=by
 let f l:=(Ioi (pred l)).indicator (fun _ => amt l)
 have mono l:Monotone (f l):=by
  intro x y xy
  by_cases hx:pred l<x
  · simp [f,hx,hx.trans_le xy]
  · simp [f,hx,indicator_nonneg (fun _ _ => hn l)]
 let claim u:=(∑ l,f l u)-err
 have sum_mono:Monotone (fun u => ∑ l,f l u):=fun _ _ xy =>
  Finset.sum_le_sum fun l _ => mono l xy
 have mono':Monotone claim:=fun _ _ xy => sub_le_sub (sum_mono xy) le_rfl
 have e l:(∫ u in a..b,f l u)=amt l*max 0 (b-pred l):=by
  rw [intervalIntegral.integral_of_le (hat.trans htb),setIntegral_indicator measurableSet_Ioi,
   Ioc_inter_Ioi,max_eq_right (ha l),setIntegral_const,volume_real_Ioc,
   smul_eq_mul,mul_comm,max_comm]
 have tot:(∫ u in a..b,claim u)=(∑ l,amt l*max 0 (b-pred l))-(b-a)*err:=by
  unfold claim
  rw [intervalIntegral.integral_sub sum_mono.intervalIntegrable intervalIntegrable_const,
   intervalIntegral.integral_finsetSum (fun l _ => (mono l).intervalIntegrable),
   intervalIntegral.integral_const,smul_eq_mul]
  simp only [e]
 rw [← sub_le_iff_le_add, ← tot,s.deficit_eq hr P z g g' hat htb,
  ← intervalIntegral.integral_add_adjacent_intervals
   (b:=t) mono'.intervalIntegrable mono'.intervalIntegrable]
 exact add_le_add
  (intervalIntegral.integral_mono hat mono'.intervalIntegrable
   (s.lacking_mono P z _).intervalIntegrable (fun u => sub_le_iff_le_add.mpr (h u)))
  (intervalIntegral.integral_mono htb mono'.intervalIntegrable
   (s.lacking_mono P z _).intervalIntegrable (fun u => sub_le_iff_le_add.mpr (h' u)))
end Stage
def Stage.penny (s:Stage r) (z:ℝ):=exp (-(s.T^2/2+z+r.N))
def Stage.Proxy (s:Stage r) (P:ℝ → Y) (f:Score Y):=
 ∀ {z : ℝ}, |z| ≤ log r.L → dirDist (f.level (s.cut z)) (P z) ≤ s.penny z
namespace Prob.Show
variable {K L:Type} [Fintype K] (d:Show Y K L) (s:Stage r)
structure Pool (P:ℝ → Y) {W:Type} [Fintype W] (w:W → Score Y):Prop where
 cover:d.Covers w
 count:s.q*(Fintype.card W:ℝ)≤r.M*(2*(r.k:ℝ))^r.D*s.advance
 proxy : ∀ i,s.Proxy P (w i)
def Forecast (g:Score Y) (pred:L → ℝ):Prop:=
 ∃ (v:L → Take Y K) (B:ℝ),0<B∧d.Loan (g.scale (√r.W)⁻¹) v ∧
  (∀ l,cvs (v l).law (coord d.port) (coord d.port)≤B^2) ∧
  ∀ l,s.T*cvs (v l).law (d.read l) (coord d.port)+(r.N+1)*B≤pred l*s.Λ
variable {s d} {P:ℝ → Y} {W:Type} [Fintype W] {w:W → Score Y}
private lemma Pool.buy (p:d.Pool s P w) {z} (hz : |z| ≤ log r.L):
  ∃ Q:Y,
   (∀ l,(d.witness l).level (s.cut z)≤Q) ∧
   dirDist Q (P z) ≤ s.penny z * Fintype.card W := by
 let f i:=(w i).level (s.cut z)
 refine ⟨Finset.univ.sup f,fun l => ?_,?_⟩
 · obtain ⟨i,hi⟩:=p.cover l
   rw [←hi]
   exact Finset.le_sup (f:=f) (Finset.mem_univ i)
 refine (dirDist_mono le_rfl (Finset.sup_le (s:=Finset.univ (α:=W)) fun _ _ => le_rfl)).trans ?_
 exact (dirDist_finset_sup_le ..).trans ((Finset.sum_le_sum fun i _ => p.proxy i hz).trans
  (by simp [mul_comm]))
variable [Fintype L] [CompleteSpace Y]
private lemma Forecast.claim (hr:r.Ok) (p:d.Pool s P w) {z} (hz : |z| ≤ log r.L)
  {g:Score Y} {pred:L → ℝ} (h:d.Forecast s g pred) (u:ℝ):
  (∑ l,(Ioi (pred l)).indicator (fun _ => d.dividend (s.cut z) l) u) ≤
   s.lacking P z g u+r.ε*(exp (-z)*s.advance):=by
 obtain ⟨v,B,hb,hv,hq,hpr⟩:=h
 let A l:={x | s.cut z≤d.read l x}∩{x | pred l*s.Λ≤coord d.port x}
 have tail : (∑ l, (v l).law.real (d.scene l ∩ A l)) ≤ s.penny z * Fintype.card W := by
  rw [Stage.penny]
  refine hv.tail p.cover _
   (fun l => s.T•d.read l+B⁻¹•coord d.port) ⟨_,_,fun _ => rfl⟩ A
   (fun _ => (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le measurable_const (by fun_prop))) ?_
  rintro l x ⟨high,pred⟩
  have a:=mul_le_mul_of_nonneg_left high (hr.T_pos s).le
  rw [hr.T_mul_cut] at a
  have b:=(hpr l).trans pred
  rw [cg_add]
  simp only [add_apply,smul_apply,cg,Take.avg_zero,map_smul,hv.std,smul_eq_mul]
  field_simp
  linear_combination (2*B^2)*a+(2*B)*b+hq l+sq_nonneg B
 let event l:=d.scene l∩{x | coord d.port x<u*s.Λ}∩{x | s.cut z≤d.read l x}
 obtain ⟨Q,high,cheap⟩:=p.buy hz
 calc
  _ ≤ ∑ l,((v l).law.real (event l)+(v l).law.real (d.scene l∩A l)):=by
   refine Finset.sum_le_sum fun l _ => ?_
   rw [indicator]
   split
   next hu =>
    rw [hv.dividend_eq]
    refine (measureReal_mono ?_).trans (measureReal_union_le ..)
    rintro x ⟨hx,k⟩
    rcases lt_or_ge (coord d.port x) (u*s.Λ) with g|g
    · exact Or.inl ⟨⟨hx,g⟩,k⟩
    · exact Or.inr ⟨hx,k,(mul_le_mul_of_nonneg_right
       (show pred l<u from hu).le (hr.Λ_pos s).le).trans g⟩
   · exact add_nonneg measureReal_nonneg measureReal_nonneg
  _≤(dirDist Q (P z)+s.lacking P z g u)+s.penny z*Fintype.card W:=by
   rw [Finset.sum_add_distrib]
   refine add_le_add ?_ tail
   have eq:(g.scale s.Δ⁻¹).level u=(g.scale (√r.W)⁻¹).level (u*s.Λ):=by
    rw [Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)),
     Score.level_scale _ (inv_pos.mpr (sqrt_pos_of_pos hr.W_pos)),
     div_inv_eq_mul,div_inv_eq_mul,Stage.Δ]
    congr 1
    ring
   rw [Stage.lacking,eq]
   exact (hv.debt Q (s.cut z) (u*s.Λ) high).trans (dirDist_triangle ..)
  _≤_:=by
   have eq:2*s.penny z*Fintype.card W =
     exp (-z)*(2*s.T*exp (-(r.N:ℝ))*(s.q*Fintype.card W)):=by
    have:=hr.T_pos s
    rw [Stage.penny,Stage.q,neg_add,neg_add,exp_add,exp_add]
    field_simp
   have tiny:2*s.penny z*Fintype.card W≤r.ε*(exp (-z)*s.advance):=by
    rw [eq,mul_left_comm r.ε]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have:=hr.T_pos s
    have:=hr.q_pos s
    refine (mul_le_mul ?_ p.count (by positivity)
     (show 0≤4*s.T*exp (-(r.N:ℝ)) by positivity)).trans ?_
    · gcongr; norm_num
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr.pool_margin s) (hr.advance_pos s).le
   linarith only [cheap,tiny]
lemma ledger (hr:r.Ok) {z} (hz : |z| ≤ log r.L)
  (p:d.Pool s P w) {g g':Score Y} {pred:L → ℝ}
  (h:d.Forecast s g pred) (h':d.Forecast s g' pred)
  {a t b:ℝ} (hat:a≤t) (htb:t≤b) (ha : ∀ l,a≤pred l):
  ∑ l,d.dividend (s.cut z) l*max 0 (b-pred l) ≤
   (s.deficit P g g' a t b z+(b-a)*r.ε)*(exp (-z)*s.advance):=by
 rw [add_mul,mul_assoc (b-a)]
 exact s.deficit_lb hr P z g g' hat htb _ _ _ (d.dividend_nonneg _) ha
  (h.claim hr p hz) (h'.claim hr p hz)
end Prob.Show
open Filter Topology
private lemma fray (t:ℝ) {z:ℝ} (hz:0<z):
  (gaussianReal 0 1).real (Icc (t-z) (t+z))≤2*z:=by
 rw [Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
  ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
 calc
  _ ≤ ∫ _ in Icc (t-z) (t+z),(1:ℝ):=
   integral_mono (integrable_gaussianPDFReal _ _).restrict (integrable_const _) fun x => by
    rw [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,mul_one]
    refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans ?_
    · exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith only [two_le_pi]))
    · exact exp_le_one_iff.mpr (by nlinarith)
  _=_:=by rw [setIntegral_const,volume_real_Icc_of_le (by linarith),smul_eq_mul]; ring
variable [CompleteSpace Y]
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 {G:Score X → Score Y}
private lemma ledgerCharge (h:Broad G) {a z:ℝ} (ha:0≤a) (hz:0<z)
  {f g:Score X} (hf:f.L2) (hg:g.L2) (hunit:a^2*f.inner f=1)
  (hfg:f.d₂ g≤z^2) (t:ℝ):
  dirDist (((G f).scale a).level t) (((G g).scale a).level t)≤2*z+a^2*z^2:=by
 obtain ⟨u,ef,eg,vf,vg,c⟩:=h.duet hf hg ha ha
 rw [←ef, ←eg,u.gap]
 let Z:StrongDual ℝ (Bool → ℝ):=coord false-coord true
 have var:Var[Z; u.law]/z^2≤a^2*z^2:=by
  have eq:cvs u.law Z Z=a^2*(f.d₂ g)^2:=by
   rw [Score.d₂_sq_inner hf hg]
   simp only [Z,map_sub,sub_apply]
   rw [cvs_comm _ (coord true) (coord false),vf,vg,c]
   ring
  rw [← cvs_self,eq,div_le_iff₀ (by positivity),mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (Score.d₂_nonneg ..) hfg 2) (sq_nonneg _)
 have memZ:MemLp Z 2 u.law:=(memLp_id u.law).continuousLinearMap_comp _
 have cheb:=meas_ge_le_variance_div_sq memZ hz
 simp only [← avg_eq,u.avg_zero,sub_zero] at cheb
 have tail:u.law.real {x | z ≤ |Z x|}≤a^2*z^2:=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (cheb.trans (ENNReal.ofReal_le_ofReal var))
 have law:u.law.map (coord false)=gaussianReal 0 1:=by
  simpa only [u.avg_zero,vf,hunit,toNNReal_one] using map_normal u.law (coord false)
 refine le_trans ?_ (add_le_add (fray t hz) (le_refl _))
 rw [←law,map_measureReal_apply (by fun_prop) measurableSet_Icc]
 refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add le_rfl tail))
 rintro x ⟨(hl:t≤coord false x),(hr:coord true x<t)⟩
 rcases le_total (coord false x) (t+z) with e | e
 · exact Or.inl ⟨by linarith,e⟩
 · exact Or.inr (le_trans (by linarith:z≤coord false x-coord true x) (le_abs_self _))
lemma Round.proxy_exists (hr:r.Ok) (hX:size (⊤:X)=r.W)
  (h:Broad G) (P:Stage r → ℝ → Y):
  ∃ δ:ℝ,0<δ ∧ ∀ (s:Stage r) (f:Score X),Geo.Approximate f (r.Permit G P s) δ →
   s.Proxy (P s) ((G f).scale (√r.W)⁻¹):=by
 let a:=(√r.W)⁻¹
 have ev : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ s:Stage r,
   2*z+a^2*z^2 ≤ s.penny (log r.L):=by
  have h:Tendsto (fun z => 2*z+a^2*z^2) (𝓝 0) (𝓝 0):=by
   simpa using (show Continuous (fun z => 2*z+a^2*z^2) from by fun_prop).tendsto 0
  exact eventually_all.mpr fun s =>
   (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (exp_pos _))
 obtain ⟨z,hz,he⟩:=(eventually_mem_nhdsWithin.and ev).exists
 change 0<z at hz
 refine ⟨z^2,by positivity,?_⟩
 rintro s f ⟨hf,hn,g,⟨hg,ok⟩,hfg⟩
 have hu:a^2*f.inner f=1:=by simp [a,hn,hX,sq_sqrt hr.W_pos.le,hr.W_pos.ne']
 intro y hy
 refine (dirDist_mono le_rfl (ok y)).trans
  ((ledgerCharge h (by unfold a; positivity) hz hf.l2 hg.l2 hu hfg (s.cut y)).trans
   ((he s).trans ?_))
 exact exp_le_exp.mpr (by linarith only [abs_le.mp hy])
lemma Prob.square_bound {f:Score X} {B:ℝ}
  (hl:Score.const (-B)≤f) (hu:f≤Score.const B):
  f.inner f ≤ size (⊤:X) * B^2 := by
 rw [Score.inner_self,← f.law_univ,← smul_eq_mul,← integral_const]
 refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  (integrable_const _) ?_
 filter_upwards [(f.const_le_iff_ae _).mp hl,(f.le_const_iff_ae _).mp hu] with x hx hx'
 nlinarith only [hx,hx']
end CurveBSD.BSD.H.Restrict
end
end
