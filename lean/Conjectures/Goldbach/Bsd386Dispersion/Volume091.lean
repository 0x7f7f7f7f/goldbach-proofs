import Conjectures.Goldbach.Bsd386Dispersion.Volume081
import Conjectures.Goldbach.Bsd386Dispersion.Volume082
import Conjectures.Goldbach.Bsd386Dispersion.Volume087
import Conjectures.Goldbach.Bsd386Dispersion.Volume088
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
section Penalty
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
private lemma pair (a b c:L):
  size (c ⊓ a) + size (c ⊓ b) ≤ size (c ⊓ (a ⊓ b)) + size (c ⊓ (a ⊔ b)) := by
 rw [← size_inf_add_size_sup]
 exact add_le_add
  (size_mono (le_inf (le_trans inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)))
  (size_mono (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)))
def Penalizes (a b z:L) (s:ℝ):Prop:=
 ∀ c:L,dist c z +
  (2*size (c⊓a)+2*size (c⊓b)-s*size c) ≤
  2*size (z⊓a)+2*size (z⊓b)-s*size z
lemma penalizes_inf (a b:L):Penalizes a b (a⊓b) 3:=by
 intro c
 rw [LengthLattice.dist_eq,inf_of_le_left (inf_le_left (a:=a) (b:=b)),
  inf_of_le_left (inf_le_right (a:=a) (b:=b))]
 linarith only [pair a b c,size_mono (show c⊓(a⊔b)≤c from inf_le_left),
  size_inf_add_size_sup c (a⊓b)]
lemma penalizes_sup (a b:L):Penalizes a b (a⊔b) 1:=by
 intro c
 rw [LengthLattice.dist_eq,inf_of_le_right (le_sup_left (a:=a) (b:=b)),
  inf_of_le_right (le_sup_right (a:=a) (b:=b))]
 linarith only [pair a b c,size_mono (show c⊓(a⊓b)≤a⊓b from inf_le_right),
  size_inf_add_size_sup c (a⊔b),size_inf_add_size_sup a b]
open scoped NNReal
lemma Penalizes.bound {a b z:L} {s:ℝ} (h:Penalizes a b z s)
  (d:Degree L) (hz:d.Rat z) (nonpos : ∀ x,d x≤0)
  (w:ℝ≥0) {c}
  (win:(d.tilt [(a,2*w),(b,2*w)]).Wins (w*s) c):
  w*dist c z ≤ -d.val z:=by
 have hc:=(Degree.tilt_rat ..).mp win.rat
 have k:=(Degree.le_call (hz.tilt _) _).trans win.2.ge
 rw [Degree.tilt_val _ _ hz,Degree.tilt_val _ _ hc] at k
 simp only [Tilt.score_cons,Tilt.score_nil,NNReal.coe_mul,NNReal.coe_ofNat] at k
 linarith only [k,hc.ge_iff.mp (nonpos c),mul_le_mul_of_nonneg_left (h c) w.coe_nonneg]
end Penalty
namespace Setup
variable (P:Setup) {X Y:P.R}
def keep (X:P.R):Set (P.LC X):=closure (Set.range Req.cut)
lemma closed (X:P.R):IsClosed (P.keep X):=isClosed_closure
lemma keep_cut (i:Req P X):i.cut∈P.keep X:=subset_closure ⟨_,rfl⟩
lemma of_closed {a:P.LC X} (ha:a∈P.keep X) {q:P.LC X → Prop}
  (closed:IsClosed {b | q b}) (h : ∀ i:Req P X,q i.cut):q a:=
 closure_minimal (Set.range_subset_iff.mpr h) closed ha
lemma of_closed₂ {a:P.LC X} {b:P.LC Y} (ha:a∈P.keep X) (hb:b∈P.keep Y)
  {q:P.LC X → P.LC Y → Prop}
  (closed:IsClosed {p:P.LC X×P.LC Y | q p.1 p.2})
  (h : ∀ (i:Req P X) (j:Req P Y),q i.cut j.cut):q a b:=
 P.of_closed ha (q:=(q · b)) (closed.preimage (continuous_id.prodMk continuous_const))
  (fun i ↦ P.of_closed hb (q:=q i.cut)
   (closed.preimage (continuous_const.prodMk continuous_id)) (h i))
lemma keep_free {a:P.LC X} (ha:a∈P.keep X):P.Free a:=
 P.of_closed ha (P.orth_closed ..) (fun i ↦ P.free i.key)
lemma keep_gap {a:P.LC X} {b:P.LC Y} (ha:a∈P.keep X) (hb:b∈P.keep Y):
  P.gap a b=0:=
 P.of_closed ha (q:=fun z ↦ P.gap z b=0)
  (isClosed_eq (P.gap_cont ..) continuous_const)
  (fun i ↦ (P.gap_comm ..).trans (P.keep_free hb i.key trivial))
lemma keep_penalty (a b:Aim P X) {z:P.LC X} {s}
  (h:Penalizes a.cut b.cut z s) (hz:(P.δ (P.base X)).Rat z):
  z∈P.keep X:=by
 rw [keep,Metric.mem_closure_iff]
 intro ε he
 obtain ⟨w,u⟩:=exists_gt (max 0 (- (P.δ (P.base X)).val z/ε))
 obtain ⟨hw,k⟩:=max_lt_iff.mp u
 let w':NNReal:=⟨w,hw.le⟩
 have win:=Req.form_wins (P.base X) [(a,2*w'),(b,2*w')] (w*s)
 have le:=h.bound _ hz (P.neutral X) w' win
 exact ⟨_,⟨_,rfl⟩,(dist_comm ..).trans_lt
  ((mul_lt_mul_iff_right₀ hw).mp (le.trans_lt ((div_lt_iff₀ he).mp k)))⟩
lemma keep_aim (a:Aim P X) {x:P.Mark X} (ha:(P.δ x).Rat a.cut):
  a.cut∈P.keep X:=
 P.keep_penalty a a (s:=3) (by simpa only [inf_idem] using penalizes_inf a.cut a.cut)
  (P.δ_rat x _ ha)
lemma keep_old {x:P.Mark X} {a} (ha:(P.d x).Rat a):
  P.old a∈P.keep X:=by
 rw [← Aim.cut_old]
 apply P.keep_aim _ (x:=x)
 rw [Aim.cut_old]
 exact P.old_rat ha
lemma keep_inf {a b:P.LC X} (ha:a∈P.keep X) (hb:b∈P.keep X):
  a⊓b∈P.keep X:=
 P.of_closed₂ ha hb (q:=fun a b ↦ a⊓b∈P.keep X)
  ((P.closed X).preimage (continuous_fst.inf continuous_snd))
  (fun i j ↦ P.keep_penalty (.direct i) (.direct j) (penalizes_inf _ _)
   ((i.rat _).inf (j.rat _)))
lemma keep_sup {a b:P.LC X} (ha:a∈P.keep X) (hb:b∈P.keep X):
  a⊔b∈P.keep X:=
 P.of_closed₂ ha hb (q:=fun a b ↦ a⊔b∈P.keep X)
  ((P.closed X).preimage (continuous_fst.sup continuous_snd))
  (fun i j ↦ P.keep_penalty (.direct i) (.direct j) (penalizes_sup _ _)
   ((i.rat _).sup (j.rat _)))
lemma rat_sum (x:P.Mark X) (y:P.Mark Y) (a:P.LC X) (b:P.LC Y):
  (P.δ (P.D.add x y)).Rat (sumCut P.J a b) ↔ (P.δ x).Rat a∧(P.δ y).Rat b:=by
 rw [Degree.Rat,δ,P.system.sum,WithBot.add_ne_bot]
 rfl
lemma rat_graph (f:X ⟶ Y) (z):
  (P.δ z).Rat (graphCut P.J (P.J.map f)):=by
 rw [← P.old_graph]
 exact P.δ_rat _ _ (P.old_rat (P.ready.graph f))
lemma rat_pull (f:X ⟶ Y) (x:P.Mark X) (y:P.Mark Y) {b} (hb:(P.δ y).Rat b):
  (P.δ x).Rat (b.pull (P.J.map f)):=by
 refine ((P.rat_sum x y _ ⊤).mp ?_).1
 rw [graph_pull]
 exact ((P.rat_sum ..).mpr ⟨(P.δ x).rat_bot,(P.δ y).rat_top⟩).sup
  ((P.rat_graph f _).inf ((P.rat_sum ..).mpr ⟨(P.δ x).rat_top,hb⟩))
lemma keep_pull (f:X ⟶ Y) {b} (hb:b∈P.keep Y):
  b.pull (P.J.map f)∈P.keep X:=by
 refine P.of_closed hb (q:=fun b ↦ b.pull (P.J.map f)∈P.keep X)
  ((P.closed X).preimage (continuous_pull _)) (fun i ↦ ?_)
 rw [← Aim.cut_pull]
 apply P.keep_aim _ (x:=P.base X)
 rw [Aim.cut_pull]
 exact P.rat_pull f _ (P.base Y) (i.rat _)
lemma keep_left (Y:P.R) {a} (ha:a∈P.keep X):
  P.cyl.left Y a∈P.keep _:=by
 refine P.of_closed ha (q:=fun a ↦ P.cyl.left Y a∈P.keep _)
  ((P.closed _).preimage (P.left_cont X Y)) (fun i ↦ ?_)
 rw [← Aim.cut_left]
 apply P.keep_aim _ (x:=P.mul (P.base X) (P.base Y))
 rw [Aim.cut_left]
 exact Degree.rat_of_le (P.δ_left _ _ (i.rat _))
lemma retains:P.cyl.Retains P.keep where
 closed:=P.closed
 bot X:=by simpa [old] using! P.keep_old (P.d (P.base X)).rat_bot
 top X:=by simpa [old] using! P.keep_old (P.d (P.base X)).rat_top
 sup:=P.keep_sup
 inf:=P.keep_inf
 pull:=P.keep_pull
 left:=P.keep_left
 len_unit:=(P.len_J _).trans P.unit
 size_rect ha hb:=sub_eq_zero.mp (P.keep_gap ha hb)
end Setup
end Election
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Setup
variable (P:Setup) {X Y Z:P.R}
variable (T:P.cyl.Tensorization)
abbrev K (X:P.R):=Subobject (T.E.obj X)
abbrev finalDegree (x:P.Mark X):Degree (P.K T X):=
 (T.restrict P.system).degree x
lemma final_apply (x:P.Mark X) (a):
  P.finalDegree T x a=P.δ x (T.cut a):=rfl
lemma final_val (x:P.Mark X) (a):
  (P.finalDegree T x).val a=(P.δ x).val (T.cut a):=rfl
lemma final_size (X:P.R):size (⊤:P.K T X)=P.m X:=by
 rw [SharedCat.size_top,T.len_obj,P.len_J]
lemma cut_score (p:Tilt (P.K T X)) (a:P.K T X):
  (p.via T.cut).score (T.cut a)=p.score a:=by
 induction p with
 | nil => rfl
 | cons i p ih => rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons, ← T.cut_inf,
    T.size_cut,ih]
lemma cut_tilt (x:P.Mark X) (p:Tilt (P.K T X)) (a:P.K T X):
  (P.δ x).tilt (p.via T.cut) (T.cut a)=(P.finalDegree T x).tilt p a:=by
 rw [Degree.tilt_apply,Degree.tilt_apply,P.cut_score,P.final_apply]
lemma cut_call (x:P.Mark X) (p:Tilt (P.K T X)) (s:ℝ):
  ((P.finalDegree T x).tilt p).call s≤((P.δ x).tilt (p.via T.cut)).call s:=by
 refine Degree.call_le fun a ha ↦ ?_
 obtain ⟨hr,hv⟩:=Degree.coe_le_iff.mp (ha.coe.le.trans (P.cut_tilt T x p a).ge)
 rw [← T.size_cut a]
 exact (sub_le_sub hv le_rfl).trans (Degree.le_call hr s)
variable (eq:T.cuts=P.keep)
include eq
lemma keep_iff (a:P.LC X):
  a∈P.keep X ↔ ∃ b:P.K T X,T.cut b=a:=by rw [← eq]; rfl
def gen (i:Req P X):=((P.keep_iff T eq _).mp (P.keep_cut i)).choose
lemma cut_gen (i:Req P X):T.cut (P.gen T eq i)=i.cut:=
 ((P.keep_iff T eq _).mp (P.keep_cut i)).choose_spec
lemma gen_dense (X:P.R):DenseRange (P.gen T eq (X:=X)):=by
 intro a
 have ha:=(P.keep_iff T eq _).mpr ⟨a,rfl⟩
 rw [keep,Metric.mem_closure_iff] at ha
 refine Metric.mem_closure_iff.mpr fun ε he ↦ ?_
 obtain ⟨-,⟨i,rfl⟩,h⟩:=ha ε he
 exact ⟨_,⟨i,rfl⟩,by rwa [← T.isometry_cut.dist_eq,P.cut_gen]⟩
abbrev restricted (x:P.Mark X) (p:Tilt (Req P X)):=
 (P.finalDegree T x).tilt (p.via (P.gen T eq))
lemma call_eq (x:P.Mark X) (p:Tilt (Req P X)):
  (P.restricted T eq x p).call=(P.tilt x p).call:=by
 have e:(p.via (P.gen T eq)).via T.cut=p.via Req.cut:=by
  simp only [Tilt.via_via,Function.comp_def,P.cut_gen]
 funext s
 apply le_antisymm
 · rw [tilt, ← e]
   exact P.cut_call T ..
 have win:=P.ask_win x p s
 let i:=P.ask x p s
 let a:=P.gen T eq i
 have de:P.tilt x p i.cut=P.restricted T eq x p a:=by
  rw [tilt, ← e, ← P.cut_gen T eq i]
  exact P.cut_tilt T ..
 obtain ⟨hr,hv⟩:=Degree.coe_le_iff.mp (win.rat.coe.le.trans de.le)
 have sz:=T.size_cut (P.gen T eq i)
 rw [P.cut_gen] at sz
 rw [← win.2,sz]
 exact (sub_le_sub hv le_rfl).trans (Degree.le_call hr s)
lemma law_eq (x:P.Mark X) (p:Tilt (Req P X)):
  (P.restricted T eq x p).law=(P.tilt x p).law:=by
 refine Degree.law_eq _ (P.tilt x p).integrable fun s ↦ ?_
 rw [Degree.integral_call,P.call_eq]
lemma conv_eq (x:P.Mark X) (y:P.Mark Y) (p) (q) (s):
  (P.restricted T eq x p).conv (P.restricted T eq y q) s =
   (P.tilt x p).conv (P.tilt y q) s:=by
 rw [Degree.conv,Degree.conv,P.call_eq,P.law_eq]
lemma upper_gen (x:P.Mark X) (y:P.Mark Y)
  (p:Tilt (Req P X)) (q:Tilt (Req P Y)) (s:ℝ):
  ((P.finalDegree T (P.mul x y)).tilt
   ((p.via (P.gen T eq)).via (leftCut T.E Y) ++
    (q.via (P.gen T eq)).via (rightCut T.E X))).call s ≤
  (P.restricted T eq x p).conv (P.restricted T eq y q) s:=by
 rw [P.conv_eq]
 apply (P.cut_call T ..).trans
 simpa only [Tilt.via_append,Tilt.via_via,Function.comp_def,T.cut_leftCut,
  T.cut_rightCut,P.cut_gen] using P.upper x y p q s
lemma ops (X Y:P.R):FrameOps (leftCut T.E Y) (rightCut T.E X) where
 l_inf a b:=T.cut_injective (by simp only [T.cut_inf,T.cut_leftCut]; exact P.cyl.left_inf Y (T.cut a) (T.cut b))
 l_sup a b:=T.cut_injective (by simp only [T.cut_sup,T.cut_leftCut]; exact P.cyl.left_sup Y (T.cut a) (T.cut b))
 l_top:=T.cut_injective (by simp [T.cut_leftCut]; exact P.cyl.left_top X Y)
 r_inf a b:=T.cut_injective (by simp only [T.cut_inf,T.cut_rightCut]; exact P.cyl.right_inf X (T.cut a) (T.cut b))
 r_sup a b:=T.cut_injective (by simp only [T.cut_sup,T.cut_rightCut]; exact P.cyl.right_sup X (T.cut a) (T.cut b))
 r_top:=T.cut_injective (by simp [T.cut_rightCut]; exact P.cyl.right_top X Y)
 rect a b:=by
  rw [← T.size_cut,T.cut_inf,T.cut_leftCut,T.cut_rightCut, ← T.size_cut a, ← T.size_cut b]
  exact P.retains.size_rect ((P.keep_iff T eq _).mpr ⟨_,rfl⟩) ((P.keep_iff T eq _).mpr ⟨_,rfl⟩)
lemma framed (x:P.Mark X) (y:P.Mark Y):
  Frame (P.finalDegree T x) (P.finalDegree T y) (P.finalDegree T (P.mul x y))
   (leftCut T.E Y) (rightCut T.E X) where
 toFrameOps:=P.ops T eq ..
 upper:=DenseTest.upper _ _ _ (P.ops T eq X Y)
  (P.gen_dense T eq X) (P.gen_dense T eq Y) (P.upper_gen T eq x y)
 lower_l a ha:=by
  rw [P.final_apply,T.cut_leftCut,P.final_size,P.final_val,P.final_val,
   T.cut_top, ← T.size_cut a]
  exact P.δ_left x y ha
 lower_r b hb:=by
  rw [P.final_apply,T.cut_rightCut,P.final_size,P.final_val,P.final_val,
   T.cut_top, ← T.size_cut b,mul_comm,mul_comm (P.m X),add_comm]
  exact P.δ_right x y hb
omit eq
def span:Span P.F where
 B:=T.G
 P:=T.E
 I:=P.I
 old:=P.lift
 fresh:=T.π
 len_old:=P.len_lift
 len_fresh:=T.len_π
 iso:=T.e.symm
lemma match_iff (a:P.Cut X) (b:P.K T X):
  (P.span T).Match a b ↔ T.cut b=P.old a:=by
 change (P.old a).push (T.iso X).inv=b.fmap T.π ↔
  (b.fmap T.π).push (T.iso X).hom=P.old a
 constructor
 · intro h
   rw [← h, ← Subobject.push_comp,Iso.inv_hom_id,Subobject.push_id]
 · intro h
   rw [← h, ← Subobject.push_comp,Iso.hom_inv_id,Subobject.push_id]
def extension (eq:T.cuts=P.keep):Extension P.ready where
 toSpan:=P.span T
 scheme:=T.restrict P.system
 framed:=P.framed T eq
 exists_match x a ha:=by
  obtain ⟨b,h⟩:=(P.keep_iff T eq _).mp (P.keep_old ha)
  exact ⟨b,(P.match_iff T a b).mpr h⟩
 match_left {X a b} h Y:=by
  refine (P.match_iff T (leftCut P.F Y a) (leftCut T.E Y b)).mpr ?_
  erw [T.cut_leftCut,(P.match_iff T a b).mp h,P.left_old,Cyl.ofBraided_left]
 match_right {Y a b} h X:=by
  refine (P.match_iff T (rightCut P.F X a) (rightCut T.E X b)).mpr ?_
  erw [T.cut_rightCut,(P.match_iff T a b).mp h,P.right_old,Cyl.ofBraided_right]
 top x:=by
  change P.finalDegree T x ⊤=P.d x ⊤
  rw [P.final_apply,T.cut_top, ← (P.δ x).rat_top.coe,P.δ_top,(P.d x).rat_top.coe]
 base_nonpos X b:=P.neutral X (T.cut b)
 lower {X} x {a b} h:=by
  change P.d x a≤P.δ x (T.cut b)
  rw [(P.match_iff T a b).mp h]
  exact P.δ_old x a
 difference {X} x y {a b} h ha:=by
  change (P.δ x).val (T.cut b)-(P.δ y).val (T.cut b)=_
  rw [(P.match_iff T a b).mp h]
  exact P.δ_difference x y ha
lemma exists_extension:Nonempty (Extension P.ready):=by
 obtain ⟨T,h⟩:=P.retains.tensorize
 exact ⟨P.extension T h⟩
end Setup
end Election
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
variable [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
  [Length.Complete G] [Length.Multiplicative G] [F.Braided]
lemma extension_impl {s:Scheme D F} (r:Ready s):
  Nonempty (Extension r):=
 Election.Setup.exists_extension {
  R:=R
  D:=D
  G:=G
  F:=F
  scheme:=s
  ready:=r }
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
variable [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
  [Length.Complete G] [Length.Multiplicative G] [F.Braided]
lemma Ready.exists_extension {s:Scheme D F} (r:Ready s):
  Nonempty (Extension r):=by
 exact extension_impl r
end BSD.H.Bundles
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits OrderDual
namespace BSD.P2.Tape.Pack
open H SharedCat Amplification
variable {ι:Type} [Fintype ι]
section
private lemma joint_kernel {C D:Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D] (G:C ⥤ D) [G.Additive]
  {X:C} {B:ι → C} (f : ∀ i,X ⟶ B i):
  Subobject.pull (G.map (biproduct.lift f)) ⊥ =
   Finset.univ.inf (fun i => Subobject.pull (G.map (f i)) ⊥):=by
 refine eq_of_forall_le_iff fun S => ?_
 simp only [Finset.le_inf_iff,Finset.mem_univ,forall_true_left,
  Subobject.pull_bot,Subobject.le_kernel_iff]
 constructor
 · intro h i
   rw [← biproduct.lift_π f i,G.map_comp, ← Category.assoc,h,zero_comp]
 intro h
 rw [← Category.comp_id (S.arrow ≫ _), ← G.map_id,
  ← biproduct.total,G.map_sum,Preadditive.comp_sum]
 refine Finset.sum_eq_zero fun i _ => ?_
 rw [Category.assoc, ← G.map_comp, ← Category.assoc (biproduct.lift f),biproduct.lift_π,
  G.map_comp, ← Category.assoc,h,zero_comp]
end
variable {A:Arith}
section
variable {X Y:A.C} [Bundle Y]
private lemma budget_eval {S K:Cut X} (hs:Rational S)
  (f:X ⟶ Y) (hk:S⊓pullCut f ⊥=K)
  (hr:size S-size K=P2.H.mass Y):
  Budget (fun d =>
   P2.H.mass Y*d.cost-dirDist (d.spec S) (Subobject.pull (d.redMap f) ⊥))
   (deg Y-(cutDeg S-cutDeg K)):=by
 have gen:liftCut ((sat S).push f)=⊤:=by
  refine eq_of_le_of_size_eq le_top ?_
  rw [liftCut_push,hs.liftCut_sat,size_pushCut,hk,hr,size_cut_top]
 have budget:subdeg ((sat S).push f)=cutDeg S-cutDeg K:=by
  rw [subdeg_push, ← Subobject.pull_bot, ← hk,cutDeg,cutDeg,
   hs.sat_inf ((rational_bot Y).pull _),(rational_bot Y).sat_pull,sat_bot]
 intro σ _ D hd
 have h:=Depth.sum_gap_le ⊤ ((sat S).push f) (s:=Finset.univ) (D:=D)
  (fun _ _ _ _ ne => hd ne) (by rw [gen]; exact le_top)
 rw [top_sup_eq,subdeg_top,budget] at h
 refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) h
 dsimp only
 rw [← Torsion.dirDist_push,Depth.spec,Depth.π_push_redMap,Depth.gap,
  Subobject.push_top,Subobject.image_eq_top_iff.mpr inferInstance,
  dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,top_sup_eq,sup_bot_eq,
  size_bot,sub_zero, ← Depth.deg_red,size_eq_subdeg (S:=⊤),subdeg_top]
end
open MeasureTheory in
structure Adds (F:Level) (J:Profile) (M:ι → Profile) (s:Set ℝ) (t:ι → Set ℝ):
  Prop where
 old:J.Phase F
 phase : ∀ i,(M i).Phase F
 oldOn:On J s
 piece : ∀ i,On (M i) (t i)
 sep : ∀ᵐ z, ∀ i,M i z≠0 → J z=0 ∧ ∀ j,j≠i → M j z=0
 narrow : ∀ i, ∃ x,t i⊆Set.Icc x (x+0.54)
def fee (T:Tape A) (J:Profile) (M:ι → Profile) (w:ℝ) (d:Depth A):ℝ:=
 (∑ i,M i).mu*d.cost -
  dirDist (d.spec (T.kernel w J)) (Finset.univ.inf (fun i => T.muted d w (M i)))
variable {F:Level} {J:Profile} {M:ι → Profile} {s:Set ℝ} {t:ι → Set ℝ}
variable {T:Tape A} {E:Profile → ℝ} {w:ℝ}
namespace Adds
variable (a:Adds F J M s t)
include a
lemma tail:(∑ i,M i).Phase F := .sum fun i _ => a.phase i
omit [Fintype ι] in
lemma spoken (h:Agreement T F E) (i):T.Spoken (M i):=
 let ⟨x,hx⟩:=a.narrow i
 ⟨(h (a.phase i)).echo,x,Filter.Eventually.of_forall (fun z hz => hx (a.piece i z hz))⟩
omit [Fintype ι] in
private lemma meet (T:Tape A) [T.Base] (w) (r:Finset ι):
  T.kernel w J⊓r.inf (fun i => T.kernel w (M i)) =
   T.kernel w (J + ∑ i∈r,M i):=by
 classical
 induction r using Finset.induction_on with
 | empty => simp
 | @insert i r hi ih =>
   have hp:=(a.phase i).nonneg
   have hq:0≤J + ∑ j∈r,M j:= add_nonneg a.old.nonneg (Finset.sum_nonneg fun j _ => (a.phase j).nonneg)

   rw [Finset.inf_insert,inf_left_comm,ih, ← T.kernel_sup w hp hq,
    Finset.sum_insert hi,add_left_comm]
   apply T.kernel_congr _ (hp.trans le_sup_left) (add_nonneg hp hq)
   filter_upwards [a.sep] with z hz
   change max (M i z) ((J + ∑ j∈r,M j) z)=M i z+_
   by_cases h:M i z=0
   · rw [h,zero_add]; exact max_eq_right (hq z)
   obtain ⟨hj,hr⟩:=hz i h
   have:((J + ∑ j∈r,M j) z)=0:=by
    rw [Profile.add_apply,Profile.sum_apply,hj,zero_add]
    exact Finset.sum_eq_zero fun j hj => hr j (ne_of_mem_of_not_mem hj hi)
   rw [this,add_zero]; exact max_eq_left (hp z)
variable [Shifts A] [H.Good A] [T.Good]
lemma allowed (h:Agreement T F E) (hw:(J + ∑ i,M i).mu≤w):
  Budget (fee T J M w)
   ((∑ i,(w*(M i).nu+ξ E (M i))) -
    (cutDeg (T.kernel w J)-cutDeg (T.kernel w (J + ∑ i,M i)))):=by
 let B i:=T.slot w (M i)
 let f i:T.obj w ⟶ B i:=T.eval w (M i)
 have m:P2.H.mass (⨁ B)=(∑ i,M i).mu:=by
  rw [mass_biproduct,Profile.mu_sum]
  exact Finset.sum_congr rfl (fun i _ => (h (a.phase i)).echo.mass_slot _)
 have c:deg (⨁ B) = ∑ i,(w*(M i).nu+ξ E (M i)):=by
  rw [deg_biproduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ξ, ← (h (a.phase i)).overtone]
  exact (a.spoken h i).slot_degree _
 have gen:pullCut (biproduct.lift f) ⊥ =
   Finset.univ.inf (fun i => T.kernel w (M i)):=
  (joint_kernel A.η f).trans
   (Finset.inf_congr rfl fun i _ => (h (a.phase i)).echo.pull_eval_bot _)
 have feeEq:fee T J M w=fun d => P2.H.mass (⨁ B)*d.cost -
   dirDist (d.spec (T.kernel w J)) (Subobject.pull (d.redMap (biproduct.lift f)) ⊥):=by
  ext d
  rw [m,fee]
  congr 2
  exact (joint_kernel d.R f).symm
 rw [← c,feeEq]
 apply budget_eval ((h a.old).rational _) _ (by rw [gen,a.meet])
 have wJ:J.mu≤w:=
  le_trans (by rw [Profile.mu_add]; simpa using a.tail.mu_nonneg) hw
 rw [T.size_kernel _ a.old.nonneg,T.size_kernel _ (a.old.add a.tail).nonneg,
  posPart_of_nonneg (sub_nonneg.mpr wJ),posPart_of_nonneg (sub_nonneg.mpr hw),
  Profile.mu_add,m]
 ring
lemma fee_anti (h:Agreement T F E) {x:ℝ} (le:w≤x) (v:FPlace F) (D):
  fee T J M x (A.shiftAt F (.finite v) D)≤fee T J M w (A.shiftAt F (.finite v) D):=by
 obtain ⟨q,hq⟩:=exists_ne v.p
 let d:=A.shiftAt F (.finite v) D
 let ker z:=Finset.univ.inf (fun i => T.muted d z (M i))
 let f:=T.radix q w x
 have pull:(ker x).pull (d.redMap f)=ker w:=by
  refine eq_of_forall_le_iff fun S => ?_
  rw [← Subobject.push_le_iff_le_pull,Finset.le_inf_iff,Finset.le_inf_iff]
  refine forall₂_congr fun i _ => ?_
  rw [Subobject.push_le_iff_le_pull,
   (a.spoken h i).pull_radix_muted q le (A.shiftAt_coprm_shiftP F hq.symm _)]
 have r:=(h a.old).rational
 have map:=(d.spec_push_le (r w) f).trans
  (d.spec_mono ((r w).push f) (r x) (by
   rw [pushCut_le_iff,T.pull_radix_kernel q le a.old.nonneg]))
 refine sub_le_sub_left ?_ _
 change dirDist _ (ker w)≤dirDist _ (ker x)
 rw [← pull, ← Torsion.dirDist_push]
 exact dirDist_mono map le_rfl
end Adds
end BSD.P2.Tape.Pack
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual Filter
namespace BSD.P2.Tape.Pack
open SharedCat H Amplification Common
variable {A:Arith} {T:Tape A} {F:Level} {E:Profile → ℝ}
variable {J M N:Profile} {s t u:Set ℝ}
private lemma no_band {l:Nat.Primes} (h : ¬ Relevant (logPeriod l) t u)
  (ht:On M t) (hu:On N u):
  primeSum F l {1,2} M N=0:=by
 apply primeSum_eq_zero
 intro j hj
 have p:0<Real.log l:=logPeriod_pos l
 have band {x y:ℝ} (e:y=x+(j:ℕ)*Real.log l):
   |y-x| = Real.log l ∨ |y-x| = 2*Real.log l:=by
  subst y
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  rcases hj with rfl|rfl
  · left; norm_num
  · right; norm_num
 constructor
 · exact primeBand_eq_zero fun x y hx hy e =>
    h ⟨_,ht _ hx,_,hu _ hy,by rw [abs_sub_comm]; exact band e⟩
 · exact primeBand_eq_zero fun x y hx hy e =>
    h ⟨_,ht _ hy,_,hu _ hx,band e⟩
private lemma by_score (hJ:J.Phase F) (hM:M.Phase F) (hN:N.Phase F) (l:Nat.Primes):
  primeSum F l {1,2} M N≤primeSum F l Set.univ (J+M+N) (J+M+N)/2:=by
 rw [score_add (hJ.add hM) hN,
  primeSum_add_left F l _ hJ.compact hM.compact hN.compact,
  ← primeSum_add_compl F l {1,2} hM.compact hN.compact]
 have nn {p q:Profile} (hp:p.Phase F) (hq:q.Phase F):=
  primeSum_nonneg F l Set.univ hp.nonneg hq.nonneg
 linarith only [nn (hJ.add hM) (hJ.add hM),nn hJ hN,nn hN hN,
  primeSum_nonneg F l ({1,2}:Set ℕ+)ᶜ hM.nonneg hN.nonneg]
private def charge (T:Tape A) (J M N:Profile) (w:ℝ) (d:Depth A):ℝ:=
 size (atom T w d (J+M+N))-size (atom T w d (J+M)⊔atom T w d (J+N))
namespace Agreement
variable [Shifts A] [T.Good] (h:Agreement T F E)
include h
private lemma charge_nonneg (hJ:J.Phase F) (hM:M.Phase F) (hN:N.Phase F)
  (w d):0≤charge T J M N w d:=by
 have ht:=(hJ.add hM).add hN
 exact sub_nonneg.mpr (size_mono (sup_le
  (h.atom_mono (hJ.add hM) ht (by simpa using hN.nonneg) _ _)
  (h.atom_mono (hJ.add hN) ht (by simpa using hM.nonneg) _ _)))
private lemma claims [H.Good A]
  (hJ:J.Phase F) (hM:M.Phase F) (hN:N.Phase F)
  (hs:On J s) (ht:On M t) (hu:On N u)
  (hst:Disjoint s t) (hsu:Disjoint s u)
  {l:Nat.Primes} (hl:F.Unram l)
  (hf:Relevant (logPeriod l) t u →
   DeckFree (logPeriod l) (s∪t)∧DeckFree (logPeriod l) (s∪u)):
  ∀ᶠ w in atTop,Claims A F l (charge T J M N w) (primeSum F l {1,2} M N):=by
 by_cases rel:Relevant (logPeriod l) t u
 swap
 · rw [no_band rel ht hu]
   exact .of_forall fun _ =>
    ⟨0,Finset.sum_nonneg fun _ _ => h.charge_nonneg hJ hM hN _ _⟩
 obtain ⟨fm,fn⟩:=hf rel
 let p := ![J,M,N]
 let r := ![s,t,u]
 have hp (i):(p i).Phase F:=by
  fin_cases i
  · exact hJ
  · exact hM
  · exact hN
 have sp:Spaced p (logPeriod l) r:=by
  constructor
  · intro i
    fin_cases i
    · exact hs
    · exact ht
    · exact hu
  · intro i x hx y hy
    fin_cases i
    · exact fm _ (.inl hx) _ (.inl hy)
    · exact fm _ (.inr hx) _ (.inr hy)
    · exact fn _ (.inr hx) _ (.inr hy)
 obtain ⟨D,hD⟩:=h.book hp hl sp
 filter_upwards [hD,eventually_ge_atTop (J+M+N).mu,eventually_ge_atTop J.mu,
  eventually_ge_atTop M.mu,eventually_ge_atTop N.mu] with w b wTot wJ wM wN
 have eq : ∑ i,p i=J+M+N:=Fin.sum_univ_three _
 have b1:=b.1
 rw [eq] at b1
 refine ⟨D,(by_score hJ hM hN _).trans (b1.trans ?_)⟩
 refine le_of_eq (Finset.sum_congr rfl (fun v _ => ?_))
 have em:=b.2 v {0,1} (by simp [Clear,Set.Pairwise,r,fm,hst,hst.symm])
 have en:=b.2 v {0,2} (by simp [Clear,Set.Pairwise,r,fn,hsu,hsu.symm])
 simp [p] at em en
 have all:Finset.univ=({0,1,2}:Finset (Fin 3)):=by decide
 rw [charge,em,en,sup_assoc,sup_left_comm _ (atom _ _ _ J),sup_left_idem,
  saving,Fin.sum_univ_three,all,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton]
 apply congrArg₂ _ _ rfl
 simp [p]
 rw [h.size_atom hJ wJ,h.size_atom hM wM,h.size_atom hN wN,
  h.size_atom ((hJ.add hM).add hN) wTot,Profile.mu_add,Profile.mu_add]
 ring
lemma mixed [H.Good A]
  (hJ:J.Phase F) (hM:M.Phase F) (hN:N.Phase F)
  (hs:On J s) (ht:On M t) (hu:On N u)
  (hst:Disjoint s t) (hsu:Disjoint s u) (htu:Disjoint t u)
  (hf : ∀ l∈Retained F,Relevant (Real.log l) t u →
   DeckFree (Real.log l) (s∪t)∧DeckFree (Real.log l) (s∪u)):
  E (J+M+N)+E J≤E (J+M)+E (J+N)+primePair F (Retained F) {1,2} M N:=by
 rw [primePair, ← add_sub_assoc,le_sub_comm]
 refine sumClaims (F:=F) (charge T J M N) ?_ (fun l =>
  h.claims hJ hM hN hs ht hu hst hsu l.2 (hf _ l.2))
 have disj:M⊓N=0:=by
  apply Profile.ext; intro z
  have m:0≤M z:=hM.nonneg z
  have n:0≤N z:=hN.nonneg z
  change min (M z) (N z)=0
  by_cases hm:M z=0
  · simp [hm,n]
  have hn:N z=0:=by
   by_contra ne; exact Set.disjoint_left.mp htu (ht z hm) (hu z ne)
  simp [hn,m]
 have all:(J+M)⊔(J+N)=J+M+N:=by
  have:M⊔N=M+N:=by rw [← inf_add_sup M N,disj,zero_add]
  rw [← add_sup,this, ← add_assoc]
 have hm:=hJ.add hM
 have hn:=hJ.add hN
 have htot:=hm.add hN
 filter_upwards [eventually_gt_atTop J.mu,eventually_gt_atTop (J+M).mu,
  eventually_gt_atTop (J+N).mu,eventually_gt_atTop (J+M+N).mu] with w wJ wM wN wTot
 have inf:=T.kernel_sup w hm.nonneg hn.nonneg
 rw [all] at inf
 have sup:=T.kernel_inf (w:=w) hm.nonneg hn.nonneg (by rw [all]; exact wTot.le)
 rw [← add_inf,disj,add_zero] at sup
 intro ι _ d hd
 refine le_trans ?_ ((Depth.sum_intersection_loss ((h hm).rational w) ((h hn).rational w)
  (s:=Finset.univ) (D:=d) (fun _ _ _ _ ne => hd ne)).trans ?_)
 · refine Finset.sum_le_sum fun i _ => ?_
   let S (p):=(d i).spec (T.kernel w p)
   change size (toDual (S (J+M+N)))-size (toDual (S (J+M)⊓S (J+N)))≤_
   simp only [size_toDual,S]
   rw [← inf,(d i).size_spec ((h htot).rational w)]
   exact le_of_eq (by abel)
 · rw [← sup, ← inf]
   have jm:=(h hm).affine wM
   have jn:=(h hn).affine wN
   have tot:=(h htot).affine wTot
   simp only [Profile.mu_add,Profile.nu_add] at jm jn tot
   linear_combination jm+jn-(h hJ).affine wJ-tot
end Agreement
end BSD.P2.Tape.Pack
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual Filter
namespace BSD.P2.Tape.Pack
open H SharedCat Amplification
variable {ι:Type} [Fintype ι]
variable {F:Level} {J:Profile} {M:ι → Profile} {s:Set ℝ} {t:ι → Set ℝ}
variable {A:Arith} [Shifts A] [H.Good A] {T:Tape A} [T.Good] {E:Profile → ℝ}
variable {l:Nat.Primes}
namespace Adds
variable (a:Adds F J M s t)
include a
omit [Fintype ι] in
private lemma deck (i):DeckFree (logPeriod l) (t i):=by
 intro x hx y hy n e
 obtain ⟨b,hb⟩:=a.narrow i
 obtain ⟨hx,hx'⟩:=hb hx
 obtain ⟨hy,hy'⟩:=hb hy
 by_cases hn:n=0
 · simpa [hn,sub_eq_zero] using e
 have h:(1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hn))
 have:=mul_le_mul_of_nonneg_right h (logPeriod_pos l).le
 have:0.54 < |x-y| := by
  rw [e,abs_mul,abs_of_pos (logPeriod_pos l)]
  linarith only [lt_logPeriod l,this]
 exact False.elim ((abs_le.mpr (show -0.54≤x-y∧x-y≤0.54 by constructor <;> linarith)).not_gt this)
private lemma claims (h:Agreement T F E) (w) (hu:F.Unram l)
  {K:Profile} {u:Set ℝ} (fk:K.Phase F) (le:K≤J)
  (ku:On K u) (df:DeckFree (logPeriod l) u):
  Claims A F l (fee T J M w)
   (primeSum F l Set.univ (K + ∑ i,M i) (K + ∑ i,M i)/2):=by
 let p (i:Option ι):=i.elim K M
 have hp : ∀ i,(p i).Phase F:=by
  rintro (_|i)
  · exact fk
  · exact a.phase i
 have sp:Spaced p (logPeriod l) (fun i => i.elim u t):=by
  constructor
  · rintro (_|i)
    · exact ku
    · exact a.piece i
  · rintro (_|i)
    · exact df
    · exact a.deck i
 obtain ⟨D,b⟩:=h.book hp hu sp
 obtain ⟨x,⟨b,hx⟩,wx⟩:=((b.and (eventually_all.mpr (fun i => eventually_ge_atTop (M i).mu))).and
  (eventually_ge_atTop w)).exists
 rw [← show ∑ i,p i=K + ∑ i,M i from Fintype.sum_option _]
 refine ⟨D,b.1.trans (Finset.sum_le_sum fun v _ => le_trans ?_ (a.fee_anti h wx ..))⟩
 let d:=A.shiftAt F (.finite v.1) (D v)
 let y i:=atom T x d (p i)
 let sup:=Finset.univ.sup y
 let new:=toDual (Finset.univ.inf (fun i => T.muted d x (M i)))
 have sub i : y i ≤ sup := Finset.le_sup (Finset.mem_univ i)
 have : new ≤ sup := by
  change ofDual sup≤Finset.univ.inf _
  refine Finset.le_inf (fun i _ => ?_)
  exact le_trans (show ofDual sup≤ofDual (y (some i)) from sub (some i)) (T.spec_le_muted ..)
 have dist:dirDist new (atom T x d J)≤dirDist sup (y none):=
  dirDist_mono this (h.atom_mono fk a.old le ..)
 change saving y≤fee _ _ _ _ d
 rw [fee, ← dirDist_toDual,saving,Fintype.sum_option]
 have eq:(∑ i,M i).mu*d.cost = ∑ i,size (y (some i)):=by
  rw [Profile.mu_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (h.size_atom (a.phase i) (hx i) d).symm
 refine le_trans ?_ (sub_le_sub_left dist _)
 rw [eq,dirDist_eq_size_sup_sub,sup_eq_left.mpr (sub none)]
 exact le_of_eq (by unfold sup; abel)
variable {P Q:Set Nat.Primes}
lemma width_bound (h:Agreement T F E)
  (pq:P⊆Q) (qu:Q⊆Retained F) (df : ∀ l∈P,DeckFree (logPeriod l) s)
  {w} (hw:(J + ∑ i,M i).mu≤w):
  let Y := ∑ i,M i
  (∑' l:Q,primeSum F l Set.univ Y Y)/2 + ∑' l:P,primeSum F l Set.univ J Y ≤
   (∑ i,(w*(M i).nu+ξ E (M i))) -
    (cutDeg (T.kernel w J)-cutDeg (T.kernel w (J+Y))):=by
 intro Y
 let g l:=primeSum F l Set.univ J Y
 have eq : ∑' l:P,g l = ∑' l:Q,P.indicator g l:=by
  rw [tsum_subtype,tsum_subtype,Set.indicator_indicator,Set.inter_eq_self_of_subset_right pq]
 have s1:Summable (fun l:Q => primeSum F l Set.univ Y Y/2):=
  ((summable_primeSum F _ a.tail.compact a.tail.compact).subtype (· ∈ Q)).div_const 2
 have s2:Summable (fun l:Q => P.indicator g l):=
  ((summable_primeSum F _ a.old.compact a.tail.compact).indicator P).subtype (· ∈ Q)
 rw [eq,← tsum_div_const,← s1.tsum_add s2]
 refine sumClaims (F:=F) (fun _ => fee T J M w)
  (Eventually.of_forall fun _ => a.allowed h hw) ?_
 rintro ⟨l,hl⟩
 apply Eventually.of_forall
 intro _
 dsimp only
 by_cases hp:l∈P
 · rw [Set.indicator_of_mem hp]
   refine (a.claims h w (qu hl) a.old le_rfl a.oldOn (df l hp)).mono ?_
   change _≤primeSum F l _ (J+Y) (J+Y)/2
   rw [score_add a.old (show Y.Phase F from a.tail)]
   unfold g
   linarith only [primeSum_nonneg F l Set.univ a.old.nonneg a.old.nonneg]
 · rw [Set.indicator_of_notMem hp,add_zero]
   have ku:On 0 ∅ := fun _ hz => absurd rfl hz
   have b:=a.claims h w (qu hl) .zero a.old.nonneg ku
    (fun _ hx => hx.elim)
   rwa [zero_add] at b
lemma extra (h:Agreement T F E)
  (pq:P⊆Q) (qu:Q⊆Retained F) (df : ∀ l∈P,DeckFree (logPeriod l) s):
  let Y := ∑ i,M i
  E (J+Y)≤E J+primePair F P Set.univ J Y +
   primePair F Q Set.univ Y Y/2 + ∑ i,ξ E (M i):=by
 intro Y
 have hy:Y.Phase F:=a.tail
 obtain ⟨w,hw⟩:=exists_gt (J+Y).mu
 have wJ:J.mu<w:=lt_of_le_of_lt (by
  rw [Profile.mu_add]; simpa using hy.mu_nonneg) hw
 have b:=a.width_bound h pq qu df hw.le
 change (∑' l:Q,primeSum F l _ Y Y)/2+(∑' l:P,primeSum F l _ J Y) ≤
  _-(_-cutDeg (T.kernel w (J+Y))) at b
 rw [Finset.sum_add_distrib,← Finset.mul_sum,
  ← show Y.nu = ∑ i,(M i).nu from Profile.nu_sum ..] at b
 have eq:=(h (a.old.add hy)).affine hw
 rw [Profile.mu_add,Profile.nu_add] at eq
 rw [primePair,primePair]
 linear_combination b-eq+(h a.old).affine wJ
end Adds
end BSD.P2.Tape.Pack
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
open scoped NNReal
namespace BSD.H2
open CAT
variable {P:Places} {G:Rig} {A B:G} {c:ℝ}
namespace Raw.Embedding
variable {X Y:Raw G} (f:X.Embedding Y (𝟭 G) c)
abbrev send (x:X.pt A):Y.pt A:=f.map x
lemma send_ten (x:X.pt A) (y:X.pt B):
  f.send ((Device.ten _ x y))=(Device.ten _ (f.send x) (f.send y)):=
 (f.map_ten x y).trans (Y.act_refl _)
lemma send_test (m:Test A):
  f.send (m.eval X)=(m.rescale c).eval Y:=
 m.naturality_id _ _ f.map_zero f.map_shift f.map_act f.map_blk f.send_ten
lemma send_tenPow (x:X.pt A) (n:ℕ):
  f.send (tenPow x n)=tenPow (f.send x) n:=
 map_tenPow f.send (f.map_zero _) f.send_ten ..
end Raw.Embedding
namespace HSystem
lemma maximal_of_full (T:HSystem P G) (S:HeightSystem P G)
  (h : ∀ {A},S.gen.pt A → WithTop ℝ)
  (f:S.gen.Embedding T.gen (𝟭 G) c)
  (hQ : ∀ u {A} (x y:S.gen.pt A),
   T.Q u (f.send x) (f.send y)=c^2*S.Q u x y)
  (hh : ∀ {A} (x:S.gen.pt A),T.h (f.send x)=(c^2).toNNReal•h x)
  (full : ∀ {A} (x:T.gen.pt A),T.h x≠⊤ → x∈Set.range f.send):
  S.Maximal h:=by
 have p:=pow_pos f.pos 2
 have q:=Real.toNNReal_pos.mpr p
 have inj:StrictMono (HSMul.hSMul (c^2).toNNReal:WithTop ℝ → WithTop ℝ):=
  fun _ _ hz => smul_lt_smul_of_pos_left hz q
 constructor
 · intro A m
   apply inj.injective
   rw [← hh,f.send_test,T.h_test,smul_zero]
 · intro A B e x
   apply inj.injective
   have he:f.send ((Device.act _ e x))=(Device.act _ e (f.send x)):=f.map_act e x
   rw [← hh,he,T.h_act,hh]
 · intro A B x y
   apply inj.injective
   rw [← hh,f.send_ten,T.h_ten,hh,hh,smul_add]
 · intro u A x m
   apply inj.le_iff_le.mp
   rw [Cost.nn_smul_coe p.le, ← hh, ← hQ,f.send_test]
   exact T.maximal.bound ..
 · intro A x a ha
   have h':=inj ha
   rw [Cost.nn_smul_coe p.le, ← hh] at h'
   obtain ⟨k,hk,B,y,b,hy,u,m,hm⟩:=T.maximal.witness h'
   obtain ⟨y,rfl⟩:=full y (ne_top_of_le_ne_top WithTop.coe_ne_top hy)
   refine ⟨k,hk,B,y,b/(c^2), ?_,u,m.rescale c⁻¹, ?_⟩
   · apply inj.le_iff_le.mp
     rwa [Cost.nn_smul_coe p.le,mul_div_cancel₀ _ p.ne', ← hh]
   · apply (mul_lt_mul_iff_right₀ p).mp
     rwa [mul_add,mul_div_cancel₀ _ p.ne',mul_left_comm _ (k:ℝ), ←hQ,f.send_ten,
      f.send_tenPow,f.send_test,Test.rescale_rescale,mul_inv_cancel₀ f.pos.ne',Test.rescale_one]
section
open Zoom
lemma cancel_smul {r:ℝ} (p:0<r) (z:WithTop ℝ):
  (r⁻¹^2).toNNReal•(r^2).toNNReal•z=z:=by
 rw [← mul_smul, ← Real.toNNReal_mul (sq_nonneg _), ←mul_pow,inv_mul_cancel₀ p.ne']
 simp
variable (S:HSystem P G) {r:ℝ}
abbrev zoom (r:ℝ):HSystem P G where
 toSystem:=S.toSystem.zoom r
 h x:=(factor r^2).toNNReal•S.h x.1
 maximal:=S.maximal_of_full _ _ (S.gen.valEmb rfl)
  (fun u => (S.toSystem.valEmb rfl).Q_map u)
  (fun x => (cancel_smul (factor_pos _) (S.h x.1)).symm)
  (fun x _ => ⟨⟨x⟩,rfl⟩)
abbrev zoomEmb (h:factor r=c):S.Embedding (S.zoom r) c where
 toEmbedding:=S.toSystem.zoomEmb h
 h_le x:=(congrArg (fun t => (t^2).toNNReal•S.h x) h).le
abbrev valEmb (h:factor r=c):(S.zoom r).Embedding S c⁻¹ where
 toEmbedding:=S.toSystem.valEmb h
 h_le x:=by
  subst c
  exact (cancel_smul (factor_pos _) (S.h x.1)).symm.le
end
section
variable (S:HSystem P G) (p:S.gen.Region) [p.raw.Geo] [p.raw.Conical]
abbrev cut (hp : ∀ {A} (x:S.gen.pt A),S.h x≠⊤ → x∈p.set A):HSystem P G where
 toSystem:=S.toSystem.cut p
 h x:=S.h x.1
 maximal:=S.maximal_of_full _ _ p.emb
  (fun u => (S.toSystem.cutEmb p).Q_map u)
  (fun x => by simp; rfl)
  (fun x hx => ⟨⟨x,hp x hx⟩,rfl⟩)
abbrev cutEmb (hp):(S.cut p hp).Embedding S 1 where
 toEmbedding:=S.toSystem.cutEmb p
 h_le x:=by simp; exact le_rfl
end
variable (S:HSystem P G)
def finiteRegion:S.gen.Region where
 set A:={x:S.gen.pt A | S.h x≠⊤}
 zero_mem _:=by simp
 sup_mem hx hy:=by exact (S.finite_lattice hx hy).2
 inf_mem hx hy:=by exact (S.finite_lattice hx hy).1
 shift_mem t _:=by simp
 act_mem e _:=by simp
 ten_mem:=by simp; exact fun hx hy => ⟨hx,hy⟩
 blk_mem s _ _ hx hy:=by exact (S.finite_blk s).mpr ⟨hx,hy⟩
 proj_mem s _ hx:=by exact (S.finite_grade s hx).1
 restr_mem s _ hx:=by exact (S.finite_grade s hx).2
def denseRegion:S.gen.Region:=S.finiteRegion.closure
lemma mem_denseRegion (x:S.gen.pt A) (hx:S.h x≠⊤):x∈S.denseRegion.set A:=
 subset_closure (show x∈S.finiteRegion.set A from hx)
lemma isClosed_denseRegion (A:G):IsClosed (S.denseRegion.set A):=isClosed_closure
instance:S.denseRegion.raw.Geo:=
 Raw.geo_of_allTight _ fun A => (S.isClosed_denseRegion A).completeSpace_coe
instance:S.denseRegion.raw.Conical:=
 S.denseRegion.conical fun t =>
  Set.MapsTo.closure (s:=S.finiteRegion.set _) (fun _ h => S.finite_scale h t) (Continuous.catScale (continuous_const (y:=t)) continuous_id')
abbrev dense:HSystem P G:=
 S.cut S.denseRegion (S.mem_denseRegion)
abbrev denseEmb:S.dense.Embedding S 1:=
 S.cutEmb S.denseRegion S.mem_denseRegion
lemma dense_finite (A:G):Dense {x:S.dense.gen.pt A | S.dense.h x≠⊤}:=by
 intro x
 rw [Metric.mem_closure_iff]
 intro ε hε
 have hx:x.1∈closure (S.finiteRegion.set A):=x.2
 obtain ⟨y,hy,h⟩:=Metric.mem_closure_iff.mp hx ε hε
 exact ⟨⟨y,S.mem_denseRegion y hy⟩,hy,h⟩
end HSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2.HSystem
open Raw CAT
open scoped NNReal
variable {P:Places} {G:Rig} (S:HSystem P G) (T:Finset P) {A B C:G}
variable {ι:Type*} [Fintype ι]
section Act
variable (e:A ≅ B) (u : ∀ v,(S.loc v).pt A) (f:ι → S.gen.pt A)
lemma expenses_act (x:S.gen.pt A):
  (expenses P.weight (S.solar B) S.h T) (fun v => (Device.act _ e (u v))) (fun i => (Device.act _ e (f i))) ((Device.act _ e x))=(expenses P.weight (S.solar A) S.h T) u f x:=by
 simp [expenses,S.aug_act]
lemma objective_act (x:S.gen.pt A):
  objective ((expenses P.weight (S.solar B) S.h T) (fun v => (Device.act _ e (u v))) (fun i => (Device.act _ e (f i)))) ((Device.act _ e x)) =
   objective ((expenses P.weight (S.solar A) S.h T) u f) x:=by
 rw [objective,objective,expenses_act, ← S.gen.act_zero e,Device.dist_act]
lemma prox_expenses_act:
  prox ((expenses P.weight (S.solar B) S.h T) (fun v => (Device.act _ e (u v))) (fun i => (Device.act _ e (f i))))=(Device.act _ e (prox ((expenses P.weight (S.solar A) S.h T) u f))):=by
 symm
 apply ((S.isAR B).isExpense_expenses ..).cone.eq_prox_of_le
 intro y
 rw [objective_act, ← Device.act_symm_act e y,objective_act]
 exact ((S.isAR A).isExpense_expenses ..).cone.prox_le _
end Act
section Block
variable (s:SumFrame A B C)
  (u : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B)
  (f:ι → S.gen.pt A) (g:ι → S.gen.pt B)
lemma expenses_blk (x:S.gen.pt A) (y:S.gen.pt B):
  ((expenses P.weight (S.solar C) S.h T) (fun v => (Raw.blk _ s (u v) (w v))) (fun i => (Raw.blk _ s (f i) (g i)))) (Raw.blk _ s x y)=shareN A B•(expenses P.weight (S.solar A) S.h T) u f x+shareN B A•(expenses P.weight (S.solar B) S.h T) w g y:=by
 dsimp only [expenses]
 rw [aug_blk,smul_add,smul_add]
 symm
 rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN]
 simp only [pair_blk,Finset.sum_add_distrib,← Finset.mul_sum,mul_neg,neg_add]
lemma expenses_grade (z:S.gen.pt C):
  shareN A B•(expenses P.weight (S.solar A) S.h T) u f ((Raw.proj _) s z)+shareN B A•(expenses P.weight (S.solar B) S.h T) w g ((Raw.restr _) s z)≤((expenses P.weight (S.solar C) S.h T) (fun v => (Raw.blk _ s (u v) (w v))) (fun i => (Raw.blk _ s (f i) (g i)))) z:=by
 dsimp only [expenses]
 rw [smul_add,smul_add,add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,
  coe_shareN,coe_shareN]
 apply add_le_add (S.aug_grade ..)
 rw [WithTop.coe_le_coe,mul_neg,mul_neg,← neg_add,neg_le_neg_iff,
  Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i _
 have h:=pair_le_render s z (f i) (g i)
 rwa [render,pair_blk] at h
lemma objective_blk (x:S.gen.pt A) (y:S.gen.pt B):
  objective ((expenses P.weight (S.solar C) S.h T) (fun v => (Raw.blk _ s (u v) (w v))) (fun i => (Raw.blk _ s (f i) (g i)))) (Raw.blk _ s x y) =
   shareN A B•objective ((expenses P.weight (S.solar A) S.h T) u f) x+shareN B A•objective ((expenses P.weight (S.solar B) S.h T) w g) y:=by
 rw [objective,objective,objective,expenses_blk,← S.gen.blk_zero s,
  S.gen.dist_blk_sq,smul_add,smul_add]
 symm
 rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN, add_div,mul_div_assoc,mul_div_assoc]

lemma objective_grade (z:S.gen.pt C):
  shareN A B•objective ((expenses P.weight (S.solar A) S.h T) u f) ((Raw.proj _) s z) +
   shareN B A•objective ((expenses P.weight (S.solar B) S.h T) w g) ((Raw.restr _) s z)≤objective ((expenses P.weight (S.solar C) S.h T) (fun v => (Raw.blk _ s (u v) (w v))) (fun i => (Raw.blk _ s (f i) (g i)))) z:=by
 rw [objective,objective,objective,smul_add,smul_add,add_add_add_comm,
  Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN]
 apply add_le_add (S.expenses_grade ..)
 have h:=dist_grade_sq s 0 z
 rw [proj_zero,restr_zero] at h
 rw [WithTop.coe_le_coe]
 linarith only [h]
lemma prox_expenses_blk:
  prox ((expenses P.weight (S.solar C) S.h T) (fun v => (Raw.blk _ s (u v) (w v))) (fun i => (Raw.blk _ s (f i) (g i))))=(Raw.blk _ s (prox ((expenses P.weight (S.solar A) S.h T) u f)) (prox ((expenses P.weight (S.solar B) S.h T) w g))):=by
 symm
 apply ((S.isAR C).isExpense_expenses ..).cone.eq_prox_of_le
 intro z
 rw [objective_blk]
 apply le_trans _ (S.objective_grade ..)
 exact add_le_add
  (Cost.smul_le (((S.isAR A).isExpense_expenses ..).cone.prox_le _) _)
  (Cost.smul_le (((S.isAR B).isExpense_expenses ..).cone.prox_le _) _)
end Block
def expectedVol (u : ∀ v,(S.loc v).pt A) (f:ι → S.gen.pt A):=
 (∑ v∈T,P.weight v*vol (u v)) + ∑ i,vol (f i)
section Tensor
variable (u : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B)
  (f:ι → S.gen.pt A) (g:ι → S.gen.pt B)
private lemma reshape {h k:WithTop ℝ} {s t r c d:ℝ}
  (he:s+t=r+c+d):
  h+k + ↑s + ↑t=(h + ↑r)+(k + ↑c) + ↑d:=by
 rw [add_assoc _ (↑s:WithTop ℝ),← WithTop.coe_add,he,WithTop.coe_add,WithTop.coe_add]
 ac_rfl
lemma expenses_ten (x:S.gen.pt A) (y:S.gen.pt B):
  ((expenses P.weight (S.solar (A ⊗ B)) S.h T) (fun v => (Device.ten _ (u v) (w v))) (fun i => (Device.ten _ (f i) (g i)))) ((Device.ten _ x y))=(expenses P.weight (S.solar A) S.h T) u f x+(expenses P.weight (S.solar B) S.h T) w g y + ↑(-(vol x*(S.expectedVol T w g)+vol y*(S.expectedVol T u f))):=by
 rw [expenses,expenses,expenses,aug,aug,aug,HeightSystem.Jsum_ten,h_ten, add_assoc (S.h x) (↑(-Jsum ..):WithTop ℝ), add_assoc (S.h y),


  ← WithTop.coe_add, ← WithTop.coe_add]
 apply reshape
 simp only [pair_ten,Finset.sum_add_distrib,← Finset.mul_sum,expectedVol]
 ring
lemma objective_ten (x:S.gen.pt A) (y:S.gen.pt B):
  objective ((expenses P.weight (S.solar (A ⊗ B)) S.h T) (fun v => (Device.ten _ (u v) (w v))) (fun i => (Device.ten _ (f i) (g i)))) ((Device.ten _ x y))=objective ((expenses P.weight (S.solar A) S.h T) u f) x+objective ((expenses P.weight (S.solar B) S.h T) w g) y +
   ↑((vol x-(S.expectedVol T u f))*(vol y-(S.expectedVol T w g))-(S.expectedVol T u f)*(S.expectedVol T w g)):=by
 rw [objective,objective,objective,expenses_ten]
 apply reshape
 rw [norm_ten_sq,Raw.Factor.eq,vol_zero,vol_zero]
 ring
end Tensor
lemma Q_le_h {m:S.gen.pt A} (hm:S.h m=0) (x:S.gen.pt A):
  ↑(S.Q T x m)≤S.h x:=
 (S.isAR _).defect_le_height T hm x
section Single
lemma prox_expense_act (e:A ≅ B) (u : ∀ v,(S.loc v).pt A) (f:S.gen.pt A):
  prox ((expense P.weight (S.solar B) S.h T) (fun v => (Device.act _ e (u v))) ((Device.act _ e f)))=(Device.act _ e (prox ((expense P.weight (S.solar A) S.h T) u f))):=by
 simpa only [expenses_single] using S.prox_expenses_act T e u (fun _:Unit => f)
variable (u : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B)
  (f:S.gen.pt A) (g:S.gen.pt B)
end Single
end BSD.H2.HSystem
end CurveBSD
end
section
private alias zeroAddPoint:=zero_add
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
open Sch SmPoint
section Extension
variable {X Y Z:Sch R}
abbrev FieldRule (X Y:Sch R):=
 ∀ {K:Type} [Field K] [DecidableEq K] (f:R →+* K),X.pt f → Y.pt f
def Realizes (g:X ⟶ Y) (F:FieldRule X Y):Prop:=
 ∀ {K:Type} [Field K] [DecidableEq K] (f:R →+* K) (x:X.pt f),g.app f x=F f x
private lemma realize_of_local [AlgebraicGeometry.IsIntegral X.scheme.left]
  [LocallyOfFiniteType Y.scheme.hom] [IsSeparated Y.scheme.hom] (F:FieldRule X Y)
  (lift : ∀ {R':Type} [CommRing R'] [IsDomain R'] [IsLocalRing R'] (a:R →+* R') (x:X.pt a),
   ∃ y:Y.pt a, ∀ {K:Type} [Field K] [DecidableEq K] (i:R' →+* K)
    {b:R →+* K} (e:i.comp a=b),Y.map i e y=F b (X.map i e x)):
  ∃ g:X ⟶ Y,Realizes g F:=by
 classical
 let z:=F _ X.eta
 choose y hy using (fun p => lift _ (X.localPt p))
 have h (p):Y.map (X.stalkFF p).toRingHom (X.stalkFF p).comp_algebraMap (y p)=z:=
  (hy p _ _).trans (congrArg (F _) (X.map_stalkFF p))
 obtain ⟨g,e⟩:=Sch.Rat.exists_hom (Y:=Y) (X:=X) (y:=z) (fun p => ⟨_,h p⟩)
 refine ⟨g,?_⟩
 intro K _ _ f x
 let p:=X.support x
 obtain ⟨i,c,k,-⟩:=Sch.exists_map_localPt_of_eq (show X.support x=p from rfl)
 have q:g.app _ (X.localPt p)=y p:=by
  apply Y.map_injective_sep _ (X.stalkFF p).comp_algebraMap
  · rw [← g.naturality]
    exact (congrArg (g.app _) (X.map_stalkFF p)).trans (e.trans (h p).symm)
  · exact X.stalkFF_injective p
 rw [← k,g.naturality,q,hy]
lemma prod_smooth [Smooth X.scheme.hom] [Smooth Y.scheme.hom]:
  Smooth (X.prod Y).scheme.hom:=by
 rw [← Over.w (prodFst X Y).scheme]
 have:Smooth (prodFst X Y).scheme.left:=prodFst_prop _ inferInstance
 infer_instance
lemma prod_geom [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
  [GeometricallyIntegral X.scheme.hom] [GeometricallyIntegral Y.scheme.hom]:
  GeometricallyIntegral (X.prod Y).scheme.hom:=by
 rw [← Over.w (prodFst X Y).scheme]
 have:Smooth (prodFst X Y).scheme.left:=prodFst_prop _ inferInstance
 have:GeometricallyIntegral (prodFst X Y).scheme.left:=prodFst_prop _ inferInstance
 exact GS.geomInt_comp _ _
lemma domain_total (X:Sch R) [IsDomain R] [IsNoetherianRing R]
  [Smooth X.scheme.hom] [GeometricallyIntegral X.scheme.hom]:
  AlgebraicGeometry.IsIntegral X.scheme.left:=
 GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.scheme.hom
end Extension
noncomputable local instance projection406L80p1:BsdAux.TypeOf (@prod_smooth) := @prod_smooth
noncomputable local instance projection406L80p2:BsdAux.TypeOf (@prod_geom) := @prod_geom
section
variable [IsDomain R] [IsNoetherianRing R]
private lemma realize_desc {X Y Z:Sch R} [Smooth X.scheme.hom] [Smooth Z.scheme.hom]
  [GeometricallyIntegral X.scheme.hom] [GeometricallyIntegral Z.scheme.hom]
  [IsSeparated Y.scheme.hom] (F:FieldRule X Y)
  (nat : ∀ {K L:Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
   (f:R →+* K) (i:K →+* L) (x:X.pt f),
   Y.map i rfl (F f x)=F (i.comp f) (X.map i rfl x))
  (h : ∃ u:X.prod Z ⟶ Y,Realizes u (fun f p => F f p.1)):
  ∃ u:X ⟶ Y,Realizes u F:=by
 classical
 obtain ⟨u,r⟩:=h
 let P:=(X.prod Z).prod Z
 let a:P ⟶ X.prod Z:=prodFst ..
 let b:=prodLift (a ≫ prodFst ..) (prodSnd (X.prod Z) Z)
 have e:a ≫ u=b ≫ u:=by
  have:AlgebraicGeometry.IsIntegral P.scheme.left:=domain_total _
  apply hom_ext_eta
  exact (r _ P.eta.1).trans (r _ (P.eta.1.1,P.eta.2)).symm
 have:Smooth (prodFst X Z).scheme.left:=prodFst_prop _ inferInstance
 have:Surjective (prodFst X Z).scheme.left:=prodFst_prop _ inferInstance
 have epi:FpqcEpi (prodFst X Z):=fpqcEpi_smooth (prodFst X Z)
 obtain ⟨v,hv⟩:=epi.desc u (by
  rintro S _ f ⟨x,z⟩ ⟨y,w⟩ (hxy:x=y)
  subst y
  exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app f ((x,z),w)) e))
 refine ⟨v,?_⟩
 intro K _ _ f x
 obtain ⟨S,_,j,hj,t,-⟩:=epi x
 have:=hj.injective.nontrivial
 obtain ⟨m,_⟩:=Ideal.exists_maximal S
 let:=Ideal.Quotient.field m
 let i:=(Ideal.Quotient.mk m).comp j
 apply Y.map_injective_sep i.injective rfl
 rw [nat, ← v.naturality]
 let p:(X.prod Z).pt (i.comp f):=(X.map i rfl x,Z.map (Ideal.Quotient.mk m) rfl t.2)
 exact ((congrArg (fun φ:Sch.NatHom _ _ => φ.app (i.comp f) p) hv)).trans (r _ p)
end
section
variable (W:WeierstrassCurve R)
abbrev auxiliary:(smSpace W).OpenSub where
 contains p:=p.val.proj.InChart 2
 definesOpen:=by
  let U:=(OpenSub.ofHom (PS.incl R (2:Fin 3))).pull (incl W ≫ embed W)
  exact ⟨U.opens,fun p => (PS.range_incl ..).symm.trans (U.contains_iff p)⟩
private lemma aux_nonempty (V:WeierstrassCurve K):
  Nonempty (auxiliary V).obj.scheme.left:=by
 have H:(regOpen V).opens.carrier.Nonempty:=by
  exact ⟨infinity V,((regOpen V).contains_local _).mp (Point.regular_origin _)⟩
 obtain ⟨z,e,d⟩:=(xy_dense V).inter_open_nonempty _ (regOpen V).opens.isOpen H
 obtain ⟨L,_,f,p,rfl⟩:=exists_support_field z
 have c:=((Plane.xy.chart V).contains_iff p).mpr d
 let q:(smSpace V).pt f:=⟨p,((regOpen V).contains_local p).mpr e⟩
 exact ⟨(auxiliary V).obj.support (f:=f) ⟨q,(Plane.xy.chart_contains V p).mp c⟩⟩
private lemma aux_int:GeometricallyIntegral (auxiliary W).obj.scheme.hom:=by
 apply geomInt
 intro L _ f
 change AlgebraicGeometry.IsIntegral (auxiliary (W.map f)).obj.scheme.left
 have:=aux_nonempty (W.map f)
 exact isIntegral_of_isOpenImmersion (auxiliary (W.map f)).ι.scheme.left
end
variable (W:WeierstrassCurve R)
def sumRule:FieldRule ((smSpace W).prod (smSpace W)) (smSpace W):=
 fun _ p => interp _ (p.1.read+p.2.read)
def negRule:FieldRule (smSpace W) (smSpace W):=
 fun _ p => interp _ (-p.read)
section
variable {L:Type} [Field L] [DecidableEq K] [DecidableEq L]
lemma map_interp [Algebra R K] [Algebra R L] (i:K →ₐ[R] L)
  (p:(W.toAffine.baseChange K).Point):
  (smSpace W).map i.toRingHom i.comp_algebraMap (interp _ p) =
  interp _ (WeierstrassCurve.Affine.Point.map i p):=by
 cases p with
 | zero => exact map_origin _ (map_triangle W i.comp_algebraMap)
 | some x y h =>
   rw [WeierstrassCurve.Affine.Point.map_some]
   exact SmPoint.ext
    (Point.map_affine i.toRingHom (map_triangle W i.comp_algebraMap) x y h.1)
private lemma sumRule_nat (f:R →+* K) (i:K →+* L)
  (p:((smSpace W).prod (smSpace W)).pt f):
  (smSpace W).map i rfl (sumRule W f p) =
   sumRule W (i.comp f) (((smSpace W).prod (smSpace W)).map i rfl p):=by
 let:=f.toAlgebra
 let:=(i.comp f).toAlgebra
 let j:K →ₐ[R] L:={ i with commutes':=fun _ => rfl }
 let g:=WeierstrassCurve.Affine.Point.map (W':=W.toAffine) j
 have k (x:(smSpace W).pt f):
   g x.read=((smSpace W).map i rfl x).read:=
  (interp _).eq_symm_apply.mpr ((map_interp W j x.read).symm.trans (by
   exact congrArg ((smSpace W).map i rfl) ((interp _).apply_symm_apply x)))
 refine (map_interp W j _).trans (congrArg (interp _) ?_)
 exact (map_add g p.1.read p.2.read).trans (congrArg₂ _ (k _) (k _))
end
section
variable [IsDomain R] [IsNoetherianRing R]
lemma realize_neg : ∃ u,Realizes u (negRule W):=by
 refine realize_of_local (negRule W) ?_
 intro A _ _ _ a x
 obtain ⟨y,h⟩:=exists_neg x
 refine ⟨y,?_⟩
 intro K _ _ i b e
 subst b
 exact (interp _).symm_apply_eq.mp (h i)
lemma realize_sum : ∃ u,Realizes u (sumRule W):=by
 let Z:=(auxiliary W).obj
 have:Smooth Z.scheme.hom:=by
  rw [← Over.w (auxiliary W).ι.scheme]
  infer_instance
 have:GeometricallyIntegral Z.scheme.hom:=aux_int W
 have:=domain_total (((smSpace W).prod (smSpace W)).prod Z)
 refine realize_desc (Z:=Z) _ (sumRule_nat W) (realize_of_local _ ?_)
 intro A _ _ _ a p
 obtain ⟨z,h⟩:=exists_sum p.2.val p.2.property p.1.1 p.1.2
 refine ⟨z,?_⟩
 intro K _ _ i b e
 subst b
 exact (interp _).symm_apply_eq.mp (h i)
end
structure Realization where
 add:(smSpace W).prod (smSpace W) ⟶ smSpace W
 neg:smSpace W ⟶ smSpace W
 hadd:Realizes add (sumRule W)
 hneg:Realizes neg (negRule W)
def realization [IsDomain R] [IsNoetherianRing R]:Realization W:=
 ⟨_,_,(realize_sum W).choose_spec,(realize_neg W).choose_spec⟩
namespace Realization
variable {W} (s:Realization W)
lemma add_read [DecidableEq K] (f:R →+* K) (x y:(smSpace W).pt f):
  (s.add.app f (x,y)).read=x.read+y.read:=
 (interp _).symm_apply_eq.mpr (s.hadd f (x,y))
lemma neg_read (f:R →+* K) (x:(smSpace W).pt f):
  (s.neg.app f x).read = -x.read:=by
 classical
 exact (interp _).symm_apply_eq.mpr (s.hneg f x)
variable [IsDomain R] [IsNoetherianRing R]
def zero (W:WeierstrassCurve R):smSpace W ⟶ smSpace W where
 app _ _ := .origin _
 naturality _ h _:=(map_origin _ (map_triangle W h)).symm
private lemma test {X:Sch R} [Smooth X.scheme.hom] [GeometricallyIntegral X.scheme.hom]
  (u v:X ⟶ smSpace W)
  (h : ∀ {K:Type} [Field K] [DecidableEq K] (f:R →+* K) (x:X.pt f),
   (u.app f x).read=(v.app f x).read) (f:R →+* S) (x:X.pt f):
  u.app f x=v.app f x:=by
 classical
 have:=domain_total X
 rw [show u=v from hom_ext_eta (read_injective (h _ _))]
lemma zero_add (f:R →+* S) (x:(smSpace W).pt f):
  s.add.app f (.origin _,x)=x:=by
 refine test (prodLift (zero W) (𝟙 _) ≫ s.add) (𝟙 _) ?_ f x
 intro K _ _ g y
 exact (s.add_read _ (.origin _) y).trans (by rw [read_origin,zeroAddPoint]; rfl)
lemma neg_add (f:R →+* S) (x:(smSpace W).pt f):
  s.add.app f (s.neg.app f x,x) = .origin _:=by
 refine test (prodLift s.neg (𝟙 _) ≫ s.add) (zero W) ?_ f x
 intro K _ _ g y
 exact (s.add_read _ (s.neg.app g y) y).trans (by rw [neg_read,neg_add_cancel]; exact read_origin.symm)
lemma comm (f:R →+* S) (x y:(smSpace W).pt f):
  s.add.app f (x,y)=s.add.app f (y,x):=by
 refine test s.add (prodLift (prodSnd ..) (prodFst ..) ≫ s.add) ?_ f (x,y)
 intro K _ _ g p
 exact (s.add_read g p.1 p.2).trans ((add_comm ..).trans (s.add_read ..).symm)
lemma assoc (f:R →+* S) (x y z:(smSpace W).pt f):
  s.add.app f (s.add.app f (x,y),z)=s.add.app f (x,s.add.app f (y,z)):=by
 let a:=prodFst ((smSpace W).prod (smSpace W)) (smSpace W)
 let b:=prodSnd ((smSpace W).prod (smSpace W)) (smSpace W)
 refine test (prodLift (a ≫ s.add) b ≫ s.add)
  (prodLift (a ≫ prodFst ..) (prodLift (a ≫ prodSnd ..) b ≫ s.add) ≫ s.add) ?_ f ((x,y),z)
 intro K _ _ g p
 change (s.add.app g (s.add.app g (p.1.1,p.1.2),p.2)).read =
  (s.add.app g (p.1.1,s.add.app g (p.1.2,p.2))).read
 rw [add_read,add_read,add_read,add_read,add_assoc]
abbrev group (f:R →+* S):AddCommGroup ((smSpace W).pt f):=
 letI:Zero ((smSpace W).pt f):=⟨.origin _⟩
 letI:Add ((smSpace W).pt f):=⟨fun x y => s.add.app f (x,y)⟩
 letI:Neg ((smSpace W).pt f):=⟨s.neg.app f⟩
 { add_assoc:=s.assoc f
   , zero_add:=s.zero_add f
   , add_zero:=fun x => (s.comm f x _).trans (s.zero_add f x)
   , add_comm:=s.comm f
   , neg_add_cancel:=s.neg_add f
   , nsmul:=nsmulRec
   , zsmul:=zsmulRec }
end Realization
end CurveBSD.BSD.Common.Cubic
end
section
open Filter
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
section
variable {X:Type} [CompleteLattice X]
variable {α:Type} (U:α → X) (v:α → ℝ)
def burst (t:ℝ):X:=if t≤0 then ⊤ else ⨆ x, ⨆ (_:t≤v x),U x
lemma le_burst (x) {t} (h:t≤v x):U x≤burst U v t:=by
 unfold burst
 split
 · exact le_top
 · exact le_iSup₂_of_le x h le_rfl
lemma burst_anti:Antitone (burst U v):=by
 intro t u h
 by_cases l:u≤0
 · simp [burst,l,h.trans l]
 · rw [burst,ite_eq_right l]; exact iSup₂_le fun x hx ↦ le_burst U v x (h.trans hx)
variable (hv : ∀ x,v x≤1)
include hv
def record (hv : ∀ x,v x≤1):Score X:=
 .ofAnti (burst U v) (burst_anti U v)
  (top_unique (le_iSup_of_le 0 (by simp [burst])))
  (bot_unique (iInf_le_of_le 2 (by
   rw [burst,ite_eq_right (by norm_num)]
   exact iSup₂_le fun x hx ↦ False.elim (by linarith [hv x]))))
lemma record_strict {t} (ht:0≤t):
  (record U v hv).strict t = ⨆ x:{x // t<v x},U x:=by
 rw [record,Score.strict_ofAnti]
 apply le_antisymm
 · refine iSup₂_le fun u hu ↦ ?_
   rw [burst,ite_eq_right (not_le.mpr (ht.trans_lt hu))]
   exact iSup₂_le fun x hx ↦ le_iSup_of_le ⟨x,hu.trans_le hx⟩ le_rfl
 · exact iSup_le fun x ↦ le_iSup₂_of_le (v x) x.property (le_burst U v x le_rfl)
lemma record_nonneg:0≤record U v hv:=by
 rw [Score.le_iff_strict]
 intro t
 change (Score.const 0).strict t≤_
 rw [Score.strict_const]
 split
 · rw [record,Score.strict_ofAnti]
   exact le_iSup₂_of_le 0 ‹_› (by simp [burst])
 · exact bot_le
lemma record_level (x):U x≤(record U v hv).level (v x):=
 le_iInf₂ fun _ l ↦ le_burst U v x l.le
end
variable [LinearOrder ι] [Fintype ι]
 {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
structure Address (r:Round ι) where
 label : ∀ i,Label r i
 bin:r.Bin
 center:r.Cell
section
variable (V:Venue r I X) (s:Stage r) (a:Address r)
def Venue.blob:Blob I where
 B:=Mesh.band s (a.label ⊥) a.bin a.center
 paint i:=V.paint i (some (a.label i))
 tint:=V.tint
 k i:=(s.v i)⁻¹
def Venue.film:=V.g.simplex (V.blob s a)
lemma Venue.film_nonneg:0≤V.film s a:=V.g.simplex_nonneg _
lemma Venue.film_le:V.film s a≤Score.const 1:=V.g.simplex_le_one _
lemma Venue.film_bounded:(V.film s a).Bounded:=⟨0,1,V.film_nonneg s a,V.film_le s a⟩
end
namespace Mesh
variable (M:Mesh r) (V:Venue r I X) (s:Stage r) (a:Address r)
def corner (x:M.Ages) (i):=M.upper (x i)*extent s i
def rect (x:M.Ages):=
 let b:=V.blob s a
 V.g.jacket b.tint b.B b.paint (M.corner s x)
def snapshot:=record (M.rect V s a) M.ξ M.ξ_le
def sample:=(M.snapshot V s a).scale (M.σ s)⁻¹
def blur:=(r.D:ℝ)*M.step
lemma blur_nonneg:0≤M.blur:=mul_nonneg (by positivity) M.step_pos.le
lemma corner_cube (x):Cube (M.corner s x):=
 ⟨fun _ ↦ mul_nonneg (M.upper_pos _).le (M.extent_pos ..).le,
  fun _ ↦ (mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..)⟩
include M in
lemma blob_ok:(V.blob s a).OK r.W:=
 ⟨(M.band_placed ..).usable,fun _ ↦ inv_nonneg.mpr (M.ok.v_pos ..).le⟩
lemma snapshot_nonneg:0≤M.snapshot V s a:=record_nonneg _ _ _
lemma rect_le (x):M.rect V s a x≤(M.snapshot V s a).level (M.ξ x):=record_level ..
private lemma value_eq (y):simplexValue (V.blob s a).k y =
  1 - ∑ i,y i/extent s i:=by
 rw [simplexValue,sum_axis]
 simp [Venue.blob,extent_bot,extent_coe,div_eq_inv_mul,sub_sub]
lemma snapshot_le:M.snapshot V s a≤V.film s a:=by
 rw [Score.le_iff_strict]
 intro t
 rcases lt_or_ge t 0 with lt|ge
 · exact le_trans (by rw [Score.strict_const,ite_eq_left lt]; exact le_top)
    (Score.strict_mono (show Score.const 0≤V.film s a from V.film_nonneg s a) t)
 rw [snapshot,record_strict _ _ _ ge]
 refine iSup_le fun ⟨x,hx⟩ ↦
  (V.g.jacket_le_level (M.blob_ok V s a) (M.corner_cube s x)).trans
   ((V.film s a).level_le_strict ?_)
 rw [value_eq]
 simp_rw [corner,mul_div_cancel_right₀ _ (M.extent_pos s _).ne']
 exact (lt_max_iff.mp hx).resolve_right (not_lt.mpr ge)
lemma snapshot_one:M.snapshot V s a≤Score.const 1:=
 (M.snapshot_le V s a).trans (V.film_le s a)
lemma snapshot_bounded:(M.snapshot V s a).Bounded:=
 ⟨0,1,M.snapshot_nonneg V s a,M.snapshot_one V s a⟩
private lemma pixelate {y} (hy:Cube y)
  (h : 0 ≤ simplexValue (V.blob s a).k y) :
  ∃ x:M.Ages,y≤M.corner s x ∧
   simplexValue (V.blob s a).k y≤M.ξ x+M.blur:=by
 rw [value_eq] at *
 have l (i):0≤y i/extent s i:=div_nonneg (hy.1 _) (M.extent_pos ..).le
 have u (i):y i/extent s i≤1:=
  le_trans (single_le_sum (fun j _ ↦ l j) (mem_univ i)) (sub_nonneg.mp h)
 choose x xl xu using fun i ↦ M.cover (l i) (u i)
 refine ⟨x,fun i ↦ (div_le_iff₀ (M.extent_pos ..)).mp (xu i),?_⟩
 refine le_trans ?_ (add_le_add_left (le_max_left _ _) M.blur)
 simp only [upper,sum_add_distrib,sum_const,card_univ,card_ax r,nsmul_eq_mul,blur]
 linarith [sum_le_sum (s:=univ) (fun i _ ↦ xl i)]
lemma le_snapshot:V.film s a≤(M.snapshot V s a).shift M.blur:=by
 rw [Score.le_iff_strict]
 intro t
 rw [Score.strict_shift]
 rcases lt_or_ge (t-M.blur) 0 with lt|ge
 · exact le_trans (by rw [Score.strict_const,ite_eq_left lt]; exact le_top)
    (Score.strict_mono (show Score.const 0≤_ from M.snapshot_nonneg V s a) _)
 have ht:0≤t:=by linarith [M.blur_nonneg]
 rw [Venue.film,V.good.strict_eq (M.blob_ok V s a) ht]
 apply iSup_le; intro z
 have h:t<simplexValue (V.blob s a).k (Steps.pt z):=z.property.2
 obtain ⟨x,xc,xv⟩:=M.pixelate V s a z.property.1 (ht.trans h.le)
 exact le_trans
  (V.good.jacket_le (by rfl) le_rfl (M.blob_ok V s a).usable
   z.property.1.1 xc (M.corner_cube ..).2 (by simp))
  ((M.rect_le V s a x).trans ((M.snapshot V s a).level_le_strict
   (sub_lt_iff_lt_add.mpr (h.trans_le xv))))
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary MeasureTheory
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
private def squareCell (x:M.Ages):=
 tile (fun i ↦ M.lower (x i)*extent s i) (M.corner s x)
private lemma square_volume (x:M.Ages):
  Chart.μ.real (M.squareCell s x) =
   (∏ i,extent s i)/Fintype.card M.Ages:=by
 have h i:M.corner s x i-M.lower (x i)*extent s i=extent s i/M.n:=by
  rw [corner,upper,step]; ring
 rw [squareCell,tile_volume]
 · simp_rw [h]
   rw [prod_div_distrib,prod_const,card_univ,card_ax r,M.card_ages,Nat.cast_pow]
 · exact fun i ↦ mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le
 · intro i
   exact mul_le_mul_of_nonneg_right (M.lower_lt _).le (M.extent_pos ..).le
 · exact (M.corner_cube s x).2
private lemma square_le {x y} {p} (h:p∈M.squareCell s x)
  (k:p.2≤M.corner s y):x≤y:=by
 intro i
 by_contra! ne
 exact (h.1 i).not_ge ((k i).trans
  (mul_le_mul_of_nonneg_right (M.upper_le_lower ne) (M.extent_pos ..).le))
private lemma square_disjoint {x y} (ne:x≠y):
  Disjoint (M.squareCell s x) (M.squareCell s y):=
 Set.disjoint_left.mpr fun _ hx hy ↦ ne
  (le_antisymm (M.square_le s hx hy.2) (M.square_le s hy hx.2))
omit [LinearOrder ι] in
private lemma unit_tile : ∀ᵐ p:Chart.Ω ι ∂Chart.μ,p∈tile 0 1:=by
 rw [ae_iff_prob_eq_one (measurableSet_tile 0 1).mem]
 apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
 change Chart.μ.real (tile 0 1)=_
 rw [tile_volume le_rfl zero_le_one le_rfl]
 simp
private def cells (t:ℝ):Finset M.Ages:={x | t<M.ξ x}
private lemma tiled (t:ℝ) : ∀ᵐ p:Chart.Ω ι ∂Chart.μ,
  p ∈ ⋃ x:{x // t<M.ξ x},{q:Chart.Ω ι | q.2≤M.corner s x} ↔
   p ∈ ⋃ x∈M.cells t,M.squareCell s x:=by
 filter_upwards [unit_tile] with p hp
 simp only [Set.mem_iUnion,Set.mem_ofPred,cells,mem_filter,mem_univ,true_and,exists_prop]
 constructor
 · rintro ⟨⟨y,l⟩,k⟩
   have lo (i):0<p.2 i/extent s i:=div_pos (hp.1 i) (M.extent_pos ..)
   have hi (i):p.2 i/extent s i≤1:=
    le_trans ((div_le_iff₀ (M.extent_pos ..)).mpr (k i)) (M.upper_le (y i))
   choose x l' u' using fun i ↦ M.cover_pos (lo i) (hi i)
   have m:p∈M.squareCell s x:=
    ⟨fun i ↦ (lt_div_iff₀ (M.extent_pos ..)).mp (l' i),
     fun i ↦ (div_le_iff₀ (M.extent_pos ..)).mp (u' i)⟩
   have le:=M.square_le s m k
   exact ⟨x,l.trans_le (max_le_max (sub_le_sub_left
    (sum_le_sum (fun i _ ↦ M.upper_mono.monotone (le i))) _) le_rfl),m⟩
 · rintro ⟨x,h,m⟩; exact ⟨⟨x,h⟩,m.2⟩
end Mesh
namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I:P2.Primary.Ink ι} {X:Type}
 [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 (M:Mesh r) (V:Venue r I X) (s:Stage r) (a:Address r)
include M in
private lemma shape:s.Shape (V.blob s a) where
 height:=((M.band_placed ..).h).trans (mul_one _)
 len:=((M.band_placed ..).len).trans (by rw [strip_len,one_mul])
 tint:=V.tint_eq.symm
 slope:=rfl
include M in
private lemma factor:size (V.g.pad V.tint (V.blob s a).B)*(∏ i,extent s i) =
  size (⊤:X)*s.V:=by
 rw [prod_axis,← (M.shape V s a).volume M.ok V.good]
 simp [extent_bot,extent_coe,Venue.blob]
variable [CompleteSpace X]
private lemma tail (t:ℝ) (ht:0≤t):
  (M.snapshot V s a).law.real (Set.Ioi t) =
   (size (⊤:X)*s.V/Fintype.card M.Ages)*(M.cells t).card:=by
 let C:=Chart.plain V.good (M.blob_ok V s a).usable V.tint (V.blob s a).paint
 have h:C.R ((M.snapshot V s a).strict t) (⋃ x∈M.cells t,M.squareCell s x):=by
  rw [snapshot,record_strict _ _ _ ht]
  exact (Chart.R.iSup fun x:{x // t<M.ξ x} ↦ C.R_here (M.corner_cube s x)).ae
   (M.tiled s t)
 rw [Score.law_Ioi,h.size_eq,measureReal_biUnion_finset]
 · simp_rw [M.square_volume]
   rw [sum_const,nsmul_eq_mul, ← M.factor V s a]; ring
 · exact fun _ _ _ _ ↦ M.square_disjoint s
 · exact fun _ _ ↦ measurableSet_tile ..
private lemma moment (n:ℕ) (hn:0<n):
  (∫ x,x^n ∂(M.snapshot V s a).law) =
   (size (⊤:X)*s.V)*𝔼 x,(M.ξ x)^n:=by
 let c:NNReal:=⟨size (⊤:X)*s.V/Fintype.card M.Ages,
  div_nonneg (mul_nonneg (size_nonneg _) (M.ok.V_pos s).le) (by positivity)⟩
 let m := ∑ x,Measure.dirac (M.ξ x)
 have tailEq t (ht:0≤t):(M.snapshot V s a).law.real (Set.Ioi t) =
   (c•m).real (Set.Ioi t):=by
  have e:m (Set.Ioi t)=(M.cells t).card:=by
   rw [Measure.finsetSum_apply]
   simp [Measure.dirac_apply',Set.indicator,cells]
  rw [M.tail V s a t ht,Measure.real,Measure.smul_apply,e,ENNReal.smul_def,
   smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal]
  rfl
 calc
  _ = ∫ x,(max 0 x)^n ∂(M.snapshot V s a).law:=by
   apply integral_congr_ae
   filter_upwards [((M.snapshot V s a).const_le_iff_ae 0).mp (M.snapshot_nonneg V s a)]
    with x hx
   rw [max_eq_right hx]
  _ = ∫ x,(max 0 x)^n ∂(c•m):=positiveMoment_congr _ _ tailEq n hn
  _=_:=by
   rw [integral_smul_nnreal_measure,integral_finsetSum_measure]
   · simp_rw [integral_dirac,max_eq_right (M.ξ_nonneg _)]
     change (size (⊤:X)*s.V/Fintype.card M.Ages)*_=_
     rw [expect_eq_sum_div_card,card_univ]; ring
   · exact fun _ _ ↦ integrable_dirac (by simp)
lemma snapshot_trace:
  (M.snapshot V s a).trace=size (⊤:X)*M.m s:=by
 rw [Score.trace,m,μ,← mul_assoc]
 simpa only [pow_one] using M.moment V s a 1 (by decide)
lemma snapshot_inner:
  (M.snapshot V s a).inner (M.snapshot V s a)=size (⊤:X)*(M.σ s)^2:=by
 rw [Score.inner_self,M.moment V s a 2 (by decide),M.σ_sq,ν,mul_assoc]
include M in
lemma film_trace:(V.film s a).trace=size (⊤:X)*s.m:=
 (M.shape V s a).trace M.ok V.good
include M in
lemma film_inner:(V.film s a).inner (V.film s a)=size (⊤:X)*s.σ^2:=
 (M.shape V s a).inner_self M.ok V.good
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
open Filter Topology
namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I:P2.Primary.Ink ι} {X:Type}
 [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 (M:Mesh r) (V:Venue r I X) (s:Stage r) (a:Address r)
include M in
lemma address:Nonempty (Address r):=by
 have h (i):0<r.A i:=pow_pos (by exact_mod_cast M.ok.N_pos) _
 exact ⟨⟨fun i ↦ ⟨0,h i⟩,0,0⟩⟩
include V in
lemma mean_gap:s.m-M.m s∈Set.Icc 0 M.blur:=by
 obtain ⟨a⟩:=M.address
 have f:=(M.snapshot_bounded V s a).l1
 have g:=(V.film_bounded s a).l1
 have l:=Score.trace_mono f g (M.snapshot_le V s a)
 have u:=Score.trace_mono g (f.shift _) (M.le_snapshot V s a)
 rw [Score.trace_shift f] at u
 rw [M.film_trace,M.snapshot_trace] at l u
 constructor <;> apply le_of_mul_le_mul_left _ V.good.mass <;> linarith
lemma cross:
  size (⊤:X)*(M.σ s)^2≤(M.snapshot V s a).inner (V.film s a):=by
 rw [← M.snapshot_inner V s a,Score.inner_comm _ (V.film s a)]
 have f:=(M.snapshot_bounded V s a).l2
 exact Score.inner_mono f (V.film_bounded s a).l2 f
  (M.snapshot_le V s a) (M.snapshot_nonneg V s a)
include V in
lemma square_gap:s.σ^2-(M.σ s)^2∈Set.Icc 0 (2*M.blur):=by
 obtain ⟨a⟩:=M.address
 have f:=(M.snapshot_bounded V s a).l2
 have g:=(V.film_bounded s a).l2
 have h:=M.snapshot_le V s a
 constructor
 · rw [sub_nonneg]
   apply le_of_mul_le_mul_left _ V.good.mass
   rw [← M.film_inner V s a]
   exact (M.cross V s a).trans (Score.inner_mono f g g h (V.film_nonneg s a))
 · have x:=Score.inner_sub_le_mul f g f h (M.snapshot_one V s a)
   have y:=Score.inner_sub_le_mul f g g h (V.film_le s a)
   rw [M.film_trace,M.snapshot_trace] at x y
   rw [Score.inner_comm,M.snapshot_inner] at x
   rw [M.film_inner] at y
   apply le_of_mul_le_mul_left _ V.good.mass
   linarith [mul_le_mul_of_nonneg_left (M.mean_gap V s).2 V.good.mass.le]
include M in
lemma film_scaled:
  ((V.film s a).scale s.σ⁻¹).inner ((V.film s a).scale s.σ⁻¹)=size (⊤:X):=by
 have h:=M.ok.σ_pos s
 rw [Score.inner_scale_sq _ (inv_nonneg.mpr h.le),M.film_inner]
 field_simp
section
variable [M.Sharp]
lemma sample_inner:(M.sample V s a).inner (M.sample V s a)=size (⊤:X):=by
 have h:=M.σ_pos s
 rw [sample,Score.inner_scale_sq _ (inv_nonneg.mpr h.le),M.snapshot_inner]
 field_simp
lemma sample_gap {η:ℝ} (h:(1-η)*s.σ^2≤(M.σ s)^2):
  ((M.sample V s a).d₂ ((V.film s a).scale s.σ⁻¹))^2≤2*size (⊤:X)*η:=by
 have m:=M.σ_pos s
 have p:=M.ok.σ_pos s
 have f:(M.sample V s a).L2:=((M.snapshot_bounded V s a).scale _).l2
 rw [Score.d₂_sq_inner f ((V.film_bounded s a).scale _).l2,M.sample_inner,M.film_scaled]
 rw [sample,Score.scale_inner _ _ (inv_nonneg.mpr m.le),Score.inner_scale _ _ (inv_nonneg.mpr p.le)]
 have l:(1-η)*s.σ≤M.σ s:=by
  apply le_of_mul_le_mul_right _ p
  linarith [mul_le_mul_of_nonneg_left (M.σ_le s) m.le]
 field_simp
 linarith [M.cross V s a,
  mul_le_mul_of_nonneg_left l (mul_nonneg V.good.mass.le m.le)]
end
lemma focused (ok:r.Ok) (hs:r.slack≤1)
  (Accept:Stage r → Score X → Prop)
  (acc : ∀ s a,Accept s ((V.film s a).scale s.σ⁻¹))
  (δ:ℝ) (hδ:0<δ):
  ∃ M:Mesh r,M.Sharp ∧ ∀ s a,Approximate (M.sample V s a) (Accept s) δ:=by
 have pos:=V.good.mass
 let η:=min r.ε (δ^2/(2*size (⊤:X)))
 have hη:0<η:=lt_min r.ε_pos (by positivity)
 have t:Tendsto (fun n:ℕ ↦ (r.D:ℝ)*(1/n)) atTop (𝓝 0):=by
  simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (r.D:ℝ)
 have ev : ∀ᶠ n:ℕ in atTop, ∀ s:Stage r,
   (r.D:ℝ)*(1/n)≤r.ε*s.m∧(r.D:ℝ)*(1/n)≤η*s.σ^2/2:=
  eventually_all.mpr fun s ↦
   (t.eventually (ge_mem_nhds (mul_pos r.ε_pos (ok.m_pos s)))).and
   (t.eventually (ge_mem_nhds (by have:=ok.σ_pos s; positivity)))
 obtain ⟨n,h⟩:=eventually_atTop.mp ev
 obtain ⟨M,hm⟩:=mesh_exists ok hs n
 have b (s:Stage r):M.blur≤r.ε*s.m∧M.blur≤η*s.σ^2/2:=h M.n hm s
 have gap (s:Stage r):(1-η)*s.σ^2≤(M.σ s)^2:=by
  linarith [(b s).2,(M.square_gap V s).2]
 have sharp:M.Sharp:=by
  constructor
  · intro s
    obtain ⟨l,u⟩:=M.mean_gap V s
    constructor <;> linarith [(b s).1]
  · intro s
    refine ⟨le_trans ?_ (gap s),sub_nonneg.mp (M.square_gap V s).1⟩
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _) (sq_nonneg _)
 refine ⟨M,sharp,fun s a ↦ ⟨(M.snapshot_bounded V s a).scale _,
  M.sample_inner V s a,_,acc s a,?_⟩⟩
 apply le_of_sq_le_sq _ hδ.le
 exact (M.sample_gap V s a (gap s)).trans
  ((le_div_iff₀' (by positivity)).mp (min_le_right ..))
end Mesh
end BSD.H.Restrict.Geo
end CurveBSD
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CurveBSD
open CategoryTheory CategoryTheory Limits SharedCat
open scoped NNReal
lemma Safe.of_grades
  {C:Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
  {I:Type*} {D:I → Type*}
  [∀ i,Category* (D i)] [∀ i,Abelian (D i)] [∀ i,Linear ℚ (D i)] [∀ i,Length (D i)]
  {d:Type} {p:SVal d} (hp:Scalar p)
  (F : ∀ i,C ⥤ D i) [∀ i,PreservesFiniteLimits (F i)] [∀ i,PreservesFiniteColimits (F i)]
  (w:I → ℝ) (hw : ∀ i,0≤w i)
  (len_eq : ∀ Y,HasSum (fun i => w i*len ((F i).obj Y)) (len Y))
  {X} (h : ∀ i,Safe p ((F i).obj X)):Safe p X:=by
 apply Safe.of_criterion hp
 intro T j _ _
 let P:=T.standard X
 refine ⟨P,fun U => ?_⟩
 rw [Test.Ports.gap,dirDist]
 change _*(len _-len _)≤_
 refine hasSum_le (fun i => ?_)
  (((len_eq _).sub (len_eq _)).mul_left _) ((len_eq _).mul_left _)
 have b:=(h i).criterion (P.map (F i)) j (U.fmap (F i))
 rw [P.map_gap] at b
 rw [← mul_sub,mul_left_comm _ (w i),mul_left_comm _ (w i)]
 exact mul_le_mul_of_nonneg_left b (hw i)
lemma Gaussian.pieces
  {C:Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
  (g:Gaussian C)
  {I:Type*} [AddCommMonoid I] (d:Multiplicative I →* ℝ≥0ˣ):
  Gaussian (Pieces d C):=by
 intro points _ _
 obtain ⟨p,hp,hr,h⟩:=g points
 exact ⟨p,hp,hr,fun X => Safe.of_grades hp.toScalar (Pieces.eval d C)
  (Pieces.weight d) (fun i => (Pieces.weight_pos d i).le)
  (fun Y => by
   unfold HasSum
   apply tendsto_nhds_of_eventually_eq
   filter_upwards [Filter.eventually_ge_atTop Y.support] with s hs
   exact (Pieces.len_sum Y hs).symm)
  (fun _ => h _)⟩
end CurveBSD.BSD.P2.Gauss
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter
namespace Count.Copies
variable {σ τ:Scale} (C:Copies σ τ)
variable {I:Index}
lemma cost_zero_of_flat {A B:ℕ → Type} [∀ n,Finite (A n)]
  {x : ∀ n,I n → C.blocks n → B n} {y : ∀ n,A n → B n}
  (r : ∀ n,I n → C.blocks n → A n) (hy:cost σ y=0)
  (he : ∀ n i j,x n i j=y n (r n i j)):cost τ x=0:=by
 have hh:x=fun n i => C.many y n (r n i):=
  funext fun n => funext fun i => funext (he n i)
 rw [hh]
 exact le_antisymm ((cost_reindex_le _ _ _).trans (C.cost_many_zero hy).le) zero_le
def batches (I:Index):Index:=⟨fun n => I n×C.blocks n⟩
def flat {A:ℕ → Type} (x : ∀ n,I n → C.blocks n → A n):
  ∀ n,C.batches I n → A n:=fun n i => x n i.1 i.2
variable {c:Coords σ} {c':Coords τ} {F L:Level} {p p':Pole}
lemma of_flat {A:ℕ → Type} {x : ∀ n,I n → C.blocks n → A n}
  (h:cost σ (C.flat x)=0):cost τ x=0:=
 C.cost_zero_of_flat (fun _ i b => (i,b)) h (fun _ _ _ => rfl)
abbrev Multi (X:CountCat σ) (I:Index):=
 ∀ n,I n → C.functor.obj X n
def dec {c:Coords σ} {p:Pole} {F:Level}
  (z:C.Multi (room c F p) I):
  ∀ n,I n → C.blocks n → c n → Qbar:=
 fun n i b => roomLift c F p n (z n i b)
lemma flat_bound (hp:p.Valid F) (z:C.Multi (room c F p) I):
  BB σ F p (C.flat (C.dec z)):=
 roomDecode_bound hp (C.flat z)
lemma flat_read (hp:p.Valid F) (z:C.Multi (room c F p) I):
  roomRead c F p (C.batches I) (C.flat (C.dec z)) =
   (room c F p).test (C.batches I) (C.flat z):=roomRead_decode hp _
abbrev Move (c:Coords σ) (c':Coords τ):=
 ∀ n,(C.blocks n → c n → Qbar) →+ (c' n → Qbar)
namespace Move
variable {C} (m:C.Move c c')
def act (x : ∀ n,I n → C.blocks n → c n → Qbar):Lists I c':=
 fun n i => m n (x n i)
lemma act_add (x y : ∀ n,I n → C.blocks n → c n → Qbar):
  m.act (x+y)=m.act x+m.act y:=by funext _ _; exact map_add ..
lemma act_sub (x y : ∀ n,I n → C.blocks n → c n → Qbar):
  m.act (x-y)=m.act x-m.act y:=by funext _ _; exact map_sub ..
structure Safe (F:Level) (p:Pole) (L:Level) (p':Pole):Prop where
 input:p.Valid F
 output:p'.Valid L
 act {I:Index} {x : ∀ n,I n → C.blocks n → c n → Qbar}:
  BB σ F p (C.flat x) → BB τ L p' (m.act x)
def use (L:Level) (p':Pole) (z:C.Multi (room c F p) I):
  (room c' L p').Test I:=
 roomRead c' L p' I (m.act (C.dec z))
def rule (I:Index) (u:(C.functor.obj (room c F p)).Test I) (v:(room c' L p').Test I):
  Prop:=
 ∃ z,(C.functor.obj (room c F p)).test I z=u∧m.use L p' z=v
def arrow (F:Level) (p:Pole) (L:Level) (p':Pole):
  C.functor.obj (room c F p) ⟶ room c' L p':=
 byRule m.rule
namespace Safe
variable {m} (hm:m.Safe F p L p')
include hm
lemma read_eq {x y : ∀ n,I n → C.blocks n → c n → Qbar}
  (hx:BB σ F p (C.flat x)) (hy:BB σ F p (C.flat y))
  (he:roomRead c F p (C.batches I) (C.flat x) =
   roomRead c F p (C.batches I) (C.flat y)):
  roomRead c' L p' I (m.act x)=roomRead c' L p' I (m.act y):=by
 rw [roomRead_eq hm.input hx hy] at he
 rw [roomRead_eq hm.output (hm.act hx) (hm.act hy), ← act_sub]
 have he':cost τ (x-y)=0:=C.of_flat he
 exact le_antisymm ((cost_map_le τ (x-y) (fun n => m n)).trans he'.le) zero_le
lemma bound (z:C.Multi (room c F p) I):BB τ L p' (m.act (C.dec z)):=
 hm.act (C.flat_bound hm.input z)
lemma use_add (z z':C.Multi (room c F p) I):
  m.use L p' (z+z')=m.use L p' z+m.use L p' z':=by
 rw [use,use,use,← roomRead_add hm.output (hm.bound z) (hm.bound z'),← act_add]
 have hx:=C.flat_bound hm.input z
 have hy:=C.flat_bound hm.input z'
 apply hm.read_eq (C.flat_bound hm.input _) (hx.add hy)
 change _=roomRead _ _ _ _ (C.flat (C.dec z)+C.flat (C.dec z'))
 rw [roomRead_add hm.input hx hy,C.flat_read hm.input,
  C.flat_read hm.input,C.flat_read hm.input, ← map_add]
 rfl
lemma good:GoodRule (X:=C.functor.obj (room c F p)) (Y:=room c' L p') m.rule where
 total I u:=by
  obtain ⟨z,rfl⟩:=Reduced.mk_surj u
  exact ⟨_,z,rfl,rfl⟩
 add:=by
  rintro _ _ _ _ _ ⟨z,rfl,rfl⟩ ⟨z',rfl,rfl⟩
  exact ⟨_,map_add ..,hm.use_add z z'⟩
 nat:=by
  rintro _ _ _ _ r ⟨z,rfl,rfl⟩
  exact ⟨_,rfl,(reindex_roomRead hm.output (hm.bound z) r).symm⟩
 unique:=by
  rintro I _ _ _ ⟨z,rfl,rfl⟩ ⟨z',e,rfl⟩
  rw [Reduced.mk_eq_mk] at e
  have he:m.use L p' (z'-z)=0:=by
   rw [use,← Reduced.charge_eq_zero,charge_roomRead hm.output (hm.bound _)]
   let f n (a:C.functor.obj (room c F p) n):=
    m n (fun b => roomLift c F p n (a b))
   exact le_antisymm ((cost_map_le τ (z'-z) f).trans e.le) zero_le
  have h:=hm.use_add (z'-z) z
  rw [sub_add_cancel,he,zero_add] at h
  exact h.symm
lemma spec (z:C.Multi (room c F p) I):
  app I (m.arrow F p L p') ((C.functor.obj (room c F p)).test I z) =
   roomRead c' L p' I (m.act (C.dec z)):=
 hm.good.spec ⟨z,rfl,rfl⟩
end Safe
def Faithful (F:Level):Prop:=
 ∀ᶠ n in τ.f,Set.InjOn (m n) {x | ∀ b j,x b j∈F.toIntermediateField}
variable {m}
lemma Safe.mono (hm:m.Safe F p L p') (h:m.Faithful F):
  Mono (m.arrow F p L p'):=by
 apply mono_of_app
 intro I
 rw [injective_iff_map_eq_zero]
 intro z
 obtain ⟨z,rfl⟩:=Reduced.mk_surj z
 rw [hm.spec,← Reduced.charge_eq_zero,charge_roomRead hm.output (hm.bound _),
   Reduced.mk_eq_zero]
 intro hz
 apply le_antisymm ((cost_le_of_fibers ?_).trans hz.le) zero_le
 have hmem:=(C.flat_bound hm.input z).mem
 rw [← C.same] at hmem
 filter_upwards [h,hmem] with n h hn i j e
 have ed:C.dec z n i=C.dec z n j:=
  h (fun b k => hn ((i,b),k)) (fun b k => hn ((j,b),k)) e
 exact funext fun b => roomLift_injective c F p n (congrFun ed b)
variable {d:Coords σ} {d':Coords τ} {o:C.Move d d'}
variable {M:Mat c d} {M':Mat c' d'} {q q':Pole}
lemma Safe.square (h:m.Safe F p L p') (h':o.Safe F q L q')
  (hM:MatBound σ F (q-p) M) (hM':MatBound τ L (q'-p') M')
  (hs : ∀ n x,o n (fun b => (M n).mulVec (x b))=(M' n).mulVec (m n x)):
  C.functor.map (roomMap c d F p q M) ≫ o.arrow F q L q' =
   m.arrow F p L p' ≫ roomMap c' d' L p' q' M':=by
 obtain ⟨f,hf⟩:=exists_rep (roomMap c d F p q M)
 have hr:Rep (C.functor.map _) (C.many f):=C.rep_map hf
 apply hom_ext
 intro I z
 obtain ⟨z,rfl⟩:=Reduced.mk_surj z
 let w n i:=C.many f n (z n i)
 let y n i b:=(M n).mulVec (C.dec z n i b)
 have e:o.act y=run M' (m.act (C.dec z)):=
  funext fun _ => funext fun _ => hs _ _
 rw [app_comp,app_comp,hr.app_test]
 erw [h'.spec,h.spec z,
   roomMap_read h.output h'.output hM' (h.bound z),← e]
 have hz:=C.flat_bound h.input z
 apply h'.read_eq (y:=y) (C.flat_bound h'.input w) (hM.run hz)
 change _=roomRead _ _ _ _ (run M (C.flat (C.dec z)))
 erw [C.flat_read h'.input,← roomMap_read h.input h'.input hM hz,C.flat_read h.input,
   hf.app_test]
 rfl
lemma Safe.incl (h:m.Safe F p L p') (h':m.Safe F q L q')
  (hp:p≤q) (hp':p'≤q'):
  C.functor.map (roomIncl c F p q) ≫ m.arrow F q L q' =
   m.arrow F p L p' ≫ roomIncl c' L p' q':=by
 classical
 apply h.square h' (MatBound.one.mono (sub_nonneg.mpr hp))
  (MatBound.one.mono (sub_nonneg.mpr hp'))
 intros
 simp
end Move
include C in
lemma resize_bound {A:ℕ → Type} {x : ∀ n,A n → Qbar}
  (hx:Bound σ F p x):Bound τ F p x where
 mem:=C.same ▸ hx.mem
 point v ε hε:=by simpa [C.same,Scale.rad,C.k] using hx.point v ε hε
 outside:=C.same ▸ hx.outside
end CurveBSD.BSD.P2.Count.Copies
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology
namespace Count
variable {σ:Scale}
lemma cost_zero_iff_delta {I A:ℕ → Type} [∀ n,Finite (I n)]
  [∀ n,AddCommGroup (A n)] (x : ∀ n,I n → A n):
  cost σ x=0 ↔ ∀ᶠ r in pairs σ I,delta x r=0:=by
 simp only [delta,sub_eq_zero,cost_zero_iff_pairs]
lemma delta_run {I A B:ℕ → Type} [∀ n,Fintype (A n)]
  {K:Type} [Ring K] (M : ∀ n,Matrix (B n) (A n) K) (x:Lists I A K) (r):
  delta (run M x) r=(M r.n).mulVec (delta x r):=
 (Matrix.mulVec_sub ..).symm
lemma roomRead_eq_zero {F:Level} {p:Pole} {c:Coords σ}
  {I:Index} {x:Lists I c} (hp:p.Valid F) (hx:BB σ F p x):
  roomRead c F p I x=0 ↔ cost σ x=0:=by
 rw [← roomRead_zero hp,roomRead_eq hp hx BB.zero,sub_zero]
lemma in_kernel_roomMap {F:Level} {p q:Pole} {c d:Coords σ}
  {M:Mat c d} {I:Index} {x:Lists I c}
  (hp:p.Valid F) (hq:q.Valid F)
  (hM:MatBound σ F (q-p) M) (hx:BB σ F p x):
  In (roomRead c F p I x) (kernelSubobject (roomMap c d F p q M)) ↔
  ∀ᶠ r in pairs σ I,(M r.n).mulVec (delta x r)=0:=by
 rw [in_kernel,roomMap_read hp hq hM hx,roomRead_eq_zero hq (hM.run hx)]
 simp only [cost_zero_iff_delta,delta_run]
end Count
namespace Canvas
def Rows (C:Canvas) (m:ℕ → ℕ) (t:ℝ):Prop:=
 Tendsto (fun n => (m n:ℝ)/n.factorial) C.u.f (𝓝 t)
lemma Rows.rows (C:Canvas) (t):C.Rows (Canvas.rows t) t⁺ :=
 tendsto_rows C.u _
lemma Rows.sub {C:Canvas} {m m':ℕ → ℕ} {s t}
  (h:C.Rows m s) (h':C.Rows m' t):
  C.Rows (fun n => m n-m' n) (s-t)⁺ := by
 apply ((Filter.Tendsto.sub h h').max tendsto_const_nhds).congr
 intro n
 rw [← sub_div, ← zero_div (n.factorial:ℝ),max_div_div_right (by positivity)]
 congr 1
 dsimp only
 rcases le_total (m n) (m' n) with he|he
 · rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr he)),Nat.sub_eq_zero_of_le he]
   simp
 · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr he)),Nat.cast_sub he]
end Canvas
lemma Pencil.bound_coeff_term (P:Pencil) [P.IsArith] (x:P.Point) (D:ℝ):
  ∃ p:Pole,(∀ F,p.Valid F)∧0≤p ∧
   ∀ (k:ℕ) (v:AbsPlace) (m:P.Mon) (j:ℕ),
    ((j:ℝ)+P.weight m+1≤k*D) →
    v.abs (PowerSeries.coeff j (P.term x m))≤Real.exp ((k:ℝ)*p (.inl v)):=by
 have ht : ∃ p:Pole,p.IsPin∧0≤p ∧ ∀ (v:AbsPlace) (m:P.Mon) (n:ℕ),
   v.abs (PowerSeries.coeff n (P.term x m)) ≤
    Real.exp (((n:ℝ)+P.weight m+1)*p (.inl v)):=by
  exact P.exists_term_bound x
 obtain ⟨p,-,-,h⟩:=ht
 obtain ⟨b,hv,hb,he⟩:=p.exists_valid_envelope
 refine ⟨D⁺ • b,fun F => (hv F).smul _,smul_nonneg (posPart_nonneg _) hb, ?_⟩
 intro k v m j hj
 refine (h v m j).trans (Real.exp_le_exp.mpr ?_)
 rw [Pole.smul_apply, ← mul_assoc]
 exact (mul_le_mul_of_nonneg_left (he v) (by positivity)).trans
  (mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left
   (le_posPart D) (by positivity))) (hb _))
namespace Canvas
variable {C:Canvas} {ι:Type} [DecidableEq ι] {P:ι → Pencil} {a:ι → ℚ}
 {i:ι} {b:(P i).Point} {p:Pole} {m m':ℕ → ℕ} {s t:ℝ}
variable (a) in
lemma matrix_bound [(P i).IsArith] (hb:(P i).GoodPoint b C.F) (D:ℝ):
  ∃ p:Pole,p.Valid C.F∧0≤p ∧
   ∀ {m t} (_:C.Rows m t) (_:t≤D) (u:ℕ → ℕ),
    MatBound (C.scale ι) C.F p (fun n => matrix P a i b n (u n) (m n-u n)):=by
 obtain ⟨p,hv,hp,h⟩:=(P i).bound_coeff_term b (D+1+((a i)⁺ : ℚ))
 refine ⟨p,hv _,hp,?_⟩
 intro m t hm ht u
 apply Bound.of_exact
 have ht':t<D+1:=by linarith
 filter_upwards [Tendsto.eventually_le_const ht' hm] with n hn
 rintro ⟨j,k⟩
 change Exact _ _ _ _ (matrix _ _ _ _ _ _ _ j k)
 rcases matrix_entry P a i b n (u n) (m n-u n) j k with hz|he
 · rw [hz]; exact Exact.zero
 rw [he]
 refine ⟨hb.term _ _,fun v => h n.factorial v _ _ ?_⟩
 rw [(k i).2,add_right_comm,mul_add]
 apply add_le_add
 · have hj : ((u n + j.1.val : ℕ) : ℝ) + 1 ≤ m n := by
    exact_mod_cast (show u n + j.1.val + 1 ≤ m n by omega)
   rw [mul_comm]
   exact hj.trans ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp hn)
 · rw [mul_comm,degrees, ← Pencil.power_posPart]
   exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (P i).deg_pos)).trans
    ((P i).power_upper (posPart_nonneg _) _)
variable [Fintype ι]
lemma JetTest.unique (hp:p.Valid C.F) {U V}
  (h:C.JetTest P a p i b m U) (h':C.JetTest P a p i b m V):U=V:=by
 apply eq_of_in
 intro I x
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hp x
 exact (h I x hx).trans (h' I x hx).symm
lemma JetTest.jetCut (hp:p.Valid C.F) {U} (h:C.JetTest P a p i b m U):
  C.jetCut P a p i b m=U:=by
 have he : ∃ U,C.JetTest P a p i b m U:=⟨U,h⟩
 rw [Canvas.jetCut,dite_eq_left he]
 exact unique hp he.choose_spec h
lemma jetTest_kernel {d:Coords (C.scale ι)} {q:Pole} {M:Mat (C.coords P a) d}
  (hp:p.Valid C.F) (hq:q.Valid C.F) (hM:MatBound (C.scale ι) C.F (q-p) M)
  (he : ∀ᶠ n in C.u.f, ∀ z,Vanish P (degrees P a n) i b (m n) z ↔ (M n).mulVec z=0):
  C.JetTest P a p i b m (kernelSubobject (roomMap (C.coords P a) d C.F p q M)):=by
 intro I x hx
 rw [in_kernel_roomMap hp hq hM hx]
 apply eventually_congr
 filter_upwards [(pairs_tendsto (C.scale ι) I).eventually he] with r hr
 exact (hr _).symm
variable [(P i).IsArith]
lemma jetTest_jetCut (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F) (hm:C.Rows m t):
  C.JetTest P a p i b m (C.jetCut P a p i b m):=by
 obtain ⟨q,hq,-,h⟩:=matrix_bound a hb t
 let d:=C.window P a i hm
 let M:Mat (C.coords P a) d:=fun n => matrix P a i b n 0 (m n)
 have hM:MatBound (C.scale ι) C.F (p+q-p) M:=by
  rw [add_sub_cancel_left]
  exact h hm le_rfl (fun _ => 0)
 have ht:=jetTest_kernel (i:=i) (b:=b) (m:=m) hp (hp.add hq) hM
  (Eventually.of_forall fun _ _ => vanish_matrix ..)
 rwa [ht.jetCut hp]
lemma in_jetCut (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F) (hm:C.Rows m t)
  {I:Index} {x:Lists I (Box P a)} (hx:BB (C.scale ι) C.F p x):
  In (C.read P a p I x) (C.jetCut P a p i b m) ↔
   ∀ᶠ r in pairs (C.scale ι) I,Vanish P (degrees P a r.n) i b (m r.n) (delta x r):=
 jetTest_jetCut hp hb hm I x hx
lemma dirDist_jetCut (a:ι → ℚ) (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F) (D:ℝ):
  ∃ K:ℝ, ∀ {m m':ℕ → ℕ} {s t:ℝ},C.Rows m s → C.Rows m' t → t≤D →
   dirDist (C.jetCut P a p i b m) (C.jetCut P a p i b m')≤(t-s)⁺ * K:=by
 obtain ⟨q,hq,-,h⟩:=matrix_bound a hb D
 refine ⟨volume (fun j:{j // j≠i} => a j)⁺ / (C.F.degree*C.c)
  * C.F.degree*(p+q).width⁺, ?_⟩
 intro m m' s t hm hm' ht
 let d:=C.window P a i (hm'.sub hm)
 let M:Mat (C.coords P a) d:=fun n => matrix P a i b n (m n) (m' n-m n)
 have hM:MatBound (C.scale ι) C.F (p+q-p) M:=by
  rw [add_sub_cancel_left]; exact h hm' ht m
 let f:=roomMap (C.coords P a) d C.F p (p+q) M
 let U:=C.jetCut P a p i b m
 let V:=C.jetCut P a p i b m'
 have he:U⊓kernelSubobject f≤V:=by
  apply le_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩:=roomRead_surj hp x
  rw [in_inf,in_kernel_roomMap hp (hp.add hq) hM hx,
   in_jetCut hp hb hm hx,in_jetCut hp hb hm' hx]
  rintro ⟨hu,hk⟩
  exact (hu.and hk).mono fun _ ⟨h₁,h₂⟩ => vanish_extend _ _ _ _ _ h₁ h₂
 calc
  dirDist U V≤dirDist U (kernelSubobject f):=
   sub_le_sub_left (size_mono (le_inf inf_le_left he)) _
  _≤rk f:=by
   rw [dirDist_eq_size_sup_sub,sub_le_iff_le_add',size_kernel_add_rk]
   exact size_le_len _
  _≤_:=(rk_le_len_target f).trans (by erw [len_room,volume_window]; exact le_of_eq (by ring))
lemma jetCut_le (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F)
  (hm : C.Rows m s) (hm' : C.Rows m' t) (h : t ≤ s) :
  C.jetCut P a p i b m≤C.jetCut P a p i b m':=by
 obtain ⟨K,hK⟩:=dirDist_jetCut a hp hb t
 apply dirDist_eq_zero.mp
 apply le_antisymm _ (dirDist_nonneg ..)
 simpa [posPart_of_nonpos (sub_nonpos.mpr h)] using hK hm hm' le_rfl
lemma jetCut_eq (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F)
  (hm:C.Rows m t) (hm':C.Rows m' t):
  C.jetCut P a p i b m=C.jetCut P a p i b m':=
 le_antisymm (jetCut_le hp hb hm hm' le_rfl) (jetCut_le hp hb hm' hm le_rfl)
lemma continuous_jetCut (a:ι → ℚ) (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F):
  Continuous (fun t => C.jetCut P a p i b (rows t)):=by
 apply continuous_iff_continuousAt.mpr
 intro t
 obtain ⟨K,hK⟩:=dirDist_jetCut a hp hb (t⁺+1)
 have hc:Tendsto (fun s => (t⁺-s⁺)⁺ * K+(s⁺-t⁺)⁺ * K) (𝓝 t) (𝓝 0):=by
  have h:Continuous (fun s => (t⁺-s⁺)⁺ * K+(s⁺-t⁺)⁺ * K):=by
   simp_rw [posPart_def]; fun_prop
  simpa using h.tendsto t
 apply tendsto_iff_dist_tendsto_zero.mpr
 apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hc
 have ht:t⁺ < t⁺+1:=by simp
 have hp':Continuous (fun s:ℝ => s⁺):=continuous_id.max continuous_const
 filter_upwards [(hp'.tendsto t).eventually_le_const ht] with s hs
 rw [dist_eq_dirDist_add]
 exact add_le_add (hK (.rows _ _) (.rows _ _) ht.le) (hK (.rows _ _) (.rows _ _) hs)
lemma jetCut_zero (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F):
  C.jetCut P a p i b (rows 0)=⊤:=by
 apply top_unique
 apply le_of_in
 intro I x _
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hp x
 rw [in_jetCut hp hb (.rows _ _) hx]
 exact Eventually.of_forall fun _ => by rw [rows_of_nonpos le_rfl]; exact vanish_zero
end CurveBSD.BSD.P2.Canvas
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology
namespace Canvas
variable {C:Canvas} {ι:Type} {P:ι → Pencil} {a:ι → ℚ}
 {i:ι} {b:(P i).Point} {p:Pole}
lemma vanish_many {d:ι → ℕ} {z:Frame P d → Qbar}
  {s:Finset (P i).Point} {m:(P i).Point → ℕ}
  (hv : ∀ b∈s,Vanish P d i b (m b) z)
  (h:d i*(P i).deg < ∑ b∈s,m b):
  z=0:=by
 classical
 funext y
 change z y=0
 let x:=(P i).inflate (d i) (fun k => z (Function.update y i k))
 by_contra hy
 have hn:x≠0:=by
  intro hn
  apply hy
  have:x (y i).1=z y:=by rw [Pencil.inflate_hMon,Function.update_eq_self]
  rw [← this,hn]; rfl
 obtain ⟨D,hD,hs⟩:=(P i).good.divisor _ _ ((P i).pure_inflate _ _) hn
 rw [← hs] at h
 refine (not_le.mpr h) (le_trans (b := ∑ b∈s,D b) (Finset.sum_le_sum ?_) ?_)
 · intro b hb
   have:(m b:ℕ∞)≤((P i).expansion b x).order:=
    (Pencil.taylor_mulVec_eq_zero_iff ..).mp (hv b hb y)
   rwa [hD,Nat.cast_le] at this
 · calc
    ∑ b∈s,D b ≤ ∑ b∈s∪D.support,D b:=
     Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _=_:=(Finset.sum_subset Finset.subset_union_right
     (fun b _ hb => Finsupp.notMem_support_iff.mp hb)).symm
lemma rows_many {s:Finset (P i).Point} {r:(P i).Point → ℝ}
  (hs:s.Nonempty) (h:(a i:ℝ) ≤ ∑ b∈s,r b) (n:ℕ):
  degrees P a n i*(P i).deg < ∑ b∈s,(rows (r b) n+1):=by
 by_cases ha:0≤a i
 · have hh:(degrees P a n i:ℝ)*(P i).deg≤(a i:ℝ)*n.factorial:=
    (P i).power_upper ha _
   have hh':=hh.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
   rw [mul_comm _ (n.factorial:ℝ),Finset.mul_sum] at hh'
   have:(degrees P a n i:ℝ)*(P i).deg < ∑ b∈s,((rows (r b) n:ℝ)+1):=
    hh'.trans_lt (Finset.sum_lt_sum_of_nonempty hs (fun _ _ => Nat.lt_floor_add_one _))
   exact_mod_cast this
 · rw [degrees, ← Pencil.power_posPart,posPart_of_nonpos (le_of_not_ge ha)]
   simpa [Pencil.power] using (Finset.sum_pos
    (fun b (_:b∈s) => Nat.zero_lt_succ (rows (r b) n)) hs)
lemma Rows.add_one {m t} (h:C.Rows m t):C.Rows (fun n => m n+1) t:=by
 unfold Rows at *
 simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
  h.add (C.u.tendsto_factorial_real.const_div_atTop 1)
variable [Fintype ι] [DecidableEq ι]
lemma eq_bot_of_nonpos {U:Subobject (C.obj P a p)} (ha:a i≤0):U=⊥:=by
 have hv:volume a⁺ = 0:=by
  rw [volume_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
   (by change (((a i)⁺ : ℚ):ℝ)=0; rw [posPart_of_nonpos ha,Rat.cast_zero])
 rw [← size_eq_zero]
 refine le_antisymm ((size_le_len U).trans ?_) (size_nonneg _)
 rw [len_obj,hv,zero_div,zero_mul]
variable [(P i).IsArith]
lemma iInf_jetCut_eq_bot {s:Finset (P i).Point} {r:(P i).Point → ℝ}
  (hp:p.Valid C.F) (hb : ∀ b∈s,(P i).GoodPoint b C.F)
  (h:(a i:ℝ) ≤ ∑ b∈s,r b):
  (⨅ b∈s,C.jetCut P a p i b (rows (r b)))=⊥:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [Finset.sum_empty] at h
   exact eq_bot_of_nonpos (i:=i) (by exact_mod_cast h)
 apply bot_unique
 apply le_of_in
 intro I x hx
 obtain ⟨x,hx',rfl⟩:=roomRead_surj hp x
 rw [in_bot,roomRead_eq_zero hp hx',cost_zero_iff_delta]
 have hv : ∀ b∈s, ∀ᶠ z:Pair I in pairs (C.scale ι) I,
   Vanish P (degrees P a z.n) i b (rows (r b) z.n+1) (delta x z):=by
  intro b hb'
  have hm:=Rows.rows C (r b)
  refine (in_jetCut hp (hb b hb') hm.add_one hx').mp ?_
  rw [jetCut_eq hp (hb b hb') hm.add_one hm]
  exact hx.mono (iInf₂_le b hb')
 filter_upwards [(eventually_all_finset _).mpr hv] with z hz
 exact vanish_many hz (rows_many hs h _)
lemma jetCut_end (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F):
  C.jetCut P a p i b (rows (a i))=⊥:=by
 simpa using iInf_jetCut_eq_bot (s:={b}) (a:=a) (r:=fun _ => (a i:ℝ))
  hp (by simpa) (by simp)
lemma jetScore_level (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F) (t:ℝ):
  (C.jetScore P a p i b).level t=C.jetCut P a p i b (rows t):=by
 have hr:Regular (fun t => C.jetCut P a p i b (rows t)):=
  .of_continuous
   (fun _ _ h => jetCut_le hp hb (.rows ..) (.rows ..) (posPart_mono h))
   (continuous_jetCut a hp hb) (jetCut_zero hp hb) (jetCut_end hp hb)
 rw [jetScore,hr.level]
lemma in_jetScore (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F)
  {I:Index} {x:Lists I (Box P a)} (hx:BB (C.scale ι) C.F p x) (t:ℝ):
  In (C.read P a p I x) ((C.jetScore P a p i b).level t) ↔
   ∀ᶠ r in pairs (C.scale ι) I,
    Vanish P (degrees P a r.n) i b (rows t r.n) (delta x r):=by
 rw [jetScore_level hp hb,in_jetCut hp hb (.rows ..) hx]
lemma jetScore_zero (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F):
  (C.jetScore P a p i b).level 0=⊤:=by
 rw [jetScore_level hp hb,jetCut_zero hp hb]
lemma jetScore_end (hp:p.Valid C.F) (hb:(P i).GoodPoint b C.F):
  (C.jetScore P a p i b).level (a i)=⊥:=by
 rw [jetScore_level hp hb,jetCut_end hp hb]
lemma iInf_jetScore_eq_bot {s:Finset (P i).Point} {r:(P i).Point → ℝ}
  (hp:p.Valid C.F) (hb : ∀ b∈s,(P i).GoodPoint b C.F)
  (h:(a i:ℝ) ≤ ∑ b∈s,r b):
  (⨅ b∈s,(C.jetScore P a p i b).level (r b))=⊥:=by
 rw [← iInf_jetCut_eq_bot hp hb h]
 exact iInf_congr (fun b => iInf_congr fun h => jetScore_level hp (hb b h) _)
end CurveBSD.BSD.P2.Canvas
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
lemma World.isMap (w:World σ F) {X:CountCat σ}:
  Score.IsMap (fmap w.inc (X:=X)):=
 .of_continuous (fun _ _ ↦ fmap_mono _) w.lenPres.isometry_fmap.continuous (fmap_bot _) (fmap_top _)
structure Problem (ι:Type) where
 P:ι → Pencil
 a:ι → ℚ
 u:Factorial
 W:ℝ
 a_pos (i):0<a i
 W_pos:0<W
variable {ι:Type} [Fintype ι]
namespace Problem
variable (p:Problem ι)
lemma vol_pos:0<Canvas.volume p.a:=Canvas.volume_pos p.a_pos
abbrev canvas (F:Level):Canvas:=⟨p.u,F,Canvas.volume p.a,p.vol_pos⟩
abbrev scale (F:Level):Scale:=(p.canvas F).scale ι
end Problem
structure Register (p:Problem ι) where
 F:Level
 world:World (p.scale F) F
 [good:world.Good]
namespace Register
noncomputable instance projection1982L66p1:BsdAux.TypeOf (@good) := @good
variable {p:Problem ι} (r:Register p)
abbrev canvas:=p.canvas r.F
abbrev scale:=p.scale r.F
variable [DecidableEq ι]
abbrev coords:Coords r.scale:=r.canvas.coords p.P p.a
lemma cap_coords:cap r.F r.coords=1:=by
 have h:p.a⁺ = p.a:=posPart_of_nonneg (show 0≤p.a from fun i ↦ (p.a_pos i).le)
 rw [cap,coords,Canvas.volume_coords,h]
 change Canvas.volume p.a/(r.F.degree*Canvas.volume p.a)*_=_
 rw [mul_comm (r.F.degree:ℝ), ← div_div,div_self p.vol_pos.ne',
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.F.degree_pos.ne')]
abbrev L:=Subobject (r.world.tape r.coords p.W)
def cut:Pole → r.L:=r.world.cut r.coords p.W
def loc:LocTests r.L:=r.world.loc r.coords p.W
def jet (i) (x:(p.P i).Point):Score r.L:=
 (r.canvas.jetScore p.P p.a (p.W•Pole.H) i x).map _ r.world.isMap
def table:Table p.P r.L:=⟨r.cut,fun i x ↦ (r.jet i x).level⟩
def depth (d:Pole):Score r.L:=
 regularize (fun t ↦ r.cut (t⁺ • d))
def slice (A d:Pole):Score (Set.Iic (r.cut A)):=
 regularize (fun t ↦ Score.restrictMap (r.cut A) (r.cut (A+t⁺ • d)))
def score (A:Pole):Marker p.P → Score (Set.Iic (r.cut A))
 | .jet i x => (r.jet i x).restrict _
 | .pin d => if d.IsPin∧0<d then r.slice A d else 0
lemma cut_zero:r.cut 0=⊤:=r.world.cut_zero ..
lemma size_top:size (⊤:r.L)=p.W:=by
 rw [SharedCat.size_top,World.len_tape,r.cap_coords,one_mul,posPart_of_nonneg p.W_pos.le]
variable {A B d:Pole}
lemma size_cut (h:0≤A) (hl:A.AtLevel r.F):
  size (r.cut A)=(p.W-A.width)⁺ := by
 rw [cut,World.size_cut _ _ _ h hl,r.cap_coords,one_mul]
lemma comp_cut (h:0≤A) (hl:A.AtLevel r.F):IsComplemented (r.cut A):=
 r.world.comp_cut _ _ h hl
lemma cut_bot (h:0≤A) (hl:A.AtLevel r.F) (hw:p.W≤A.width):r.cut A=⊥:=
 r.world.cut_bot _ h hl hw
lemma cut_sup (h:0≤A) (hl:A.AtLevel r.F) (k:0≤B) (kl:B.AtLevel r.F):
  r.cut (A⊔B)=r.cut A⊓r.cut B:=
 r.world.cut_sup _ p.W_pos.le h hl k kl
lemma cut_anti (h:0≤A) (hl:A.AtLevel r.F) (kl:B.AtLevel r.F) (hab:A≤B):
  r.cut B≤r.cut A:=
 r.world.cut_anti _ p.W_pos.le h hl kl hab
lemma jet_level (i x t):
  (r.jet i x).level t=((r.canvas.jetScore p.P p.a (p.W•Pole.H) i x).level t).fmap
   r.world.inc:=
 Score.level_map ..
lemma jet_split (i x):(r.jet i x).Split:=by
 intro t; rw [jet_level]; exact r.world.comp_fmap _
section
variable {i:ι} [(p.P i).IsArith] {x:(p.P i).Point}
variable (hx:(p.P i).GoodPoint x r.F)
include hx
lemma jet_start:(r.jet i x).level 0=⊤:=by
 rw [jet_level,Canvas.jetScore_zero (valH _) hx,fmap_top]
lemma jet_end:(r.jet i x).level (p.a i)=⊥:=by
 rw [jet_level,Canvas.jetScore_end (valH _) hx,fmap_bot]
lemma jet_nonneg:0≤r.jet i x:=(Score.const_le_iff _).mpr (r.jet_start hx)
lemma jet_le:r.jet i x≤Score.const (p.a i):=
 (Score.le_const_iff _).mpr <| bot_unique <|
  ((r.jet i x).strict_le_level _).trans (r.jet_end hx).le
end
section
variable (ha:0≤A) (hl:A.AtLevel r.F) (hd:0<d) (hk:d.AtLevel r.F)
include ha hl hd hk
lemma ray_anti:Antitone (fun t:ℝ ↦ r.cut (A+t⁺ • d)):=
 fun _ _ h ↦ r.cut_anti (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
  (hl.add (hk.smul _)) (hl.add (hk.smul _))
  (by gcongr; exact posPart_mono h)
lemma ray_cts:Continuous (fun t:ℝ ↦ r.cut (A+t⁺ • d)):=by
 apply continuous_antitone (r.ray_anti ha hl hd hk)
 simp_rw [r.size_cut (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
  (hl.add (hk.smul _)),Pole.width_add,Pole.width_smul,posPart_def]
 fun_prop
lemma ray_end:r.cut (A+(p.W/d.width)⁺ • d)=⊥:=by
 apply r.cut_bot (add_nonneg ha (smul_nonneg (posPart_nonneg _) hd.le))
  (hl.add (hk.smul _))
 rw [Pole.width_add,Pole.width_smul]
 exact le_add_of_nonneg_of_le (Pole.width_nonneg ha)
  ((div_le_iff₀ (Pole.width_pos hd)).mp (le_posPart _))
omit ha hl in
lemma depth_level (t):(r.depth d).level t=r.cut (t⁺ • d):=by
 have h:Regular (fun t:ℝ ↦ r.cut (0+t⁺ • d)):=
  .of_continuous (r.ray_anti le_rfl (.zero _) hd hk) (r.ray_cts le_rfl (.zero _) hd hk)
   (l:=0) (by simp [r.cut_zero]) (r.ray_end le_rfl (.zero _) hd hk)
 simp only [zero_add] at h
 rw [depth,h.level]
lemma slice_level (t):
  ((r.slice A d).level t:r.L)=r.cut (A+t⁺ • d):=by
 let g (t:ℝ):=Score.restrictMap (r.cut A) (r.cut (A+t⁺ • d))
 have hg (t):(g t:r.L)=r.cut (A+t⁺ • d):=
  inf_eq_left.mpr (r.cut_anti ha hl (hl.add (hk.smul _))
   (le_add_of_nonneg_right (smul_nonneg (posPart_nonneg _) hd.le)))
 have h:Regular g:=by
  refine .of_continuous (l:=0) (u:=p.W/d.width) ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · intro x y h
    show (g y:r.L)≤g x
    rw [hg,hg]
    exact r.ray_anti ha hl hd hk h
  · apply continuous_induced_rng.mpr
    simpa only [Function.comp_def,hg] using r.ray_cts ha hl hd hk
  · simp [hg]
  · exact (hg _).trans (r.ray_end ha hl hd hk)
 change ((regularize g).level t:r.L)=_
 rw [h.level,hg]
omit ha hl
lemma depth_split:(r.depth d).Split:=by
 intro t
 rw [r.depth_level hd hk]
 exact r.comp_cut (smul_nonneg (posPart_nonneg _) hd.le) (hk.smul _)
lemma depth_nonneg:0≤r.depth d:=by
 apply (Score.const_le_iff _).mpr
 simp [r.depth_level hd hk,r.cut_zero]
lemma depth_le:r.depth d≤Score.const (p.W/d.width):=by
 apply (Score.le_const_iff _).mpr
 apply bot_unique
 apply le_trans ((r.depth d).strict_le_level _)
 rw [r.depth_level hd hk]
 simpa using (r.ray_end le_rfl (.zero _) hd hk).le
end
lemma score_level (ha:0≤A) (hl:A.AtLevel r.F) {m:Marker p.P} (hm:m.AtLevel r.F) (t):
  ((r.score A m).level t:r.L)=r.table.raw A m t:=by
 cases m with
 | jet => rfl
 | pin d =>
   rw [score,Table.raw]
   split_ifs with h ht
   · exact r.slice_level ha hl h.2 (hm h) _
   · simp [ht,table]
   · simp [ht]
def Native (f:Score r.L):=
 ∃ g,Score.map g _ r.world.isMap=f
namespace Native
variable {r} {f g:Score r.L}
lemma split (hf:r.Native f):f.Split:=by
 obtain ⟨f,rfl⟩:=hf
 intro a; exact r.world.comp_fmap _
lemma eval {M:Type*} (x:M → Score r.L) (hx : ∀ i,r.Native (x i)) (e:Term M):
  r.Native (e.eval x):=by
 choose y hy using hx
 refine ⟨e.eval y, ?_⟩
 rw [e.map_eval _ _ _ (fmap_inf _) (fmap_sup _),funext hy]
end Native
end Register
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig} {σ:Scale}
abbrev HeightSystem.site (S:HeightSystem P G):Option P → Raw G:=
 Option.rec S.gen S.loc
instance (priority:=low) geo_select
  {I:Type} {X:Raw G} {Y:I → Raw G} [X.Geo] [∀ i,(Y i).Geo] (j:Option I):
  (Option.rec (motive:=fun _ => Raw G) X Y j).Geo:=by
 cases j with
 | none => exact inferInstanceAs X.Geo
 | some i => exact inferInstanceAs (Y i).Geo
instance HeightSystem.geo_site (S:HeightSystem P G) (j:Option P):(S.site j).Geo:=by
 cases j <;> dsimp only [HeightSystem.site] <;> infer_instance
structure Assignment (G:Rig) (σ:Scale) where
 F:Label σ ⥤ G.Ob
 [braided:F.Braided]
 count (A:Label σ):cnt (F.obj A)=1
namespace Assignment
noncomputable instance projection2196L61p1:BsdAux.TypeOf (@braided) := @braided
@[simp] theorem rewrite2196L62p1:BsdAux.TypeOf (@count) := @count
variable (B:Assignment G σ)
open Functor.Monoidal
abbrev point (X:Raw G) (A:Label σ):=X.pt (B.F.obj A)
def dev (X:Raw G):Device.{0,0,0} (Label σ):=
 X.toDevice.pull B.F
variable {X:Raw G} {A C D:Label σ}
def act (e:A ≅ C) (x:B.point X A):B.point X C:=(Device.act _ (B.F.mapIso e) x)
def ten (x:B.point X A) (y:B.point X C):B.point X (A ⊗ C):=
 (Device.act _ (μIso B.F A C) (((Device.ten _ x y))))
def emits (x:B.point X A) (f:Label.Map A C) (y:B.point X C):Prop:=
 B.act (Label.S f) (B.ten x y)=B.ten x y
end Assignment
structure Assigned (P:Places) (G:Rig) (σ:Scale) extends HSystem P G,Assignment G σ
namespace Assigned
variable (B:Assigned P G σ)
abbrev st (j:Option P) (A:Label σ):=(B.site j).pt (B.F.obj A)
def optimum (s:Finset P) {A:Label σ} (z : ∀ j,B.st j A):B.st none A:=
 prox (expense P.weight (B.solar _) B.h s (fun v => z (some v)) (z none))
end Assigned
structure Burner (P:Places) (G:Rig) (σ:Scale) (S:Set ℝ) extends Assigned P G σ where
 c (j:Option P) (t:ℝ) (A:Label σ):toAssigned.st j A
 c_zero (j A):c j 0 A=0
 coil (j):Device.Coil (X:=toAssignment.dev (toSystem.site j)) S (c j)
 ray_c (j A):Ray (fun t => c j t A) (√A.rate)
 centered_c (j) {t} (ht:t∈S) (A):Centered (c j t A)
 h_c {t} (ht:t∈S) (A):h (c none t A)=0
 R_c (v t A):R v (c none t A)=c (some v) t A
abbrev PRE (P:Places) (G:Rig) (σ:Scale):=
 Burner P G σ (Set.Ici 0)
structure Anchored (P:Places) (G:Rig) (σ:Scale) extends Burner P G σ Set.univ where
 spin (j:Option P) (A:Label σ):Splitter (toAssigned.st j A)
 spin_zero (j A t):(spin j A).shift t 0=c j t A
structure Bouquet (B:Anchored P G σ) where
 set (j:Option P) (A:Label σ):Set (B.st j A)
 closed (j A):IsClosed (set j A)
 centered {j A} {x}:x∈set j A → Centered x
 anchor (j t A):B.c j t A∈set j A
 mix {j A} (t) {x y}:x∈set j A → y∈set j A → mix t x y∈set j A
 act {j A C} (e:A ≅ C) {x}:x∈set j A → B.act e x∈set j C
 ten {j A C} {x y}:
  x∈set j A → y∈set j C → B.ten x y∈set j (A ⊗ C)
 scale {A} (t) {x}:x∈set none A → scale t x∈set none A
 spec (v) {A} {x}:x∈set none A → B.R v x∈set (some v) A
 swap {j A C} {x}:
  x∈set j (A ⊗ C) →
  B.act (flipSnd A C) (B.ten x x)=B.ten x x →
  ∃ a∈set j A, ∃ b∈set j C,x=B.ten a b
 opt (s) {A} {z}:
  (∀ j,z j∈set j A) → B.optimum s z∈set none A
 opt_split (s) {A C} {z w}:
  (∀ j,z j∈set j A) → (∀ j,w j∈set j C) →
  B.optimum s (fun j => B.ten (z j) (w j))=B.ten (B.optimum s z) (B.optimum s w)
namespace Assignment
variable (B:Assignment G σ) {X:Raw G} {A C D E:Label σ}
open Functor.Monoidal
lemma dev_act (e:A ≅ C) (x:B.point X A):
  (B.dev X).act e x=B.act e x:=rfl
lemma dev_ten (x:B.point X A) (y:B.point X C):
  (B.dev X).ten x y=B.ten x y:=rfl
@[simp] theorem dist_act (e:A ≅ C) (x y:B.point X A):
  dist (B.act e x) (B.act e y)=dist x y:=Device.dist_act ..
lemma dist_ten (x x':B.point X A) (y y':B.point X C):
  dist (B.ten x y) (B.ten x' y')=dist ((Device.ten _ x y)) ((Device.ten _ x' y')):=Device.dist_act ..
@[simp] theorem dist_ten_left (x:B.point X A) (y y':B.point X C):
  dist (B.ten x y) (B.ten x y')=dist y y':=(B.dev X).dist_ten_left ..
@[simp] theorem dist_ten_right (x x':B.point X A) (y:B.point X C):
  dist (B.ten x y) (B.ten x' y)=dist x x':=(B.dev X).dist_ten_right ..
@[simp] theorem act_refl (x:B.point X A):B.act (Iso.refl _) x=x:=
 (B.dev X).act_refl x
@[simp] theorem act_trans (e:A ≅ C) (f:C ≅ D) (x:B.point X A):
  B.act (e ≪≫ f) x=B.act f (B.act e x):=(B.dev X).act_trans _ _ x
@[simp] theorem act_symm_act (e:A ≅ C) (x:B.point X A):
  B.act e.symm (B.act e x)=x:=by rw [← act_trans]; simp
@[simp] theorem act_act_symm (e:A ≅ C) (x:B.point X C):
  B.act e (B.act e.symm x)=x:=B.act_symm_act e.symm x
@[simp] theorem act_inj (e:A ≅ C) (x y:B.point X A):
  B.act e x=B.act e y ↔ x=y:=Device.act_inj ..
@[simp] theorem act_tensor (e:A ≅ C) (f:D ≅ E) (x:B.point X A) (y:B.point X D):
  B.act (e ⊗ᵢ f) (B.ten x y)=B.ten (B.act e x) (B.act f y):=
 (B.dev X).act_tensor _ _ x y
@[simp] theorem act_assoc (x:B.point X A) (y:B.point X C) (z:B.point X D):
  B.act (α_ A C D) (B.ten (B.ten x y) z)=B.ten x (B.ten y z):=
 (B.dev X).act_assoc x y z
@[simp] theorem act_braid (x:B.point X A) (y:B.point X C):
  B.act (β_ A C) (B.ten x y)=B.ten y x:=(B.dev X).act_braid x y
@[simp] theorem act_zero (e:A ≅ C):
  B.act e (0:B.point X A)=0:=X.act_zero _
@[simp] theorem ten_zero_zero (A C:Label σ):
  B.ten (0:B.point X A) (0:B.point X C)=0:=by simp [ten]
lemma continuous_act (e:A ≅ C):Continuous (B.act (X:=X) e):=
 Device.continuous_act ..
lemma continuous_ten (A C:Label σ):
  Continuous (fun p:B.point X A×B.point X C => B.ten p.1 p.2):=by
 exact (B.dev X).continuous_ten A C
section
variable [X.Geo]
lemma act_mix (e:A ≅ C) (s:ℝ) (x y:B.point X A):
  B.act e (mix s x y)=mix s (B.act e x) (B.act e y):=Raw.act_mix ..
lemma ten_mix (s:ℝ) (x x':B.point X A) (y y':B.point X C):
  B.ten (mix s x x') (mix s y y')=mix s (B.ten x y) (B.ten x' y'):=by
 rw [ten,Raw.ten_mix,Raw.act_mix]; rfl
variable [X.Conical]
lemma act_scale (e:A ≅ C) (s:ℝ) (x:B.point X A):
  B.act e (scale s x)=scale s (B.act e x):=Raw.act_scale ..
lemma ten_scale (s:ℝ) (x:B.point X A) (y:B.point X C):
  B.ten (scale s x) (scale s y)=scale s (B.ten x y):=by
 rw [ten,Raw.ten_scale,Raw.act_scale]; rfl
end
variable (S:HeightSystem P G)
@[simp] theorem R_label_act (v:P) (e:A ≅ C) (x:B.point S.gen A):
  S.R v (B.act e x)=B.act e (S.R v x):=S.R_act ..
@[simp] theorem R_label_ten (v:P) (x:B.point S.gen A) (y:B.point S.gen C):
  S.R v (B.ten x y)=B.ten (S.R v x) (S.R v y):=by
 rw [ten,S.R_act,S.R_ten]; rfl
variable (T:HSystem P G)
@[simp] theorem h_label_act (e:A ≅ C) (x:B.point T.gen A):
  T.h (B.act e x)=T.h x:=T.h_act ..
@[simp] theorem h_label_ten (x:B.point T.gen A) (y:B.point T.gen C):
  T.h (B.ten x y)=T.h x+T.h y:=by rw [ten,T.h_act,T.h_ten]
end Assignment
namespace Burner
variable {S:Set ℝ} (B:Burner P G σ S) (j:Option P) {A C:Label σ}
@[simp] theorem rewrite2196L252p1:BsdAux.TypeOf (@c_zero) := @c_zero
@[simp] theorem rewrite2196L252p2:BsdAux.TypeOf (@R_c) := @R_c
lemma act_c {t:ℝ} (ht:t∈S) (e:A ≅ C):
  B.act e (B.c j t A)=B.c j t C:=((B.coil j).coherent t ht).act e
lemma ten_c {t:ℝ} (ht:t∈S) (A C:Label σ):
  B.ten (B.c j t A) (B.c j t C)=B.c j t (A ⊗ C):=
 (((B.coil j).coherent t ht).tensor A C).symm
lemma norm_c {t:ℝ} (ht:0≤t) (A:Label σ):
  dist 0 (B.c j t A)=t * √A.rate:=by
 simpa [abs_of_nonneg ht] using B.ray_c j A le_rfl ht
def hot (A:Label σ):Direction (B.st j A):=
 (B.ray_c j A).dir
@[simp] theorem hot_speed (A:Label σ):(B.hot j A).speed = √A.rate:=
 (B.ray_c j A).dir_speed
lemma hot_flow {t:ℝ} (ht:0≤t) (A:Label σ):
  (B.hot j A).flow 0 t=B.c j t A:=by
 simpa [hot] using (B.ray_c j A).dir_flow ht
lemma c_eq_scale {t:ℝ} (ht:0≤t) (A:Label σ):
  B.c none t A=scale t (B.c none 1 A):=
 (B.ray_c none A).eq_scale (B.c_zero ..) ht
end Burner
namespace Anchored
variable (B:Anchored P G σ) (j:Option P) (A:Label σ)
@[simp] theorem rewrite2196L289p1:BsdAux.TypeOf (@spin_zero) := @spin_zero
@[simp] theorem spin_dir:
  (B.spin j A).dir=B.hot j A:=
 Direction.ext _ _ 0 (fun _ ht => by rw [Splitter.dir_flow _ _ ht,spin_zero,B.hot_flow _ ht])
@[simp] theorem spin_speed:
  (B.spin j A).speed = √A.rate:=by
 rw [← Splitter.dir_speed,spin_dir,Burner.hot_speed]
lemma hot_eq_spin (x:B.st j A) {t:ℝ} (ht:0≤t):
  (B.hot j A).flow x t=(B.spin j A).shift t x:=by
 rw [← spin_dir,Splitter.dir_flow _ _ ht]
lemma dist_c (s t:ℝ):
  dist (B.c j s A) (B.c j t A) = |s-t| * √A.rate:=by
 simp only [← spin_zero,Splitter.line,spin_speed]
@[simp] theorem spin_c (s t:ℝ):
  (B.spin j A).shift s (B.c j t A)=B.c j (s+t) A:=by
 rw [← spin_zero, ← Splitter.shift_add,spin_zero]
end Anchored
lemma Bouquet.zero {B:Anchored P G σ} (Q:Bouquet B) (j A):
  0∈Q.set j A:=by simpa using Q.anchor j 0 A
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
variable {P:Places} {G H K:Rig} {σ:Scale}
variable {A B:Label σ} {j:Option P}
variable {X:Anchored P G σ} {Y:Anchored P H σ} {Z:Anchored P K σ}
structure Step (X:Anchored P G σ) (Y:Anchored P H σ) where
 map (j:Option P) {A:Label σ}:X.st j A → Y.st j A
 centered {j:Option P} {A:Label σ} {x:X.st j A}:
  Centered x → Centered (map j x)
 dist_map {j:Option P} {A:Label σ} {x y:X.st j A}:
  Centered x → Centered y → dist (map j x) (map j y)=dist x y
 map_c (j t A):map j (X.c j t A)=Y.c j t A
 map_act {j:Option P} {A B:Label σ} (e:A ≅ B) {x:X.st j A}:
  Centered x → map j (X.act e x)=Y.act e (map j x)
 map_ten {j:Option P} {A B:Label σ} {x:X.st j A} {y:X.st j B}:
  Centered x → Centered y → map j (X.ten x y)=Y.ten (map j x) (map j y)
 map_R (v) {A:Label σ} {x:X.st none A}:
  Centered x → map (some v) (X.R v x)=Y.R v (map none x)
 h_le {A:Label σ} {x:X.st none A}:Centered x → Y.h (map none x)≤X.h x
section
variable {F:Assignment G σ} {U:Raw G}
variable {x:F.point U A} {y:F.point U B}
lemma Centered.as_act (hx:Centered x) (e:A ≅ B):Centered (F.act e x):=
 hx.act _
lemma Centered.as_ten [U.Geo] (hx:Centered x) (hy:Centered y):
  Centered (F.ten x y):=(hx.ten hy).act _
end
namespace Step
@[simp] theorem rewrite2232L58p1:BsdAux.TypeOf (@map_c) := @map_c
variable (f:Step X Y)
@[simp] lemma map_zero (j:Option P) (A:Label σ):
  f.map j (0:X.st j A)=0:=by
 simpa using f.map_c j 0 A
lemma map_inj {x y:X.st j A} (hx:Centered x) (hy:Centered y):
  f.map j x=f.map j y ↔ x=y:=by
 rw [← dist_eq_zero,f.dist_map hx hy,dist_eq_zero]
lemma norm_map {x:X.st j A} (hx:Centered x):
  dist 0 (f.map j x)=dist 0 x:=by
 rw [← f.map_zero,f.dist_map centered_zero hx]
lemma pair_map {x y:X.st j A} (hx:Centered x) (hy:Centered y):
  pair (f.map j x) (f.map j y)=pair x y:=by
 rw [pair,f.dist_map hx hy,f.norm_map hx,f.norm_map hy]
 rfl
lemma emits {x:X.st j A} {y:X.st j B} (hx:Centered x) (hy:Centered y)
  (u:Label.Map A B):
  Y.emits (f.map j x) u (f.map j y) ↔ X.emits x u y:=by
 unfold Assignment.emits
 rw [← f.map_ten hx hy, ← f.map_act _ (hx.as_ten hy)]
 exact f.map_inj ((hx.as_ten hy).as_act _) (hx.as_ten hy)
lemma map_mix (t:ℝ) {x y:X.st j A} (hx:Centered x) (hy:Centered y):
  f.map j (mix t x y)=mix t (f.map j x) (f.map j y):=by
 rw [← mix_clip _ (f.map j x)]
 apply IsMix.eq_mix _ (clip_mem _)
 have h:=hx.mix hy t
 rw [IsMix,f.dist_map hx h,f.dist_map h hy,f.dist_map hx hy]
 exact isMix_mix_clip ..
lemma map_scale (t:ℝ) {x:X.st none A} (hx:Centered x):
  f.map none (scale t x)=scale t (f.map none x):=by
 rcases le_total t 0 with ht | ht
 · rw [scale_nonpos ht,scale_nonpos ht,f.map_zero]
 apply dist_eq_zero.mp
 apply sq_eq_zero_iff.mp
 have h:=hx.scale t
 rw [dist_sq_pair,pair_scale_right ht,f.pair_map h hx,
  pair_scale_left ht,pair_self,f.norm_map h,dist_zero_scale ht,
  dist_zero_scale ht,f.norm_map hx]
 ring
lemma J_map (v:P) {x:X.st none A} {z:X.st (some v) A}
  (hx:Centered x) (hz:Centered z):
  (Y.solar _ v).J (f.map none x) (f.map (some v) z)=(X.solar _ v).J x z:=by
 have e (t:ℝ):
   pair (Y.solar _ v (scale t (f.map none x))) (f.map (some v) z) =
    pair (X.solar _ v (scale t x)) z:=by
  rw [← f.map_scale t hx,HeightSystem.solar_apply, ← f.map_R v (hx.scale t)]
  exact f.pair_map ((X.centered_R ..).mpr (hx.scale t)) hz
 apply le_antisymm
 · apply Solar.J_le _ _ _ (dist 0 z^2/2)
   intro t ht
   rw [e]
   exact Solar.pair_le_J _ ht ..
 · apply Solar.le_J _ _ _ 0
   intro t ht
   rw [e,add_zero]
   exact Solar.J_le_pair _ ht ..
def id (X:Anchored P G σ):Step X X where
 map _ {_} x:=x
 centered hx:=hx
 dist_map _ _:=rfl
 map_c _ _ _:=rfl
 map_act _:=fun _ => rfl
 map_ten _ _:=rfl
 map_R _:=fun _ => rfl
 h_le _:=le_refl _
def trans (g:Step Y Z):Step X Z where
 map j {_} x:=g.map j (f.map j x)
 centered hx:=g.centered (f.centered hx)
 dist_map hx hy:=(g.dist_map (f.centered hx) (f.centered hy)).trans (f.dist_map hx hy)
 map_c j t A:=by simp
 map_act e:=fun hx => by rw [f.map_act e hx,g.map_act e (f.centered hx)]
 map_ten hx hy:=by rw [f.map_ten hx hy,g.map_ten (f.centered hx) (f.centered hy)]
 map_R v:=fun hx => by rw [f.map_R v hx,g.map_R v (f.centered hx)]
 h_le hx:=(g.h_le (f.centered hx)).trans (f.h_le hx)
end Step
namespace Sat
def spend (X:Anchored P G σ) (s:Finset P) {A:Label σ}
  (z : ∀ j,X.st j A):X.st none A → WithTop ℝ:=
 expense P.weight (X.solar _) X.h s (fun v => z (some v)) (z none)
def phi (X:Anchored P G σ) (s:Finset P) {A:Label σ}
  (z : ∀ j,X.st j A):X.st none A → WithTop ℝ:=
 objective (spend X s z)
end Sat
namespace Step
open Sat
variable (f:Step X Y)
lemma spend_le (s:Finset P) {z : ∀ j,X.st j A} (hz : ∀ j,Centered (z j))
  {x:X.st none A} (hx:Centered x):
  spend Y s (fun j => f.map j (z j)) (f.map none x) ≤ spend X s z x := by
 simp only [spend,expense,aug,Jsum,f.pair_map hx (hz none),
  fun v => f.J_map v hx (hz _)]
 exact add_le_add (add_le_add (f.h_le hx) le_rfl) le_rfl
lemma phi_le (s:Finset P) {z : ∀ j,X.st j A} (hz : ∀ j,Centered (z j))
  {x:X.st none A} (hx:Centered x):
  phi Y s (fun j => f.map j (z j)) (f.map none x)≤phi X s z x:=by
 unfold phi objective
 rw [f.norm_map hx]
 exact add_le_add (f.spend_le s hz hx) le_rfl
end Step
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig} {σ:Scale} {A C D:Label σ}
namespace Assignment
variable (B:Assignment G σ) {X:Raw G} [X.Geo]
omit [X.Geo] in
@[simp] theorem centered_act (e:A ≅ C) (x:B.point X A):
  Centered (B.act e x) ↔ Centered x:=by simp [act]
lemma dist_ten_of_centered {x x':B.point X A}
  (hx:Centered x) (hx':Centered x') (y y':B.point X C):
  dist (B.ten x y) (B.ten x' y')^2=dist x x'^2+dist y y'^2:=by
 rw [dist_ten,hx.dist_ten hx']
lemma emits_R (S:HeightSystem P G) (v:P) {x:B.point S.gen A} {y:B.point S.gen C}
  {f:Label.Map A C} (h:B.emits x f y):B.emits (S.R v x) f (S.R v y):=by
 rw [emits, ← R_label_ten, ← R_label_act,h]
end Assignment
namespace PRE
variable (B:PRE P G σ) (j:Option P)
end PRE
namespace Anchored
variable (B:Anchored P G σ) (j:Option P)
lemma act_spin (e:A ≅ C) (x:B.st j A) (t:ℝ):
  B.act e ((B.spin j A).shift t x)=(B.spin j C).shift t (B.act e x):=
 Splitter.map_shift _ _ _ (B.continuous_act e) (B.act_mix e) 0 (fun s => by
  rw [spin_zero,B.act_zero,spin_zero]
  exact B.act_c j trivial e) _ _
lemma ten_spin (x:B.st j A) (y:B.st j C) (t:ℝ):
  B.ten ((B.spin j A).shift t x) ((B.spin j C).shift t y) =
   (B.spin j (A ⊗ C)).shift t (B.ten x y):=
 Splitter.map₂_shift _ _ _ _ (B.continuous_ten A C) B.ten_mix 0 0 (fun s => by
  rw [spin_zero,spin_zero,B.ten_zero_zero,spin_zero]
  exact B.ten_c j trivial ..) _ _ _
@[simp] theorem emits_spin (x:B.st j A) (y:B.st j C) (f:Label.Map A C) (t:ℝ):
  B.emits ((B.spin j A).shift t x) f ((B.spin j C).shift t y) ↔ B.emits x f y:=by
 rw [Assignment.emits,Assignment.emits,B.ten_spin,B.act_spin,
  ← dist_eq_zero,Splitter.dist_shift_shift,dist_eq_zero]
theorem scale_c {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (A : Label σ) :
  scale s (B.c none t A)=B.c none (s*t) A:=by
 simpa using (B.spin none A).scale_shift_zero hs t
lemma plus_c (x:B.st none A) (t:ℝ):
  plus x (B.c none t A)=(B.spin none A).shift t x:=by
 simpa using (B.spin none A).plus_shift_zero x t
@[simp] theorem R_spin (v:P) (x:B.st none A) (t:ℝ):
  B.R v ((B.spin none A).shift t x)=(B.spin (some v) A).shift t (B.R v x):=
 Splitter.map_shift_of_short _ _ _ (B.dist_R v) (by simp) 0 (by simp) x t
def coord (x:B.st j A):ℝ:=
 (B.spin j A).coord 0 x
@[simp] theorem coord_zero (A:Label σ):B.coord j (0:B.st j A)=0:=by simp [coord]
@[simp] theorem coord_R (v:P) (x:B.st none A):
  B.coord (some v) (B.R v x)=B.coord none x:=by
 unfold coord
 simpa using Splitter.coord_map_of_short (B.spin none A) (B.spin (some v) A)
  _ (B.dist_R v) (by simp) 0 (by simp) 0 x
lemma speed_sq (A:Label σ):
  (B.spin j A).speed^2=A.rate:=by rw [spin_speed,Real.sq_sqrt A.rate_nonneg]
@[simp] theorem coord_spin (x:B.st j A) (t:ℝ):
  B.coord j ((B.spin j A).shift t x)=B.coord j x+t*A.rate:=by
 rw [coord,Splitter.coord_shift,speed_sq]; rfl
@[simp] theorem coord_c (t:ℝ) (A:Label σ):
  B.coord j (B.c j t A)=t*A.rate:=by
 rw [← spin_zero,coord_spin,coord_zero,zero_add]
@[simp] theorem coord_act (x:B.st j A) (e:A ≅ C):
  B.coord j (B.act e x)=B.coord j x:=by
 have h:(B.spin j A).speed=(B.spin j C).speed:=by
  rw [← Splitter.dist_shift_one _ 0, ← B.dist_act e,B.act_spin,Splitter.dist_shift_one]
 unfold coord
 simpa using Splitter.coord_map_of_short (B.spin j A) (B.spin j C) (B.act e)
  (fun _ _ => (B.dist_act e ..).le) h 0 (B.act_spin j e 0) 0 x
lemma pair_c (x:B.st j A) (t:ℝ):
  pair x (B.c j t A)=t*B.coord j x:=by
 simpa [coord] using (B.spin j A).pair_shift_zero t x
lemma dist_c_sq (x:B.st j A) (t:ℝ):
  dist x (B.c j t A)^2=dist 0 x^2-2*t*B.coord j x+t^2*A.rate:=by
 rw [← spin_zero,Splitter.dist_shift_sq,speed_sq,coord,Splitter.coord_swap,
  dist_comm x 0]
 ring
end Anchored
namespace Bouquet
variable {B:Anchored P G σ} (Q:Bouquet B) {j:Option P}
lemma spin {x:B.st j A} (hx:x∈Q.set j A) (t:ℝ):
  (B.spin j A).shift t x∈Q.set j A:=
 Splitter.shift_mem _ (Q.closed ..) (fun s _ _ => Q.mix s) 0
  (fun s => by rw [B.spin_zero]; exact Q.anchor ..) hx t
end Bouquet
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
namespace BSD.H2
open Label (Map)
variable {σ:Scale} {A B C D:Label σ}
private lemma factor_small (f:Map A B) (hf:cost σ f=0):
  ∃ M:Label σ,M.rate=0 ∧
   ∃ r:Map A M, ∃ p:Map M B,f=fun n => p n∘r n:=by
 let V (n):=Set.range (f n)
 let k (n):=(V n).ncard
 have nz (n):NeZero (k n):=
  ⟨((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)).ne'⟩
 let M (n):=Letter.of (ZMod (k n))
 have card (n):Nat.card (M n)=k n:=
  (Nat.card_congr (Letter.equiv (ZMod (k n))).symm.toEquiv).trans (Nat.card_zmod _)
 have rate:rate σ (fun n => Nat.card (M n))=0:=by
  simp only [card]; exact hf
 let e (n):V n ≃ M n:=
  (Finite.equivFin (V n)).trans ((finCongr
   ((Nat.card_coe_set_eq (V n)).trans (card n).symm)).trans (Finite.equivFin (M n)).symm)
 refine ⟨⟨M,rate.trans_ne ENNReal.zero_ne_top⟩,
  (congrArg ENNReal.toReal rate).trans ENNReal.toReal_zero,
  fun n a => e n ⟨f n a,⟨a,rfl⟩⟩,fun n m => ((e n).symm m).val, ?_⟩
 funext n a
 exact (congrArg Subtype.val ((e n).symm_apply_apply ⟨f n a,⟨a,rfl⟩⟩)).symm
variable {T:Therm σ} {x:T.pt A} {y:T.pt B} {z:T.pt C}
variable {f g:Label.Map A B}
lemma Therm.Lower.small_anchor (hx:T.Lower x) (t:ℝ) (hf:cost σ f=0):
  Emit x f (T.c t B):=by
 obtain ⟨a,ha⟩:=hx
 obtain ⟨M,hm,r,p,rfl⟩:=factor_small f hf
 have h:=ha.emit r
 rw [T.c_eq hm a t] at h
 exact (T.ea t).emit h p
lemma Therm.Lower.small (hx:T.Lower x) (hy:T.Upper y) (hf:cost σ f=0):
  Emit x f y:=
 let ⟨b,hb⟩:=hy
 (hx.small_anchor b hf).trans hb
lemma Emit.congr_small (h:Emit x f y) (hx:T.Lower x) (hy:T.Upper y)
  (hf:cost σ (f-g)=0):Emit x g y:=by
 simpa using h.sub (hx.small hy hf)
private def defect (f:Map A B) (n:ℕ) (a b:A n):=
 f n (a+b)-(f n a+f n b)
private lemma defect_small (hf:AlmostAdd σ f) (a b:Map C A):
  cost σ (fun n p => defect f n (a n p) (b n p))=0:=
 le_antisymm ((cost_reindex_le σ
  (fun n (z:A n×A n) => defect f n z.1 z.2)
  (fun n p => (a n p,b n p))).trans hf.le) zero_le
lemma Emit.comp_approx {g:Map B C}
  (h:Emit x f y) (k:Emit y g z) (hg:AlmostAdd σ g)
  (hx:T.Lower x) (hy:T.Lower y) (hz:T.Upper z):
  Emit x (fun n => g n∘f n) z:=by
 apply (fst_iff x y _ z).mp
 let d:Map (A ⊗ B) C:=fun n p => defect g n p.2 (f n p.1)
 have hd:Emit ((Device.ten _ x y)) d z:=(hx.tensor hy).small hz <|
  defect_small hg (C:=A ⊗ B) (fun _ => Prod.snd) (fun n p => f n p.1)
 exact ((h.difference k).sub hd).congr fun n p => by
  change _-(_-(g n p.2+g n (f n p.1)))=_
  simp
lemma Emit.act_shear_iff (hf:AlmostAdd σ f)
  (hz:T.Lower z) (g:Map C (A ⊗ B)) {w:T.pt (A ⊗ B)} (hw:T.Capped w):
  Emit z (fun n => (Label.S f).hom n∘g n) ((Device.act _ (Label.S f) w)) ↔ Emit z g w:=by
 let Sf:=Label.S f
 let e:=C ◁ᵢ Sf
 let Sg:=Label.S g
 let S':=Label.S (fun n => Sf.hom n∘g n)
 let j:=e ≪≫ S' ≪≫ e.symm ≪≫ Sg.symm
 let i:Map B (C ⊗ A ⊗ B):=fun _ b => (0,0,b)
 let d:Map (C ⊗ A ⊗ B) B:=
  fun n p => -defect f n p.2.1 (g n p.1).1
 have hd:cost σ d=0:=
  (cost_neg ..).trans
   (defect_small hf (C:=C ⊗ A ⊗ B) (fun _ p => p.2.1) (fun n p => (g n p.1).1))
 have hj:(Device.act _ j (((Device.ten _ z w))))=(Device.ten _ z w):=by
  obtain ⟨b,hb⟩:=hw.upper
  have hi:Emit (T.c b B) i ((Device.ten _ z w)):=
   (hb.emit (fun _ b => (0,b))).inr z
  apply ((hz.tensor hw.lower).small_anchor b hd).twist hi
  · intro n a b
    exact Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl)
  · intro n a b
    change -defect _ _ (_+0) (g n (_+0)).1=_
    simp [d]
  · intro n p
    let a:=p.2.1
    let b₀:=p.2.2
    let a':=(g n p.1).1
    let b':=(g n p.1).2
    change (p.1,a+a' + -a',
     b₀+f n a+(b'+f n a') + -f n (a+a') + -b') =
     (p.1+0,a+0,b₀ + -defect f n a a')
    rw [add_zero,add_zero,add_neg_cancel_right]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    unfold defect
    change b₀+f n a+(b'+f n a') + -f n (a+a') + -b' =
     b₀ + -(f n (a+a')-(f n a+f n a'))
    abel
 change (Device.act _ S' (((Device.ten _ z (Device.act _ Sf w)))))=(Device.ten _ z (Device.act _ Sf w)) ↔ (Device.act _ Sg (((Device.ten _ z w))))=(Device.ten _ z w)
 have comp:e ≪≫ S'=j ≪≫ Sg ≪≫ e:=by
  apply CategoryTheory.Iso.ext; apply Label.hom_ext; intro n x
  simp [j]
 rw [← Device.act_whiskerLeft, ← Device.act_trans,comp,
   Device.act_trans,hj,Device.act_trans,Device.act_inj]
namespace Therm
variable {v:T.pt (A ⊗ B)}
end Therm
def Carries {X:Device (Label σ)} (x:X.pt A) (u:A.lab ⟶ B.lab) (y:X.pt B):Prop:=
 ∃ f:Map A B,Lab.Rep u f∧Emit x f y
variable {u v:A.lab ⟶ B.lab}
lemma Emit.carries {X:Device (Label σ)} {x:X.pt A} {y:X.pt B} (h:Emit x f y) (hf:Lab.Rep u f):Carries x u y:=
 ⟨_,hf,h⟩
namespace Carries
lemma emit (h:Carries x u y) (hx:T.Lower x) (hy:T.Upper y)
  (hf:Lab.Rep u f):Emit x f y:=
 let ⟨_,hg,e⟩:=h
 e.congr_small hx hy ((hg.eq_iff hf).mp rfl)
lemma iff_emit (hx:T.Lower x) (hy:T.Upper y) (hf:Lab.Rep u f):
  Carries x u y ↔ Emit x f y:=
 ⟨fun h => h.emit hx hy hf,fun h => h.carries hf⟩
lemma id_iff {y:T.pt A} (hx:T.Lower x) (hy:T.Upper y):
  Carries x (𝟙 A.lab) y ↔ Emits x y:=
 iff_emit hx hy .id
lemma comp {v:B.lab ⟶ C.lab} (h:Carries x u y) (k:Carries y v z)
  (hx:T.Lower x) (hy:T.Lower y) (hz:T.Upper z):
  Carries x (u ≫ v) z:=
 let ⟨_,hf,e⟩:=h
 let ⟨_,hg,d⟩:=k
 (e.comp_approx d hg.almostAdd hx hy hz).carries (hf.comp hg)
section
variable {X:Device (Label σ)} {x:X.pt A} {y:X.pt B}
lemma zero (x:X.pt A) (y:X.pt B):Carries x 0 y:=
 (Emit.zero x y).carries .zero
lemma add (h:Carries x u y) (k:Carries x v y):Carries x (u+v) y:=
 let ⟨_,hf,e⟩:=h
 let ⟨_,hg,d⟩:=k
 (e.add d).carries (hf.add hg)
lemma neg (h:Carries x u y):Carries x (-u) y:=
 let ⟨_,hf,e⟩:=h
 e.neg.carries hf.neg
end
end Carries
namespace Therm
def Gate (T:Therm σ) (e:A ≅ B):Prop:=
 ∀ ⦃C⦄ ⦃z:T.pt C⦄,T.Lower z → ∀ ⦃x:T.pt A⦄,T.Capped x → ∀ g:Map C A,
  (Emit z (fun n => e.hom n∘g n) ((Device.act _ e x)) ↔ Emit z g x)
lemma Gate.of_add (e:A ≅ B)
  (he : ∀ n a b,e.hom n (a+b)=e.hom n a+e.hom n b):T.Gate e:=
 fun _ _ _ _ _ g => Emit.act_tgt_iff e he _ g _
lemma Gate.braid:T.Gate (β_ A B) := .of_add _ (fun _ _ _ => rfl)
lemma Gate.shear (hf:AlmostAdd σ f):T.Gate (Label.S f):=
 fun _ _ hz _ hw g => Emit.act_shear_iff hf hz g hw
variable {e:A ≅ B}
lemma Gate.emits_iff (h:T.Gate e) {y:T.pt A} (hx:T.Lower x) (hy:T.Capped y):
  Emits ((Device.act _ e x)) ((Device.act _ e y)) ↔ Emits x y:=
 (Emit.act_src_iff ..).trans (h hx hy A.identity)
lemma Gate.high_iff (h:T.Gate e) (hx:T.Capped x) (b:ℝ):
  T.High b ((Device.act _ e x)) ↔ T.High b x:=by
 have h:=h.emits_iff (T.emitter_c b _).lower hx
 rwa [act_c] at h
lemma Bounds.act {a b:ℝ} (hx:T.Bounds a b x) (h:T.Gate e):
  T.Bounds a b ((Device.act _ e x)):=
 ⟨hx.low.act _,(h.high_iff hx.capped b).mpr hx.high⟩
lemma Capped.act (hx:T.Capped x) (h:T.Gate e):
  T.Capped ((Device.act _ e x)):=
 let ⟨_,_,hb⟩:=hx.exists_bounds
 (hb.act h).capped
lemma Emitter.act (hx:T.Emitter x) (h:T.Gate e):
  T.Emitter ((Device.act _ e x)):=
 ⟨hx.capped.act h,(h.emits_iff hx.lower hx.capped).mpr hx.self_emit⟩
lemma Gate.trans {d:B ≅ C} (h:T.Gate e) (k:T.Gate d):
  T.Gate (e ≪≫ d):=by
 intro D z hz x hx g
 rw [Device.act_trans]
 exact (k hz (hx.act h) _).trans (h hz hx g)
lemma Emitter.carried {v:A.lab ≅ B.lab} (hx:T.Emitter x)
  (h:T.Gate e) (hf:Lab.Rep v.hom e.hom) (hb:Lab.Rep v.inv e.inv):
  Carries x v.hom ((Device.act _ e x))∧Carries ((Device.act _ e x)) v.inv x:=by
 refine ⟨Emit.carries ((h hx.lower hx.capped A.identity).mpr hx.self_emit) hf,
  Emit.carries ?_ hb⟩
 rw [Emit.act_src_iff]
 exact hx.self_emit.congr fun n a =>
  (congrArg (fun p:A ⟶ A => p n a) e.hom_inv_id).symm
end Therm
def Label.Sleft (f:Map A B):B ⊗ A ≅ B ⊗ A:=
 β_ B A ≪≫ Label.S f ≪≫ β_ A B
lemma Therm.Gate.shearLeft (hf:AlmostAdd σ f):T.Gate (Label.Sleft f):=
 Gate.braid.trans ((Gate.shear hf).trans Gate.braid)
lemma Lab.Rep.shearLeft (hf:Lab.Rep u f):
  Lab.Rep ((Lab.frame B.lab A.lab).swap.shearIso u).hom (Label.Sleft f).hom:=
 (Lab.Rep.id.add (Lab.Rep.snd.comp (hf.comp Lab.Rep.inl))).of_eq
  fun _ p => Prod.ext rfl (add_zero p.2)
lemma Lab.Rep.shearLeft_inv (hf:Lab.Rep u f):
  Lab.Rep ((Lab.frame B.lab A.lab).swap.shearIso u).inv (Label.Sleft f).inv:=by
 have q:=hf.neg.shearLeft
 rw [SumFrame.shearIso_neg] at q
 exact q
lemma Therm.Emitter.carried_shearLeft {w:T.pt (B ⊗ A)}
  (h:T.Emitter w) (hf:Lab.Rep u f):
  Carries w ((Lab.frame B.lab A.lab).swap.shearIso u).hom ((Device.act _ (Label.Sleft f) w)) ∧
  Carries ((Device.act _ (Label.Sleft f) w)) ((Lab.frame B.lab A.lab).swap.shearIso u).inv w:=
 h.carried (.shearLeft hf.almostAdd) hf.shearLeft hf.shearLeft_inv
end BSD.H2
end CurveBSD
end
end
