import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P079
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open scoped Proof
variable {D:Script} {S:Square D} (t:Tape S)
def deficit (T:t.Cut->S.Sections) (X) (w):=w*len X - len (T X w)
abbrev defect:=t.deficit t.sat
lemma bound_iff (X r) :
   t.Small X/\t.ht X<=r ↔ ∀ w,t.defect X w<=r :=
 ⟨λh w=>(h.1.defect_le w).trans h.2,
  λh=>⟨⟨r,λw=>by have:=h w;unfold defect deficit at this;linarith⟩,ciSup_le h⟩⟩
lemma cheap_of_defect {X} (h:∀ w,t.defect X w<=0):t.Cheap X:=by
 obtain ⟨m,k⟩:=(t.bound_iff ..).mpr h
 exact ⟨m,k.antisymm m.ht_nonneg⟩
lemma grade_deficit (T:t.Cut->S.Sections) (f:D.R) (X Y:t.Cut) (w c:ℝ)
  (hk:T (X⊓(t.act f).comap Y) w =
   T X w⊓(S.send f w (w+c)).comap (T Y (w+c)))
  (hi:(S.send f w (w+c)).map (T X w)⊔T Y (w+c)<=T ((t.act f).map X⊔Y) (w+c)) :
  let K:=X⊓(t.act f).comap Y
  let I:=(t.act f).map X⊔Y
  t.deficit T K w+t.deficit T I (w+c) +
   gap (T I (w+c)) ((S.send f w (w+c)).map (T X w)⊔T Y (w+c)) =
   t.deficit T X w+t.deficit T Y (w+c)+c*(len I - len Y):=by
 have e:=(t.act f).gap_map X Y
 have k:=(S.send f w (w+c)).gap_map (T X w) (T Y (w+c))
 rw [gap_eq_sup,gap_eq] at e k
 dsimp only [deficit]
 rw [hk,gap_eq,inf_eq_right.mpr hi]
 linear_combination w*e - k
variable [t.Register] {X Y:t.Cut} {f:D.R}
lemma defect_mono (X):Monotone (t.defect X):=by
 intro a b h
 unfold defect deficit
 linarith [t.len_sat_increment h X]
lemma defect_nonneg (X) {w} (h:0<=w):0<=t.defect X w :=
 sub_nonneg.mpr (t.len_sat_le X h)
lemma tendsto_defect (h:t.Small X):Tendsto (t.defect X) atTop (𝓝 (t.ht X)) :=
 tendsto_atTop_ciSup (t.defect_mono X) ⟨_,Set.forall_mem_range.mpr h.defect_le⟩
lemma bound_eventually {r} (h:∀ᶠ w in atTop,t.defect X w<=r) :
  t.Small X/\t.ht X<=r:=by
 refine (t.bound_iff ..).mpr λw => ?_
 obtain ⟨v,hv,h⟩:=((eventually_ge_atTop w).and h).exists
 exact (t.defect_mono X hv).trans h
lemma small_eventually {r} (h:∀ᶠ w in atTop,t.defect X w<=r):t.Small X :=
 (t.bound_eventually h).1
lemma cheap_eventually (h:∀ᶠ w in atTop,t.defect X w<=0):t.Cheap X :=
 t.cheap_of_defect ((t.bound_iff ..).mp (t.bound_eventually h))
lemma cheap_top':t.Cheap ⊤ := by
 apply t.cheap_eventually
 filter_upwards [eventually_ge_atTop 0] with w hw
 rw [defect,deficit,t.len_top,t.sat_top,Pi.top_apply,mul_one]
 exact sub_nonpos.mpr (S.V_vol_eq hw).ge
omit [t.Register] in
lemma cheap_bot':t.Cheap ⊥ := by
 refine t.cheap_of_defect λw => ?_
 simp only [defect,deficit,Cut.len_bot,mul_zero,sub_nonpos]
 exact Cut.len_nonneg _
lemma grade_bound (hf:f.Good D.n) (h:t.Small X) (k:t.Small Y) (w) :
   let c:=f.cost D.n
   let K:=X⊓(t.act f).comap Y
   let I:=(t.act f).map X⊔Y
   t.defect K w+t.defect I (w+c) +
    gap (t.sat I (w+c)) ((S.send f w (w+c)).map (t.sat X w)⊔t.sat Y (w+c))
    <= t.ht X+t.ht Y+c:=by
 dsimp only [defect]
 rw [t.grade_deficit _ _ _ _ _ _ (by rw [t.sat_inf,Pi.inf_apply,t.sat_act hf le_rfl])
   (sup_le (t.map_sat_le hf le_rfl le_sup_left) (t.sat_mono le_sup_right _))]
 refine add_le_add (add_le_add (h.defect_le _) (k.defect_le _)) ?_
 exact mul_le_of_le_one_right hf.cost_nonneg
   ((sub_le_self _ (Cut.len_nonneg _)).trans (t.len_le_one _))
lemma grade_parts (hf:f.Good D.n) (h:t.Small X) (k:t.Small Y) {w} (hw:0<=w) :
  let c:=f.cost D.n
  let K:=X⊓(t.act f).comap Y
  let I:=(t.act f).map X⊔Y
  let r:=t.ht X+t.ht Y+c
  t.defect K w<=r/\t.defect I w<=r ∧
   gap (t.sat I (w+c)) ((S.send f w (w+c)).map (t.sat X w)⊔t.sat Y (w+c))<=r:=by
 intro c K I r
 have g:=t.grade_bound hf h k w
 have hw':w<=w+c:=le_add_of_nonneg_right hf.cost_nonneg
 have hK:=t.defect_nonneg K hw
 have hI:=t.defect_nonneg I (hw.trans hw')
 exact ⟨((le_add_of_nonneg_right hI).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g,
  (t.defect_mono I hw').trans
   (((le_add_of_nonneg_left hK).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g),
  (le_add_of_nonneg_left (add_nonneg hK hI)).trans g⟩
lemma small_grade (hf:f.Good D.n) (h:t.Small X) (k:t.Small Y) :
   t.Small (X⊓(t.act f).comap Y)/\t.Small ((t.act f).map X⊔Y) :=
 ⟨t.small_eventually ((eventually_ge_atTop 0).mono λ _ hw=>(t.grade_parts hf h k hw).1),
  t.small_eventually ((eventually_ge_atTop 0).mono λ _ hw=>(t.grade_parts hf h k hw).2.1)⟩
lemma small_map' (hf:f.Good D.n) (h:t.Small X):t.Small ((t.act f).map X):=by
 simpa using (t.small_grade hf h t.cheap_bot'.small).2
lemma small_comap' (hf:f.Good D.n) (h:t.Small X):t.Small ((t.act f).comap X):=by
 simpa using (t.small_grade hf t.cheap_top'.small h).1
lemma small_sup' (h:t.Small X) (k:t.Small Y):t.Small (X⊔Y):=by
 simpa [t.act_one] using (t.small_grade Op.good_one h k).2
lemma small_inf' (h:t.Small X) (k:t.Small Y):t.Small (X⊓Y):=by
 simpa [t.act_one] using (t.small_grade Op.good_one h k).1
lemma cheap_sup' (h:t.Cheap X) (k:t.Cheap Y):t.Cheap (X⊔Y):=by
 apply t.cheap_eventually
 filter_upwards [eventually_ge_atTop 0] with w hw
 simpa [t.act_one,h.ht,k.ht] using (t.grade_parts Op.good_one h.small k.small hw).2.1
lemma sat_sup_cheap (h:t.Cheap X) (k:t.Cheap Y) :
  t.sat (X⊔Y)=t.sat X⊔t.sat Y:=by
 funext w
 rcases le_total w 0 with hw|hw
 · exact (S.bot_V hw _).trans (S.bot_V hw _).symm
 have g:=(t.grade_parts Op.good_one h.small k.small hw).2.2
 rw [t.act_one,Op.cost_one,add_zero,S.send_one_self] at g
 simp only [Hom.one_map,h.ht,k.ht,add_zero] at g
 refine le_antisymm (gap_eq_zero.mp (le_antisymm g (gap_nonneg ..)))
  (sup_le (t.sat_mono le_sup_left _) (t.sat_mono le_sup_right _))
end Tape
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
def send (f:D.R) (v w:ℝ):(OAI.NumberTheory.RFS.Stage.Obj.Hom (b.stockObj v) (b.stockObj w)) :=
 (S.send f (b.a+v) (b.a+w)).patch (b.denom v) (b.numer v) (b.denom w) (b.numer w)
structure Descent (f:D.R) (v w:ℝ):Prop where
 denom:(S.send f (b.a+v) (b.a+w)).map (b.denom v)<=b.denom w
 numer:(S.send f (b.a+v) (b.a+w)).map (b.numer v)<=b.numer w
lemma shift_cost {f:D.R} {v w} (h:v+f.cost D.n<=w) :
  b.a+v+f.cost D.n<=b.a+w:=by
 rwa [add_assoc,add_le_add_iff_left]
variable {v w:ℝ} {f:D.R}
lemma desc_scalar (hf:f.Good D.n) (hs:f.Scalar) (hw:v+f.cost D.n<=w) :
   b.Descent f v w :=
 ⟨S.tape.module_sec _ _ hf hs (b.shift_cost hw),
  S.tape.module_sec _ _ hf hs (b.shift_cost hw)⟩
lemma desc_one (hw:v<=w):b.Descent 1 v w :=
 b.desc_scalar Op.good_one Op.scalar_one' (D.wc_one hw)
lemma desc_pow (q) {d} (hd:0<=d) (hw:v+d<=w):b.Descent (D.pow q d) v w :=
 b.desc_scalar (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow _ hd hw)
variable {b} {X Y:S.tape.Cut} {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
namespace Descent
variable (h:b.Descent f v w)
include h
lemma send_eq :
  b.send f v w =
   (S.send f (b.a+v) (b.a+w)).intervalMap _ _ _ _ h.denom h.numer :=
 Hom.patch_eq h.denom h.numer
lemma integral (hf:f.Good D.n) (hw:v+f.cost D.n<=w) :
  (b.stock v).Integral (b.stock w) (b.send f v w):=by
 rw [h.send_eq]
 exact (S.send_integral hf (b.shift_cost hw)).intervalMap ..
lemma carries (k:b.Valid B) (hx:b.Fine X) {C} (k':b.Valid C) (hy:b.Fine Y) :
  (b.send f v w).map (b.sect B X v)<=b.sect C Y w ↔
   (S.send f (b.a+v) (b.a+w)).map (S.tape.sec (B ++ b.H) X (b.a+v)) ≤
    S.tape.sec (C ++ b.H) Y (b.a+w):=by
 rw [h.send_eq,Hom.interval_map_le,k.pre_sect hx,k'.pre_sect hy]
end Descent
namespace Valid
variable (k:b.Valid B) (hx:b.Fine X)
include k hx
lemma scalar (hf:f.Good D.n) (hs:f.Scalar) (hw:v+f.cost D.n<=w) :
  (b.send f v w).map (b.sect B X v)<=b.sect B X w :=
 ((b.desc_scalar hf hs hw).carries k hx k hx).mpr
  (S.tape.module_sec _ _ hf hs (b.shift_cost hw))
lemma closed (hw:v<=w) :
  (b.send 1 v w).comap (b.sect B X w)=b.sect B X v:=by
 apply Cut.pre_injective
 rw [(b.desc_one hw).send_eq,Hom.pre_comap,k.pre_sect hx,k.pre_sect hx,
  S.tape.prefixClosed_sec _ _ (by gcongr),inf_eq_right.mpr (sec_le_numer hx.hi ..)]
lemma reflect (hf:f.Good D.n) (hs:f.Scalar) (hne:f≠0) (hw:v+f.cost D.n<=w) :
  b.sect B b.hi v⊓(b.send f v w).comap (b.sect B X w)=b.sect B X v:=by
 refine le_antisymm ?_ (le_inf (b.sect_mono _ hx.hi _) ((Hom.gc ..).mp (k.scalar hx hf hs hw)))
 rw [← Cut.pre_le_pre,Cut.pre_inf,k.pre_sect b.fine_high,k.pre_sect hx,
  (b.desc_scalar hf hs hw).send_eq,Hom.pre_comap,k.pre_sect hx]
 refine le_inf (inf_le_left.trans (S.tape.sec_le_sol ..)) (inf_le_right.trans
  (inf_le_right.trans ?_))
 rw [Tape.sec,Hom.comap_inf,S.tape.comap_sat_scalar hf hs hne (b.shift_cost hw)]
 exact inf_le_right
end Valid
lemma Valid.clear (k:b.Valid (m :: B)) (hf:D.Clears m.v m.d f) (hw:v+m.cost<=w) :
  (b.send f v w).map (b.sect B b.hi v)<=b.sect (m :: B) b.hi w:=by
 have c:v+f.cost D.n<=w:=(add_le_add le_rfl hf.cost).trans hw
 rw [(b.desc_scalar hf.good hf.scalar c).carries k.tail b.fine_high k b.fine_high,
  List.cons_append]
 exact le_inf
  ((Hom.map_mono _ (S.tape.sec_le_sol ..)).trans
   (S.tape.sol_shift_clears _ hf (by linarith)))
  ((Hom.map_mono _ (S.tape.sec_le_sat ..)).trans
   (S.tape.module_sat _ hf.good hf.scalar (b.shift_cost c)))
lemma Valid.sect_bot (k:b.Valid B) (w):b.sect B b.lo w = ⊥ := by
 rw [← len_eq_zero,k.len_sect b.fine_low,count,sub_self]
variable (b)
lemma inj_scalar (hf:f.Good D.n) (hs:f.Scalar) (hne:f≠0) (hw:v+f.cost D.n<=w) :
  Function.Injective (b.send f v w):=by
 rw [← Hom.ker_eq_bot]
 simpa [b.sect_top,b.valid_nil.sect_bot] using b.valid_nil.reflect b.fine_low hf hs hne hw
lemma inj_one (hw:v<=w):Function.Injective (b.send 1 v w) :=
 b.inj_scalar Op.good_one Op.scalar_one' one_ne_zero (D.wc_one hw)
end FinSum.Bin
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
def length (X:P.Cuts):=P.scale.score λi=>(P.b i).wt (X i)
def degree (B:P.Hist) (X:P.Cuts) :=
 P.scale.score λi=>(P.b i).score (P.run B i) (X i)
def count (B:P.Hist) (X:P.Cuts) (w:ℝ) :=
 P.scale.score λi=>(P.b i).count (P.run B i) (X i) w
@[simp] theorem length_hi:P.length P.hi=1:=P.reads_mass.score
variable {P} {X Y:P.Cuts} {B:P.Hist} {m:Move D.K P.Cuts}
lemma Good.rank (h:P.Good X) :
  P.scale.Reads (λi=>(P.b i).wt (X i)) (P.length X) :=
 (P.reads_mass.bound.mono (λi=>(h i).wt_nonneg) (λi=>(h i).wt_le)).reads
lemma Bounded.reads0 (h:P.Bounded X) :
  P.scale.Reads (λi=>(P.b i).score [] (X i)) (P.degree [] X) :=
 ((P.bound_iff_of_nonpos (λi=>(h.fine i).score_nil_nonpos)).mpr h.bound).reads
lemma Bounded.reads (h:P.Bounded X) (B) :
  P.scale.Reads (λi=>(P.b i).score (P.run B i) (X i)) (P.degree B X):=by
 have a:=(h.reads0.sub (h.good.rank.const_mul B.cost)).bound
 refine (a.between P.scale.bound_zero ?_ (λi=>(h.fine i).score_nonpos _)).reads
 intro i
 simpa only [P.cost_run] using (h.good i).score_lower (P.run B i)
lemma bounded_of_lower (hx:∀ i,(P.b i).Fine (X i))
  {f:P.I->ℝ} (hf:P.scale.Bound f) (hl:∀ i,f i<=(P.b i).score [] (X i)) :
  P.Bounded X:=by
 have hn i:=(hx i).score_nil_nonpos
 exact ⟨hx,(P.bound_iff_of_nonpos hn).mp (hf.between P.scale.bound_zero hl hn)⟩
variable (P)
lemma bounded_lo:P.Bounded P.lo :=
 bounded_of_lower (λi=>(P.b i).fine_low) P.scale.bound_zero
  λi=>((P.b i).score_lo []).ge
lemma bounded_hi:P.Bounded P.hi :=
 bounded_of_lower (λi=>(P.b i).fine_high) P.reads_mesh.bound.neg
  λi=>(P.b i).score_hi_nil
lemma degree_nil_hi:P.degree [] P.hi=0:=by
 have h:=P.bounded_hi.reads0
 refine le_antisymm (h.le P.scale.reads_zero (λi=>(P.b i).fine_high.score_nil_nonpos)) ?_
 simpa using P.reads_mesh.neg.le h (λi=>(P.b i).score_hi_nil)
variable {P}
lemma degree_cons_hi (hm:P.Good m.X) (B) :
  P.degree (m :: B) P.hi=P.degree B P.hi - m.cost*(1 - P.length m.X) :=
 (((P.bounded_hi.reads B).sub ((P.reads_mass.sub hm.rank).const_mul m.cost)).congr λi =>
  ((P.b i).score_hi_cons (m:=m.map (λX:P.Cuts=>X i)) (hm i) (P.run B i)).symm).score
namespace Valid
variable (h:P.Valid B)
include h
lemma reads (hx:P.Good X) (w) :
  P.scale.Reads (λi=>(P.b i).count (P.run B i) (X i) w) (P.count B X w) :=
 ((P.reads_mass.const_mul _).bound.mono
  (λi=>FinSum.Bin.count_nonneg (hx i).lo _ _)
  (λi=>(FinSum.Bin.count_le_value (hx i).hi _ _).trans ((h.run i).value_upper w))).reads
lemma reads_hi (w) :
  P.scale.Reads (λi=>(P.b i).value (P.run B i) w) (P.count B P.hi w) :=
 h.reads P.good_hi w
lemma count_hi {w} (hw:B.cost<w):P.count B P.hi w=P.degree B P.hi+w:=by
 refine (h.reads_hi w).unique ?_
 conv_rhs=>rw [← mul_one w]
 refine ((P.bounded_hi.reads B).add (P.reads_mass.const_mul w)).congr' ?_
 filter_upwards [P.fine_mesh (sub_pos.mpr hw)] with i hi
 exact ((h.run i).value_final (by rw [P.cost_run];linarith)).symm
lemma lower (hx:P.Bounded X) (w) :
  P.degree B X+max w 0*P.length X<=P.count B X w :=
 ((hx.reads B).add (hx.good.rank.const_mul _)).le (h.reads hx.good w)
  (λi=>(h.run i).count_lower (hx.fine i) w)
lemma upper (hx:P.Bounded X) (w):P.count B X w <= max w 0*P.length X :=
 (h.reads hx.good w).le (hx.good.rank.const_mul _)
  (λi=>(h.run i).count_upper (hx.fine i) w)
lemma nonneg (hx:P.Good X) (w):0<=P.count B X w :=
 (h.reads hx w).nonneg (λi=>FinSum.Bin.count_nonneg (hx i).lo _ _)
lemma slope (hx:P.Bounded X) {v w} (hv:0<=v) (hw:v<=w) :
  P.count B X w<=P.count B X v+(w - v)*P.length X :=
 (h.reads hx.good w).le ((h.reads hx.good v).add (hx.good.rank.const_mul _))
  (λi=>(h.run i).count_slope (hx.fine i) hv hw)
lemma asymptote (hx:P.Bounded X) :
  ∃ r,Tendsto (λw=>P.count B X w - w*P.length X) atTop (𝓝 r):=by
 let f w:=P.count B X w - w*P.length X
 let g w:=f (max w 0)
 have bound:BddBelow (Set.range g):=by
  refine ⟨P.degree B X, ?_⟩
  rintro _ ⟨w,rfl⟩
  apply le_sub_iff_add_le.mpr
  simpa using h.lower hx (max w 0)
 have anti:Antitone g:=by
  intro x y le
  have k:=h.slope hx (le_max_right x 0) (max_le_max le (le_refl 0))
  dsimp only [g,f]
  linear_combination k
 refine ⟨_,(tendsto_atTop_ciInf anti bound).congr' ?_⟩
 filter_upwards [eventually_ge_atTop 0] with w hw
 simp [g,f,max_eq_left hw]
lemma hit {w} (hw:0<=w) :
  ∃ X,P.Bounded X ∧
   P.count B P.hi w=P.degree B X+w*P.length X/\P.count B X w=P.count B P.hi w:=by
 choose X hx e sec using λi=>(h.run i).hit hw
 have g:P.Good X:=λi=>(hx i).good
 have bd:P.Bounded X:=by
  refine bounded_of_lower hx (g.rank.const_mul w).bound.neg ?_
  intro i
  refine le_trans ?_ ((g i).score_le (P.run B i))
  rw [neg_le_iff_add_nonneg, <- e i]
  exact (P.b i).value_nonneg ..
 refine ⟨X,bd,((h.reads_hi w).congr e).unique
  ((bd.reads B).add (g.rank.const_mul w)),(h.reads g w).unique ((h.reads_hi w).congr ?_)⟩
 intro i
 simp only [FinSum.Bin.value,FinSum.Bin.count,sec]
end Valid
variable (P) in
@[simp] theorem count_nil (w):P.count [] P.hi w=max w 0:=by
 have l:=P.valid_nil.lower P.bounded_hi w
 rw [P.degree_nil_hi,zero_add] at l
 simpa using (P.valid_nil.upper P.bounded_hi w).antisymm l
end Pack
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
variable (t:Tape S) [t.Register] [t.Saturation]
lemma colors:t.Colors where
 exists_color q {w m} hw hm:=by
  let:NeZero m:=⟨hm.ne'⟩
  let b:=t.palette q hw m
  refine ⟨{ proj:=b.proj
            ortho:=b.proj_mul_proj
            sum:=b.sum_proj
            rank:=λi => ?_
            cheap:=λi _ h=>(b.split_proj _).mp (t.palette_split q hw h) i
            commute := ?_
            shift := ?_
            speed := ?_ }⟩
  · rw [b.range_proj]
    exact t.len_cell q hw m _
  · intro i f hf hc
    exact b.commute_proj id Function.injective_id
      (λ _=>t.band_spread q _ _ hf (by simpa)) i
  · intro i j h
    have e:j=i+Fin.ofNat m 1:=Fin.ext (h.trans (Nat.add_mod_mod ..).symm)
    rw [e]
    exact b.commute_proj (· + Fin.ofNat m 1) (add_left_injective _)
      (λk=>(t.palette_shift q hw k).le) i
  · intro f k hf hc i j h
    have sub:(t.act f).map (b.block i)<=(b.proj j).ker:=by
      refine t.palette_speed q hw hf hc i λa ha x hx=>Hom.mem_ker.mpr (b.proj_off hx ?_)
      exact λhe=>h a ha (congrArg Fin.val he.symm)
    exact Hom.ext λx=>Hom.mem_ker.mp (sub ((t.act f).map_mem (b.proj_mem i x)))
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {e:(fixed Env)} {S:(Transfer.Prog.readType ((_:PUnit.{1})×Env) (λρ=>Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (λρ=>Env) (fixed Env) Transfer.Prog.empty e))}
variable (a:Action e S V) (U W:V.Sub)
def sub (h:a.Stable U):Action e S U.obj :=
 a.pullback U.inc U.inc_injective (by rwa [Sub.inc_range])
abbrev atSub (k:Key e S) (h:a.Stable U):=(a.sub U h).atKey k
variable (k:Key e S) (hu:a.Stable U) (hv:a.Stable W)
lemma inc_links :
  U.inc.Links (a.atSub U k hu) (a.atKey k):=by
 unfold Hom.Links;apply Hom.ext;intro x
 simp only [Hom.comp_apply]
 exact a.apply_pullback ..
lemma ker_sub_le:(a.atSub U k hu).ker.dim<=(a.atKey k).ker.dim :=
 a.ker_pullback_le ..
lemma legal_atSub :
  Legal (λ(U:V.Sub) (h:a.Stable U)=>a.atSub U k h):=by
 have q:(λ(U:V.Sub) (h:a.Stable U)=>a.atSub U k h) =
   λU h=>(a.atKey k).subMap U U (h k):=by
  funext T h
  apply Hom.ext;intro x
  apply T.inc_injective
  simp [(a.inc_links T k h).app]
 rw [q];exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x_1 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_subMap J_1) (legal_auto V J_1)) (legal_auto V J_1)) (legal_auto (atKey a k) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof λi=>x_1 i k)
lemma sub_weight {w:∀ {A},C.Zone A->G.R} (hw:IsWeight (@w))
  (h₁:w (a.atKey k).graph.zone=0) (h₂:w U.zone=0) :
  w (a.atSub U k hu).graph.zone=0:=by
 rw [Hom.zone_graph_restrict _ (a.atKey k) (a.inc_links U k hu)]
 exact hw.inf_zero h₁ (hw.prod_zero h₂ h₂)
lemma links_of_billboard (f:(HX.Hom U.obj W.obj))
  (h:((a.atKey k).prod (a.atKey k)).image f.billboard<=f.billboard) :
  f.Links (a.atSub U k hu) (a.atSub W k hv):=by
 unfold Hom.Links
 apply Hom.ext;intro x
 have v:=Hom.image_le_iff.mp h (show ((f.billboard).contains ((U.inc x).pair (W.inc (f x)))) by simp)
 simpa [← (a.inc_links U k hu).app, <- (a.inc_links W k hv).app] using v
lemma links_of_map [V.Whole] {r} (h:Descends U.obj W.obj r)
    (l:(V.byMap V r).Links (a.atKey k) (a.atKey k)) :
    h.hom.Links (a.atSub U k hu) (a.atSub W k hv):=by
  apply (a.inc_links W k hv).of_comp_mono W.inc_injective
  have p:W.inc.comp h.hom=(V.byMap V r).comp U.inc:=by
    apply Hom.ext;intro x;induction x using El.ind with
    | view p hp =>
      erw [byMap,Hom.comp_apply,Descends.hom_view,W.inc_view,Hom.comp_apply,U.inc_view,Descends.hom_view]
      rfl
  rw [p];exact l.comp (a.inc_links U k hu)
end OAI.NumberTheory.EllipticRank.Housing.Action
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
open Stage.Obj
lemma score_grade {X Y} (hx:b.Fine X) (hy:b.Fine Y)
  {T:D.R} (ht:T.Good D.n) (stable:b.H.On (S.tape.Stable T)) :
  let K:=X⊓(S.tape.act T).comap Y
  let I:=(S.tape.act T).map X⊔Y
  b.score [] X+b.score [] Y ≤
   b.score [] K+b.score [] I+T.cost D.n*(b.wt I - b.wt Y):=by
 simp only [score,wt,List.nil_append]
 linear_combination S.tape.deg_grade ht stable hx.cut.small hy.cut.small -
  b.a*(S.tape.act T).len_grade X Y
end FinSum.Bin
namespace Pack
variable (P:Pack D)
abbrev action (i:P.I) (T):=(P.S i.1).tape.act (Op.rename P.e T)
def ker (T:D.R) (X Y:P.Cuts):P.Cuts:=λi =>
 X i⊓(P.action i T).comap (Y i)
def img (T:D.R) (X Y:P.Cuts):P.Cuts:=λi =>
 (P.action i T).map (X i)⊔Y i
@[simp] theorem ker_one (X Y):P.ker 1 X Y=X⊓Y:=by
 funext i;simp [ker,action,Tape.act_one]
@[simp] theorem img_one (X Y):P.img 1 X Y=X⊔Y:=by
 funext i;simp [img,action,Tape.act_one]
lemma resp (i):(P.b i).Respects P.e:=P.respects _ _
variable {P} {X Y:P.Cuts} {T:D.R}
lemma Good.ker (hx:P.Good X) (hy:P.Good Y) (ht:T.Rat D.n) :
  P.Good (P.ker T X Y):=by
 intro i
 refine ⟨le_inf (hx i).lo ?_,inf_le_left.trans (hx i).hi,
  (hx i).cut.inf ((hy i).cut.comap (ht.rename (P.resp i).inj))⟩
 rw [← (P.action i T).gc]
 exact le_trans ((P.resp i).stable_rename_lo ht) (hy i).lo
lemma Good.img (hx:P.Good X) (hy:P.Good Y) (ht:T.Rat D.n) :
  P.Good (P.img T X Y):=by
 intro i
 exact ⟨(hy i).lo.trans le_sup_right,
  sup_le (((P.action i T).map_mono (hx i).hi).trans ((P.resp i).stable_rename_hi ht))
   (hy i).hi,
  ((hx i).cut.map (ht.rename (P.resp i).inj)).sup (hy i).cut⟩
namespace Bounded
lemma grade (hx:P.Bounded X) (hy:P.Bounded Y) (ht:T.Good D.n) :
  P.Bounded (P.ker T X Y)/\P.Bounded (P.img T X Y):=by
 let K:=P.ker T X Y
 let I:=P.img T X Y
 have gk:P.Good K:=hx.good.ker hy.good ht.rat
 have gi:P.Good I:=hx.good.img hy.good ht.rat
 have fk i:(P.b i).Fine (K i):=⟨(gk i).lo,(gk i).hi,
  (hx.fine i).cut.inf ((hy.fine i).cut.comap (ht.rat.rename (P.resp i).inj))⟩
 have fi i:(P.b i).Fine (I i):=⟨(gi i).lo,(gi i).hi,
  ((hx.fine i).cut.map (ht.rat.rename (P.resp i).inj)).sup (hy.fine i).cut⟩
 have bound:=((hx.reads0.add hy.reads0).sub
  ((gi.rank.sub hy.good.rank).const_mul (T.cost D.n))).bound
 have cmp i:(P.b i).score [] (X i)+(P.b i).score [] (Y i) -
   T.cost D.n*((P.b i).wt (I i) - (P.b i).wt (Y i)) ≤
   (P.b i).score [] (K i)+(P.b i).score [] (I i):=by
  have g:=(P.b i).score_grade (hx.fine i) (hy.fine i) (ht.rename (P.resp i).inj)
   ((P.resp i).stable_rename ht.rat)
  rw [Op.cost_rename (P.resp i).inj] at g
  exact sub_le_iff_le_add.mpr g
 exact ⟨bounded_of_lower fk bound (λi =>
  (cmp i).trans (add_le_of_nonpos_right (fi i).score_nil_nonpos)),
  bounded_of_lower fi bound (λi =>
  (cmp i).trans (add_le_of_nonpos_left (fk i).score_nil_nonpos))⟩
lemma inf (hx:P.Bounded X) (hy:P.Bounded Y):P.Bounded (X⊓Y):=by
 simpa using (hx.grade hy Op.good_one).1
lemma sup (hx:P.Bounded X) (hy:P.Bounded Y):P.Bounded (X⊔Y):=by
 simpa using (hx.grade hy Op.good_one).2
end Bounded
end Pack
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
variable {S:FinSum D} {B:S.tape.Hist} {X:S.tape.Cut} {a w:ℝ}
open Topology
lemma telescope (P:S.tape.Cut->Prop) (hP:∀ a,P (S.tape.hn B a))
    (f:S.tape.Cut->ℝ) (c:ℝ)
    (h:∀ a b x y,S.tape.Opt B a x->S.tape.Opt B b y->P x->P y->x<=y->a<=b →
      f x - f y<=c*(b-a)*(len y - len x))
    {a b x y} (ox:S.tape.Opt B a x) (oy:S.tape.Opt B b y)
    (px:P x) (py:P y) (le:x<=y) (ab:a<=b):f x<=f y:=by
  have aux (n:ℕ):f x - f y<=c*(b-a)*(len y - len x)/2^n:=by
    induction n generalizing a b x y with
    | zero=>simpa using h a b x y ox oy px py le ab
    | succ n ih =>
      rcases ab.eq_or_lt with rfl|lt
      · simpa using h a a x y ox oy px py le ab
      have oz:=S.tape.opt_hn B ((a+b)/2)
      have l:a<(a+b)/2:=by linarith
      have r:(a+b)/2<b:=by linarith
      rw [pow_succ]
      linear_combination ih ox oz px (hP _) (ox.mono oz l) l.le +
        ih oz oy (hP _) py (oz.mono oy r) r.le
  exact sub_nonpos.mp (ge_of_tendsto'
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) aux)
lemma price_view_modify (hx:S.Good X) (s) (hg:(S.slot s).Good (S.view s X))
  (w w') (L:(S.slot s).Bases) (h) :
  (((S.slot s).can w').modify L h).price (S.view s X) =
  (((S.slot s).can w).modify L h).price (S.view s X) +
   s.val.nu*(w' - w)*len X:=by
 rw [(S.slot s).price_width_modify (S.tie.cal_view s hx) hg w,
  S.tie.len_view s hx, <- s.val.rate_mul]
 ring
lemma price_view_width (hx:S.Good X) (s) (hg:(S.slot s).Good (S.view s X))
  (w w') :
  (S.charged B s w').price (S.view s X) =
  (S.charged B s w).price (S.view s X)+s.val.nu*(w' - w)*len X :=
 S.price_view_modify hx s hg w w' _ (S.bases_fin B s)
namespace Valid
variable (H:S.Valid B)
include H
lemma ready:S.Ready S.Good S.view B :=
 ⟨H.current,H.small,H.fine.imp λ _=>Fine.ev_sat⟩
lemma quote (hx:S.Fine X) (ox:S.tape.Opt B a X)
  (s:S.menu) (hw:a+s.val.width<=w) :
  (S.charged B s w).Quote (S.view s X) 0:=by
 rw [← H.ev_sec_opt hx ox s hw]
 exact H.ready.quote_sec s X w
private lemma good_opt (hx:S.Fine X) (ox:S.tape.Opt B a X) (s) :
  (S.slot s).Good (S.view s X) :=
 (S.good_charged _ _ _).mp (H.quote hx ox s le_rfl).good
lemma price_mono {b Y} (hx:S.Fine X) (ox:S.tape.Opt B a X)
  (hy:S.Fine Y) (oy:S.tape.Opt B b Y) (le:X<=Y) (ab:a<=b) (s:S.menu) :
  (S.charged B s s.val.width).price (S.view s X) - s.val.nu*S.tape.deg B X ≤
  (S.charged B s s.val.width).price (S.view s Y) - s.val.nu*S.tape.deg B Y:=by
 refine telescope S.Fine H.fine_hn
  (λZ=>(S.charged B s s.val.width).price (S.view s Z) - s.val.nu*S.tape.deg B Z)
  s.val.nu ?_ ox oy hx hy le ab
 intro a b x y ox oy px py le _
 have q:=(H.quote py oy s le_rfl).le_zero ((S.tie.view_le_view s px.good py.good).mpr le)
  ((S.good_charged _ _ _).mpr (H.good_opt px ox s))
 rw [S.price_view_width px.good s (H.good_opt px ox s) s.val.width,
   S.price_view_width py.good s (H.good_opt py oy s) s.val.width] at q
 linear_combination q+mul_le_mul_of_nonneg_left (ox.bound py.small) s.val.nu_pos.le
private lemma price_opt (hx:S.Fine X) (ox:S.tape.Opt B a X) (s:S.menu) :
   s.val.nu*S.tape.deg B X<=(S.charged B s s.val.width).price (S.view s X):=by
 have bp:(S.charged B s s.val.width).price (S.view s ⊥)=0:=by
   rw [S.view_bot]
   exact Bundle.price_bot _
 rcases le_or_gt 0 a with ha|ha
 · simpa only [bp,Tape.deg_bot,mul_zero,sub_zero,sub_nonneg] using H.price_mono S.fine_bot (S.tape.opt_bot B) hx ox bot_le ha s
 · obtain rfl:X = ⊥ := bot_unique (ox.mono (S.tape.opt_bot B) ha)
   rw [bp];simp
lemma deg (hx:S.Fine X) (s:S.menu) :
  ↑(s.val.nu*S.tape.deg B X)<=(S.charged B s s.val.width).deg (S.view s X):=by
 obtain ⟨m,a,Y,d,hY,_,hd,h⟩:=S.heavy H hx
 by_contra! k
 obtain ⟨r,hr,kr⟩:=exists_between k
 lift r to ℝ using (bot_le.trans_lt hr).ne'
 refine hr.not_ge (((S.charged B s s.val.width).usc r).mem_of_tendsto
  ((S.tie.continuousOn s _ hx.good).tendsto.comp
   (tendsto_nhdsWithin_iff.mpr ⟨hY,Eventually.of_forall λi=>(h i).2.2.1.good⟩)) ?_)
 filter_upwards [(hd.const_mul s.val.nu).eventually_const_lt (WithBot.coe_lt_coe.mp kr)]
  with i hi
 obtain ⟨_,Hi,pi,ei,di⟩:=h i
 have oi:S.tape.Opt (m i :: B) (a i) (Y i):=ei.symm ▸ S.tape.opt_hn _ _
 have gi:=Hi.good_opt pi oi s
 change ↑r<=(S.charged B s s.val.width).deg (S.view s (Y i))
 rw [((S.good_charged B _ _).mpr gi).price,WithBot.coe_le_coe]
 refine hi.le.trans ((mul_le_mul_of_nonneg_left di s.val.nu_pos.le).trans
  ((Hi.price_opt pi oi s).trans ?_))
 exact (S.price_bite S.view B s (m i) _ gi).ge.trans'
  (le_add_of_nonneg_right (H.current.bite_nonneg s (m i) _))
end Valid
lemma Fine.good_view (hx:S.Fine X) (s):(S.slot s).Good (S.view s X) :=
 (S.good_charged [] s s.val.width).mp (bot_lt_iff_ne_bot.mp
  ((WithBot.bot_lt_coe _).trans_le (S.valid_nil.deg hx s)))
lemma Valid.price (H:S.Valid B) (hx:S.Fine X) (s:S.menu) :
  s.val.nu*S.tape.deg B X<=(S.charged B s s.val.width).price (S.view s X):=by
 have h:=H.deg hx s
 rwa [((S.good_charged B _ _).mpr (hx.good_view s)).price,WithBot.coe_le_coe] at h
end FinSum
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace Scale
open Growth HMeasure Lift
variable {D G:Scale} {I J:Obj} [Testable I] [Testable J]
open Lift Filter
set_option maxRecDepth 4096 in
private lemma epabs {j:ShelfModel.Stage} {x:Hy ℝ} {X:Sample->ℝ} (h:Rep j x X) :
  Rep j |x| (λi => |X i|):=by
 simpa only [abs_eq_max_neg] using pmax h (pn h)
set_option maxRecDepth 4096 in
private lemma epall {n:Hy ℕ} [Nonempty (HFin n)] {j:ShelfModel.Stage}
  {N:Sample->ℕ} (hn:Rep j n N) (x:∀ i,Fin (N i)) :
  Rep j (HDist.unif (HFin n))
   (λi=>FProb.uniform (Finset.univ:Finset (Fin (N i))) ⟨x i,Finset.mem_univ _⟩):=by
 have hu:=HFinset.rep_allS (rep_hfin hn) (inferInstance:HFinite (HFin n)).out (λ _=>inferInstance)
 have ha:Rep j (HFinset.univ (HFin n)) (λi=>(Finset.univ:Finset (Fin (N i)))):=by
  convert hu using 2
  · rfl
  congr 1
  exact Subsingleton.elim _ _
 exact HDist.rep_uniform (rep_hfin hn) ha _ (λi=>⟨x i,Finset.mem_univ _⟩)
set_option maxRecDepth 4096 in
private lemma epav {j:ShelfModel.Stage} {B:Sample->Type _} (hJ:Rep j J B)
  {P:HDist J} {Q:∀ z,FProb (B z)} (hp:Rep j P Q)
  {A:Sample->Type _} (hI:Rep j I A)
  {a:Arr (ProdObj I J) (fixed ℝ)} {g:∀ z,A z×B z->ℝ}
  (ha:Rep j a g) {u:I} {v:∀ z,A z} (hu:Rep j u v) :
  Rep j (hexpect P (λy=>a (ipair u y))) (λz=>(Q z).eval (λy=>g z (v z,y))) :=
 rep_heval hJ (HDist.rep_measure hJ hp) _ _
  (λ _ r _ h=>rep_ieval ((rep_prod hI hJ).reidx r) (zs ℝ) (ha.reidx r)
   (rep_ipair (hI.reidx r) (hJ.reidx r) (hu.reidx r) h))
set_option maxRecDepth 4096 in
private lemma epav2 {j:ShelfModel.Stage} {B:Sample->Type _} (hJ:Rep j J B)
  {A:Sample->Type _} (hI:Rep j I A)
  {a:Arr (ProdObj I J) (fixed ℝ)} {g:∀ z,A z×B z->ℝ}
  (ha:Rep j a g) {u:I} {v:∀ z,A z} (hu:Rep j u v)
  {n:Hy ℕ} [Nonempty (HFin n)] {N:Sample->ℕ} (hn:Rep j n N) (x:∀ i,Fin (N i))
  {s:Arr (HFin n) J} {t:∀ z,Fin (N z)->B z} (hs:Rep j s t) :
  Rep j (hexpect (HDist.unif (HFin n)) (λy=>a (ipair u (s y))))
   (λz=>(FProb.uniform (Finset.univ:Finset (Fin (N z))) ⟨x z,Finset.mem_univ _⟩).eval
    (λy=>g z (v z,t z y))) :=
 rep_heval (rep_hfin hn) (HDist.rep_measure (rep_hfin hn) (epall hn x)) _ _
  (λ _ r _ h=>rep_ieval ((rep_prod hI hJ).reidx r) (zs ℝ) (ha.reidx r)
   (rep_ipair (hI.reidx r) (hJ.reidx r) (hu.reidx r)
    (rep_ieval ((rep_hfin hn).reidx r) (hJ.reidx r) (hs.reidx r) h)))
set_option maxRecDepth 4096 in
private lemma epTransfer {q:Hy ℝ} {n:Hy ℕ} [Nonempty (HFin n)]
  (P:HDist J) (a:Arr (ProdObj I J) (fixed ℝ))
  (ab:∀ z, |a z| <= q) (b10:10<=q) (bl:hlog (hcard I)<=q)
  (l:q^8<=(n:Hy ℝ)) :
  ∃ x:Arr (HFin n) J, ∀ i,
    |hexpect (HDist.unif (HFin n)) (λk=>a (ipair i (x k)))
      - hexpect P (λj=>a (ipair i j))| <= 1/q:=by
 obtain ⟨j,T,U,hT,hU⟩:=pair_rep_hy I J
 obtain ⟨r₁,Q,hQ⟩:=(rep_std j ℝ).exists_rep q
 obtain ⟨r₂,N,hN⟩:=(rep_std r₁.stage ℕ).exists_rep n
 obtain ⟨r₃,F,hF⟩:=(rep_arr (rep_prod ((hT.reidx r₁).reidx r₂) ((hU.reidx r₁).reidx r₂)) (zs ℝ)).exists_rep a
 obtain ⟨r₄,M,hM⟩:=(rep_hDist (((hU.reidx r₁).reidx r₂).reidx r₃)).exists_rep P
 obtain ⟨r₅,X,_⟩:=(rep_hfin ((hN.reidx r₃).reidx r₄)).exists_rep (Classical.ofNonempty:HFin n)
 have ht:=((((hT.reidx r₁).reidx r₂).reidx r₃).reidx r₄).reidx r₅
 have hu:=((((hU.reidx r₁).reidx r₂).reidx r₃).reidx r₄).reidx r₅
 have hq:=(((hQ.reidx r₂).reidx r₃).reidx r₄).reidx r₅
 have hn:=((hN.reidx r₃).reidx r₄).reidx r₅
 have hf:=(hF.reidx r₄).reidx r₅
 have hm:=hM.reidx r₅
 let iT z:=T (r₁ (r₂ (r₃ (r₄ (r₅ z)))))
 let iU z:=U (r₁ (r₂ (r₃ (r₄ (r₅ z)))))
 let iF z:=F (r₄ (r₅ z))
 let iQ z:=Q (r₂ (r₃ (r₄ (r₅ z))))
 let iN z:=N (r₃ (r₄ (r₅ z)))
 have hh:Tr r₅.stage (∀ z, |a z| <= q) (λz=>∀ y:iT z×iU z, |iF z y| <= iQ z) :=
  zl (rep_prod ht hu) (λ _ r _ h =>
    ple (epabs (rep_ieval ((rep_prod ht hu).reidx r) (zs ℝ) (hf.reidx r) h)) (hq.reidx r))
 have he:=(ple (zs (10:ℝ)) hq).mp b10
 have hl:=(ple (rep_map Real.log (phnat (α:=ℝ) (rep_hcard ht))) hq).mp bl
 have hd:=(ple (pnp 8 hq) (phnat (α:=ℝ) hn)).mp l
 have hi:=(rep_finite ht).mp (Testable.finite:HFinite I).out
 apply (zw (q:=λz (x:Fin (iN z)->iU z)=>∀ i:iT z,
  |(FProb.uniform (Finset.univ:Finset (Fin (iN z))) ⟨X z,Finset.mem_univ _⟩).eval (λk=>iF z (i,x k))
     - (M (r₅ z)).eval (λy=>iF z (i,y))| <= 1/iQ z)
  (rep_arr (rep_hfin hn) hu) (λx r y h =>
    zl (ht.reidx r) (λi s v g=>ple
      (epabs (ps (epav2 ((hu.reidx r).reidx s) ((ht.reidx r).reidx s) ((hf.reidx r).reidx s) g
        ((hn.reidx r).reidx s) (λz=>X (r (s z))) (h.reidx s))
       (epav ((hu.reidx r).reidx s) ((hm.reidx r).reidx s) ((ht.reidx r).reidx s)
        ((hf.reidx r).reidx s) g)))
      (pd (zs (1:ℝ)) ((hq.reidx r).reidx s))))).mpr
 filter_upwards [hh.mp ab,he,hl,hd,hi] with z aa bb cc dd ii
 letI:Finite (iT z):=ii
 obtain ⟨x,_,g⟩:=(M (r₅ z)).empirical (I:=iT z) (λi y=>iF z (i,y)) bb
  (λi y _=>aa (i,y)) cc dd
 refine ⟨x,λi => ?_⟩
 have r:=FProb.eval_uniform (Finset.univ:Finset (Fin (iN z))) ⟨X z,Finset.mem_univ _⟩ (λk=>iF z (i,x k))
 have q1:=g i
 simp only [Finset.card_univ,Fintype.card_fin] at r
 exact (show |(FProb.uniform (Finset.univ:Finset (Fin (iN z))) ⟨X z,Finset.mem_univ _⟩).eval (λk=>iF z (i,x k)) -
   (M (r₅ z)).eval (λy=>iF z (i,y))| <= 1/iQ z by rw [r];exact q1)
set_option maxRecDepth 4096 in
lemma empirical (h:D<=G) (hI:D.Mod (hlog (hcard I)))
  (P:HDist J) (f:I->J->G.R) (lf:Legal f)
  (hf:∀ i j,D.Mod (f i j).val)
  (δ:G.R) (p:0<δ) (m:D.Mod δ.val⁻¹) :
  ∃ (K:Obj.{0}) (_:D.Small K) (_:G.Small K) (_:HFinite K) (_:Nonempty K)
   (x:(Arr K J)), ∀ i, |ravg (λk=>f i (x k)) - rexpect P (f i)| <= δ:=by
 obtain ⟨a,u⟩:=(show Legal (λz:(ProdObj I J)=>f (ifst z) (isnd z)) by exact (λw0=>(plot_fun (λw1 _ w3 w4=>(Plot.app (Plot.app (lf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))).approxRes
 have hg:=le_def.mp h
 have am z:D.Mod (a z):=by
  apply AlmostEq.bounded (g:=D.v) _ (hf (ifst z) (isnd z))
  exact λe=>u z (Grow.change e hg)
 obtain ⟨c,cm,_,ac⟩:=Legal.exists_mod_bound (by exact (λw0=>(legal_ieval_const a w0))) am
 let b:=max (max 10 c) (max (hlog (hcard I)) δ.val⁻¹)
 have bm:D.Mod b:=((show D.Mod 10 from D.mod_std 10).max cm).max (hI.max m)
 have b10:10<=b:=le_trans (le_max_left ..) (le_max_left ..)
 have bl:hlog (hcard I)<=b:=le_trans (le_max_left ..) (le_max_right ..)
 have d:1/b<=δ.val:=by
  rw [one_div]
  exact (inv_le_of_inv_le₀ (show 0<δ.val by simpa only [R.val_zero] using R.val_lt.mpr p) (le_trans (le_max_right ..) (le_max_right ..)))
 have ab z : |a z| <= b:=(ac z).trans ((le_max_right ..).trans (le_max_left ..))
 obtain ⟨n,l,r⟩:∃ n:(fixed ℕ),b^8<=(n:(fixed ℝ))/\(n:(fixed ℝ))<=b^8+1:=by
  generalize b=x at b10 ⊢
  (suffices q7:∀ (x:ℝ), ↑10<=x -> ∃ (n:ℕ),x^8 <= ↑n /\ ↑n<=x^8+1 by exact (zc (λw0=>(zx (x) (zs (ℝ)) (λw1 w2=>(zp (b10) (ple (zs (↑10)) w2) (λw3 w4=>(zb (zf (zw (zs (ℕ)) (λw5 w6 w7 w8=>(za (ple (pnp 8 ((w2.reidx w3).reidx w6)) (phnat (α:=ℝ) w8)) (ple (phnat (α:=ℝ) w8) (pa (pnp 8 ((w2.reidx w3).reidx w6)) (zs (1))))))) (λw5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro x b10
  exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity:0<=x^8)).le⟩
 have np:(0:(fixed ℝ))<n:=(pow_pos (by linarith only [b10]:0<b) 8).trans_le l
 have ne:Nonempty (HFin n):=by (suffices q7:∀ (n:ℕ),(0:ℝ) < ↑n->Nonempty (Fin n) by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zp (np) (plt (zs (0)) (phnat (α:=ℝ) w2)) (λw3 w4=>(zb (zf (zj (rep_hfin (w2.reidx w3))) (λw5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro n np;exact ⟨⟨0,by exact_mod_cast np⟩⟩
 have ks:D.Small (HFin n):=⟨inferInstance,by rw [hcard_hFin];exact Mod.of_between ((bm.pow 8).add D.mod_one) np.le r⟩
 have ks':G.Small (HFin n):=⟨inferInstance,(D.small_mod _).mono h⟩
 obtain ⟨x,k⟩:∃ x:(Arr (HFin n) J), ∀ i,
   |hexpect (HDist.unif (HFin n)) (λk=>a (ipair i (x k)))
    - hexpect P (λj=>a (ipair i j))| <= 1/b:=by
  exact epTransfer P a ab b10 bl l
 refine ⟨_,ks,ks',inferInstance,ne,x,λi => ?_⟩
 have e j:(AlmostEq G.v (a (ipair i j)) ((f i j).val)):=by simpa using u (ipair i j)
 have ap:(AlmostEq G.v (hexpect P (λj=>a (ipair i j))) ((rexpect P (f i)).val)) :=
  reval_approx _ (by exact (λw0=>(plot_fun (λw1 _ w3 w4=>(Plot.app (legal_ieval_const a w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) e
 have tk:Testable (HFin n):=Small.testable G _
 have ax:(AlmostEq G.v (hexpect (HDist.unif (HFin n)) (λk=>a (ipair i (x k)))) ((ravg λk=>f i (x k)).val)) :=
  reval_approx _ (by exact (λw0=>(plot_fun (λw1 _ w3 w4=>(Plot.app (legal_ieval_const a w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Plot.app (legal_ieval_const x w1) w4)))))))) (λ _=>e _)
 have mx:=AlmostEq.bounded ax (R.mod _)
 have mp:=AlmostEq.bounded ap (R.mod _)
 have o:=(res_le_iff (Mod.abs (Mod.sub mx mp)) δ.mod).mpr (AlmostLE.of_le ((k i).trans d))
 rw [res_abs (Mod.sub mx mp),res_sub mx mp,res_eq ax,res_eq ap,res_val] at o
 exact o
end Scale
end RankCircuits.NSA
end OAI.NumberTheory
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
universe u
variable {Γ:Type u}
variable {g:Γ->Rod.InkHub} {D:Context Γ}
 {c:z.Cell p} {k:∀ t,Rod.InkCell (g t)} {s:Slot} {S:Γ->Stamp}
lemma cellPanesVal (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hs: Val D s (a:=λ _=>Stamp) S) :
   Val D (c.panes s) (a:=λ _=>ℕ) (λt=>((k t).room (S t)).m):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hc
   · exact hs
 all_goals rfl
lemma cellPulseVal {d:z.Pulse p} {f:∀ t,Rod.InkCell (g t)->ℕ}
   (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hd: Val D d (a:=λt=>Rod.InkCell (g t)->ℕ) f) :
   Val D (d c) (a:=λ _=>ℕ) (λt=>f t (k t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · apply Rod.inkTypeD
           · exact hg
           rfl
       · exact constV
     · exact hd
   · exact hc
 all_goals rfl
lemma deltaVal {g:Γ->Rod.InkHub} {i:Γ->Type} {D:Context Γ}
  {K L:z.soil p} {c:z.Cell p} {k:∀ t,Rod.InkCell (g t)}
  {F G:∀ t,(Rod.InkChart (g t)).Land (i t)}
  {f a:Γ->ℝ}
  (hg: Model D (z.landSpace p).e g)
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hK: Val D K (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
  (hL: Val D L (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G)
  (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k)
  (hf: Val D c.freq (a:=λ _=>ℝ) f)
  (ha: Val D z.area (a:=λ _=>ℝ) a) :
  Val D (z.delta K L c) (a:=λ _=>ℝ)
   (λt=>Atlas.len (F t) (G t) (k t)/f t/a t -
    Atlas.len (G t) (F t) (k t)/f t/a t):=by
 have h₁:=chipLenVal hg hi hK hL hc
 have h₂:=chipLenVal hg hi hL hK hc
 exact mapV₂ (u:=λx y:ℝ=>x-y)
  (mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x/y) h₁ hf) ha)
  (mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x/y) h₂ hf) ha)
end
set_option maxHeartbeats 470000 in
private abbrev Ftdeltagust0:=(a:BerthAxis)×(Rod.InkCell a.1->ℕ)
private abbrev Ftdeltagust1:=(_:Ftdeltagust0)×Stamp
private abbrev Ftdeltagust2:=(_:Ftdeltagust1)×Gauge
private abbrev Ftdeltagust3:=(a:Ftdeltagust2)×Rod.InkCell a.1.1.1.1
set_option maxHeartbeats 470000 in
lemma delta_gust (s a) (d:z.Pulse p) (c) :
  z.delta ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a) c =
   c.height (d c)*z.runs (c.panes s):=by
 let D:Context Ftdeltagust3:=adLand (adLand (adLand (adLand (z.landAxis p z.L) d) s) a) c
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=(prev (prev here2))
 have hd: Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1->ℕ)) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.2):=here
 have hB:=z.berthVal hg hi hs ha
 have hA:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.gustVal hg hd)) hB
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1):=(prev (prev (prev (prev (prev (prev (prev here2)))))))
 have hn: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.2):=(prev (prev (prev (prev (prev here2)))))
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.2):=(prev (prev (prev (prev (prev (prev here2))))))
 have hArea:=z.axisAreaVal (g:=λt=>t.1.1.1.1.1) hk hn hi
 have hf:=z.cellFreqVal hg hc
 have hm:=z.cellPanesVal hg hc hs
 have hnr:=mapV (u:=λn:ℕ=>(n:ℝ)) hn
 have hmr:=mapV (u:=λn:ℕ=>(n:ℝ)) hm
 have hruns:=mapV₂ (u:=λx y:ℝ=>x/y) hmr hnr
 have hdc:=mapV (u:=λn:ℕ=>(n:ℝ)) (z.cellPulseVal hg hc hd)
 have htick:=z.cellTickVal hg hc
 have hu:=mapV₂ (u:=λx y:ℝ=>x*y) hdc htick
 have hh:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x/y) hu hf) hnr
 have hR:=mapV₂ (u:=λx y:ℝ=>x*y) hh hruns
 have hZ:=z.deltaVal hg hi hA hB hc hf hArea
 have hfin:=z.finite.out
 have he:=z.nonempty
 have hz:=z.n_pos
 revert hfin he hz
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (impV (inhabitedV hi)
  (impV (ltAt (constV (x:=(0:ℕ))) hn) (eqV hZ hR)))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,d⟩,s⟩,a⟩,c⟩ hfin he hz
 letI:=hfin
 letI:=he
 simp only [FieldAt]
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,gap_lanes]
 rw [(((c.room s).fee_U.of_link ((c.room s).link a)).pow _).2]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have cardnz:(Nat.card L:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=L)).ne'
 field_simp [cardnz]
private abbrev Ftdeltaballast0:=(_:BerthAxis)×ℤ
private abbrev Ftdeltaballast1:=(_:Ftdeltaballast0)×Stamp
private abbrev Ftdeltaballast2:=(_:Ftdeltaballast1)×Gauge
private abbrev Ftdeltaballast3:=(a:Ftdeltaballast2)×Rod.InkCell a.1.1.1.1
set_option maxHeartbeats 470000 in
lemma delta_ballast (s a e) (c:z.Cell p) :
  z.delta ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth s a))) (z.berth s a) c =
   z.fare p e*z.runs (c.panes s)/c.pitch s:=by
 let D:Context Ftdeltaballast3:=adLand (adLand (adLand (adLand (z.landAxis p z.L) e) s) a) c
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=(prev (prev here2))
 have he: Val D e (a:=λ _=>ℤ) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.2):=here
 have hB:=z.berthVal hg hi hs ha
 have hA:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg he)) hB
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1):=(prev (prev (prev (prev (prev (prev (prev here2)))))))
 have hn: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.2):=(prev (prev (prev (prev (prev here2)))))
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.2):=(prev (prev (prev (prev (prev (prev here2))))))
 have hArea:=z.axisAreaVal (g:=λt=>t.1.1.1.1.1) hk hn hi
 have hf:=z.cellFreqVal hg hc
 have hm:=z.cellPanesVal hg hc hs
 have hnr:=mapV (u:=λn:ℕ=>(n:ℝ)) hn
 have hmr:=mapV (u:=λn:ℕ=>(n:ℝ)) hm
 have hruns:=mapV₂ (u:=λx y:ℝ=>x/y) hmr hnr
 have hee:=mapV (u:=λn:ℤ=>(n:ℝ)) he
 have hlogp:=mapV (u:=Real.log) (mapV (u:=λn:ℕ=>(n:ℝ)) (mapV (u:=λp:Nat.Primes=>p.val) hp))
 have hfare:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x*y) hee hlogp) hnr
 have hpitch:=z.cellPitchVal hg hc hs
 have hR:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x*y) hfare hruns) hpitch
 have hZ:=z.deltaVal hg hi hA hB hc hf hArea
 have hfin:=z.finite.out
 have he:=z.nonempty
 have hz:=z.n_pos
 revert hfin he hz
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (impV (inhabitedV hi)
  (impV (ltAt (constV (x:=(0:ℕ))) hn) (eqV hZ hR)))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,e⟩,s⟩,a⟩,c⟩ hfin he hz
 letI:=hfin
 letI:=he
 simp only [FieldAt]
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,gap_lanes]
 rw [(((c.room s).fee_P.of_link ((c.room s).link a)).zpow _).2,zpow_neg,
  Atlas.Chip.freq,rho]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have cardnz:(Nat.card L:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=L)).ne'
 field_simp [cardnz]
private abbrev Ftdeltasep0:=(_:BerthAxis)×Stamp
private abbrev Ftdeltasep1:=(a:Ftdeltasep0)×Rod.InkCell a.1.1
set_option maxHeartbeats 470000 in
lemma delta_sep (s) (c:z.Cell p) :
  z.delta (z.plain s) (z.berth s .sep) c =
    z.k.diff p/2*z.runs (c.panes s)^2/c.pitch s:=by
 let D:Context Ftdeltasep1:=adLand (adLand (z.landAxis p z.L) s) c
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.2):=here
 have hA:=z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))
 have hB:=z.berthVal hg hi hs (constV (x:=(⟨1,0⟩:Gauge)))
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1):=(prev (prev (prev (prev (prev here2)))))
 have hn: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.2):=(prev (prev (prev here2)))
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.2):=(prev (prev (prev (prev here2))))
 have hArea:=z.axisAreaVal (g:=λt=>t.1.1.1) hk hn hi
 have hf:=z.cellFreqVal hg hc
 have hm:=z.cellPanesVal hg hc hs
 have hnr:=mapV (u:=λn:ℕ=>(n:ℝ)) hn
 have hmr:=mapV (u:=λn:ℕ=>(n:ℝ)) hm
 have hruns:=mapV₂ (u:=λx y:ℝ=>x/y) hmr hnr
 have hdiff: Val D (z.k.diff p) (a:=λ _=>ℝ)
    (λt=>diffLog (FieldAt t.1.1.1).K t.1.1.1.1.1.1.2):=by
  apply dataD
  · apply pushV
    · apply pushV
      · exact emptyV
      · exact hk
    · exact hp
  all_goals rfl
 have hhalf:=mapV₂ (u:=λx y:ℝ=>x/y) hdiff (constV (x:=(2:ℝ)))
 have hsq:=mapV (u:=λx:ℝ=>x^2) hruns
 have hpitch:=z.cellPitchVal hg hc hs
 have hR:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x*y) hhalf hsq) hpitch
 have hZ:=z.deltaVal hg hi hA hB hc hf hArea
 have hfin:=z.finite.out
 have he:=z.nonempty
 have hz:=z.n_pos
 revert hfin he hz
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (impV (inhabitedV hi)
  (impV (ltAt (constV (x:=(0:ℕ))) hn) (eqV hZ hR)))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,s⟩,c⟩ hfin he hz
 letI:=hfin
 letI:=he
 simp only [FieldAt]
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,gap_lanes]
 have h:c.P.gap ((c.room s).rack 0) ((c.room s).rack 1)=_:=c.P.gap_sep _ _
 rw [h,zpow_neg,Atlas.Chip.freq,rho]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have cardnz:(Nat.card L:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=L)).ne'
 field_simp [cardnz]
end Params
end Square
namespace Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def SplitJoint (s t:Stamp):=∀ c:A.Chip,(c.room s).SplitJoint (c.room t)
def joint {I:Type} (s t:Stamp):A.Land I :=
 λc=>lanes I ((c.room s).lock (c.room t))
def slit {I:Type} (s t:Stamp):A.Land I :=
 λc=>lanes I ((c.room s).slit (c.room t))
lemma LensMatch.split {s t k} (h:A.LensMatch s t k):A.SplitJoint s t:=by
 intro c
 by_cases l:c.Lit t
 · exact Cabin.split_of (h.lt l)
 · exact Cabin.split_off (h.off l).1 (h.off l).2
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def SplitJoint (s t:Slot) (p:HPrime):Prop :=
 (by refine (pred (adLand (adLand (z.landSpace p) s) t) ?_);exact (λρ=>Atlas.SplitJoint (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
def joint (s t:Slot):z.soil p:=(by refine (imLand (adLand (adLand (z.landAxis p z.L) s) t) _).pick ?_;exact (λρ=>Atlas.joint (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2))
def slit (s t:Slot):z.soil p:=(by refine (imLand (adLand (adLand (z.landAxis p z.L) s) t) _).pick ?_;exact (λρ=>Atlas.slit (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2))
abbrev freejoint (s t:Slot):z.soil p:=z.plain s⊓z.plain t
lemma jointVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {s:Slot} {S:∀ t:Γ,Stamp}
   {t:Slot} {T:∀ t:Γ,Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hI: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λt=>Stamp) S)
   (ht: Val D t (a:=λt=>Stamp) T)
  : Val D (z.joint (p:=p) s t) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
       (λt=>(Rod.InkChart (g t)).joint (I:=i t) (S t) (T t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hs
   · exact ht
 all_goals rfl
lemma slitVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {s:Slot} {S:∀ t:Γ,Stamp}
   {t:Slot} {T:∀ t:Γ,Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hI: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λt=>Stamp) S)
   (ht: Val D t (a:=λt=>Stamp) T)
  : Val D (z.slit (p:=p) s t) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
       (λt=>(Rod.InkChart (g t)).slit (I:=i t) (S t) (T t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hs
   · exact ht
 all_goals rfl
lemma splitVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {s t:Slot} {S T:Γ->Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hs: Val D s (a:=λ _=>Stamp) S)
   (ht: Val D t (a:=λ _=>Stamp) T) :
   Pin21.Rel D (z.SplitJoint s t p) (λu=>(Rod.InkChart (g u)).SplitJoint (S u) (T u)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hs
   · exact ht
 all_goals rfl
private abbrev Ftjointswap0:=(_:BerthAxis)×Stamp
private abbrev Ftjointswap1:=(_:Ftjointswap0)×Stamp
lemma joint_swap (s t):z.joint (p:=p) s t=z.joint t s:=by
 let D:Context Ftjointswap1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (z.jointVal hg hi hs ht) (z.jointVal hg hi ht hs)⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩
 funext c;unfold Atlas.joint;rw [Cabin.lock_swap]
lemma freejoint_swap (s t):z.freejoint (p:=p) s t=z.freejoint t s:=inf_comm _ _
private abbrev Ftjointle0:=(_:BerthAxis)×Stamp
private abbrev Ftjointle1:=(_:Ftjointle0)×Stamp
lemma joint_le (s t):z.joint (p:=p) s t<=z.freejoint s t:=by
 let D:Context Ftjointle1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi (z.jointVal hg hi hs ht) (z.landInfVal hg hi (z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))) (z.berthVal hg hi ht (constV (x:=(⟨0,0⟩:Gauge)))))⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩
 intro c;simp only [Atlas.joint,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero];apply lanes_mono;exact c.P.lat_double ..
lemma joint_plain (s t):z.joint (p:=p) s t<=z.plain s :=
 (z.joint_le s t).trans inf_le_left
private abbrev Ftearthjoint0:=(_:BerthAxis)×Stamp
private abbrev Ftearthjoint1:=(_:Ftearthjoint0)×Stamp
lemma earth_joint (s t):z.earth (p:=p)<=z.joint s t:=by
 let D:Context Ftearthjoint1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi (z.earthVal hg hi) (z.jointVal hg hi hs ht)⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩
 intro c;exact lanes_mono _ (c.P.O_lat _)
private abbrev Ftghostslit0:=(_:BerthAxis)×Stamp
private abbrev Ftghostslit1:=(_:Ftghostslit0)×Stamp
lemma ghost_slit (s t):z.ghost (p:=p) s<=z.slit s t:=by
 let D:Context Ftghostslit1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi (z.ghostVal hg hi hs) (z.slitVal hg hi hs ht)⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩
 intro c;exact lanes_mono _ (c.P.on_cut ..)
variable {z} {s t:Slot}
lemma Pairing.split {k} (h:z.Pairing s t p k):z.SplitJoint s t p:=by
 have m:=h.fit
 revert m
 refine (askMass (adLand (adLand (adLand (z.landSpace p) s) t) k) _).use ?_
 exact λ _ m=>Atlas.LensMatch.split _ m
namespace SplitJoint
variable (h:z.SplitJoint s t p)
include h
private abbrev Ftswap0:=(_:BerthAxis)×Stamp
private abbrev Ftswap1:=(_:Ftswap0)×Stamp
lemma swap:z.SplitJoint t s p:=by
 let D:Context Ftswap1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (z.splitVal hg hs ht) (z.splitVal hg ht hs)⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩ h
 intro c;exact Fork.symm (h c)
private abbrev Ftjointeq0:=(_:BerthAxis)×Stamp
private abbrev Ftjointeq1:=(_:Ftjointeq0)×Stamp
lemma joint_eq:z.joint (p:=p) s t=z.earth⊔(z.ghost s⊓z.ghost t):=by
 let D:Context Ftjointeq1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (z.splitVal hg hs ht) (eqV (z.jointVal hg hi hs ht) (z.landSupVal hg hi (z.earthVal hg hi) (z.landInfVal hg hi (z.ghostVal hg hi hs) (z.ghostVal hg hi ht))))⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩ h
 funext c;simp only [Atlas.joint,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero]
 have e:c.P.I ((c.room s).code*(c.room t).code) =
   (c.room s).ghost⊓(c.room t).ghost :=
  le_antisymm
   (le_inf (c.P.I_mono (dvd_mul_right ..)) (c.P.I_mono (dvd_mul_left ..)))
   (λ _ a=>c.P.mem_I.mpr (Fork.combine_zero (h c)
    (c.P.mem_I.mp a.1) (c.P.mem_I.mp a.2)))
 rw [← e]
 rfl
lemma ghost_joint (u:z.Wind p) :
  z.ghost s⊓z.ghost t<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.joint s t)):=by
 rw [h.joint_eq,Wind.sup,Wind.inf,z.ghost_wind,z.ghost_wind]
 exact le_sup_right
lemma joint_roof (u:z.Wind p) :
  z.joint s t<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.joint s t))⊔z.earth :=
 le_trans (le_of_eq h.joint_eq)
  (sup_le le_sup_right ((h.ghost_joint u).trans le_sup_left))
lemma sends_joint {r:z.Pen p} (m:r.Sends z.earth z.earth) :
  r.Sends (z.joint s t) (z.joint s t):=by
 rw [h.joint_eq]
 exact (m.to le_sup_left).sup ((((z.ghost_sends r s).on inf_le_left).inf
  ((z.ghost_sends r t).on inf_le_right)).to le_sup_right)
lemma joint_mono {a b} (l:a <= s) (m:b<=t) (g:z.SplitJoint a b p) :
  z.joint (p:=p) s t<=z.joint a b:=by
 rw [h.joint_eq,g.joint_eq]
 exact sup_le_sup le_rfl (inf_le_inf (z.ghost_mono l) (z.ghost_mono m))
end SplitJoint
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open Classical
def altitude (s:Stamp) (c:A.Chip):ℝ :=
 if c.Lit s then (c.freq s)⁻¹ else 0
lemma altitude_clip {s:Stamp} (e:s.b<=b) :
  s.toBand.mu - A.measure.eval (A.altitude s)∈Set.Icc 0 (2*(A.g.err/s.a)):=by
 let f (i):=(rho p (A.g.lap s.toBand i)*(A.g.cell i).b)⁻¹
 have t:A.altitude s=(λc=>if A.Fog s.a s.b c then f c.i else 0):=by
  funext c;rw [altitude,Chip.fog_lit]
  split
  · rw [Chip.freq,Chip.slot_lap ‹_› e]
  · rfl
 rw [t,A.fog_sum s.toBand f]
 convert A.g.clip_mu (Chip.slim _ s) using 3
 rename_i i _
 dsimp [f]
 field_simp [(A.g.cell i).pos'.ne']
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def altitude (s:Slot) (c:z.Cell p):fixed ℝ:=(by refine (imLand (adLand (adLand (z.landSpace p) s) c) _).pick ?_;exact (λρ=>Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
variable {s:Slot}
lemma altitude_mass (hs:z.Live s) :
  (AlmostEq z.G.v (heval (z.cloud p) (z.altitude s)) ((s.a⁻¹ - s.b⁻¹))):=by
 obtain ⟨l,r⟩:let d:=s.a⁻¹ - s.b⁻¹ - heval (z.cloud p) (z.altitude s);
   0<=d/\d<=2*(z.dust p/s.a):=by
  have e:s.b<=z.bar :=
  s.b_le.trans (B35.far ((B35.twoMod z.d).mul hs.mod.1) z.gaps_d.2 z.gaps.2.2.1).le
  revert e
  refine (askMass (adLand (z.landSpace p) s) _).use ?_
  intro t e
  exact (Rod.InkChart t.1).altitude_clip e
 have dm:=hs.mod.2.1.mono ((B35.gap z.gaps_d.2 z.on_r.2).trans (z.on_h.2.le.trans z.on_G.2.1.le))
 have ht:=((z.dustTiny p).mul_mod dm).mul_mod (B35.twoMod z.G)
 rw [mul_comm _ 2,← div_eq_mul_inv] at ht
 apply AlmostEq.symm
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg l).le.trans (r.trans (le_abs_self _)))) ht
lemma native_altitude:Native (z.altitude (p:=p) s):=by
 let D:=adLand (z.landSpace p) s
 let F:=imLand D (Arr (z.chip p) (fixed ℝ))
 refine ⟨F.pick (λt=>(Rod.InkChart t.1).altitude t.2), ?_⟩
 intro c
 refine (askLand (adLand D c) _).use ?_
 exact λ _=>rfl
lemma altitude_on {c:z.Cell p} (h:c.Lit s):z.altitude s c=(c.pitch s)⁻¹:=by
 revert h
 refine (askMass (adLand (adLand (z.landSpace p) s) c) _).use ?_
 exact λ _ h=>ite_eq_left h
lemma altitude_off {c:z.Cell p} (h:¬ c.Lit s):z.altitude s c=0:=by
 revert h
 refine (askMass (adLand (adLand (z.landSpace p) s) c) _).use ?_
 exact λ _ h=>ite_eq_right h
lemma altitude_total (hp:z.Has p) (hs:z.Live s)
   {d:(fixed ℝ)} (md:z.G.Mod d) (f:z.Cell p->(fixed ℝ)) (hf:Native f)
   (on:∀ c:z.Cell p,c.Lit s->(AlmostEq z.G.v (f c) (d/c.pitch s)))
   (off:∀ c:z.Cell p, ¬ c.Lit s->(AlmostEq z.G.v (f c) 0)) :
   (AlmostEq z.G.v (heval (z.cloud p) f) (d*(s.a⁻¹ - s.b⁻¹))):=by
 have:=z.mod_cloud hp
 refine (λ(h:(AlmostEq z.G.v (heval (z.cloud p) f) _))=>h.trans) ?_ ((z.altitude_mass (p:=p) hs).mul_left md)
 rw [← eval_mulNative (f:=z.altitude (p:=p) s) (hf:=z.native_altitude)]
 apply eval_aeqNative _ (z.G.mod_mass (z.cloud p)) hf (native_mul_const d z.native_altitude)
 intro (c:z.Cell p) _
 by_cases h:c.Lit s
 · rw [z.altitude_on h,
    <- div_eq_mul_inv]
   exact on c h
 · rw [z.altitude_off h,mul_zero]
   exact off c h
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {I:Type} [Fintype I]
abbrev Msg (k₀:StationField) (p:Nat.Primes) (I:Type) :=
 FinEmb k₀.K p->Gal(k₀.K/ℚ)->Matrix I I k₀.K
def Note (s:Stamp) (r:A.Rod I I) (M:Msg k₀ p I) :=
 ∀ c:A.Chip,(c.room s).Letter (r c) (M c.v)
def poem (s:Stamp) (M:Msg k₀ p I):A.Rod I I :=
 λc=>(c.room s).poem (M c.v)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Classical
abbrev MsgAt (x:Rod.InkHub) (I:Type):=Atlas.Msg (FieldAt x) x.1.1.1.2 I
abbrev NoteStep:=(_:BerthAxis)×Stamp
private abbrev NoteLine:=(t:NoteStep)×(Rod.InkChart t.1.1).Rod t.1.2 t.1.2
private abbrev NoteGrid:=(t:NoteLine)×MsgAt t.1.1.1 t.1.1.2
abbrev PoemGrid:=(t:NoteStep)×MsgAt t.1.1 t.1.2
private def noteRead (x:Rod.InkHub) (I:Type) (s:Stamp) (r:(Rod.InkChart x).Rod I I)
  (M:MsgAt x I):Prop :=
 if h:Finite I then
  letI := @Fintype.ofFinite _ h
  Atlas.Note (Rod.InkChart x) s r M
 else False
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
def Note (s:Slot) (r:z.Pen p) (M:z.localMat p):Prop :=
 readProp NoteGrid (λt=>noteRead t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2)
  (push NoteLine (λt=>MsgAt t.1.1.1 t.1.1.2) (z.localMat p)
   (push NoteStep (λt=>(Rod.InkChart t.1.1).Rod t.1.2 t.1.2) (z.rods p z.L z.L)
    (push BerthAxis (λ _=>Stamp) (fixed Stamp)
     (push Rod.InkHub (λ _=>Type) (fixed (Type 0)) (z.landSpace p).e z.L) s) r) M)
def poemRead (x:Rod.InkHub) (I:Type) (s:Stamp) (M:MsgAt x I):(Rod.InkChart x).Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite _ h
  Atlas.poem (Rod.InkChart x) s M
 else Atlas.Rod.zero
def poem (s:Slot) (M:z.localMat p):z.Pen p :=
 read PoemGrid (λt=>(Rod.InkChart t.1.1.1).Rod t.1.1.2 t.1.1.2)
  (λt=>poemRead t.1.1.1 t.1.1.2 t.1.2 t.2)
  (push NoteStep (λt=>MsgAt t.1.1 t.1.2) (z.localMat p)
   (push BerthAxis (λ _=>Stamp) (fixed Stamp)
    (push Rod.InkHub (λ _=>Type) (fixed (Type 0)) (z.landSpace p).e z.L) s) M)
  (z.rods p z.L z.L) (by
   let D:Context PoemGrid:=adLand (adLand (z.landAxis p z.L) s) M
   have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
   have hg: Model D (z.landSpace p).e (λt=>t.1.1.1) :=
    modelStepLand (modelStepLand (modelStepLand selfModelLand))
   have ht: Val D (z.rods p z.L z.L) (a:=λ _=>Type)
      (λt=>(Rod.InkChart t.1.1.1).Rod t.1.1.2 t.1.1.2):=by
    apply Rod.inkTypeD
    · apply pushV
      · apply pushV
        · exact hg
        · exact hi
      · exact hi
    all_goals rfl
   obtain ⟨j,u,good⟩:=D.ok
   exact OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.fits _ _ _ _ _ _ (D.sound good) (ht.get good))
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {s:Slot} {S:Γ->Stamp} {r:z.Pen p} {A B:z.localMat p} {M:z.mat}
 {R:∀ t,(Rod.InkChart (g t)).Rod (i t) (i t)}
 {U V:∀ t,MsgAt (g t) (i t)} {T:∀ t,MatrixAt (g t) (i t)}
private lemma noteRaw (hg: Model D (z.landSpace p).e g)
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λ _=>Stamp) S)
   (hr: Val D r (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t)) R)
   (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
   Pin21.Rel D (z.Note s r A)
     (λt=>noteRead (g t) (i t) (S t) (R t) (U t)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hs
     · exact hr
   · exact hA
 all_goals rfl
lemma noteVal (hg: Model D (z.landSpace p).e g)
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hs: Val D s (a:=λ _=>Stamp) S)
  (hr: Val D r (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t)) R)
  (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
  Pin21.Rel D (z.Note s r A)
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);
    Atlas.Note (Rod.InkChart (g t)) (S t) (R t) (U t)):=by
 have H:=z.noteRaw hg hi hs hr hA
 have e:(λt=>noteRead (g t) (i t) (S t) (R t) (U t)) =
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);
    Atlas.Note (Rod.InkChart (g t)) (S t) (R t) (U t)):=by
  funext t
  unfold noteRead
  rw [dif_pos (hf.get t)]
 exact laterV H e
private lemma poemRaw (hg: Model D (z.landSpace p).e g)
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λ _=>Stamp) S)
   (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
   Val D (z.poem s A) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
     (λt=>poemRead (g t) (i t) (S t) (U t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hi
     · exact hs
   · exact hA
 all_goals rfl
lemma poemVal (hg: Model D (z.landSpace p).e g)
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hs: Val D s (a:=λ _=>Stamp) S)
  (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
  Val D (z.poem s A) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);
    Atlas.poem (Rod.InkChart (g t)) (S t) (U t)):=by
 have H:=z.poemRaw hg hi hs hA
 refine laterValMass H ?_
 funext t
 unfold poemRead
 rw [dif_pos (hf.get t)]
abbrev PrimeAt (x:Rod.InkHub):=x.1.1.1.2
lemma finEmbVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t))) :
   Val D (z.k.fin p) (a:=λ _=>Type)
     (λt=>FinEmb (FieldAt (g t)).K (PrimeAt (g t))):=by
 apply Rod.inkTypeD
 · apply pushV
   · apply pushV
     · exact emptyV
     · exact hk
   · exact hp
 all_goals rfl
lemma galVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t))) :
   Val D z.k.Gal (a:=λ _=>Type) (λt=>Gal((FieldAt (g t)).K/ℚ)):=by
 apply Rod.inkTypeD
 · apply pushV
   · exact emptyV
   · exact hk
 all_goals rfl
lemma matVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i) :
   Val D z.mat (a:=λ _=>Type) (λt=>MatrixAt (g t) (i t)):=by
 apply Rod.inkTypeD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hk
     · exact hi
   · exact hi
 all_goals rfl
lemma branchVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i) :
   Val D z.branch (a:=λ _=>Type)
     (λt=>Gal((FieldAt (g t)).K/ℚ)->MatrixAt (g t) (i t)):=by
 apply Rod.inkTypeD
 · apply pushV
   · apply pushV
     · exact emptyV
     · exact z.galVal (g:=g) hk
   · exact z.matVal (g:=g) hk hi
 all_goals rfl
lemma vertVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hM: Val D M (a:=λt=>MatrixAt (g t) (i t)) T) :
   Val D (z.vert M) (a:=λt=>Gal((FieldAt (g t)).K/ℚ)->MatrixAt (g t) (i t))
     (λt _=>T t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact z.galVal (g:=g) hk
     · exact z.matVal (g:=g) hk hi
   · exact hM
 all_goals rfl
lemma verticalVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hM: Val D M (a:=λt=>MatrixAt (g t) (i t)) T) :
   Val D (z.vertical p M) (a:=λt=>MsgAt (g t) (i t))
     (λt _ _=>T t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact z.finEmbVal (g:=g) hk hp
     · exact z.branchVal (g:=g) hk hi
   · exact z.vertVal (g:=g) hk hi hM
 all_goals rfl
lemma penAxisVal (hg: Model D (z.landSpace p).e g)
   (hi: Val D z.L (a:=λ _=>Type) i) :
   Val D (z.rods p z.L z.L) (a:=λ _=>Type) (λt=>(Rod.InkChart (g t)).Rod (i t) (i t)):=by
 apply Rod.inkTypeD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hi
 all_goals rfl
lemma msgAxisVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi: Val D z.L (a:=λ _=>Type) i) :
  Val D (z.localMat p) (a:=λ _=>Type) (λt=>MsgAt (g t) (i t)):=by
 exact ⟨λw=>rep_arr ((z.finEmbVal (g:=g) hk hp).get w)
  (rep_arr ((z.galVal (g:=g) hk).get w) ((z.matVal (g:=g) hk hi).get w))⟩
lemma matZeroVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i) :
   Val D (0:z.mat) (a:=λt=>MatrixAt (g t) (i t)) (λ _=>0):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hk
     · exact hi
   · exact hi
 all_goals rfl
private lemma rawMsgAdd {k:NF} {P Q I:NSA.Obj.{0}} {X Y:Arr P (Arr Q (NF.mat k I I))}
   {K:Γ->StationField} {p q j:Γ->Type}
   {F G:∀ t,p t->q t->Matrix (j t) (j t) (K t).K}
   (hk: Val D k (a:=λ _=>StationField) K)
   (hp: Val D P (a:=λ _=>Type) p)
   (hq: Val D Q (a:=λ _=>Type) q)
   (hi: Val D I (a:=λ _=>Type) j)
   (hX: Val D X (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) F)
   (hY: Val D Y (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) G) :
   Val D (NF.locAdd k P Q I X Y)
     (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K)
     (λt=>F t+G t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · exact emptyV
             · exact hk
           · exact hp
         · exact hq
       · exact hi
     · exact hX
   · exact hY
 all_goals rfl
lemma msgAddVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U)
  (hB: Val D B (a:=λt=>MsgAt (g t) (i t)) V) :
  Val D (A+B) (a:=λt=>MsgAt (g t) (i t))
   (λt=>U t+V t):=by
 exact rawMsgAdd (X:=A) (Y:=B) (F:=U) (G:=V) (K:=λt=>FieldAt (g t)) (p:=λt=>FinEmb (FieldAt (g t)).K (PrimeAt (g t))) (q:=λt=>Gal((FieldAt (g t)).K/ℚ)) (j:=i) hk (z.finEmbVal (g:=g) hk hp) (z.galVal (g:=g) hk) hi hA hB
private lemma rawMsgSub {k:NF} {P Q I:NSA.Obj.{0}} {X Y:Arr P (Arr Q (NF.mat k I I))}
   {K:Γ->StationField} {p q j:Γ->Type}
   {F G:∀ t,p t->q t->Matrix (j t) (j t) (K t).K}
   (hk: Val D k (a:=λ _=>StationField) K)
   (hp: Val D P (a:=λ _=>Type) p)
   (hq: Val D Q (a:=λ _=>Type) q)
   (hi: Val D I (a:=λ _=>Type) j)
   (hX: Val D X (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) F)
   (hY: Val D Y (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) G) :
   Val D (NF.locSub k P Q I X Y)
     (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K)
     (λt=>F t - G t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · exact emptyV
             · exact hk
           · exact hp
         · exact hq
       · exact hi
     · exact hX
   · exact hY
 all_goals rfl
lemma msgSubVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U)
  (hB: Val D B (a:=λt=>MsgAt (g t) (i t)) V) :
  Val D (A - B) (a:=λt=>MsgAt (g t) (i t))
   (λt=>U t - V t):=by
 exact rawMsgSub (X:=A) (Y:=B) (F:=U) (G:=V) (K:=λt=>FieldAt (g t)) (p:=λt=>FinEmb (FieldAt (g t)).K (PrimeAt (g t))) (q:=λt=>Gal((FieldAt (g t)).K/ℚ)) (j:=i) hk (z.finEmbVal (g:=g) hk hp) (z.galVal (g:=g) hk) hi hA hB
private lemma rawMsgMul {k:NF} {P Q I:NSA.Obj.{0}} {X Y:Arr P (Arr Q (NF.mat k I I))}
   {K:Γ->StationField} {p q j:Γ->Type}
   {F G:∀ t,p t->q t->Matrix (j t) (j t) (K t).K}
   (hk: Val D k (a:=λ _=>StationField) K)
   (hp: Val D P (a:=λ _=>Type) p)
   (hq: Val D Q (a:=λ _=>Type) q)
   (hi: Val D I (a:=λ _=>Type) j)
   (h:IsHFinite I) (hf:Held D (IsHFinite I) (λt=>Finite (j t)))
   (hX: Val D X (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) F)
   (hY: Val D Y (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K) G) :
   Val D (NF.locMul k P Q I X Y h)
     (a:=λt=>p t->q t->Matrix (j t) (j t) (K t).K)
     (λt=>letI := @Fintype.ofFinite _ (hf.get t);F t*G t):=by
 apply dataD
 · apply heldModel (x:=h)
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · apply pushV
               · exact emptyV
               · exact hk
             · exact hp
           · exact hq
         · exact hi
       · exact hX
     · exact hY
   · exact hf
 all_goals rfl
lemma msgMulVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U)
  (hB: Val D B (a:=λt=>MsgAt (g t) (i t)) V) :
  Val D (NF.locMul z.k (z.k.fin p) z.k.Gal z.L A B z.finite.out) (a:=λt=>MsgAt (g t) (i t))
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);U t*V t):=by
 exact rawMsgMul (X:=A) (Y:=B) (F:=U) (G:=V) (K:=λt=>FieldAt (g t)) (p:=λt=>FinEmb (FieldAt (g t)).K (PrimeAt (g t))) (q:=λt=>Gal((FieldAt (g t)).K/ℚ)) (j:=i) hk (z.finEmbVal (g:=g) hk hp) (z.galVal (g:=g) hk) hi z.finite.out hf hA hB
universe vmsg
lemma keepMessage {I:NSA.Obj.{vmsg}} {x:I}
  {a:Γ->Type vmsg} {f:∀ t,a t}
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hx: Val D x (a:=a) f) :
  Val (hold D z.finite.out ⟨_,finiteAt hi⟩) x (a:=λt=>a t.1) (λt=>f t.1) :=
 ⟨λw=>hx.get w⟩
lemma okLocalVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
   Pin21.Rel D (z.OkLocal A)
     (λt=>∀ (v:FinEmb (FieldAt (g t)).K (PrimeAt (g t)))
       (σ:Gal((FieldAt (g t)).K/ℚ)) j l, ‖v (σ (U t v σ j l))‖ <= 1):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · exact hk
       · exact hp
     · exact hi
   · exact hA
 all_goals rfl
lemma coherentVal (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hA: Val D A (a:=λt=>MsgAt (g t) (i t)) U) :
   Pin21.Rel D (z.Coherent A)
     (λt=>∀ (v:FinEmb (FieldAt (g t)).K (PrimeAt (g t)))
       (γ σ:Gal((FieldAt (g t)).K/ℚ)),IsInertia v γ->U t v (γ*σ)=U t v σ):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · exact hk
       · exact hp
     · exact hi
   · exact hA
 all_goals rfl
end
end OAI.NumberTheory.RankCircuits.Square.Params
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open Flow HX DeskTheory
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {S:Scene} {g:Setup k₀.K S} {W:Type}
open Spectrum Sharp in
lemma Chip.tag_div {A:Atlas k₀ p n b} (c:A.Chip) {s:Stamp} (l:s.b<=b)
   {α:Type} {d:Desk g α} {σ:Gal(k₀.K/ℚ)} {f:α->𝓞 k₀.K}
   (h:PowerTag σ.toAlgHom.toRingHom s.toBand (s.m n) d f) (E:Frame S) :
   c.P.overMap _ ((c.room s).beta σ) ∣ wave (d.world ⟨p,c.v⟩) E c.cell f:=by
 unfold Cabin.beta B
 by_cases t:c.Lit s
 · rw [room_on t,wave_tag]
   exact h ⟨p,c.v⟩ E _ (at_slot t l)
 · simp [room_off t]
open Module
variable {L:Type} [Fintype L]
def lanesSale (k₀:StationField) (L:Type):ℝ :=
 (finrank ℚ k₀.K:ℝ)^2*Nat.card L
def lint (_:Atlas k₀ p n b) (L) (m:ℕ) :=
 lanesSale k₀ L*m*(ell p*(2*b*n)+1)*Real.exp (-n)
omit [Fintype L] in
lemma card_sale:(Nat.card ((Gal(k₀.K/ℚ)×L)×Arch k₀.K):ℝ)=lanesSale k₀ L:=by
 rw [Nat.card_prod,Nat.card_prod,IsGalois.card_aut_eq_finrank]
 have e:Nat.card (Arch k₀.K)=finrank ℚ k₀.K:=by
  simp [Arch,Nat.card_eq_fintype_card,Embeddings.card]
 rw [e,lanesSale]
 push_cast;ring
omit [Fintype L] in
lemma lint_covers (hb:0<=b) (m:ℕ) (v) :
    lanesSale k₀ L*m*(ell p*(2*b*n*(1+A.g.err))+(A.P v).μ) ≤
      2*b*n*(m*ell p*lanesSale k₀ L)+A.lint L m:=by
  have e:=ell_pos p
  have pos:0<=lanesSale k₀ L:=by unfold lanesSale;positivity
  calc
    _<=lanesSale k₀ L*m*(ell p*(2*b*n*(1+Real.exp (-n)))+Real.exp (-n)):=by
      gcongr
      · exact A.fine
      · exact A.tiny v
    _=_:=by rw [lint];ring
def wrap (z:Gal(k₀.K/ℚ)->L->𝓞 k₀.K):=λi:(Gal(k₀.K/ℚ)×L)=>z i.1 i.2
omit [Fintype L] in
lemma test_read {t:Kit k₀.K} {α:Type} (z:α->Gal(k₀.K/ℚ)->L->𝓞 k₀.K) {h m}
  {P:Flow.Ports} :
  Test.exact (P:=P) h (Sale.read t p m ∘ z) ≤
   Test.exact h (digit p m ∘ (stave t.b ∘ (wrap ∘ z))):=by
 refine Test.exact_le.mpr (λa a' ag => ?_)
 ext σ i
 have:=congrFun (ag.eq le_rfl) ((σ,i.1),i.2)
 simpa [Sale.read,Kit.coord,stave,digit,wrap] using this
abbrev dusk:A.Chip->ℕ:=λc=>A.g.depth c.P (2*b*n) c.i
omit [Fintype L] in
lemma dusk_long (hb:0<=b) (c:A.Chip):c.beat<=A.dusk c :=
 ceilDepth_le.mpr ((mul_le_mul_of_nonneg_left (by gcongr;linarith)
   c.cell.pos'.le).trans (A.g.depth_fit c.P (2*b*n) c.i))
variable {s:Stamp}
variable {M:Gal(k₀.K/ℚ)->Matrix L L k₀.K} {r:A.Rod L L}
 {X:A.Land L} {m:ℕ} [DeskTheory.Laws g]
lemma discount (hb:0<=b) (l:s.b<=b) (t:Kit k₀.K)
   (int:∀ σ,Integral (M σ))
   (note:A.Note s r (λ _=>M))
   (base:(A.berth (I:=L) s ⟨0,0⟩)<=X) (maps:(A.berth (I:=L) s ⟨0,0⟩)<=r.pull X)
   (pk:(A.berth (I:=L) s ⟨1,0⟩)<=(ballast (m:ℤ)).pen.pull X)
   (ud:(A.berth (I:=L) s ⟨1,0⟩)<=(gust A.dusk).pen.pull X)
   {saving:ℝ} (le:saving<=(∑ v,wt k₀.K*A.fee X (A.berth (I:=L) s ⟨1,0⟩) v) - A.lint L m) :
   Sale.Discount g t s.toBand (s.m n) p M (2*b*n) m saving:=by
 refine ⟨λv=>A.fee X (A.berth (I:=L) s ⟨1,0⟩) v - A.lint L m,le.trans ?_,?_⟩
 · simp only [mul_sub,Finset.sum_sub_distrib]
   rw [← Finset.sum_mul,wt_total,one_mul]
 intro v α d z mask q
 obtain ⟨x,y,tag⟩:=mask
 have cp:A.g.Coupon (A.P v) (d.world ⟨p,v⟩) m (2*b*n) (wrap ∘ z) (A.fee X (A.berth (I:=L) s ⟨1,0⟩) v):=by
   let E:Spectrum.Frame S:=Classical.ofNonempty
   refine ⟨E,λi=>len X (A.berth (I:=L) s ⟨1,0⟩) ⟨v,i⟩,λi => ?_,le_rfl⟩
   let c:A.Chip:=⟨v,i⟩
   have el:(A.berth (I:=L) s ⟨0,0⟩) c=lanes L (c.room s).lat:=by simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero];rfl
   have es:(A.berth (I:=L) s ⟨1,0⟩) c=lanes L (c.room s).sep:=by simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero];rfl
   change Value _ _ _ _ _ (c.P.len (X c) ((A.berth (I:=L) s ⟨1,0⟩) c))
   rw [es]
   let:Finite α:=(show ∀ C:Ctx g.flow,Finite C.Ω from λC=>inferInstance) d.ctx
   refine (note c).value int ⟨m,A.dusk c⟩ (el.ge.trans (base c)) (el.ge.trans (maps c))
    ?_ (λ _ m=>ud c (es.ge m)) _ _ _ _ x y
    (λσ j=>c.tag_div l (tag σ j) E)
   introv hy
   change (↑(c.P.pp^m):c.P.F)•_∈_
   rw [← zpow_natCast];exact pk c (es.ge hy)
 have h:=((A.g.price t.b d (by positivity) cp).smaller (test_read z)) q
 rw [zero_add,card_sale] at h
 rw [← Nat.card_eq_fintype_card]
 change _<=_+(2*b*n*(m*ell p*lanesSale k₀ L) - (A.fee X (A.berth (I:=L) s ⟨1,0⟩) v - A.lint L m))
 exact h.trans (add_le_add le_rfl (by linarith [A.lint_covers (L:=L) hb m v]))
end Atlas
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
structure Image (S:Square D) where
 slot:∀ s,P.Cuts->(S.slot s).obj.Cut
 lower (s):slot s P.lo = ⊥
 upper (s):slot s P.hi = ⊤
 grade (s) {X Y} (hx:P.Good X) (hy:P.Good Y) {T:D.R} (ht:T.Good D.n) :
  slot s (P.ker T X Y)=slot s X⊓((S.slot s).vert T).comap (slot s Y) ∧
  slot s (P.img T X Y)=((S.slot s).vert T).map (slot s X)⊔slot s Y
 split (s) {X} (hx:P.Good X):(S.slot s).Split (slot s X)
 branch (s σ) {X} (hx:P.Good X) :
  len ((S.slot s).branch σ (slot s X))=s.val.width/D.g*P.length X
 cal (s σ) {X} (hx:P.Bounded X):(S.slot s).Cal ((S.slot s).branch σ (slot s X))
 sect:P.Hist->P.Cuts->S.Sections
 count {B} (k:P.Valid B) {X} (hx:P.Bounded X) (w) :
  len (sect B X w)=P.count B X w
 modules {B} (k:P.Valid B) {X} (hx:P.Bounded X):S.Module (sect B X)
 neutral {B} (k:P.Valid B) {X} (hx:P.Bounded X):S.Neutral (sect B X)
 inside {B} (k:P.Valid B) {X} (hx:P.Bounded X):sect B X <= sect B P.hi
 ev {B} (k:P.Valid B) {X} (hx:P.Bounded X) (s w) :
  (S.ev s w).map (sect B X w) <= slot s X
 kernel {B} (k:P.Valid B) (s w) :
  len (sect B P.hi w⊓(S.ev s w).ker) =
   len (sect B P.hi (w - s.val.width))
 closed {B} (k:P.Valid B):S.PrefixClosed (sect B P.hi)
 reflect {B} (k:P.Valid B) {X} (hx:P.Bounded X)
   {f:D.R} (hf:f.Good D.n) (hs:f.Scalar) (hne:f≠0)
   {v w} (hw:v+f.cost D.n<=w) :
  sect B P.hi v⊓(S.send f v w).comap (sect B X w)=sect B X v
 anchor {m B} (k:P.Valid (m :: B)):sect B m.X <= sect (m :: B) P.hi
 clear {m B} (k:P.Valid (m :: B)) {f} (hf:D.Clears m.v m.d f) (w) :
  (S.send f (w - m.cost) w).map (sect B P.hi (w - m.cost)) <= sect (m :: B) P.hi w
namespace Image
variable {P} {S:Square D} (I:P.Image S) {X Y:P.Cuts} {T:D.R}
def seq (X:P.Cuts):S.LongSeq:=λn=>I.slot (S.long n) X
def lift (X):=S.tape.take (I.seq X)
lemma len_slot (s) (hx:P.Good X):len (I.slot s X)=s.val.width*P.length X:=by
 rw [(I.split s hx).len]
 simp only [I.branch s _ hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D.card_br]
 field_simp [D.g_pos.ne']
lemma len_lift (hx:P.Good X):len (I.lift X)=P.length X:=by
 apply S.tape.len_take
 refine tendsto_const_nhds.congr λn => ?_
 rw [seq,I.len_slot _ hx,S.long_width]
 field_simp
lemma lift_lo:I.lift P.lo = ⊥ := by
 have h:I.seq P.lo = ⊥ := funext λ _=>I.lower _
 rw [lift,h,S.tape.take_bot]
lemma lift_hi:I.lift P.hi = ⊤ := by
 have h:I.seq P.hi = ⊤ := funext λ _=>I.upper _
 rw [lift,h,S.tape.take_top]
lemma lift_img (hx:P.Good X) (hy:P.Good Y) (ht:T.Good D.n) :
  I.lift (P.img T X Y)=(S.tape.act T).map (I.lift X)⊔I.lift Y:=by
 unfold lift
 rw [← S.tape.take_act ht.rat,← S.tape.take_sup]
 exact congrArg _ (funext λn=>(I.grade (S.long n) hx hy ht).2)
lemma lift_ker (hx:P.Good X) (hy:P.Good Y) (ht:T.Good D.n) :
   I.lift (P.ker T X Y)=I.lift X⊓(S.tape.act T).comap (I.lift Y):=by
 apply eq_of_len_eq
 · apply le_inf
   · exact S.tape.take_mono λn=>((I.grade (S.long n) hx hy ht).1.le.trans inf_le_left)
   · rw [← (S.tape.act T).gc,lift,← S.tape.take_act ht.rat]
     exact S.tape.take_mono λn=>(Stage.Obj.Hom.gc ..).mpr
      ((I.grade (S.long n) hx hy ht).1.le.trans inf_le_right)
 · let s:=S.long 0
   have l Z (hz:P.Good Z):len (I.lift Z)=len (I.slot s Z):=by
     simp [s,I.len_lift hz,I.len_slot _ hz,S.long_width]
   apply add_right_cancel (b:=len ((S.tape.act T).map (I.lift X)⊔I.lift Y))
   rw [(S.tape.act T).len_grade,← I.lift_img hx hy ht,
     l _ (hx.ker hy ht.rat),l _ (hx.img hy ht.rat),l _ hx,l _ hy,
     (I.grade s hx hy ht).1,(I.grade s hx hy ht).2,Stage.Obj.Hom.len_grade]
lemma lift_inf (hx:P.Good X) (hy:P.Good Y) :
  I.lift (X⊓Y)=I.lift X⊓I.lift Y:=by
 simpa [S.tape.act_one] using I.lift_ker hx hy Op.good_one
lemma lift_sup (hx:P.Good X) (hy:P.Good Y) :
  I.lift (X⊔Y)=I.lift X⊔I.lift Y:=by
 simpa [S.tape.act_one] using I.lift_img hx hy Op.good_one
lemma slot_le (hx:P.Good X) (hy:P.Good Y) (s)
  (h:I.lift X<=I.lift Y):I.slot s X<=I.slot s Y:=by
 rw [← inf_eq_left]
 apply eq_of_len_eq inf_le_left
 have e:I.slot s (X⊓Y)=I.slot s X⊓I.slot s Y:=by
  simpa using (I.grade s hx hy Op.good_one).1
 rw [← e,I.len_slot s (hx.inf hy),I.len_slot s hx,
  <- I.len_lift hx,← I.len_lift (hx.inf hy),I.lift_inf hx hy,inf_eq_left.mpr h]
lemma sp (hx:P.Good X) (k:∀ i,(P.S i.1).tape.Sp (X i)):S.tape.Sp (I.lift X):=by
 intro T ht hp
 rw [Tape.Stable,← sup_eq_right,← I.lift_img hx hx ht]
 apply congrArg
 funext i
 rw [img,action,Op.rename_pure _ hp]
 exact sup_eq_right.mpr (k i ht hp)
lemma lift_gate (hx:P.Good X) (g) :
  I.lift (λi=>((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
   (S.tape.act (Op.gate g)).map (I.lift X):=by
 have h:=I.lift_img hx P.good_lo (Op.good_gate g)
 rw [I.lift_lo,sup_bot_eq] at h
 rw [← h]
 apply congrArg
 funext i
 rw [img,action,Op.rename_gate]
 refine (sup_eq_left.mpr ?_).symm
 let t:=(P.S i.1).tape
 let f:=t.act (Op.gate (P.e g))
 have e:f.map (P.lo i)=P.lo i:=by
  apply eq_of_len_eq ((P.resp i).stable_lo g)
  exact Stage.Obj.Hom.len_map_of_injective (t.act_gate_bijective _).1 _
 exact e.ge.trans (f.map_mono (hx i).lo)
lemma le_sat {B} (k:P.Valid B) (hx:P.Bounded X) :
  I.sect B X<=S.tape.sat (I.lift X) :=
 S.tape.le_sat_of_neutral (I.modules k hx) (I.neutral k hx)
  (S.tape.take_mono λn=>I.ev k hx (S.long n) _)
lemma small (hx:P.Bounded X):S.tape.Small (I.lift X):=by
 refine ⟨- P.degree [] X,λw => ?_⟩
 have nn:0<=P.length X:=hx.good.rank.nonneg λi=>(hx.good i).wt_nonneg
 have h:=len_mono (I.le_sat P.valid_nil hx w)
 rw [I.count P.valid_nil hx w] at h
 rw [I.len_lift hx.good]
 linear_combination h+P.valid_nil.lower hx w +
  mul_le_mul_of_nonneg_right (le_max_left w 0) nn
end Image
end Pack
end OAI.NumberTheory.RFS
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
omit [PrismAPI] in
lemma runs_zero:z.runs 0=0:=by (refine (askMass (adLand start z.n) _).use ?_;rintro ⟨_,cap0⟩);simp
omit [PrismAPI] in
lemma runs_slot (s:Slot):(AlmostEq z.G.v (z.runs (s.m z.n)) s.t):=by
 unfold runs
 rw [← ratioBill, <- hintCast_hnatCast]
 exact z.smallRounding (z.ratioBill_load s).1 (z.ratioBill_load s).2
lemma dLeG:z.d<=z.G :=
 (B35.gap z.gaps_d.2 z.on_r.2).trans (z.on_h.2.le.trans z.on_G.2.1.le)
lemma runsSlotMod (h:z.Live s):z.G.Mod (z.runs (s.m z.n)) :=
 (z.runs_slot s).symm.grow ((z.t29 h).mono z.dLeG)
lemma fareModG (hp:z.Has p) {e} (m:z.G.Mod (z.load e)):z.G.Mod (z.fare p e):=by
 rw [fare_eq]
 exact m.mul ((z.log_mod _ hp).mono (z.ur.trans z.rG).le)
lemma pitchInvMod (h:z.Live s) {c:z.Cell p} (hc:c.Lit s):z.G.Mod (c.pitch s)⁻¹:=by
 have u:=(hc.pitch h).1
 exact B35.down (h.mod.2.1.mono z.dLeG) (inv_nonneg.mpr (s.a_pos.trans u).le) (inv_anti₀ s.a_pos u.le)
lemma halfDiffMod (p:HPrime):z.G.Mod (z.k.diff p/2) :=
 B35.down ((z.mod_diff p).mono (z.ur.trans z.rG).le)
  (div_nonneg (z.k.diff_nonneg p) zero_le_two) (div_le_self (z.k.diff_nonneg p) one_le_two)
include hs
lemma density_gust {d:z.Pulse p} {h} (md:z.G.Mod h) (b:z.Beats d h)
  (a) (c:z.Cell p) (hc:c.Lit s) :
  (AlmostEq z.G.v (z.density ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a) c) (h*s.t)):=by
 rw [←z.delta_eq (z.gust_le ..),delta_gust,hc.panes]
 exact (b c).mul (z.runs_slot s) (by (exact AlmostEq.grow (AlmostEq.symm (b c)) md)) (z.runsSlotMod hs)
include hp
lemma vol_gust {d:z.Pulse p} {h} (md:z.G.Mod h) (b:z.Beats d h) (a) :
    (AlmostEq z.G.v (z.vol ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a)) (h*s.mu)):=by
  rw [Slot.mu,show s.ell=hlog (s.b/s.a) by (refine (askMass (adLand start s) _).use ?_;rintro ⟨_,s⟩);rfl,←mul_assoc]
  refine z.integrate_shade hp s.a_pos s.lt.le ?_ (md.mul ((z.t29 hs).mono z.dLeG)) _ (z.native_density _ _) ?_ ?_
  · exact s.b_le.trans (by rw [mul_comm];gcongr <;> (first | exact le_of_lt (HB.a_pos s.I) | exact HPrime.num_two_le p))
  · intro c hc;exact z.density_gust hs md b a c (Cell.fog_lit.mp hc)
  · intro c hc
    rw [←z.delta_eq (z.gust_le ..),delta_gust,
      Cell.panes_off (Cell.fog_lit.not.mp hc),runs_zero,mul_zero]
    (exact AlmostEq.fromEq (Eq.refl 0))
lemma debt_ballast {e} (md:z.G.Mod (z.load e)) (a) :
   (AlmostEq z.G.v (z.debt ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth (p:=p) s a))) (z.berth s a)) (z.fare p e*s.nu)):=by
 rw [Slot.nu, <-mul_assoc,debt_eval]
 refine z.altitude_total hp hs ((z.fareModG hp md).mul ((z.t29 hs).mono z.dLeG)) _ (z.native_delta _ _) ?_ ?_
 · intro c hc
   rw [delta_ballast,hc.panes,div_eq_mul_inv,div_eq_mul_inv]
   exact (((z.runs_slot s).mul_left (z.fareModG hp md)).mul_right (z.pitchInvMod hs hc))
 · intro c hc
   rw [delta_ballast,Cell.panes_off hc,runs_zero,mul_zero,zero_div]
   (exact AlmostEq.fromEq (Eq.refl 0))
lemma debt_sep :
   (AlmostEq z.G.v (z.debt (z.plain (p:=p) s) (z.berth s .sep)) (s.t*s.nu*z.k.diff p/2)):=by
 rw [show s.t*s.nu*z.k.diff p/2 =
    (z.k.diff p/2*s.t^2)*(s.a⁻¹ - s.b⁻¹) by rw [Slot.nu];ring,debt_eval]
 refine z.altitude_total hp hs ((z.halfDiffMod p).mul (((z.t29 hs).mono z.dLeG).pow 2)) _ (z.native_delta _ _) ?_ ?_
 · intro c hc
   rw [delta_sep,hc.panes,div_eq_mul_inv _ (Cell.pitch ..),
    div_eq_mul_inv _ (Cell.pitch ..),sq,sq]
   have h:=z.runs_slot s
   exact (((h.mul h (z.runsSlotMod hs) (z.runsSlotMod hs)).mul_left (z.halfDiffMod p)).mul_right (z.pitchInvMod hs hc))
 · intro c hc
   rw [delta_sep,Cell.panes_off hc,runs_zero]
   rw [zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_div]
   exact AlmostEq.refl _
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable (z:Params)
def buoy:=z.d.mid (Scale.of z.bar z.bar_below)
lemma gaps_buoy:z.d<z.buoy/\((Much z.buoy.v 1 z.bar)):=by
 have hd:z.d<Scale.of z.bar z.bar_below:=lt_of_not_ge λe=>z.gaps_d.2 (Scale.of_le.mp e)
 have hs:=Scale.mid_gap hd
 exact ⟨hs.1,λe=>(not_le_of_gt (Scale.lt_def.mpr hs.2)) (Scale.of_le.mpr e)⟩
def Light (a:Mode):=z.buoy.Mod (z.load a.shift)
def stow (a:Mode):=if |z.load a.shift| <= z.buoy.v then a else Mode.canon
lemma light_stow (a:Mode):z.Light (z.stow a):=by
 unfold stow;split
 · exact Grow.trans (Grow.of_abs_le (le_trans (by assumption) (le_abs_self _))) (B35.selfMod z.buoy)
 · exact Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le
lemma stow_valid {a} (ha:z.Valid a):z.stow a=a:=ite_eq_left (by
 have h:=Grow.trans_much ha (Scale.lt_def.mp z.gaps_buoy.1)
 exact h.abs_lt.le.trans_eq (abs_of_pos z.buoy.v_pos))
lemma load_sub_cast (x y:(fixed ℤ)) :
 ((x-y:(fixed ℤ)):(fixed ℝ))=x - y:=by (refine (askMass (adLand (adLand start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩);simp
variable [PrismAPI] {p:HPrime}
def drag (s) (p) (a):=z.debt (z.plain (p:=p) s) (z.berth s a)
lemma drag_sub (s) (p) (a b) :
  z.drag s p b - z.drag s p a=z.debt (z.berth (p:=p) s a) (z.berth s b) :=
 (sub_eq_of_eq_add' (z.debt_add (z.link_room ..) (z.link_berth ..)).symm)
lemma drag_mono {s a b} (h:z.berth (p:=p) s a<=z.berth s b) :
  z.drag s p a<=z.drag s p b:=by
 rw [←sub_nonneg,drag_sub];exact z.debt_nonneg h
lemma drag_canon (s p):z.drag s p .canon=0:=z.debt_self _
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
include hp hs
lemma drag_twist (a) {e} (me:z.G.Mod (z.load e)) :
  (AlmostEq z.G.v (z.drag s p a - z.drag s p (a.twist e)) (z.fare p e*s.nu)):=by
 rw [drag_sub,berth_twist]
 exact z.debt_ballast hp hs me a
lemma mod_drag {a} (h:z.Light a):z.G.Mod (z.drag s p a):=by
 have aux {e} (m:z.G.Mod (z.load e)):z.G.Mod (z.drag s p (Mode.canon.twist e)):=by
   have v:=z.drag_twist hp hs .canon m
   rw [z.drag_canon,zero_sub] at v
   have w:z.G.Mod (-z.drag s p (Mode.canon.twist e)) :=
    v.symm.grow ((z.fareModG hp m).mul ((z.nu29 hs).mono z.dLeG))
   simpa using w.neg
 have lo:=z.berth_low (p:=p) s a
 have hi:=z.berth_high (p:=p) s a
 rw [plain,← berth_twist] at lo hi
 have m:z.G.Mod (z.load a.shift) :=
   Scale.Mod.mono h ((B35.gap z.gaps_buoy.2 z.on_r.2).trans (z.on_h.2.le.trans z.on_G.2.1.le))
 have high:z.G.Mod (z.load (a.shift - z.fullBill s p)):=by
   have u:z.G.Mod (z.load (z.fullBill s p)):=by
    rw [fullBill,load_add]
    exact ((z.sep29 hs hp).add (z.ratio29 hs)).mono z.dLeG
   unfold load
   rw [load_sub_cast,sub_div]
   exact m.sub u
 rcases le_total 0 (z.drag s p a) with p0|p0
 · exact B35.down (aux high) p0 (z.drag_mono hi)
 · have v:=B35.down (aux m).neg (neg_nonneg.mpr p0) (neg_le_neg (z.drag_mono lo))
   simpa using v.neg
omit hp hs
open Classical
def wharf (s:Slot) (p:HPrime) (a:Mode):z.G.R :=
 if h:z.Has p/\z.Live s then
  z.G.res' (z.drag s p (z.stow a)) (z.mod_drag h.1 h.2 (z.light_stow a))
 else 0
private abbrev WharfShape:=(_:(_:(_:Rod.InkHub)×Type)×Stamp)×Gauge
private lemma plot_berthKeel {N:Probe} {p:N->HPrime}
  {s:N->Slot} {m:N->Mode} (hp:Plot p) (hs:Plot s) (hm:Plot m) :
  Plot (λi=>z.berth (p:=p i) (s i) (m i)):=by
 have u₁:=Transfer.Prog.plot_push _ (λ _=>Nat.Primes) (A:=λ _=>fixed Nat.Primes)
  (legal_auto (adLand start z.k).e N) hp
 have u₂:=Transfer.Prog.plot_push _ (λ _=>ℕ) (A:=λ _=>fixed ℕ) u₁ (legal_auto z.n N)
 have u₃:=Transfer.Prog.plot_push _ (λ _=>ℝ) (A:=λ _=>fixed ℝ) u₂ (legal_auto z.bar N)
 have u₄:=Transfer.Prog.plot_push _ (λt=>(p:Nat.Primes)->Atlas t.1.1.1.2 p t.1.2 t.2)
  (A:=λ _=>z.atlases) u₃ (legal_auto z.maps N)
 have u₅:=Transfer.Prog.plot_push _ (λ _=>Type) (A:=λ _=>fixed Type) u₄ (legal_auto z.L N)
 have u₆:=Transfer.Prog.plot_push _ (λ _=>Stamp) (A:=λ _=>fixed Stamp) u₅ hs
 have u₇:=Transfer.Prog.plot_push _ (λ _=>Gauge) (A:=λ _=>fixed Gauge) u₆ hm
 exact Transfer.Prog.plot_read WharfShape (λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2)
  (λt=>Atlas.berth (Rod.InkChart t.1.1.1) t.1.2 t.2) u₇
private lemma plot_dragKeel {N:Probe} {p:N->HPrime} {s:N->Slot} {m:N->Mode}
  (hp:Plot p) (hs:Plot s) (hm:Plot m) :
  Plot (λi=>z.drag (s i) (p i) (m i)):=by
 have v:=(z.legal_vol.map hp).app (legal_auto z.L N)
 have h:=z.plot_berthKeel hp hs hm
 have g:=z.plot_berthKeel hp hs (legal_auto Mode.canon N)
 exact Lift.plot_map₂ (λx y:ℝ=>x-y) ((v.app g).app h) ((v.app h).app g)
private lemma plotLiveKeel {N:Probe} {s:N->Slot} (hs:Plot s) :
  Plot (λi=>z.Live (s i)):=by
 have hI:=Lift.plot_map Stamp.toBand hs
 have a:=Lift.plot_map (λx:ℝ=>x⁻¹) (Lift.plot_map Band.a hI)
 have b:=Lift.plot_map Band.b hI
 have c:=Lift.plot_map Stamp.t hs
 have bound {x:N->Hy ℝ} (h:Plot x):Plot (λi=>x i<=z.slotCap) :=
  legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) h (legal_auto z.slotCap N))
 exact (legal_and.map (bound b)).app ((legal_and.map (bound a)).app (bound c))
private lemma plotStowKeel {N:Probe} {m:N->Mode} (hm:Plot m) :
  Plot (λi=>z.stow (m i)):=by
 have h₁:=Lift.plot_map Gauge.shift hm
 have h₂:=Lift.plot_map (λe:ℤ=>(e:ℝ)) h₁
 have h₃:=Lift.plot_map₂ (λx y:ℝ=>x/y) h₂ (legal_auto (z.n:Hy ℝ) N)
 have h₄:=NSA.legal_abs.map h₃
 have h₅:=legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<=y) h₄ (legal_auto z.buoy.v N))
 unfold stow
 exact plot_ite h₅ hm (legal_auto Mode.canon N)
private lemma plotHasKeel {N:Probe} {p:N->HPrime} (hp:Plot p) :
  Plot (λi=>z.Has (p i)):=by
 have h:=legal_truth.map ((legal_ieval_const (HFinset.pred z.primes)).map hp)
 simpa only [HFinset.mem_pred] using (show Plot (λi=>p i∈HFinset.pred z.primes) from h)
lemma legal_wharf:Legal z.wharf:=by
 refine legal_fun λ _ s hs=>plot_fun λ _ u p hp=>plot_fun λN v m hm => ?_
 have s₁:=(hs.reindex u).reindex v
 have p₁:=hp.reindex v
 have c:=(legal_and.map (z.plotHasKeel p₁)).app (z.plotLiveKeel s₁)
 have d:=z.plot_dragKeel p₁ s₁ (z.plotStowKeel hm)
 unfold wharf
 refine plot_dite c ?_ ?_
 · refine plot_fun λW r h _ => ?_
   exact (Scale.legal_res'.map (d.reindex r)).app (plot_proof _)
 · exact plot_fun λW _ _ _=>legal_auto (0:z.G.R) W
include hp hs
lemma wharf_follows {a} (ha:z.Valid a) :
  (AlmostEq z.G.v (z.drag s p a) ((z.wharf s p a).val)):=by
 rw [wharf,dite_eq_left ⟨hp,hs⟩,Scale.res',z.stow_valid ha]
 exact Scale.res_approx (z.mod_drag hp hs (Scale.Mod.mono ha z.gaps_buoy.1.le))
lemma wharf_canon:z.wharf s p .canon=0:=by
 rw [wharf,dite_eq_left ⟨hp,hs⟩,Scale.res',z.stow_valid z.valid_canon,z.drag_canon,Scale.res_zero]
lemma wharf_twist {a e} (ha:z.Valid a) (me:z.d.Mod (z.load e)) :
  z.wharf s p (a.twist e)=z.wharf s p a - z.G.res (z.fare p e*s.nu):=by
 have h:=z.drag_twist hp hs a (e:=e) (me.mono z.dLeG)
 rw [eq_sub_iff_add_eq, <- eq_sub_iff_add_eq']
 exact Scale.res_eq (h.symm.trans ((z.wharf_follows hp hs ha).sub (z.wharf_follows hp hs (ha.twist me))))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z} (c:z.Cell p)
def tempo (s:Slot):(fixed ℤ):=(by refine (imLand (adLand (adLand (z.landSpace p) c) s) _).pick ?_;exact (λρ=>Nat.cast ((Atlas.Chip.P ρ.1.2).e (Atlas.Chip.room ρ.1.2 ρ.2).j)))
def score (s:Slot) (x:(fixed ℤ)) :=
 (x:(fixed ℝ))*c.tick/c.freq/z.n*c.pitch s
lemma score_le (s) (x y):c.score s x<=c.score s y↔x<=y:=by
 rw [score,score,mul_le_mul_iff_left₀ (by (exact pitch_pos c s)),div_le_div_iff_of_pos_right (by (exact (Settings.on_n z.toSettings).left)),
   div_le_div_iff_of_pos_right (by (linarith only [(frequencies c).left,(frequencies c).right.left])),mul_le_mul_iff_left₀ (by (exact (tick_bounds c).left))]
 (refine (askMass (adLand (adLand start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩);exact_mod_cast Iff.rfl
lemma score_add (s x y):c.score s (x+y)=c.score s x+c.score s y:=by
 simp [score,hintCast_add,add_mul,add_div]
lemma score_nat (s) (d:(fixed ℕ)):c.score s d=c.height d*c.pitch s:=by
 rw [score,hintCast_hnatCast,height]
lemma score_tempo (s) (e):c.score s (c.tempo s*e)=z.fare p e:=by
 have hn:=z.n_pos
 revert hn
 refine (askMass (adLand (adLand (adLand (z.landSpace p) c) s) e) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,c⟩,s⟩,e⟩ hn;push_cast
 rw [mul_right_comm,c.P.e_mul,zpow_neg,Atlas.Chip.freq,rho]
 have h:=rho_pos p (c.room s).j
 rw [rho] at h
 field_simp [c.cell.pos'.ne']
end Cell
section
omit [PrismAPI]
def ask (p:HPrime) (s:Slot):=z.fare p (s.m z.n)
lemma ask_nonneg (s) (p):0<=z.ask p s:=z.fare_nonneg ..
lemma ask_approx (hp:z.Has p) (s) :
  (AlmostEq z.G.v (z.ask p s) (s.t*p.log)):=by
 rw [ask,z.fare_eq,load,hintCast_hnatCast]
 exact (z.runs_slot s).mul_right ((z.log_mod p hp).mono (z.ur.trans z.rG).le)
end
lemma Cell.Lit.score_m {z:Params} {c:z.Cell p} {s} (h:c.Lit s) :
  c.score s (c.tempo s*c.panes s)=z.ask p s:=by
 rw [Cell.score_tempo,h.panes,ask]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
section
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
def tax (a:Gauge):ℤ :=
 if a.shape=2 then 0 else P.e X.j*(X.m:ℤ)
lemma balance (a:Gauge) (x y:ℤ)
   (h:X.tax a<=(P.e X.j:ℤ)*x+y) :
   (OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^x*P.uu^y)) (X.berth a))<=X.berth a:=by
 rw [tax] at h
 split at h
 · rename_i t
   rw [berth,t,shift_comm,shift_le_shift]
   exact P.ratio_pp_uu _ _ h
 · exact P.pp_uu (X.on_berth _) h
lemma transfer_P (a:Gauge) (x:ℤ) (d:ℕ)
  (h:X.tax a+d<=(P.e X.j:ℤ)*x) :
  (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^x) (X.berth a))<=(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) (X.berth a)):=by
 rw [← shift_le_shift (P.uu^d)⁻¹,shift_inv,←shift_mul,mul_comm,
  <-zpow_natCast,←zpow_neg]
 exact X.balance _ _ _ (by omega)
lemma transfer_U (a:Gauge) (x:ℤ) (d:ℕ)
  (h:X.tax a+(P.e X.j:ℤ)*x<=d) :
  (OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) (X.berth a))<=(OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^x) (X.berth a)):=by
 rw [← shift_le_shift (P.pp^x)⁻¹,shift_inv,←shift_mul,
  <-zpow_natCast,←zpow_neg]
 exact X.balance _ _ _ (by rw [mul_neg];omega)
end Cabin
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z}
def tax (c:z.Cell p) (s:Slot) (a:Mode):fixed ℤ:=(by refine (imLand (adLand (adLand (adLand (z.landSpace p) c) s) a) _).pick ?_;exact (λρ=>Cabin.tax (Atlas.Chip.room ρ.1.1.2 ρ.1.2) ρ.2))
lemma Lit.score_tax {c:z.Cell p} {s} (h:c.Lit s) (a) :
   c.score s (c.tax s a)=z.ask p s*a.flag:=by
 rw [Mode.flag];split
 · rename_i t
   rw [mul_zero,show c.tax s a=0 by (revert t;refine (askMass (adLand (adLand (adLand (z.landSpace p) c) s) a) _).use ?_;rintro ⟨⟨⟨_,c⟩,s⟩,a⟩ t);exact ite_eq_left t,score]
   simp
 · rename_i t
   rw [mul_one,show c.tax s a=c.tempo s*c.panes s by
    (revert t;refine (askMass (adLand (adLand (adLand (z.landSpace p) c) s) a) _).use ?_;rintro ⟨⟨⟨_,c⟩,s⟩,a⟩ t);exact ite_eq_right t,h.score_m]
end Cell
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
 {C:∀ t,Rod.InkCell (g t)} {s:Slot} {S:Γ->Stamp} {a:Mode} {A:Γ->Gauge}
 {c:z.Cell p} {d:z.Pulse p} {F:∀ t,Rod.InkCell (g t)->ℕ}
lemma tempoVal (hg:Model D (z.landSpace p).e g)
   (hc:Val D c (a:=λt=>Rod.InkCell (g t)) C)
   (hs:Val D s (a:=λ _=>Stamp) S) :
   Val D (c.tempo s) (a:=λ _=>ℤ)
     (λt=>((C t).P.e ((C t).room (S t)).j:ℤ)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hc
   · exact hs
 all_goals rfl
lemma taxVal (hg:Model D (z.landSpace p).e g)
   (hc:Val D c (a:=λt=>Rod.InkCell (g t)) C)
   (hs:Val D s (a:=λ _=>Stamp) S)
   (ha:Val D a (a:=λ _=>Gauge) A) :
   Val D (c.tax s a) (a:=λ _=>ℤ)
     (λt=>((C t).room (S t)).tax (A t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hc
     · exact hs
   · exact ha
 all_goals rfl
end
end Params
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Harp.UnionObj
open NSA
variable {I J:Obj.{0}}
def onLeft (z:UnionObj I J):Prop:=(readProp ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ⊕ ρ.2)) (λρ=>ρ.2.isLeft=true) (push _ (λρ=>ρ.1.2 ⊕ ρ.2) _ (push _ (λρ=>Type) _ (push _ (λρ=>Type) _ Prog.empty (I)) (J)) (z)))
def getLeft (z:UnionObj I J) (h:onLeft z):I:=(Prog.read ({ ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ⊕ ρ.2) // ρ.2.isLeft=true }) (λρ=>ρ.1.1.1.2) (λρ=>ρ.1.2.getLeft ρ.2) (assumeProof _ (λρ=>ρ.2.isLeft=true) _ (push _ (λρ=>ρ.1.2 ⊕ ρ.2) _ (push _ (λρ=>Type) _ (push _ (λρ=>Type) _ Prog.empty (I)) (J)) (z)) (h)) _ (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (z) (zt (zm (zm zk w2) w4)) (λw5 w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)) (λw8 w9=>(zb (zg (zv (y:=w9) (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8))) ((w2.reidx w5).reidx w8))))))))))))))
def rightOf {α β:Type} (z:α ⊕ β) (h:z.isLeft≠true):β :=
 z.getRight (by cases z <;> simp_all)
def getRight (z:UnionObj I J) (h:¬ onLeft z):J :=
 (Prog.read ({ ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ⊕ ρ.2) // ¬ρ.2.isLeft=true }) (λρ=>ρ.1.1.2) (λρ=>rightOf ρ.1.2 ρ.2) (assumeProof _ (λρ=>¬ρ.2.isLeft=true) _ (push _ (λρ=>ρ.1.2 ⊕ ρ.2) _ (push _ (λρ=>Type) _ (push _ (λρ=>Type) _ Prog.empty (I)) (J)) (z)) (h)) _ (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (z) (zt (zm (zm zk w2) w4)) (λw5 w6 w7=>(zp (h) (zn (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))) (λw8 w9=>(zb (zg (zv (P:=λ(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ⊕ ρ.2))=>¬ ρ.2.isLeft=true) (y:=w9) (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8))) ((w4.reidx w5).reidx w8))))))))))))))
open Classical in
def fork {α:Type*} (l:I->α) (r:J->α) (z:UnionObj I J):α :=
 if h:onLeft z then l (getLeft z h) else r (getRight z h)
@[simp] theorem fork_left {α:Type*} (l:I->α) (r:J->α) (i:I) :
  fork l r (left i)=l i:=by
 have h:onLeft (left (J:=J) i):=by (suffices q7:∀ {I J:Type} (i:I),(Sum.inl i:I ⊕ J).isLeft=true by exact (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (i) w2 (λw5 w6 w7=>(zb (zf (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)))) (λw8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro I J i;rfl
 rw [fork,dite_eq_left h,show getLeft _ h=i by (suffices q7:∀ {I J:Type} (i:I) (h:(Sum.inl i:I ⊕ J).isLeft=true),(Sum.inl i:I ⊕ J).getLeft h=i by exact (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (i) w2 (λw5 w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)))) (λw8 w9=>(zb (zf (ze (by exact zr (zv (y:=w9) (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (by exact zr (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)))))) (w7.reidx w8)) (λw10=>(@q7 ((λi=>w1 (w5.run i)) (w8.run w10)) ((λi=>w3 (w5.run i)) (w8.run w10)) (w6 (w8.run w10)) (w9 w10))))))))))))))));intro I J i h;rfl]
@[simp] theorem fork_right {α:Type*} (l:I->α) (r:J->α) (j:J) :
  fork l r (right j)=r j:=by
 have h:¬onLeft (right (I:=I) j):=by (suffices q7:∀ {I J:Type} (j:J), ¬(Sum.inr j:I ⊕ J).isLeft=true by exact (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (j) w4 (λw5 w6 w7=>(zb (zf (zn (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))))) (λw8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro I J j;simp
 rw [fork,dite_eq_right h,show getRight _ h=j by (suffices q7:∀ {I J:Type} (j:J) (h:¬(Sum.inr j:I ⊕ J).isLeft=true),rightOf (Sum.inr j:I ⊕ J) h=j by exact (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zd (j) w4 (λw5 w6 w7=>(zp (h) (zn (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))))) (λw8 w9=>(zb (zf (ze (by exact zr (zv (P:=λ(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ⊕ ρ.2))=>¬ ρ.2.isLeft=true) (y:=w9) (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (by exact zr (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)))))) (w7.reidx w8)) (λw10=>(@q7 ((λi=>w1 (w5.run i)) (w8.run w10)) ((λi=>w3 (w5.run i)) (w8.run w10)) (w6 (w8.run w10)) (w9 w10))))))))))))))));intro I J j h;rfl]
private lemma plLeftRF {T:Probe} {I J:T->Obj.{0}} {z:∀ i,UnionObj (I i) (J i)}
  (hI:Plot I) (hJ:Plot J) (hz:Plot z) (e:∀ i,onLeft (z i)) :
  Plot (λi=>getLeft (z i) (e i)) :=
 Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_assumeProof _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
   (legal_auto Transfer.Prog.empty T) hI) hJ) hz))
private lemma plRightRF {T:Probe} {I J:T->Obj.{0}} {z:∀ i,UnionObj (I i) (J i)}
  (hI:Plot I) (hJ:Plot J) (hz:Plot z) (e:∀ i, ¬ onLeft (z i)) :
  Plot (λi=>getRight (z i) (e i)) :=
 Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_assumeProof _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
   (legal_auto Transfer.Prog.empty T) hI) hJ) hz))
lemma plot_fork {T:Probe} {I J:T->Obj.{0}} {α:T->Type*} {S:Space}
   [∀ t,Law (α t) S]
   {l:∀ t,I t->α t} {r:∀ t,J t->α t}
   (hI:Plot I) (hJ:Plot J) (hl:Plot l) (hr:Plot r) :
   Plot (λt=>fork (l t) (r t)):=by
 classical
 unfold fork
 refine plot_fun λP u z hz=>plot_dite ?_ ?_ ?_
 · exact Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (legal_auto Transfer.Prog.empty P) (hI.reindex u)) (hJ.reindex u)) hz)
 · exact plot_fun λQ v e _=>((hl.reindex u).reindex v).app
    (plLeftRF ((hI.reindex u).reindex v) ((hJ.reindex u).reindex v) (hz.reindex v) e)
 · exact plot_fun λQ v e _=>((hr.reindex u).reindex v).app
    (plRightRF ((hI.reindex u).reindex v) ((hJ.reindex u).reindex v) (hz.reindex v) e)
end Harp.UnionObj
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Harp
namespace Obj
lemma evalFR (X:C.Obj) {I:NSA.Obj.{0}} [G.Small I] :
  Legal (λi:I=>Hom.eval (λ _:I=>X) i) :=
 legal_fun λT _ h =>
  ((((Hom.legal_eval T).app (legal_auto I T)).app (plot_proof λ _ => ‹G.Small I›)).app
   (legalK (X:=I.El) X T)).app h
private lemma evalCompFR (X:C.Obj) {Y:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
  (a:Hom Y (X.pow I)) :
  Legal (λi:I=>(Hom.eval (λ _:I=>X) i).comp a) :=
 legal_fun λT _ h=>(((((Hom.legal_comp T).app (legal_auto Y T)).app
  (legal_auto (X.pow I) T)).app (legal_auto X T)).app ((evalFR X).map h)).app (legal_auto a T)
private lemma evalForkFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal (UnionObj.fork
   (λi:I=>(Hom.eval (λ _=>X) i).comp (Hom.fst _ (X.pow J)))
   (λj:J=>(Hom.eval (λ _=>X) j).comp (Hom.snd (X.pow I) _))) :=
 λT=>UnionObj.plot_fork (legal_auto I T) (legal_auto J T)
  (evalCompFR X _ T) (evalCompFR X _ T)
private lemma evalLeftFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal λi:I=>Hom.eval (λ _:UnionObj I J=>X) (UnionObj.left i) :=
 legal_fun λT _ h=>(evalFR X).map (Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
  (legal_auto Transfer.Prog.empty T) (legal_auto I T)) (legal_auto J T)) h))
private lemma evalRightFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal λj:J=>Hom.eval (λ _:UnionObj I J=>X) (UnionObj.right j) :=
 legal_fun λT _ h=>(evalFR X).map (Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
  (legal_auto Transfer.Prog.empty T) (legal_auto I T)) (legal_auto J T)) h))
def powSum (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
    (HX.Obj.Iso (X.pow (UnionObj I J)) ((HX.Obj.prod (X.pow I) (X.pow J)))) where
  hom:=Hom.pair (Hom.pi λi=>Hom.eval _ (UnionObj.left i)) (Hom.pi λj=>Hom.eval _ (UnionObj.right j))
  bijective:=Hom.bijective_of_inverse (Hom.pi (UnionObj.fork
      (λi=>(Hom.eval _ i).comp (Hom.fst _ _))
      (λj=>(Hom.eval _ j).comp (Hom.snd _ _)))) (by
      intro x
      apply El.pi_ext;intro z
      rw [Hom.eval_pi (legalK _) (evalForkFR X I J)]
      rcases UnionObj.cases z with (⟨i,rfl⟩ | ⟨j,rfl⟩) <;> simp (disch:=(first | assumption | exact legalK _ | exact evalForkFR X I J | exact evalLeftFR X I J | exact evalRightFR X I J))) (by
      intro x
      apply El.ext <;> apply El.pi_ext <;> intro <;> simp (disch:=(first | assumption | exact legalK _ | exact evalForkFR X I J | exact evalLeftFR X I J | exact evalRightFR X I J)))
section
variable [G.Small I] [G.Small J] {X:C.Obj}
@[simp] theorem powSum_left (x:(X.pow (UnionObj I J)).El s) (i:I) :
    ((X.powSum I J) x).fst.eval i=x.eval (UnionObj.left i):=by
  simp (disch:=(first | assumption | exact legalK _ | exact evalForkFR X I J | exact evalLeftFR X I J | exact evalRightFR X I J)) [powSum]
@[simp] theorem powSum_right (x:(X.pow (UnionObj I J)).El s) (j:J) :
    ((X.powSum I J) x).snd.eval j=x.eval (UnionObj.right j):=by
  simp (disch:=(first | assumption | exact legalK _ | exact evalForkFR X I J | exact evalLeftFR X I J | exact evalRightFR X I J)) [powSum]
end
lemma ecompFR {X Y Z:C.Obj} {f:I->HX.Hom Y Z} {g:I->HX.Hom X Y}
  (hf:Legal f) (hg:Legal g):Legal λi=>(f i).comp (g i) :=
 legal_fun λT _ h=>(((((Hom.legal_comp T).app (legal_auto X T)).app (legal_auto Y T)).app
  (legal_auto Z T)).app (hf.map h)).app (hg.map h)
private lemma eprodFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal (λz:ProdObj I J=>(Hom.eval (λ _:J=>X) (isnd z)).comp
   (Hom.eval (λ _:I=>X.pow J) (ifst z))) :=
 ecompFR (legal_fun λT _ h=>(evalFR X).map (legal_isnd.map h))
  (legal_fun λT _ h=>(evalFR _).map (legal_ifst.map h))
private lemma eprodiFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] (i:I) :
  Legal (λj:J=>Hom.eval (λ _:ProdObj I J=>X) (ipair i j)) :=
 legal_fun λT _ h=>(evalFR X).map (((legal_ipair T).app (legal_auto i T)).app h)
private lemma eprodpFR (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal (λi:I=>Hom.pi (λj:J=>Hom.eval (λ _:ProdObj I J=>X) (ipair i j))) :=
 legal_fun λT _ h =>
  (((((Hom.legal_pi T).app (legal_auto J T)).app (plot_proof λ _ => ‹G.Small J›)).app
  (legal_auto (X.pow (ProdObj I J)) T)).app (legalK (X:=J.El) X T)).app
   (plot_fun λP u _ k=>(evalFR X).map (((legal_ipair P).app (h.reindex u)).app k))
def powProd (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
    (HX.Obj.Iso (X.pow ((ProdObj I J))) ((X.pow J).pow I)) where
  hom:=Hom.pi λi=>Hom.pi λj=>Hom.eval _ (ipair i j)
  bijective:=Hom.bijective_of_inverse
    (Hom.pi λz=>(Hom.eval (λ _:J=>X) (isnd z)).comp (Hom.eval (λ _:I=>X.pow J) (ifst z)))
    (by intro;apply El.pi_ext;intro;simp (disch:=(first | assumption | exact legalK _ | exact eprodFR X I J | exact eprodpFR X I J | exact eprodiFR X I J _))) (by intro;apply El.pi_ext;intro;apply El.pi_ext;intro;simp (disch:=(first | assumption | exact legalK _ | exact eprodFR X I J | exact eprodpFR X I J | exact eprodiFR X I J _)))
set_option synthInstance.maxSize 2048 in
lemma legal_powProd:Legal (@powProd G kx C):=by unfold powProd;exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λ _ w14 _ _=>(plot_fun (λw17 w18 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_mk w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (plot_proof _))) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi w17) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (plot_proof _))) (plot_fun (λw21 w22 w23 _=>(Plot.app (Plot.app (Plot.app (legal_pow w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22)) (plot_proof _))))) (plot_fun (λw21 w22 w23 w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi w21) (((w12.reindex w14).reindex w18).reindex w22)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pow w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22)))) (plot_proof _))) (plot_fun (λw25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)))) (plot_fun (λw25 w26 w27 w28=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w25) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26)))) (plot_proof _)) (plot_fun (λ _ w30 _ _=>(((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26)) (w24.reindex w26)) w28)))))))))) (plot_proof _)))))))))))))
section
variable [G.Small I] [G.Small J] {X:C.Obj}
@[simp] theorem powProd_eval (x:(X.pow ((ProdObj I J))).El s) (i:I) (j:J) :
    (((X.powProd I J) x).eval i).eval j=x.eval (ipair i j):=by
  simp (disch:=(first | assumption | exact legalK _ | exact eprodFR X I J | exact eprodpFR X I J | exact eprodiFR X I J _)) [powProd]
@[simp] theorem powProd_symm_eval (x:((X.pow J).pow I).El s) (z:(ProdObj I J)) :
  ((X.powProd I J).symm x).eval z=(x.eval (ifst z)).eval (isnd z):=by
 nth_rw 1 [← ipair_eta z]
 rw [← powProd_eval,Iso.apply_symm_apply]
end
lemma eprod2FR (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I] :
  Legal (λi:I=>(Hom.eval (λ _=>X) i).prod (Hom.eval (λ _=>Y) i)) :=
 legal_fun λT _ h=>((((((Hom.legal_prod T).app (legal_auto (X.pow I) T)).app
   (legal_auto X T)).app (legal_auto (Y.pow I) T)).app (legal_auto Y T)).app
    ((evalFR X).map h)).app ((evalFR Y).map h)
def prodPow (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I] :
    (HX.Obj.Iso (((HX.Obj.prod X Y)).pow I) ((HX.Obj.prod (X.pow I) (Y.pow I)))) where
  hom:=((Hom.fst X Y).pow I).pair ((Hom.snd X Y).pow I)
  bijective:=Hom.bijective_of_inverse
    (Hom.pi λi=>(Hom.eval (λ _=>X) i).prod (Hom.eval (λ _=>Y) i))
    (by intro;apply El.pi_ext;simp (disch:=(first | assumption | exact legalK _ | exact eprod2FR X Y I)))
    (by intro;apply El.ext <;> apply El.pi_ext <;> simp (disch:=(first | assumption | exact legalK _ | exact eprod2FR X Y I)))
lemma legal_prodPow:Legal (@prodPow G kx C):=by unfold prodPow;exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λw13 w14 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_mk w13) (Plot.app (Plot.app (Plot.app (legal_pow w13) (Plot.app (Plot.app (legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (legal_prod w13) (Plot.app (Plot.app (Plot.app (legal_pow w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w13) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) (plot_proof _)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pair w13) (Plot.app (Plot.app (Plot.app (legal_pow w13) (Plot.app (Plot.app (legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w13) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow w13) (Plot.app (Plot.app (legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Hom.legal_fst w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (w12.reindex w14)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow w13) (Plot.app (Plot.app (legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) ((w8.reindex w10).reindex w14)) (Plot.app (Plot.app (Hom.legal_snd w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (w12.reindex w14)) (plot_proof _)))) (plot_proof _)))))))))))
section
variable [G.Small I] {X Y:C.Obj}
@[simp] theorem prodPow_fst (z:(((HX.Obj.prod X Y)).pow I).El s) (i:I) :
 ((prodPow X Y I) z).fst.eval i=(z.eval i).fst:=by simp [prodPow]
@[simp] theorem prodPow_snd (z:(((HX.Obj.prod X Y)).pow I).El s) (i:I) :
 ((prodPow X Y I) z).snd.eval i=(z.eval i).snd:=by simp [prodPow]
@[simp] theorem prodPow_symm_eval (z:((HX.Obj.prod (X.pow I) (Y.pow I))).El s) (i:I) :
  ((prodPow X Y I).symm z).eval i=(z.fst.eval i).pair (z.snd.eval i):=by
 apply El.ext
 · rw [← prodPow_fst,Iso.apply_symm_apply,El.fst_pair]
 · rw [← prodPow_snd,Iso.apply_symm_apply,El.snd_pair]
end
private lemma eequivFR (X:C.Obj) {I J:NSA.Obj.{0}} [G.Small J] (e:HEquiv I J) :
  Legal λi:I=>Hom.eval (λ _:J=>X) (e i) :=
 legal_fun λT _ h=>(evalFR X).map (Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) (legal_auto I T))
   (legal_auto J T)) (legal_auto e T)) h))
def repow (X:C.Obj) {I J:NSA.Obj.{0}} [G.Small I] [G.Small J] (e:HEquiv I J) :
    (HX.Obj.Iso (X.pow I) (X.pow J)) where
  hom:=Hom.pi λj=>Hom.eval _ (hsymm e j)
  bijective:=Hom.bijective_of_inverse (Hom.pi λi=>Hom.eval _ (e i))
    (by intro;apply El.pi_ext;intro;simp (disch:=(first | assumption | exact legalK _ | exact eequivFR X e | exact eequivFR X (hsymm e))))
    (by intro;apply El.pi_ext;intro;simp (disch:=(first | assumption | exact legalK _ | exact eequivFR X e | exact eequivFR X (hsymm e))))
set_option synthInstance.maxSize 2048 in
lemma legal_repow:Legal (@repow G kx C):=by unfold repow;exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λ _ w14 _ _=>(plot_fun (λ _ w18 _ _=>(plot_fun (λw21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_mk w21) (Plot.app (Plot.app (Plot.app (legal_pow w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi w21) (((w12.reindex w14).reindex w18).reindex w22)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pow w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof _))) (plot_fun (λw25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)))) (plot_fun (λw25 w26 w27 w28=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (plot_proof _)) (plot_fun (λ _ w30 _ _=>(((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w25) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26)) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26)) (w24.reindex w26)))) w28))))))) (plot_proof _)))))))))))))))
section
variable [G.Small I] [G.Small J] {X:C.Obj}
@[simp] theorem repow_eval (x:(X.pow I).El s) (e:HEquiv I J) (j:J) :
    ((X.repow e) x).eval j=x.eval (hsymm e j):=by simp (disch:=(first | assumption | exact legalK _ | exact eequivFR X e | exact eequivFR X (hsymm e))) [repow]
end
def turn (I J:NSA.Obj.{0}):HEquiv ((ProdObj I J)) ((ProdObj J I)) :=
 (Prog.read ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2×ρ.2 ≃ ρ.2×ρ.1.2) (λρ=>Equiv.prodComm ρ.1.2 ρ.2) (push _ (λρ=>Type) _ (push _ (λρ=>Type) _ Prog.empty (I)) (J)) _ (zc (λw0=>(zx (I) (zs (Type)) (λw1 w2=>(zx (J) (zs (Type)) (λw3 w4=>(zb (zg (zm (zm zk w2) w4) (zt (zm (zm zk (rep_prod w2 w4)) (rep_prod w4 w2))))))))))))
def powSwap (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  (HX.Obj.Iso ((X.pow I).pow J) ((X.pow J).pow I)) :=
 (X.powProd J I).symm.trans <| (X.repow (turn J I)).trans <| X.powProd I J
lemma legal_powSwap:Legal (@powSwap G kx C):=by unfold powSwap;exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λ _ w14 _ _=>(plot_fun (λw17 w18 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_trans w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _))) ((w12.reindex w14).reindex w18)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (plot_proof _))) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Iso.legal_symm w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _))) ((w12.reindex w14).reindex w18)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_powProd w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _)) (plot_proof _)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Iso.legal_trans w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (legal_pow w17) (Plot.app (Plot.app (Plot.app (legal_pow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (plot_proof _))) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_repow w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)))) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)))) (plot_proof _)) (plot_proof _)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) ((w12.reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_powProd w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (plot_proof _)) (plot_proof _)))))))))))))))
section
variable [G.Small I] [G.Small J] {X:C.Obj}
@[simp] theorem powSwap_eval (x:((X.pow I).pow J).El s) (i:I) (j:J) :
  (((X.powSwap I J) x).eval i).eval j=(x.eval j).eval i:=by
 have:hsymm (turn J I) (ipair i j)=ipair j i:=by
  refine (askSt (adB1 (adB1 (adB1 (adB1 start J) I) i) j) _).use ?_
  rintro ⟨⟨⟨⟨_,J⟩,I⟩,i⟩,j⟩
  rfl
 simp [powSwap,this]
@[simp] theorem powSwap_symm:(X.powSwap I J).symm=X.powSwap J I:=by
 apply Iso.ext;intro x
 apply (X.powSwap I J).injective
 rw [Iso.apply_symm_apply]
 apply El.pi_ext;intro;apply El.pi_ext;intro;simp
end
end OAI.NumberTheory.RankCircuits.HX.Obj
end
