import Conjectures.Goldbach.Bsd386Dispersion.Volume107
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD.BSD.H.Model
open CurveBSD
open CategoryTheory CategoryTheory H2 P2 Count SharedCat Slot Filter Filter Topology
open scoped ENNReal
variable {σ:Scale} {p:Nat.Primes}
section
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {C:Cabinet.{0} (CountCat σ)}
lemma codim_pull_iso {D E:CountCat σ} (g:D ⟶ E) [IsIso g] (Y:C.Cut E):
  codim (C.pull g Y)=codim Y:=
 codim_pull_split _ _ (IsIso.inv_hom_id _) _
namespace Film.TrueTo
variable {h:ℝ} {T:Film p C} (R:T.TrueTo h)
include R
lemma compare {s:Spread K L} {c:Coords σ} {U:Job p L c} {W:Job p K (s.copies c)}
  (hu:U.Finishes h) (hw:W.Finishes h)
  (hf:U≤Job.pull (s.fwLines c) W) (hb:W≤Job.pull (s.bwLines c) U):
  U.cost=W.cost ∧ ∀ M,T.eval h M U=C.pull (s.toCopies c M) (T.eval h M W):=by
 have a (M):T.eval h M U=C.pull (s.toCopies c M) (T.eval h M W):=by
  refine eq_of_codim ?_ ?_
  · rw [R.eval_pull hw (s.digitizes_toCopies c p M)]
    exact R.eval_mono M hu (hw.pull _) (.of_le hf)
  · rw [codim_pull_iso, ← codim_pull_iso (s.fromCopies c M) (T.eval h M U),
     R.eval_pull hu (s.digitizes_fromCopies c p M)]
    exact codim_anti (R.eval_mono M hw (hu.pull _) (.of_le hb))
 obtain ⟨_,h₁,h₂⟩:=(hu.eventually.and hw.eventually).exists
 refine ⟨?_,a⟩
 rw [← R.eval_digit_cost h₁,← R.eval_digit_cost h₂,a,codim_pull_iso]
lemma raise (s:Spread K L) (c:Coords σ) (W:Wash p K) (B:FreqBox):
  ((W.raise (algebraMap K L)).job B c h).cost=(W.job B (s.copies c) h).cost ∧
   ∀ M,T.eval h M ((W.raise (algebraMap K L)).job B c h) =
    C.pull (s.toCopies c M) (T.eval h M (W.job B (s.copies c) h)):=
 R.compare ((Wash.steep ..).finishes R.nn) ((Wash.steep ..).finishes R.nn)
  (s.fw_job c W B h) (s.bw_job c W B h)
lemma raise_scale (s:Spread K L) (c:Coords σ) (W:Wash p K) (B:FreqBox) (e:ℕ → ℕ):
  (Job.pull (pScale p _ c e) ((W.raise (algebraMap K L)).job B c h)).cost =
   (Job.pull (pScale p _ _ e) (W.job B (s.copies c) h)).cost:=
 (R.compare (((Wash.steep ..).finishes R.nn).pull _)
  (((Wash.steep ..).finishes R.nn).pull _)
  (scal_pull_le _ (s.fw_job c W B h) _) (scal_pull_le _ (s.bw_job c W B h) _)).1
end Film.TrueTo
end
variable {F:Level} {A:Plan σ F}
def tintWash (v:FPlace F) (s:Shade F):Wash v.p F:=
 (Wash.basic (s.branch v)).raise s.incl.toRingHom
private lemma spread_weight (s:Shade F) [Algebra s.K F]
  (k:Spread s.K F) (c:Coords σ):(k.copies c).volume=s.units c:=by
 rw [k.copies_volume,Shade.units,Primary.cap,Level.degree,k.card,Nat.cast_mul,
   eq_div_iff (by exact_mod_cast s.deg_pos.ne'),Shade.deg]
 ring
namespace Venue
variable (V:Venue A Set.univ)
def lens:Slot.Lens A where
 eval v h c u B s:=(V.cinema v trivial).eval h (width σ u) ((tintWash v s).job B c h)
lemma chinese (v:FPlace F):Chinese V.lens v (prism σ v):=by
 intro h hh c u hu ι _ B s hm he
 refine (V.cinema v trivial).codim_joint (M:=width σ u)
  (fun i => tintWash v (s i)) c B (by simpa [posPart_of_nonneg hu] using hm)
  (fun i => (s i).units c*(B i).μ) hh ?_ he
 intro i t ht
 let:=(s i).incl.toAlgebra
 obtain ⟨k⟩:=spread_exists (s i).K F
 exact (((V.cinema v trivial).good ht).raise k c (Wash.basic ((s i).branch v)) _).1.trans
  ((Wash.cost_basic _ _ _ ht).trans (by rw [spread_weight (s i)]))
def Supplied (t:Tariff):Prop:=
 ∀ (r:Request σ F) (M:Radix σ),r.B.h*Real.log 2≤M.width → ∃ X,V.Winner t r M X
lemma cutWitness {t:Tariff} (ht:V.Supplied t):Native V.lens t:=by
 intro c B s H hH u hu
 let:=s.incl.toAlgebra
 obtain ⟨k⟩:=spread_exists s.K F
 let r:Request σ F:=⟨s,B,k.copies c,H,hH⟩
 let M:=width σ u
 have hw:M.width=u:=by
  have:0<B.h*Real.log 2:=mul_pos B.pos (Real.log_pos (by norm_num))
  exact (width_eq _).trans (posPart_of_nonneg (this.trans hu).le)
 obtain ⟨X,w⟩:=ht r M (by rw [hw]; exact hu.le)
 refine ⟨A.gen.pull (k.toCopies c M) X, ?_,?_,?_⟩
 · rw [← spread_weight s k]
   exact (codim_pull_iso (C:=A.gen) (k.toCopies c M) X).trans w.rank
 · have hp:=w.price
   rw [hw] at hp
   rw [← spread_weight s k]
   exact (A.ht_pull_le (k.toCopies c M) X).trans hp
 intro v h hh
 refine (A.red_le_pull v hh (k.toCopies c M) X).trans ?_
 exact (Subobject.pull_mono _ (w.red v trivial h hh)).trans
  ((((V.cinema v trivial).good hh).raise k c (Wash.basic (s.branch v)) B).2 M).ge
variable {c:Coords σ}
open Primary
private def beamLines (r:Beam F c):Lines F c F r.d:=
 fun n => (r.f n).mulVecLin.toAddMonoidHom
private def beamJob (v:FPlace F) (r:Beam F c) (h:ℝ):Job v.p F c:=
 Job.pull (beamLines r) ((tintWash v r.s).job r.B r.d h)
private lemma beam_mem (v:FPlace F) (r:Beam F c) (h:ℝ) (n a z):
  z∈beamJob v r h n a ↔ r.mem (prism σ v) h n a z:=by
 rw [beamJob,Job.pull,Submodule.mem_comap,beamLines,Work.act_matrix,Wash.mem_job]
 rfl
private lemma beam_fin (v:FPlace F) (r:Beam F c) {h:ℝ} (hh:0≤h):
  (beamJob v r h).Finishes h:=
 ((Wash.steep ..).finishes hh).pull _
private lemma beam_test (v:FPlace F) {r:Beam F c} {h u:ℝ} (hh:0≤h)
  (hr:r.ok u):
  r.pull V.lens v h u=(V.cinema v trivial).eval h (width σ u) (beamJob v r h):=by
 have he:Digitizes (M:=width σ u) (N:=width σ r.w) v.p (beamLines r) (feed F u r.w r.M):=
  feed_digit hr.2.1 (f:=r.f) hr.2.2 v.p
 exact ((V.cinema v trivial).good hh).eval_pull (((tintWash v r.s).steep ..).finishes hh) he
lemma horn (v:FPlace F):Horn V.lens v (prism σ v):=by
 intro h hh c u _ ι _ r y hr hy hcell
 have g:=(V.cinema v trivial).good hh
 simp_rw [fun i => V.beam_test v hh (hr i),V.beam_test v hh hy]
 have hf (i):=beam_fin v (r i) hh
 have he:=g.eval_iInf (width σ u) hf
 refine he.ge.trans (g.eval_mono _ (Job.Finishes.iInf hf) (beam_fin v y hh) ?_)
 filter_upwards [hcell] with n hn a ha z hz
 rw [beam_mem]
 refine hn a ha z ?_
 simpa only [iInf_apply,Submodule.mem_iInf,beam_mem] using hz
include V in
lemma lenPres:A.gen.inc.LenPres:=by
 obtain ⟨v,_⟩:=place_two F
 intro X
 have h:=((V.cinema v trivial).good zero_le_one).length X
 rwa [A.len_loc _ zero_le_one,one_mul,one_mul,←CountCat.len_eq] at h
private lemma save_aux (v:FPlace F) (c:Coords σ) (B:FreqBox) (s:Shade F) (u w:ℝ)
  {e:ℕ → ℕ} (he:Tendsto (fun n => e n*Real.log v.p.val/σ.k n) σ.f (𝓝 (w-u)))
  (f:wire F c u ⟶ wire F c w)
  (hf:Digitizes (M:=width σ u) (N:=width σ w) v.p (pScale v.p F c e) f):
  ∃ h:ℝ,0≤h∧codim ((A.loc v h).pull f (V.lens.eval v h c w B s)) ≤
   h*(s.units c*B.μ)-s.units c*B.ν*(w-u):=by
 let:=s.incl.toAlgebra
 obtain ⟨k⟩:=spread_exists s.K F
 obtain ⟨h,hh,hc⟩:=((eventually_ge_atTop (0:ℝ)).and
  (Wash.cost_saving (s.branch v) B (k.copies c) he)).exists
 rw [spread_weight s] at hc
 have g:=(V.cinema v trivial).good hh
 have ju:=((tintWash v s).steep B c).finishes hh
 refine ⟨h,hh,?_⟩
 exact (congrArg codim (g.eval_pull ju hf)).le.trans ((g.eval_le_cost _ (ju.pull _)).trans_eq
  ((g.raise_scale k c (Wash.basic (s.branch v)) B e).trans hc))
lemma savings:Savings V.lens:=by
 intro v c B s u w _ huw
 have d:=sub_nonneg.mpr huw.le
 have hp:=logPeriod_pos v.p
 have hl:Tendsto (fun n => expo σ v.p (w-u) n*Real.log v.p.val/σ.k n)
   σ.f (𝓝 (w-u)):=by
  have h:=(rounds_tendsto σ (div_nonneg d hp.le)).mul_const (logPeriod v.p)
  rw [div_mul_cancel₀ _ hp.ne'] at h
  exact h.congr fun n => div_mul_eq_mul_div ..
 apply V.save_aux v c B s u w hl
 have eq:pScale v.p F c (expo σ v.p (w-u)) =
   (fun n => (radInt F c v.p (w-u) n).mulVecLin.toAddMonoidHom):=by
  refine funext fun n => AddMonoidHom.ext fun x => funext fun i => ?_
  have h:=radInt_vec F c v.p (u:=w-u) (RingHom.id _) n x i
  change (v.p.val^expo σ v.p (w-u) n)•x i=_
  rw [nsmul_eq_mul,Nat.cast_pow]
  exact h.symm
 rw [eq]
 exact feed_digit (f:=radInt F c v.p (w-u)) (allowed_radMap F c v.p d)
  (Eventually.of_forall (radInt_spec F c v.p)) v.p
lemma ready {t:Tariff} (ht:V.Supplied t):Ready V.lens t (prism σ):=
 ⟨V.lenPres,V.cutWitness ht,V.savings,V.horn,V.chinese⟩
end CurveBSD.BSD.H.Model.Venue
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal
 Functor.OplaxMonoidal Functor.Monoidal
open SharedCat CAT H2 P2.H
section
variable {P:H2.Places} {R:Rig} (S:HSystem P R)
namespace Realization
variable {S} {R':Rig} {S':HSystem P R'} (i:S.Embedding S' 1)
 {A:Arith.{0}} (r:Realization S'.toSystem S'.h A)
private lemma wt_i (X:R):wt (i.F.obj X)=wt X:=by simp [wt]
private lemma ind_i {X:R} (x:S.gen.pt X):IsInd (i.gen.map x) ↔ IsInd x:=by
 have h₀:=i.gen.map_le 0 x
 have h₁:=i.gen.map_le x (shift 1 0)
 simp only [Raw.Embedding.map_zero,Raw.Embedding.map_shift,one_mul] at h₀ h₁
 exact ⟨fun h => ⟨h₀.mp h.nonneg,h₁.mp h.le,by simpa using h.dist_sq⟩,
  fun h => ⟨h₀.mpr h.nonneg,h₁.mpr h.le,by simpa using h.dist_sq⟩⟩
private def restrict:Realization S.toSystem S.h A where
 F:=i.F.op ⋙ r.F
 neutral' _:=r.neutral' _
 mass_obj X:=(r.mass_obj _).trans (wt_i i X)
 Matches x U:=r.Matches (i.gen.map x) U
 exists_matches hx hh:=r.exists_matches ((ind_i i _).mpr hx)
  ((i.h_map_finite _).mpr hh)
 ind' hx:=(ind_i i _).mp hx.ind
 rational' hx:=hx.rational
 size_cut' hx:=hx.size_cut.trans (by rw [wt_i,i.gen.vol_map,one_mul])
 price' hx _ hh:=by rw [← wt_i i]; exact hx.price (by simpa using hh)
 carry_iff' hx _ _ hy f:=((Raw.carry_map_iff i.F i.gen.map i.gen.map_act i.gen.map_blk
  (fun _ _ _ => (i.gen.map_inj ..).mp)).symm).trans (hx.carry_iff hy (i.F.map f))
 inf' hx hy:=by rw [i.gen.map_inf]; exact hx.inf hy
 sup' hx hy:=by rw [i.gen.map_sup]; exact hx.sup hy
 act' hx e:=by rw [i.gen.map_act]; exact hx.act _
 blk' hx hy d:=by rw [i.gen.map_blk]; exact hx.blk hy _
 left' hx Y:=by
  rw [i.gen.map_ten,i.gen.map_zero,comp_μ,pushCut_comp]
  exact (hx.left _).act _
 right' hy X:=by
  rw [i.gen.map_ten,i.gen.map_zero,comp_μ,pushCut_comp]
  exact (hy.right _).act _
 matches_zero X:=by rw [i.gen.map_zero]; exact r.matches_zero _
 matches_one X:=by rw [i.gen.map_shift,one_mul,i.gen.map_zero]; exact r.matches_one _
 place:=r.place
 weight:=r.weight
 coprm:=r.coprm
 dirDist_spec_sup hx hy hk v _ ht:=by
  refine (r.dirDist_spec_sup hx hy hk v ht).trans ?_
  simp only [wt_i, ← i.gen.map_scale, ← i.map_R, ← (i.loc v).map_inf,
   gap, ← (i.loc v).map_sup,(i.loc v).vol_map,one_mul]
end Realization
end
open Subobject
namespace Span.Match
variable {R G:Type}
  [SmallCategory R] [Preadditive R]
  [MonoidalCategory R] [SymmetricCategory R]
  [SmallCategory G] [Abelian G] [Length G]
  {F:R ⥤ G}
  {e:Span F} {X Y:R}
  {a b:Subobject (F.obj X)} {u v:Subobject (e.P.obj X)}
private def ic (e:Span F) (X:R):e.old.obj (F.obj X) ≅ e.fresh.obj (e.P.obj X):=e.iso.app X
private lemma aligned:e.Match a u ↔ (a.fmap e.old).push (ic e X).hom=u.fmap e.fresh:=Iff.rfl
private lemma size_eq (ha:e.Match a u):size a=size u:=by
 simp only [aligned] at ha
 rw [← Functor.LenPres.size_fmap e.len_old a,
  ← Functor.LenPres.size_fmap e.len_fresh u, ← ha,size_push_of_mono]
private lemma top (e:Span F) (X:R):e.Match (⊤:Subobject (F.obj X)) ⊤:=by
 simp only [aligned]
 rw [fmap_top,fmap_top,push_top,image_eq_top_iff]
 infer_instance
private lemma bot (e:Span F) (X:R):e.Match (⊥:Subobject (F.obj X)) ⊥:=by
 simp only [aligned]
 rw [fmap_bot,fmap_bot,push_bot]
private lemma inf (ha:e.Match a u) (hb:e.Match b v):e.Match (a⊓b) (u⊓v):=by
 simp only [aligned] at *
 rw [fmap_inf,fmap_inf,push_inf,ha,hb]
private lemma sup (ha:e.Match a u) (hb:e.Match b v):e.Match (a⊔b) (u⊔v):=by
 simp only [aligned] at *
 rw [fmap_sup,fmap_sup,push_sup,ha,hb]
private lemma le_iff (ha:e.Match a u) (hb:e.Match b v):a≤b ↔ u≤v:=by
 rw [← dirDist_eq_zero, ← dirDist_eq_zero,dirDist,dirDist,ha.size_eq,(ha.inf hb).size_eq]
private lemma push (ha:e.Match a u) (f:X ⟶ Y):
  e.Match (a.push (F.map f)) (u.push (e.P.map f)):=by
 have h:e.old.map (F.map f) ≫ (ic e Y).hom =
   (ic e X).hom ≫ e.fresh.map (e.P.map f):=e.iso.hom.naturality f
 simp only [aligned] at *
 rw [fmap_push,fmap_push, ← push_comp,h,push_comp,ha]
private lemma mapsTo_iff (ha:e.Match a u) {b' v'} (hb:e.Match b' v') (f:X ⟶ Y):
  a.MapsTo (F.map f) b' ↔ u.MapsTo (e.P.map f) v':=
 (ha.push f).le_iff hb
end Span.Match
namespace Extension
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {a:Assembly S}
 (e:Extension a.ready) {X Y:R}
private structure Link (x:S.gen.pt X) (u:Subobject (e.P.obj (a.ι.obj (op X)))):Prop where
 ind:IsInd x
 finite:S.h x≠⊤
 common:e.Match (a.cut ⟨x,ind⟩) u
namespace Link
private lemma exists_link {x:S.gen.pt X} (hx:IsInd x) (h:S.h x≠⊤):
  ∃ u,e.Link x u:=by
 have hr:=(a.rat_cut 0 ⟨x,hx⟩).mpr h
 obtain ⟨u,hu⟩:=e.exists_match _ _ hr
 exact ⟨u,hx,h,hu⟩
private lemma zero (X:R):e.Link (0:S.gen.pt X) ⊤:=by
 refine ⟨isInd_zero,by simp, ?_⟩
 rw [a.cut_zero _ rfl]
 exact Span.Match.top ..
private lemma one (X:R):e.Link (shift 1 (0:S.gen.pt X)) ⊥:=by
 refine ⟨isInd_top,by simp, ?_⟩
 rw [a.cut_one _ rfl]
 exact Span.Match.bot ..
variable {e} {x:S.gen.pt X} {u:Subobject (e.P.obj (a.ι.obj (op X)))}
private lemma size_eq (hx:e.Link x u):size u=wt X*(1-vol x):=
 hx.common.size_eq.symm.trans (a.size_cut _)
private lemma carry_iff {y:S.gen.pt Y} {v}
  (hx:e.Link x u) (hy:e.Link y v) (f:X ⟶ Y):
  Raw.Carry x f y ↔ v.MapsTo (e.P.map (a.ι.map f.op)) u:=
 (a.carry_iff ⟨x,hx.ind⟩ f ⟨y,hy.ind⟩).trans (hy.common.mapsTo_iff hx.common _)
private lemma act (hx:e.Link x u) (i:X ≅ Y):
  e.Link ((BSD.H2.Device.act _ i x)) (u.push (e.P.map (a.ι.map i.inv.op))):=by
 refine ⟨(Raw.isInd_act ..).mpr hx.ind,by simpa using hx.finite, ?_⟩
 rw [a.cut_act i ⟨x,hx.ind⟩ _ rfl]
 exact hx.common.push _
private lemma blk {Z:R} {y:S.gen.pt Y} {v}
  (hx:e.Link x u) (hy:e.Link y v) (d:SumFrame X Y Z):
  e.Link (BSD.H2.Raw.blk _ d x y)
   (u.push (e.P.map (a.ι.map d.fst.op))⊔v.push (e.P.map (a.ι.map d.snd.op))):=by
 refine ⟨(Raw.isInd_blk ..).mpr ⟨hx.ind,hy.ind⟩, ?_, ?_⟩
 · simp only [S.h_blk,ne_eq,Cost.shareN_top,not_or]
   exact ⟨hx.finite,hy.finite⟩
 · rw [a.cut_blk d ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
   exact (hx.common.push _).sup (hy.common.push _)
private lemma left (hx:e.Link x u) (Y:R):
  e.Link ((BSD.H2.Device.ten _ x (0:S.gen.pt Y)))
   ((leftCut e.P (a.ι.obj (op Y)) u).push (e.P.map (μ a.ι (op X) (op Y)))):=by
 refine ⟨(Raw.isInd_ten_zero ..).mpr hx.ind,by simpa using hx.finite, ?_⟩
 rw [a.cut_left ⟨x,hx.ind⟩ Y _ rfl]
 exact (e.match_left hx.common _).push _
private lemma right (hx:e.Link x u) (Y:R):
  e.Link ((BSD.H2.Device.ten _ (0:S.gen.pt Y) x))
   ((rightCut e.P (a.ι.obj (op Y)) u).push (e.P.map (μ a.ι (op Y) (op X)))):=by
 refine ⟨(Raw.isInd_zero_ten ..).mpr hx.ind,by simpa using hx.finite, ?_⟩
 rw [a.cut_right Y ⟨x,hx.ind⟩ _ rfl]
 exact (e.match_right hx.common _).push _
private lemma inf_sup {y:S.gen.pt X} {v} (hx:e.Link x u) (hy:e.Link y v):
  e.Link (x⊓y) (u⊔v)∧e.Link (x⊔y) (u⊓v):=by
 have h:=WithTop.add_ne_top.mp (ne_top_of_le_ne_top
  (WithTop.add_ne_top.mpr ⟨hx.finite,hy.finite⟩) (S.h_submod x y))
 refine ⟨⟨hx.ind.inf hy.ind,h.1, ?_⟩,⟨hx.ind.sup hy.ind,h.2, ?_⟩⟩
 · rw [a.cut_inf ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
   exact hx.common.sup hy.common
 · rw [a.cut_sup ⟨x,hx.ind⟩ ⟨y,hy.ind⟩ _ rfl]
   exact hx.common.inf hy.common
private lemma rat (hx:e.Link x u) (z:Refs S X):(e.scheme.degree (a.mark z)).Rat u:=
 ne_bot_of_le_ne_bot ((a.rat_cut z _).mpr hx.finite) (e.lower _ hx.common)
private lemma price (hx:e.Link x u) {r:ℝ} (h:S.h x ≤ ↑r):
  -(e.scheme.degree (a.mark 0)).val u≤wt X*r:=by
 obtain ⟨s,hs⟩:=WithTop.ne_top_iff_exists.mp hx.finite
 apply le_trans _ (mul_le_mul_of_nonneg_left
  (WithTop.coe_le_coe.mp (hs.le.trans h)) (wt_pos X).le)
 rw [neg_le, ← (hx.rat 0).le_iff, ← mul_neg, ← a.degree_zero ⟨x,hx.ind⟩ hs.symm]
 exact e.lower _ hx.common
private lemma variation (hx:e.Link x u) (z:Refs S X):
  (e.scheme.degree (a.mark z)).val u =
  (e.scheme.degree (a.mark 0)).val u+wt X*(z.charge x-z.volume):=by
 have ho (w:Refs S X):=(a.rat_cut w ⟨x,hx.ind⟩).mpr hx.finite
 rw [add_comm, ← sub_eq_iff_eq_add,e.difference _ _ hx.common (ho z),
   sub_eq_iff_eq_add,add_comm, ← WithBot.coe_eq_coe,WithBot.coe_add,(ho 0).coe,(ho z).coe]
 exact a.degree_vs_zero z _
end Link
private lemma len_obj (X:R):len (e.P.obj (a.ι.obj (op X)))=wt X:=by
 simpa using (Link.zero e X).size_eq
private lemma zero_nonpos (u:Subobject (e.P.obj (a.ι.obj (op X)))):
  e.scheme.degree (a.mark 0) u≤0:=by
 rw [a.mark_zero]
 exact e.base_nonpos _ _
private lemma zero_total (X:R):
  (e.scheme.degree (a.mark (0:Refs S X))).val ⊤=0:=by
 rw [← WithBot.coe_eq_coe,(Degree.rat_top _).coe,e.top,a.degree_top]
 simp
end Extension
namespace Scheme.Model
variable {R G:Type}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G]
  [TensorExact G] [Length.Complete G] [Length.Multiplicative G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive] [F.Braided]
  {s:Scheme D F} (m:s.Model) {X Y Z:R}
private structure Inc (x₁ x₀:D.Mark X) where
 f:m.obj x₁ ⟶ m.obj x₀
 generic:m.arith.η.map f=𝟙 (F.obj X)
namespace Inc
variable {m}
 {x₁ x₀:D.Mark X} {y₁ y₀:D.Mark Y}
 (i:m.Inc x₁ x₀) (j:m.Inc y₁ y₀)
private def sub:Subobject (m.obj x₀):=imageSubobject i.f
private lemma mono:Mono i.f:=
 (mono_generic_iff _).mp (by rw [i.generic]; infer_instance)
private lemma full:liftCut i.sub=⊤:=by
 rw [sub,liftCut_image,i.generic,image_eq_top_iff]
 infer_instance
private lemma self (i:m.Inc x₀ x₀):i.sub=⊤:=by
 have h:i.f=𝟙 _:=generic_map_injective (by rw [i.generic,m.arith.η.map_id] <;> rfl)
 rw [sub,image_eq_top_iff,h]
 infer_instance
private lemma degree {u:Cut (m.obj x₀)} (hu:Rational u):
  subdeg (sat u⊓i.sub)=(s.degree x₁).val u:=by
 have:=i.mono
 erw [inf_comm,sub, ← push_pull,subdeg_push_mono, ← hu.sat_pull,subdeg_sat,
   m.cutDeg_obj _ _ (hu.pull _),pullCut,i.generic,pull_id]
private lemma maps (g:m.obj x₀ ⟶ m.obj y₀) (h:m.obj x₁ ⟶ m.obj y₁)
  (e:m.arith.η.map g=m.arith.η.map h):
  i.sub.MapsTo g j.sub:=by
 have k:i.f ≫ g=h ≫ j.f:=generic_map_injective (by
  erw [m.arith.η.map_comp,m.arith.η.map_comp,i.generic,j.generic,
    Category.id_comp,Category.comp_id,e])
 rw [MapsTo,sub,sub, ← image_comp,k]
 exact imageSubobject_comp_le _ _
private lemma tensor {z₁ z₀:D.Mark Z} (k:m.Inc z₁ z₀)
  (g:m.obj x₀ ⊗ m.obj y₀ ⟶ m.obj z₀)
  (h:m.obj x₁ ⊗ m.obj y₁ ≅ m.obj z₁)
  (e:μ m.arith.η (m.obj x₀) (m.obj y₀) ≫ m.arith.η.map g =
     μ m.arith.η (m.obj x₁) (m.obj y₁) ≫ m.arith.η.map h.hom):
  k.sub=(i.sub.tensor j.sub).push g:=by
 have p:(i.f ⊗ₘ j.f) ≫ g=h.hom ≫ k.f:=generic_map_injective (by
  erw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ _ _ _),
    ← μ_natural_assoc,i.generic,j.generic,id_tensorHom_id,Category.id_comp,e,
    k.generic,Category.comp_id])
 haveI:TensorRightExact m.arith.C:=m.arith.iTensorC
 rw [sub,sub,sub,tensor_image, ← image_comp,p,image_comp_epi]
private lemma right_equiv {A:Arith} {X Y:A.C} (e:X ⊗ Y ≅ 𝟙_ A.C):
  (tensorRight X).IsEquivalence:=by
 let mk {B C:A.C} (g:B ⊗ C ≅ 𝟙_ A.C):=
  (tensorRightTensor B C).symm ≪≫ (tensoringRight A.C).mapIso g ≪≫ rightUnitorNatIso A.C
 exact Functor.IsEquivalence.mk' (tensorRight Y) (mk e).symm (mk ((β_ Y X) ≪≫ e))
private lemma invertible {Y:m.arith.C} (g:m.obj x₁ ⊗ Y ≅ 𝟙_ m.arith.C):
  (tensorRight (i.sub:m.arith.C)).IsEquivalence:=by
 have:=i.mono
 rw [sub,imageSubobject_mono]
 exact right_equiv (whiskerRightIso (underlyingIso i.f) Y ≪≫ g)
end Inc
variable {x:D.Mark X} {y:D.Mark Y} {z:D.Mark Z}
private lemma left_lift (g:m.obj x ⊗ m.obj y ⟶ m.obj z) (f:X ⊗ Y ⟶ Z)
  (h:μ m.arith.η (m.obj x) (m.obj y) ≫ m.arith.η.map g=μ F X Y ≫ F.map f)
  (u:Cut (m.obj x)):
  pushCut g ((BSD.P2.H.tensorCut u ⊤))=(leftCut F Y u).push (F.map f):=by
 erw [pushCut,tensorCut,leftCut, ← image_comp, ← image_comp]
 simp only [tensorHom_def',Category.assoc,μIso_hom]
 rw [image_comp_epi,h]
private lemma right_lift (g:m.obj x ⊗ m.obj y ⟶ m.obj z) (f:X ⊗ Y ⟶ Z)
  (h:μ m.arith.η (m.obj x) (m.obj y) ≫ m.arith.η.map g=μ F X Y ≫ F.map f)
  (u:Cut (m.obj y)):
  pushCut g ((BSD.P2.H.tensorCut ⊤ u))=(rightCut F X u).push (F.map f):=by
 erw [pushCut,tensorCut,rightCut, ← image_comp, ← image_comp]
 simp only [tensorHom_def,Category.assoc,μIso_hom]
 rw [image_comp_epi,h]
private lemma neutral (x:D.Mark X) (ht:(s.degree x).val ⊤=0)
  (h : ∀ u,s.degree x u≤0):
  Neutral (m.obj x):=by
 refine ⟨?_,?_⟩
 · rw [m.deg_obj,ht]
 · intro t
   refine (subdeg_le_cutDeg t).trans ?_
   have hr:Rational (liftCut t):=⟨t,rfl⟩
   have hh:=(m.rational_obj x _).mp hr
   rw [m.cutDeg_obj _ _ hr]
   exact hh.ge_iff.mp (h _)
end Scheme.Model
variable {P:H2.Places} {R:Rig}
namespace Extension
variable {S:HSystem P R} {a:Assembly S}
  (e:Extension a.ready) (m:e.scheme.Model)
private def pattern (a:Assembly S):a.D.Pattern a.ι where
 mark X:=a.mark (0:Refs S X.unop)
 shear f:=a.shear _ _ f.unop (Refs.carry_zero _)
 tensor X Y:=by
  have h:=a.tensor (0:Refs S X.unop) (0:Refs S Y.unop)
  simpa using h
 unit:=a.unit
variable {X Y:R}
private lemma rational {x:S.gen.pt X} {u:Cut (m.obj (a.mark (0:Refs S X)))}
  (hx:e.Link x u):Rational u:=
 (m.rational_obj ..).mpr (hx.rat 0)
private def hor:Horizontal S.toSystem S.h m.arith where
 F:=m.functor (pattern a)
 neutral' X:=m.neutral _ (e.zero_total X.unop) (fun u => e.zero_nonpos u)
 mass_obj X:=e.len_obj X
 Matches:=e.Link
 exists_matches:=Link.exists_link e
 ind' hx:=hx.ind
 rational' hx:=e.rational m hx
 size_cut' hx:=hx.size_eq
 price' hx _ hh:=by
  erw [m.cutDeg_obj _ _ (e.rational m hx)]
  exact hx.price hh
 carry_iff' hx _ _ hy f:=by rw [m.generic_map]; exact hx.carry_iff hy f
 inf' hx hy:=(hx.inf_sup hy).1
 sup' hx hy:=(hx.inf_sup hy).2
 act' hx i:=by rw [pushCut,m.generic_map]; exact hx.act i
 blk' hx hy d:=by rw [pushCut,pushCut,m.generic_map,m.generic_map]; exact hx.blk hy d
 left' hx Y:=by
  erw [m.left_lift _ _ (m.generic_μ ..)]
  exact hx.left Y
 right' hy X:=by
  erw [m.right_lift _ _ (m.generic_μ ..)]
  exact hy.right X
 matches_zero:=Link.zero e
 matches_one:=Link.one e
private lemma inhabited_inc {z:Refs S X} (hz:0≤z):
  Nonempty (m.Inc (a.mark z) (a.mark 0)):=by
 obtain ⟨g,hg⟩:=m.lift_of_shear _ _ _
  (a.shear _ _ _ ((Refs.pred S).carry_id.mpr hz))
 exact ⟨⟨g,by simpa using hg⟩⟩
private def inc {z:Refs S X} (hz:0≤z):m.Inc (a.mark z) (a.mark 0):=
 (e.inhabited_inc m hz).some
open scoped Classical in
private def lattice (z:Refs S X):Subobject ((e.hor m).F.obj (op X)):=
 if hz:0≤z then (e.inc m hz).sub else ⊤
private lemma lattice_eq {z:Refs S X} (hz:0≤z):
  e.lattice m z=(e.inc m hz).sub:=dite_eq_left hz
private lemma const_cancel (v:P) (t:ℝ):
  (Refs.const S v t X).ten (Refs.const S v (-t) (𝟙_ R))=0:=by
 apply Refs.ext; funext u
 rcases eq_or_ne u v with rfl | h
 · simp [Refs.const,Raw.shift_ten,Raw.ten_shift]
 · simp [Refs.const,h]
private def view:View S m.arith where
 toHorizontal:=e.hor m
 L:=e.lattice m
 L_zero X:=by rw [e.lattice_eq m le_rfl]; exact (e.inc m le_rfl).self
 full hz:=by rw [e.lattice_eq m hz]; exact (e.inc m hz).full
 L_carry hz hw hf:=by
  rw [e.lattice_eq m hz,e.lattice_eq m hw]
  obtain ⟨g,hg⟩:=m.lift_of_shear _ _ _ (a.shear _ _ _ hf)
  exact (e.inc m hw).maps (e.inc m hz) _ g ((m.generic_map (pattern a) _).trans hg.symm)
 L_ten {X Y z w} hz hw:=by
  have h:=Refs.ten_nonneg hz hw
  rw [e.lattice_eq m h,e.lattice_eq m hz,e.lattice_eq m hw]
  obtain ⟨g,hg⟩:=m.lift_of_tensor _ _ _ (a.tensor z w)
  exact (e.inc m hz).tensor (e.inc m hw) (e.inc m h) _ g
   ((m.generic_μ (pattern a) _ _).trans hg.symm)
 invertible v t ht:=by
  rw [e.lattice_eq m (Refs.const_nonneg _ ht)]
  have h:=a.tensor (Refs.const S v t (𝟙_ R)) (Refs.const S v (-t) (𝟙_ R))
  rw [const_cancel] at h
  obtain ⟨g,_⟩:=m.lift_of_tensor _ _ _ h
  haveI:(e.hor m).F.Braided:=(e.hor m).braided
  exact (e.inc m _).invertible (g ≪≫ (e.hor m).F.mapIso (ρ_ (𝟙_ _))
   ≪≫ (εIso (e.hor m).F).symm)
 degree hz _ _ hx:=by
  have hr:=e.rational m hx
  erw [e.lattice_eq m hz,(e.inc m hz).degree hr,m.cutDeg_obj _ _ hr]
  exact Link.variation hx _
end Extension
open P2.Gauss P2.Clone
namespace Extension
variable {S:HSystem P R} {a:Assembly S} [Linear ℚ a.G] (e:Extension a.ready)
private abbrev card (X:a.C):Card (TensorCat.of e.B) (TensorCat.of a.G):=
 ⟨e.P.obj X,a.F.obj X,fun U V => e.Match V U⟩
private lemma valid:Valid (fun z => ∃ X,z=e.card X) where
 reads:=by
  rintro _ ⟨X,rfl⟩
  exact ⟨fun U V => e.Match V U,
   ⟨Span.Match.bot .., fun h k => h.inf k,fun h k => h.sup k,fun h => h.size_eq.symm⟩,
   Span.Match.top .., fun _ _ h => h⟩
 tensor:=by
  rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
  refine ⟨_,⟨X ⊗ Y,rfl⟩,μIso e.P X Y,μIso a.F X Y, ?_⟩
  rintro _ _ (⟨U,V,h,rfl,rfl⟩|⟨U,V,h,rfl,rfl⟩)
  · erw [tensor_top,tensor_top,fmap_def,fmap_def,← image_comp,← image_comp]
    exact e.match_left h Y
  · erw [top_tensor,top_tensor,fmap_def,fmap_def,← image_comp,← image_comp]
    exact e.match_right h X
end Extension
lemma Impl.exists_realization (S:HSystem P R)
  {l:Set Law} (h:Approx.Warm l)
  (g : ∀ L∈l,S.gen.Obeys L):
  ∃ (A:Arith.{0}) (r:Realization S.toSystem S.h A),
   FrameCompat A ∧ ∃ d:Desk (TensorCat.of A.G),
   ∀ X:R,d.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ x,r.Matches x U):=by
 obtain ⟨R',T,hT,laws,⟨i⟩⟩:=stabilize S
 have ob L hl:=laws L (g L hl)
 obtain ⟨a⟩:=assemble T hT
 let:=a.linear h ob
 obtain ⟨e⟩:=a.ready.exists_extension
 obtain ⟨m⟩:=e.scheme.exists_model e.framed
 refine ⟨m.arith,(e.view m).realize.restrict i,m.frameCompat,
  ⟨TensorCat.of a.G,a.gaussian h ob,e.valid.world⟩,fun X => ?_⟩
 change Desk.Covers (C:=TensorCat.of m.arith.G) _
  (m.arith.η.obj ((e.view m).realize.F.obj (op (i.F.obj X))))
  (fun U => ∃ x:S.gen.pt X,(e.view m).realize.Matches (i.gen.map x) U)
 rw [View.realize_horizontal]
 refine ⟨_,_,e.valid.keeps ⟨a.ι.obj (op (i.F.obj X)),rfl⟩, ?_⟩
 rintro U ⟨x,hx⟩
 exact ⟨_,(show e.Link (i.gen.map x) U from hx).common⟩
end CurveBSD.BSD.H.Bundles
end
end
namespace CurveBSD.BSD.H.Bundles
open CAT H2 P2.H P2.Gauss P2.Clone Opposite
lemma exists_realization {P:H2.Places} {R:Rig}
  (S:HSystem P R) {l:Set Law} (h:Approx.Warm l)
  (g : ∀ L∈l,S.gen.Obeys L):
  ∃ (A:Arith.{0}) (r:Realization S.toSystem S.h A),
   FrameCompat A ∧ ∃ d:Desk (TensorCat.of A.G),
   ∀ X:R,d.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ x,r.Matches x U):=by
 exact Impl.exists_realization S h g
end CurveBSD.BSD.H.Bundles
noncomputable section
open Filter
namespace CurveBSD.BSD.H.Model
open CAT H2 P2 Count Filter Filter
variable {σ:Scale} {F:Level} {t:Tariff}
structure Reel (t:Tariff) (σ:Scale) (F:Level) where
 l:Ultrafilter ℕ
 roll:ℕ → Roll F
 cover (v:FPlace F) : ∀ᶠ n in l,v∈(roll n).core
 stage (n):Encore t σ F (roll n).core
namespace Reel
open Anchored
variable (s:Reel t σ F)
abbrev seq:=fun n => (s.stage n).A
lemma fits {D} (x:Row s.seq none D) (hb:UL.Bd s.l 0 x)
  (hx : ∀ n,x n∈(s.stage n).Q.set none D):
  Fits s.l s.seq x:=by
 apply Raw.Misty.near
 exact Raw.Misty.of_fog hb (.of_forall fun n => ((s.stage n).dyadic _).fog (hx n))
lemma tuned:Tuned s.l s.seq:=
 fun _ _ => s.fits _ (bounded_c ..) fun _ => Bouquet.anchor ..
abbrev arena:=ul s.l s.seq s.tuned
variable (v:FPlace F)
open Classical in
def rows {D:CountCat σ} (y:Trace v.p D):Row s.seq (some v) (tag D):=
 fun n => if hv:v∈(s.roll n).core then ((s.stage n).P.sketch v hv).mark y else 0
lemma rows_eq {D:CountCat σ} (y:Trace v.p D) (n) (hv:v∈(s.roll n).core):
  s.rows v y n=((s.stage n).P.sketch v hv).mark y:=by
 unfold rows
 exact dite_eq_left hv
lemma slot {D:CountCat σ} (y:Trace v.p D):
  Anchored.Slot s.l s.seq (load s.l s.seq (s.rows v y)) (s.rows v y):=by
 apply slot_some
 refine ⟨√((Trace.full y.dies 0).energy y),?_⟩
 filter_upwards [s.cover v] with n hv
 rw [dist_comm,s.rows_eq v y n hv]
 exact Real.le_sqrt_of_sq_le (Sketch.norm ..).le
def sketch:Sketch s.arena.toBurner v where
 mark y:=load s.l s.seq (s.rows v y)
 centered y:=by
  apply (s.slot v y).centered
  filter_upwards [s.cover v] with n hv
  rw [s.rows_eq v y n hv]
  exact Sketch.centered ..
 full h _ ht:=by
  refine (s.slot v _).eq (slot_c s.tuned ..) ?_
  filter_upwards [s.cover v] with n hv
  rw [s.rows_eq v _ n hv]
  exact Sketch.full _ h ht
 dist_mark y z:=by
  refine tendsto_nhds_unique_of_eventuallyEq (((s.slot v y).dist_lim (s.slot v z)).pow 2)
   tendsto_const_nhds ?_
  filter_upwards [s.cover v] with n hv
  rw [s.rows_eq v y n hv,s.rows_eq v z n hv]
  exact Sketch.dist_mark ..
 emits y z d h:=by
  refine (s.slot v y).emits (s.slot v z) ?_
  filter_upwards [s.cover v] with n hv
  rw [s.rows_eq v y n hv,s.rows_eq v z n hv]
  exact Sketch.emits _ _ _ d h
def palette:Palette s.arena.toBurner Set.univ:=⟨fun v _ => s.sketch v⟩
lemma run {r:Request σ F} {M:Radix σ}
  (x:Row s.seq none (tag (r.reel M)))
  (hx : ∀ n,x n∈(s.stage n).Q.set none _) (hr : ∀ n,(s.stage n).P.Runner t r M (x n)):
  s.palette.Runner t r M (load s.l s.seq x):=by
 have hb:UL.Bd s.l 0 x:=
  ⟨√r.rank, .of_forall fun n => (dist_comm ..).trans_le (Real.le_sqrt_of_sq_le (hr n).norm)⟩
 have k:=slot_none _ _ hb (s.fits _ hb hx)
 refine ⟨k.centered (.of_forall fun n => (hr n).centered),
  le_of_tendsto' (k.norm_lim.pow 2) (fun n => (hr n).norm),
  k.h_le (.of_forall fun n => (hr n).height),?_⟩
 intro u _ h hh
 have z:=(k.scale h).R u
 refine ⟨z.emits (slot_c s.tuned ..) ((s.cover u).mono fun n hu => ((hr n).writes _ hu _ hh).1),
  z.emits (s.slot _ _) ?_⟩
 filter_upwards [s.cover u] with n hu
 rw [s.rows_eq u _ n hu]
 exact ((hr n).writes _ hu _ hh).2
lemma complete:s.palette.Complete t:=by
 intro r M hM
 choose x hx hr using fun n => (s.stage n).finished.2 r M hM
 exact ⟨_,s.run x hx hr⟩
variable {o:Set (FPlace F) → Ornament (places F)}
lemma encore (hc:Closes o) (ho : ∀ n,(o (s.roll n).all).On (s.seq n).toHSystem):
  ∃ E:Encore t σ F Set.univ,(o Set.univ).On E.A.toHSystem:=by
 apply s.complete.finishUp
 exact hc s.l _ (fun u => (s.cover u).mono fun n hu => (s.roll n).core_subset hu) _ ho
end Reel
lemma encore {o:Set (FPlace F) → Ornament (places F)} (hc:Closes o)
  (hf : ∀ s:Finset (FPlace F),s.Nonempty → FD t σ F s (o s)):
  ∃ E:Encore t σ F Set.univ,(o Set.univ).On E.A.toHSystem:=by
 obtain ⟨f,h⟩:=Roll.reaches F
 choose E hE using fun n => (hf _ (f n).nonempty).finish
 let s:Reel t σ F:=⟨Ultrafilter.of atTop,f,
  fun v => (h v).filter_mono (Ultrafilter.of_le atTop),E⟩
 exact s.encore hc hE
open Slot
lemma assemble (hin:Input):
  ∃ t:Tariff, ∀ F:Level,
  ∃ o:Ornament (places F),
   Approx.Warm o.theory ∧
   (∀ {G:Rig} (S:HSystem (places F) G),
    o.On S → Sync.Markable Set.univ S.toSystem S.h) ∧
   ∀ σ:Scale, ∃ (G:Rig) (U:Anchored (places F) G σ),
    o.On U.toHSystem ∧
    ∃ Q:Bouquet U,(∀ A,HasDyadic (Q.set none A)) ∧
     ∃ (R:Realm Q (CC σ)) (L:Slot.Lens R.atlas),Ready L t (prism σ):=by
 obtain ⟨t,h⟩:=hin
 refine ⟨t,fun F => ?_⟩
 obtain ⟨o,hw,hm,hc,hf⟩:=h F
 refine ⟨_,hw,hm,fun σ => ?_⟩
 obtain ⟨E,hE⟩:=encore hc (hf σ)
 obtain ⟨R⟩:=exists_realm E.Q (CC σ)
 exact ⟨_,E.A,hE,E.Q,E.dyadic,R,_,(E.finished.1.venue R).ready (E.finished.supply R)⟩
end CurveBSD.BSD.H.Model
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict.Move
open Filter Filter SharedCat P2 Primary
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {V:ℕ → Type} {wt : ∀ n,V n → ℝ}
 {A : ∀ n,Body (X n) (wt n)} {B : ∀ n,Body (Y n) (wt n)}
variable {ι:Type} [Fintype ι] [LinearOrder ι] {I:ℕ → P2.Primary.Ink ι}
 {g : ∀ n,P2.Primary.Layout (I n) (X n)} {s : ∀ n,Showcase (I n)}
 {jump : ∀ n,V n → ℝ}
lemma microscope (T : ∀ n,Twin (A n) (B n))
  {W δ:ℝ} (hδ:0<δ) (hm : ∀ n,size (⊤:X n)=W)
  (h : ∀ᶠ n in atTop,(g n).Good W ∧
   (s n).Good (g n) ((A n).effects (jump n)) W n δ)
  {u:Ultrafilter ℕ} (hu : ↑u≤(atTop:Filter ℕ)):
  ∃ p:Plate u, ∃ M:ℝ → Microscope Y p,
   (∀ z,(M z).Sharp W (fun n => (T n).G) (fun n => (B n).cost)) ∧
   ∀ R:ℝ → Relay X u,(∀ z,(R z).Sees (M z) (fun n => (T n).G)) →
    ∀ z,Reaches (R z).tr g s W:=by
 exact (assemble T hδ hm h hu).elim fun p =>
  ⟨p.plate,p.scope,p.sharp,p.reach hm (h.mono fun _ hn => hn.1)⟩
end CurveBSD.BSD.H.Restrict.Move
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open P2 P2.Primary SharedCat Filter Filter
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
 {F:ℕ → Level}
 {B : ∀ n,Body (Y n) (shares (F n))}
 {P : ∀ n,Body (X n) (shares (F n))}
private lemma length_unique {Z:Type} [CompleteLattice Z] [MetricSpace Z]
  (a b:LengthLattice Z):a=b:=by
 obtain ⟨sizeA,ha,ea⟩:=a
 obtain ⟨bs,hb,eb⟩:=b
 have:sizeA=bs:=by
  funext x
  simpa [ha.bot,hb.bot] using (ea x ⊥).symm.trans (eb x ⊥)
 subst bs
 rfl
private lemma layout {Z:Type} [CompleteLattice Z] [MetricSpace Z]
  {a b:LengthLattice Z} {ι:Type} [Fintype ι] {I:P2.Primary.Ink ι}
  {g:P2.Primary.Layout I Z} {W:ℝ}:
  @Layout.Good _ _ _ g _ _ _ a W → @Layout.Good _ _ _ g _ _ _ b W:=by
 rw [length_unique a b]
 exact id
lemma criterion
  (T : ∀ n,Twin (P n) (B n))
  {L : ∀ n,LocTests (X n)ᵒᵈ}
  (hp : ∀ n,(P n).Checked (L n))
  (hb : ∀ n,(B n).Acceptable)
  (hf:Tendsto F atTop atTop)
  (jump : ∀ n,FPlace (F n) → ℝ)
  (W:ℝ):
  Criterion (X:=fun n => (X n)ᵒᵈ) W
   (fun n => (P n).effects (jump n))
   (realizable L):=by
 intro ι _ _ _ I g s δ hd hm hg
 let u:=Ultrafilter.of (atTop:Filter ℕ)
 have hu:(u:Filter ℕ)≤atTop:=Ultrafilter.of_le _
 have hm' (n):size (⊤:X n)=W:=by
  have e:=hm n
  change size (⊤:(X n)ᵒᵈ)=W at e
  rw [size_dual] at e
  simpa using e
 obtain ⟨p,M,sharp,reaches⟩:=Move.microscope (X:=X) (I:=I) (g:=g) (s:=s) (jump:=jump)
  T hd hm' (hg.mono fun _ hn => ⟨layout hn.1,hn.2⟩) hu
 have hr:=tendsto_const_nhds (f:=(u:Filter ℕ)) (x:=W)
 have rank:=hr.congr (fun n => (hm' n).symm)
 obtain ⟨D⟩:=Microscope.base (h:=fun n => (P n).cost) hu rank fun n => (P n).cost_top.le
 have hl:Microscope.IsLift (fun n => (T n).G):=
  ⟨fun n _ _ => (T n).G_l2 _,fun n _ _ hf hg => (T n).G_add hf.l2 hg.l2,
   fun n _ hf => (T n).G_scale hf.l2⟩
 let Z z:=Classical.choice (Microscope.Frame.make hu rank hl (sharp z))
 have reaches':=reaches (fun z => D.relay (Z z)) (fun z => D.sees (Z z))
 obtain ⟨m⟩:=(Z 0).exists_monitor hb (hf.mono_left hu) (sharp 0).cost
 exact ⟨u,hu,_,_,_,_,_,D.transport (Z 0),
  ⟨Microscope.Frame.receives D (Z 0) (hf.mono_left hu) hp,
   _,_,m.provider,_,Microscope.Frame.realized m hp (hf.mono_left hu)⟩,
  reaches' 0⟩
private lemma change_length {Z:ℕ → Type}
  [∀ n,CompleteLattice (Z n)] [∀ n,MetricSpace (Z n)]
  [∀ n,CompleteSpace (Z n)] {a b : ∀ n,LengthLattice (Z n)}
  {V:ℕ → Type} {e : ∀ n,Effects (Z n)ᵒᵈ (V n)} {L : ∀ n,LocTests (Z n)} {W:ℝ}:
  @Criterion Z _ _ a _ W _ e (@realizable Z _ _ a _ L) →
  @Criterion Z _ _ b _ W _ e (@realizable Z _ _ b _ L):=by
 rw [show a=b from funext fun _ => length_unique ..]
 exact id
lemma criterion_primal
  {Q : ∀ n,Body (X n)ᵒᵈ (shares (F n))}
  (T : ∀ n,Twin (Q n) (B n))
  {L : ∀ n,LocTests (X n)}
  (hp : ∀ n,(Q n).Checked (L n))
  (hb : ∀ n,(B n).Acceptable)
  (hf:Tendsto F atTop atTop)
  (jump : ∀ n,FPlace (F n) → ℝ)
  (W:ℝ):
  Criterion (X:=X) W
   (fun n => (Q n).effects (jump n))
   (realizable L):=
 change_length (criterion T hp hb hf jump W)
end CurveBSD.BSD.H.Restrict
end
noncomputable section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter Topology
namespace BSD.P2.Assembly
open CurveBSD.BSD.P2.H SharedCat
open BSD.H.Bundles.ALimit
variable {ι:Type} {P:ι → Pencil} {z:Factorial} {a:ι → ℚ} {t:Tariff}
namespace Stitch
private local instance:CountablyIncomplete (@route ι):=⟨_,tendsto_stage⟩
variable (b : ∀ i,Batch z P a t i)
private abbrev cats (i):=(b i).s.A
private local instance (i) (x:Batch z P a t i):FrameCompat x.s.A:=x.s.provider.frame
private lemma hit {u v:ℝ} {Q:Pole} (hp:Q.IsPin) (hv:v=u+Q.width):
  ∀ᶠ i in net ι,(b i).HitCore u v Q:=
 eventually_step (fun i => (b i).Ω) hp hv
private lemma back {u v:ℝ} {Q:Pole} (hp:Q.IsPin) (hv:v=u+Q.width):
  ∀ᶠ i in net ι,(b i).HitCore v u (-Q):=
 hit b (by intro z; simp [hp z]) (by rw [hv,Pole.width_neg,add_neg_cancel_right])
private lemma mass_rep (w:ℝ):
  ∀ᶠ i in net ι,P2.H.mass ((b i).obj w)=w⁺ := by
 filter_upwards [eventually_small w] with i hi
 rw [Batch.mass_obj,hi]
private abbrev row (w:ℝ):Fam (cats b) route:=
 Fam.ofNeutral (fun i => (b i).obj w)
  ⟨_,(mass_rep b w).mono fun _ => Eq.le⟩
private def step (u v:ℝ) (Q:Pole):row b u ⟶ row b v:=
 ⟨fun i => (b i).incl u v Q⟩
variable {b} (r:Receipt (cats b) route)
private abbrev roll (w:ℝ):=r.cut (row b w)
private abbrev table (w:ℝ):Table P (Cut (r.F.obj (row b w))):=
 Table.merge (roll r w) (fun i => (b i).extend w)
private lemma mass_row (w:ℝ):P2.H.mass (r.F.obj (row b w))=w⁺ :=
 tendsto_nhds_unique (r.tendsto_mass _) (tendsto_const_nhds.congr'
  ((mass_rep b w).mono fun _ => Eq.symm))
private lemma neutral_row (w:ℝ):Neutral (r.F.obj (row b w)):=
 r.neutral _ (.of_forall (fun i => inferInstanceAs (Neutral ((b i).obj w))))
private lemma full (w:ℝ):r.cut (row b w) (fun i => (b i).center w)=⊤:=by
 refine eq_of_le_of_size_eq le_top ?_
 rw [size_top]
 refine Eq.trans ?_ (mass_row r w).symm
 apply tendsto_nhds_unique (r.tendsto_size _ _)
 have h:=(tendsto_core (fun i => (b i).Ω)).const_mul w⁺
 rw [mul_one] at h
 refine h.congr' ?_
 filter_upwards [eventually_small w] with i hi
 change _=size ((b i).center w)
 rw [Batch.size_center,hi]
private lemma unwrap {w} {x y : ∀ i,Cut ((b i).obj w)}
  (h : ∀ᶠ i in net ι,(b i).Wrap w (x i) (y i)):
  roll r w x=roll r w y:=by
 apply le_antisymm (r.cut_le _ (h.mono fun _ hi => hi.le))
 have h':=r.cut_le (row b w)
  (P:=fun i => y i⊓(b i).center w) (Q:=x)
  (h.mono fun _ hi => hi.core)
 rw [r.cut_inf,full,inf_top_eq] at h'
 exact h'
private lemma killed {u v} (f:row b u ⟶ row b v)
  (h : ∀ᶠ i in net ι,pushCut (f.rep i) ((b i).center u)≤⊥):
  r.F.map f=0:=by
 have h':=r.cut_le _ h
 rw [r.cut_pushCut,full,r.cut_bot] at h'
 apply generic_map_injective
 have lift (A:Arith):A.η.PreservesZeroMorphisms:=inferInstance
 haveI:r.arith.η.PreservesZeroMorphisms:=lift _
 rw [r.arith.η.map_zero, ← Subobject.image_eq_bot_iff, ← Subobject.push_top]
 exact le_bot_iff.mp h'
private abbrev tape:Tape r.arith where
 obj w:=r.F.obj (row b w)
 incl u v Q:=r.F.map (step b u v Q)
 cut w:=(table r w).cut
private def jets:(tape r).Jets P where
 jet w:=(table r w).jet
variable {u v w:ℝ} {Q D:Pole}
private lemma zero (u):(tape r).incl u u 0=𝟙 _:=
 (r.map_congr (g:=𝟙 _) (.of_forall fun i => (b i).incl_zero u)).trans (r.F.map_id _)
private lemma add
  (hq:0≤Q) (pq:Q.IsPin) (hd:0≤D) (pd:D.IsPin)
  (hv:v=u+Q.width) (hw:w=v+D.width):
  (tape r).incl u v Q ≫ (tape r).incl v w D =
   (tape r).incl u w (Q+D):=by
 have aux {C D:Type} [SmallCategory C] [SmallCategory D] [Preadditive C] [Preadditive D]
   (F:C ⥤ D) [F.Additive] {I J K:C} (f:I ⟶ J) (g:J ⟶ K) (h:I ⟶ K)
   (a:F.map (f ≫ g-h)=0):F.map f ≫ F.map g=F.map h:=by
  rw [F.map_sub,F.map_comp,sub_eq_zero] at a
  exact a
 refine aux r.F (step b u v Q) (step b v w D) (step b u w (Q+D)) ?_
 apply killed
 have pin:(Q+D).IsPin:=fun z => by simp [pq z,pd z]
 have wid:w=u+(Q+D).width:=by rw [hw,hv,Pole.width_add,add_assoc]
 filter_upwards [hit b pq hv,hit b pin wid] with i h k
 exact (b i).incl_add hq hd h k
private lemma cut
  (hq:0≤Q) (pq:Q.IsPin) (hd:0≤D)
  (hv:v=u+Q.width):
  pushCut ((tape r).incl u v Q) ((tape r).cut u D) =
   (tape r).cut v (Q+D):=by
 dsimp [tape,table,Table.merge,roll]
 rw [← r.cut_pushCut]
 apply unwrap r
 exact (back b pq hv).mono fun i hi => (b i).incl_cut hq hd hi
private lemma jet
  (hq:0≤Q) (pq:Q.IsPin)
  (hv:v=u+Q.width) (j z a):
  pushCut ((tape r).incl u v Q) ((jets r).jet u j z a) =
   (jets r).jet v j z a⊓(tape r).cut v Q:=by
 dsimp [jets,tape,table,Table.merge,roll]
 rw [← r.cut_pushCut, ← r.cut_inf]
 apply unwrap r
 filter_upwards [back b pq hv,eventually_axis j] with i hi hj
 rw [(b i).jet ((b i).includes hj),(b i).jet ((b i).includes hj)]
 exact (b i).incl_jet hq hi ..
private lemma finish [∀ i,(P i).IsArith] (ha : ∀ i,0<a i) [Shifts r.arith]
  (hr : ∀ v d,r.arith.sector v d=r.depth (fun i => (cats b i).sector v d)):
  (tape r).Good∧(jets r).Valid z a:=by
 have deal (w) {κ:Type} [Finite κ] (f:κ ↪ ι):
   Deal (reference z _ (a∘f)) t w (cutTests _) ((table r w).restrict f):=by
  refine limit_deal r hr (row b w) (S:=fun i => ((b i).extend w).restrict f) ?_
  have ax : ∀ᶠ i in net ι, ∀ j,f j∈(b i).axes:=
   eventually_all.mpr fun j => (eventually_axis (f j)).mono fun i h => (b i).includes h
  filter_upwards [eventually_small w,ax] with i hi h
  have p:=(b i).extended ha w f h
  rw [hi] at p
  exact p
 constructor
 · have h (w):=deal w (Function.Embedding.ofIsEmpty (α:=Empty))
   exact {
    neutral:=neutral_row r
    mass:=mass_row r
    size:=fun w => (h w).models.size_eq
    rational:=fun w => (h w).rat
    sup:=fun w => (h w).models.sup
    zero:=zero r
    add:=fun _ => add r
    map_cut:=fun _ => cut r
    periods:=⟨_,fun w _ => (h w).period⟩
   }
 · intro κ _ f
   refine ⟨fun w => (deal w f).models, ?_,fun _ h p v i => jet r h p v (f i)⟩
   intro w j x d
   have:=neutral_row r w
   obtain ⟨p,h⟩:=(deal w f).jet j x d
   exact clear_of_nonneg p (neg_nonpos.mp h)
open Clone Gauss in
private lemma clones:(jets r).Clones:=by
 choose d h using fun i => (b i).clones
 refine ⟨Desk.ul d route,fun w => ?_⟩
 apply (Desk.ul_covers d route (row b w).gen (.of_forall fun i => h i w)).sub
 intro _ m
 cases m with
 | cut hp => exact ⟨_,.of_forall (fun _ => .cut hp),rfl⟩
 | jet j x a =>
   refine ⟨fun i => ((b i).extend w).jet j x a, ?_,rfl⟩
   refine (eventually_axis j).mono fun i hj => ?_
   dsimp only
   rw [(b i).jet ((b i).includes hj)]
   apply Table.Marked.jet
lemma available (pkg:Primary.specialist.Package)
  (z:Factorial) (P:ι → Pencil) [∀ i,(P i).IsArith] (fit : ∀ i,(P i).Fit)
  (a:ι → ℚ) (ha : ∀ i,0<a i)
  (j:ι) (hj:P j=Pencil.line):
  ∃ (A:Arith.{0}) (_:Shifts A) (_:Provider A) (_:ChainComplete A)
   (T:Tape A) (_:T.Good) (J:T.Jets P),J.Valid z a∧J.Clones:=by
 obtain ⟨t,ht⟩:=stations_reference pkg z
 have batch (i):Nonempty (Batch z P a t i):=by
  classical
  obtain ⟨Ω⟩:=exists_window i
  let axes:=insert j i.2.2
  let P':=P∘(Subtype.val:axes → _)
  have : ∀ i,(P' i).IsArith:=fun i => inferInstanceAs (P i.val).IsArith
  obtain ⟨s⟩:=ht P' (fun _ => fit _) (a∘Subtype.val) (fun _ => ha _)
   ⟨j,Finset.mem_insert_self ..⟩ hj Ω.W Ω.pos
  obtain ⟨c,hn,e⟩:=s.provider.neutral (m:=(Fintype.card Ω.E:ℝ)⁻¹) (by positivity)
  exact ⟨⟨Ω,axes,Finset.subset_insert .., s,c,e⟩⟩
 let b i:=(batch i).some
 obtain ⟨r⟩:=exists_receipt (cats b) route
 obtain ⟨sh,p,e⟩:=r.provider_sector (fun i => (b i).s.provider)
 obtain ⟨g,h⟩:=finish r ha e
 exact ⟨r.arith,sh,p,r.chainComplete,tape r,g,jets r,h,clones r⟩
end Stitch
end BSD.P2.Assembly
end CurveBSD
end
