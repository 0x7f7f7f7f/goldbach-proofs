import Conjectures.Goldbach.Bsd386Dispersion.Volume073
import Conjectures.Goldbach.Bsd386Dispersion.Volume079
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Norm.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open Filter Filter Topology Set CategoryTheory MonoidalCategory CAT
namespace Raw
variable {G:Rig} {A B C:G}
namespace Horizon
variable {X:Raw G} [X.Geo]
private lemma capture (p:ℝ → X.pt A) (D:Direction (X.pt A)) (K:ℝ)
  (h : ∀ s>0, ∀ t≥s,
   (D.flow 0 s ≤ p s ∧ p s ≤ mix (s/t) 0 (p t)) ∨
   (mix (s/t) 0 (p t)≤p s∧p s≤D.flow 0 s))
  (hK : ∀ t>0,dist (D.flow 0 t) (p t)≤t*K):
  ApproxRay 0 p:=by
 apply ApproxRay.of_cost (fun t => (dist (D.flow 0 t) (p t)/t)^2) (C:=K^2)
 · exact fun t ht => pow_le_pow_left₀ (div_nonneg dist_nonneg ht.le)
    ((div_le_iff₀' ht).mpr (hK t ht)) 2
 intro s hs t ht
 let y:=mix (s/t) 0 (p t)
 rw [le_sub_iff_add_le',div_pow,div_pow, ← add_div]
 calc
  _≤dist (D.flow 0 s) y^2/s^2:=by
   apply div_le_div_of_nonneg_right _ (sq_nonneg _)
   rcases h s hs t ht with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact dist_sq_add_of_le h1 h2
   · rw [dist_comm,dist_comm (p s) (mix ..),add_comm,dist_comm _ y]
     exact dist_sq_add_of_le h1 h2
  _≤(s/t*dist (D.flow 0 t) (p t))^2/s^2:=by
   rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
   gcongr
   exact dist_mix_right_le (in_div hs.le ht) ..
  _=_:=by field_simp
private lemma approx_sup (D E:Direction (X.pt A)):
  ApproxRay 0 fun t => D.flow 0 t⊔E.flow 0 t:=by
 apply capture _ D (dist D E)
 · intro s hs t ht
   refine Or.inl ⟨le_sup_left, ?_⟩
   rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht),
    (E.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
   exact sup_le (mix_mono _ le_rfl le_sup_left) (mix_mono _ le_rfl le_sup_right)
 exact fun _ ht => (dist_sup_self_le ..).trans (D.dist_flow_le E 0 ht.le)
private lemma approx_inf (D E:Direction (X.pt A)):
  ApproxRay 0 fun t => D.flow 0 t⊓E.flow 0 t:=by
 apply capture _ D (dist D E)
 · intro s hs t ht
   refine Or.inr ⟨?_,inf_le_left⟩
   rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht),
    (E.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
   exact le_inf (mix_mono _ le_rfl inf_le_left) (mix_mono _ le_rfl inf_le_right)
 exact fun _ ht => (dist_inf_self_le ..).trans (D.dist_flow_le E 0 ht.le)
private lemma capture_hull (D:Direction (X.pt C)) (p:X.pt C → X.pt C) {K:NNReal}
  (hl:LipschitzWith K p) (hz:p 0=0)
  (h : ∀ (r:ℝ) (x:X.pt C),
   ((mix r 0 x ≤ p (mix r 0 x)) ∧ p (mix r 0 x) ≤ mix r 0 (p x)) ∨
   (mix r 0 (p x) ≤ p (mix r 0 x) ∧ p (mix r 0 x) ≤ mix r 0 x)) :
  ApproxRay 0 (fun t => p (D.flow 0 t)):=by
 apply capture _ D (D.speed + ↑K * D.speed)
 · intro s hs t ht
   rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
   exact h ..
 intro t ht
 apply (dist_triangle _ 0 _).trans
 have k:=hl.dist_le_mul 0 (D.flow 0 t)
 rw [hz,D.dist_flow _ ht.le] at k
 rw [dist_comm,D.dist_flow _ ht.le,mul_add,mul_left_comm t (K:ℝ)]
 exact add_le_add le_rfl k
private lemma approx_blk_left (s:SumFrame A B C) {p:ℝ → X.pt A} {q:ℝ → X.pt B}
  (h:ApproxRay 0 fun t => (Raw.blk _ s (p t) (q t))):ApproxRay 0 p:=by
 intro ε hε
 filter_upwards [eventually_ge_atTop 0,h _ (mul_pos (share_pos A B) hε)] with r hr h t ht
 rw [← mul_lt_mul_iff_right₀ (share_pos A B), ← mul_div_assoc]
 refine lt_of_le_of_lt ?_ (h t ht)
 apply div_le_div_of_nonneg_right _ hr
 rw [← X.blk_zero s, ← blk_mix]
 apply le_trans _ (dist_proj s ..)
 simp
private lemma approx_proj (s:SumFrame A B C) (D:Direction (X.pt C)):
  ApproxRay 0 fun t => (Raw.proj _) s (D.flow 0 t):=by
 refine approx_blk_left s (q:=fun t => (Raw.proj _) s.swap (D.flow 0 t)) ?_
 apply capture_hull D (fun x => (Raw.blk _ s ((Raw.proj _) s x) ((Raw.proj _) s.swap x)))
  ((X.lipschitz_blk s).comp ((X.lipschitz_proj s).prodMk (X.lipschitz_proj s.swap))) (by simp)
 intro r x
 refine Or.inl ⟨X.le_upper s _, ?_⟩
 have h:=mix_mono r (le_refl (0:X.pt C)) (X.le_upper s x)
 rw [← X.blk_zero s, ← blk_mix,le_blk] at h
 rw [← X.blk_zero s, ← blk_mix,blk_le_iff]
 exact h
private lemma approx_restr (s:SumFrame A B C) (D:Direction (X.pt C)):
  ApproxRay 0 fun t => (Raw.restr _) s (D.flow 0 t):=by
 refine approx_blk_left s.swap (q:=fun t => (Raw.restr _) s.swap (D.flow 0 t)) ?_
 simp only [blk_swap]
 apply capture_hull D (fun x => (Raw.blk _ s ((Raw.restr _) s.swap x) ((Raw.restr _) s x)))
  ((X.lipschitz_blk s).comp ((X.lipschitz_restr s.swap).prodMk (X.lipschitz_restr s))) (by simp)
 intro r x
 refine Or.inr ⟨?_,X.lower_le s _⟩
 have h:=mix_mono r (le_refl (0:X.pt C)) (X.lower_le s x)
 rw [← X.blk_zero s, ← blk_mix,blk_le] at h
 rw [← X.blk_zero s, ← blk_mix,blk_le_iff]
 exact h
private def u:Ultrafilter ℝ := .of atTop
private lemma pos : ∀ᶠ t in (u:Filter ℝ),0<t:=
 Ultrafilter.of_le atTop (eventually_gt_atTop _)
private abbrev world (X:Raw G):Raw G:=ul u fun t => X.zoom t⁻¹
private def pack (p:ℝ → X.pt A) (t:ℝ):(X.zoom t⁻¹).pt A:=⟨p t⟩
omit [X.Geo] in
private lemma dist_pack {t:ℝ} (ht:0<t) (p q:ℝ → X.pt A):
  dist (pack p t) (pack q t)=dist (p t) (q t)/t:=by
 rw [zoom.dist_def,Zoom.factor_of_pos (inv_pos.mpr ht),inv_mul_eq_div]
 rfl
private def project (D:Direction (X.pt A)):(world X).pt A:=
 mkUL _ _ (pack (D.flow 0))
private lemma seated (D:Direction (X.pt A)):Seat (project D) (pack (D.flow 0)):=by
 refine seat_mk (UL.bd_of_le ((D.dist_lim 0 0 0).mono_left (Ultrafilter.of_le atTop)) ?_)
 filter_upwards [pos] with t ht
 exact (dist_pack ht _ ((0:Direction (X.pt A)).flow 0)).le
private lemma dist_project (D E:Direction (X.pt A)):
  dist (project D) (project E)=dist D E:=by
 refine tendsto_nhds_unique_of_eventuallyEq ((seated D).dist_lim (seated E))
  ((D.dist_lim E 0 0).mono_left (Ultrafilter.of_le atTop)) ?_
 filter_upwards [pos] with t ht using dist_pack ht ..
private lemma iso (X:Raw G) [X.Geo] (A:G):Isometry (project (X:=X) (A:=A)):=
 isometry_iff_dist_eq.mpr dist_project
private lemma project_zero:project (0:Direction (X.pt A))=0:=
 (seated _).unique seat_zero
private lemma captured {p:ℝ → X.pt A} {a:(world X).pt A} (hp:ApproxRay 0 p)
  (ha:Seat a (pack p)):
  ∃ D,project D=a∧Tracks D p:=by
 refine ⟨hp.dir,Eq.symm (ha.unique ?_),hp.tracks⟩
 refine (seated hp.dir).rep.of_le ((hp.tracks 0).mono_left (Ultrafilter.of_le atTop)) ?_
 filter_upwards [pos] with t ht using (dist_pack ht ..).le
private lemma exact_path {p:ℝ → X.pt A} {a:(world X).pt A} (ha:Seat a (pack p))
  (h : ∀ (s t:ℝ),0<t → max s 0≤t → p s=mix (max s 0/t) 0 (p t)):
  ∃ D,project D=a∧D.flow 0=p:=by
 obtain ⟨D,rfl⟩:=exists_direction_of_radial 0 p h
 exact ⟨D,(seated D).unique ha,rfl⟩
private lemma path_act (e:A ≅ B) (D:Direction (X.pt A)):
  ∃ F,project F=(Device.act _ e (project D))∧F.flow 0=fun t => (Device.act _ e (D.flow 0 t)):=by
 apply exact_path
 · exact (seated D).act e
 intro s t _ h
 rw [flow_max_mix D 0 h,act_mix,act_zero]
private lemma path_ten (D:Direction (X.pt A)) (E:Direction (X.pt B)):
  ∃ F,project F=(Device.ten _ (project D) (project E))∧F.flow 0=fun t => (Device.ten _ (D.flow 0 t) (E.flow 0 t)):=by
 apply exact_path
 · exact (seated D).ten (seated E)
 intro s t _ h
 rw [flow_max_mix D 0 h,flow_max_mix E 0 h,ten_mix,ten_zero_zero]
private lemma path_blk (b:SumFrame A B C) (D:Direction (X.pt A)) (E:Direction (X.pt B)):
  ∃ F,project F=(Raw.blk _ b (project D) (project E)) ∧
   F.flow 0=fun t => (Raw.blk _ b (D.flow 0 t) (E.flow 0 t)):=by
 apply exact_path
 · exact (seated D).blk (seated E) b
 intro s t _ h
 rw [flow_max_mix D 0 h,flow_max_mix E 0 h,blk_mix,blk_zero]
private lemma path_shift (r:ℝ) (D:Direction (X.pt A)):
  ∃ F,project F=shift r (project D) ∧
   F.flow 0=fun t => shift (max t 0*r) (D.flow 0 t):=by
 apply exact_path
 · refine ((seated D).shift r).congr ?_
   filter_upwards [pos] with t ht
   apply Zoom.ext
   rw [zoom.val_shift,Zoom.factor_of_pos (inv_pos.mpr ht),div_inv_eq_mul,mul_comm r]
   simp [pack,max_eq_left ht.le]
 intro s t ht h
 rw [mix_shift_right (in_div (le_max_right ..) h),max_eq_left ht.le,
  flow_max_mix D 0 h, ← mul_assoc (_/_) t r,div_mul_cancel₀ _ ht.ne']
private lemma path_sup (D E:Direction (X.pt A)):
  ∃ F,project F=project D⊔project E∧Tracks F (fun t => D.flow 0 t⊔E.flow 0 t):=
 captured (approx_sup D E) ((seated D).sup (seated E))
private lemma path_inf (D E:Direction (X.pt A)):
  ∃ F,project F=project D⊓project E∧Tracks F (fun t => D.flow 0 t⊓E.flow 0 t):=
 captured (approx_inf D E) ((seated D).inf (seated E))
private lemma path_proj (b:SumFrame A B C) (D:Direction (X.pt C)):
  ∃ F,project F=(Raw.proj _) b (project D)∧Tracks F (fun t => (Raw.proj _) b (D.flow 0 t)):=
 captured (approx_proj b D) ((seated D).proj b)
private lemma path_restr (b:SumFrame A B C) (D:Direction (X.pt C)):
  ∃ F,project F=(Raw.restr _) b (project D)∧Tracks F (fun t => (Raw.restr _) b (D.flow 0 t)):=
 captured (approx_restr b D) ((seated D).restr b)
omit [X.Geo] in
private lemma mem {a:(world X).pt A} {P:Direction (X.pt A) → Prop} (h : ∃ D,project D=a∧P D):
  a∈range project:=by
 obtain ⟨D,e,_⟩:=h
 exact ⟨D,e⟩
private def patch (X:Raw G) [X.Geo]:(world X).Region where
 set _:=range project
 zero_mem _:=⟨_,project_zero⟩
 sup_mem:=by rintro _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_sup D E)
 inf_mem:=by rintro _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_inf D E)
 shift_mem:=by rintro _ r _ ⟨D,rfl⟩; exact mem (path_shift r D)
 act_mem:=by rintro _ _ e _ ⟨D,rfl⟩; exact mem (path_act e D)
 ten_mem:=by rintro _ _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_ten D E)
 blk_mem:=by rintro _ _ _ b _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_blk b D E)
 proj_mem:=by rintro _ _ _ b _ ⟨D,rfl⟩; exact mem (path_proj b D)
 restr_mem:=by rintro _ _ _ b _ ⟨D,rfl⟩; exact mem (path_restr b D)
private abbrev full (X:Raw G) [X.Geo]:=(patch X).raw
private local instance:(full X).Geo:=by
 refine (patch X).geo (fun A => (iso X A).isClosedEmbedding.isClosed_range) ?_
 intro A
 constructor
 rintro t _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
 exact ⟨mix t D E,map_mix_of_dist _ 1 (fun _ _ => by rw [dist_project,one_mul]) ..⟩
private def look (x:(full X).pt A):Direction (X.pt A):=
 Classical.choose (show ∃ D,project D=x.1 from x.2)
private lemma project_look (x:(full X).pt A):project (look x)=x.1:=
 Classical.choose_spec (show ∃ D,project D=x.1 from x.2)
private lemma dist_look (x y:(full X).pt A):dist (look x) (look y)=dist x y:=by
 rw [← dist_project,project_look,project_look]; rfl
private lemma look_zero:look (0:(full X).pt A)=0:=
 (iso X A).injective ((project_look _).trans project_zero.symm)
private local instance:(full X).Conical where
 cone A:=by
  constructor
  refine ⟨fun t x => ⟨project (scale t (look x)),⟨_,rfl⟩⟩, ?_⟩
  constructor
  · intro x
    apply Subtype.ext
    exact (congrArg project (scale_zero _)).trans project_zero
  · intro x
    apply Subtype.ext
    exact (congrArg project (scale_one _)).trans (project_look _)
  · intro x s t hs ht
    refine (dist_project _ _).trans ((ray_scale (look x) hs ht).trans ?_)
    rw [← look_zero,dist_look]
  · intro t ht x y
    refine (dist_project _ _).trans ((dist_scale_scale ht (look x) (look y)).trans ?_)
    rw [dist_look]
private lemma via {a:(world X).pt A} {P:Direction (X.pt A) → Prop}
  (h : ∃ D,project D=a∧P D)
  (x:(full X).pt A) (hx:x.1=a):
  P (look x):=by
 obtain ⟨D,e,p⟩:=h
 rwa [(iso X A).injective (((project_look _).trans hx).trans e.symm)]
private def wide (X:Raw G) [X.Geo]:X.View where
 sky:=full X
 obeys h:=(patch X).emb.obeys <| obeys_ul (.of_forall fun _ => (X.valEmb rfl).obeys h)
 look:=look
 dist_look:=dist_look
 look_zero _:=look_zero
 look_shift t s x:=
  congrFun (via (path_shift s (look x)) (shift s x) (by rw [project_look]; rfl)) t
 look_act t e x:=
  congrFun (via (path_act e (look x)) ((Device.act _ e x)) (by rw [project_look]; rfl)) t
 look_ten t x y:=
  congrFun (via (path_ten (look x) (look y)) ((Device.ten _ x y)) (by rw [project_look,project_look]; rfl)) t
 look_blk t b x y:=
  congrFun (via (path_blk b (look x) (look y)) (Raw.blk _ b x y) (by rw [project_look,project_look]; rfl)) t
 tracks_sup x y:=via (path_sup (look x) (look y)) (x⊔y) (by rw [project_look,project_look]; rfl)
 tracks_inf x y:=via (path_inf (look x) (look y)) (x⊓y) (by rw [project_look,project_look]; rfl)
 tracks_proj b z:=via (path_proj b (look z)) ((Raw.proj _) b z) (by rw [project_look]; rfl)
 tracks_restr b z:=via (path_restr b (look z)) ((Raw.restr _) b z) (by rw [project_look]; rfl)
private lemma surj (D:Direction (X.pt A)) : ∃ x,(wide X).look x=D:=
 ⟨⟨project D,⟨_,rfl⟩⟩,(iso X A).injective (project_look _)⟩
private def cut (V:X.View):X.View where
 sky:=V.sky.tightPart
 obeys h:=V.sky.tightRegion.emb.obeys (V.obeys h)
 look x:=V.look x.1
 dist_look x y:=V.dist_look x.1 y.1
 look_zero:=V.look_zero
 look_shift t s x:=V.look_shift t s x.1
 look_act t e x:=V.look_act t e x.1
 look_ten t x y:=V.look_ten t x.1 y.1
 look_blk t b x y:=V.look_blk t b x.1 y.1
 tracks_sup x y:=V.tracks_sup x.1 y.1
 tracks_inf x y:=V.tracks_inf x.1 y.1
 tracks_proj b z:=V.tracks_proj b z.1
 tracks_restr b z:=V.tracks_restr b z.1
lemma exists_perfect (X:Raw G) [X.Geo] : ∃ V:X.View,V.Perfect:=by
 refine ⟨cut (wide X),inferInstanceAs (wide X).sky.tightPart.AllTight, ?_⟩
 intro A D hD
 obtain ⟨x,rfl⟩:=surj D
 exact ⟨⟨x,((wide X).near_iff x).mp hD⟩,rfl⟩
end CurveBSD.BSD.H2.Raw.Horizon
end
section
universe u
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Setup
variable (P:Setup) {X Y Z:P.R}
instance:CountablyIncomplete P.u:=by
 obtain ⟨ε,-,he,h⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 apply CountablyIncomplete.of_sets (fun n ↦ {v | v.t.err≤ε n})
 · intro n
   exact P.error.eventually (ge_mem_nhds (he n))
 · rw [Set.eq_empty_iff_forall_notMem]
   intro v hv
   exact v.t.err_pos.not_ge (ge_of_tendsto' h (Set.mem_iInter.mp hv))
def w (v:Ballot P):=v.t.w
abbrev U:=Ultra.scaled (fun _ ↦ P.G) P.u P.w
lemma scaled:P.U.ScaledBy P.w:=
 Ultra.scaled_scaledBy (.of_forall fun v ↦ v.t.wnn)
lemma approaches:P.U.Approaches (fun v ↦ tensorLeft v.t.S):=by
 apply Ultra.scaled_approaches
 intro A
 apply tendsto_const_nhds.congr
 intro v
 change len A=P.w v*len (v.t.S ⊗ A)
 rw [len_tensor,Trial.len_S,w,Trial.w_mul]
abbrev I:=P.U.UL
abbrev lift:P.G ⥤ P.I:=P.U.into _ P.approaches.lands
lemma len_lift:P.lift.LenPres:=P.approaches.lenPres
lemma lands:P.U.Lands (fun v ↦ v.t.M):=
 fun X ↦ P.approaches.lands (P.F.obj X)
abbrev J:P.R ⥤ P.I:=P.U.into _ P.lands
lemma len_J (X:P.R):len (P.J.obj X)=P.m X:=P.len_lift _
abbrev LC (X:P.R):=Subobject (P.J.obj X)
abbrev Family (X:P.R) := ∀ v:Ballot P,v.t.Cut X
def cut (A:P.Family X):P.LC X:=P.U.cut (P.J.obj X) A
lemma onto:Function.Surjective (P.cut (X:=X)):=
 P.U.cut_surjective (P.J.obj X)
lemma tends (A:P.Family X):
  Tendsto (fun v:Ballot P ↦ v.t.Q (A v)) P.u (𝓝 (size (P.cut A))):=
 P.scaled.tendsto_size (P.J.obj X) A
lemma top_size (X:P.R):size (⊤:P.LC X)=P.m X:=by
 rw [SharedCat.size_top,len_J]
def old (a:P.Cut X):P.LC X:=a.fmap P.lift
lemma old_size (a:P.Cut X):size (P.old a)=size a:=P.len_lift.size_fmap a
lemma old_cut (a:P.Cut X):P.old a=P.cut (fun v ↦ v.t.old a):=by
 rw [old,Ultra.fmap_into]
 exact congrArg (P.cut (X:=X)) (funext fun v ↦ (Subobject.top_tensor ..).symm)
lemma cut_inf (A B:P.Family X):
  P.cut (fun v ↦ A v⊓B v)=P.cut A⊓P.cut B:=P.U.cut_inf (P.J.obj X) A B
lemma cut_pull (f:X ⟶ Y) (B:P.Family Y):
  P.cut (fun v ↦ (B v).pull (v.t.M.map f))=(P.cut B).pull (P.J.map f):=
 P.U.cut_pull (P.J.obj X) (P.J.obj Y) (fun v ↦ v.t.M.map f) B
lemma cyl_ex:
  ∃ z,Cyl.IsUltra P.lands (fun v ↦ v.t.c) z ∧
   (∀ {X} (Y) (a:P.LC X),size (z.left Y a)=size a*P.m Y):=
 Cyl.exists_ultra P.lands (fun v ↦ v.t.c) P.scaled P.m (fun v ↦ v.t.left)
def cyl:Cyl P.J:=P.cyl_ex.choose
lemma cyl_size (Y:P.R) (a:P.LC X):
  size (P.cyl.left Y a)=size a*P.m Y:=
 P.cyl_ex.choose_spec.2 Y a
lemma cut_left (Y:P.R) (A:P.Family X):
  P.cut (fun v ↦ v.t.c.left Y (A v))=P.cyl.left Y (P.cut A):=
 (P.cyl_ex.choose_spec.1.left Y A).symm
lemma cut_right (X:P.R) (B:P.Family Y):
  P.cut (fun v ↦ v.t.c.right X (B v))=P.cyl.right X (P.cut B):=
 (P.cyl_ex.choose_spec.1.right X B).symm
lemma left_old (Y:P.R) (a:P.Cut X):
  P.cyl.left Y (P.old a)=P.old (P.c.left Y a):=by
 rw [P.old_cut,P.old_cut, ← P.cut_left]
 exact congrArg (P.cut (X:=X ⊗ Y)) (funext fun v ↦ v.t.left_old Y a)
lemma right_old (X:P.R) (a:P.Cut Y):
  P.cyl.right X (P.old a)=P.old (P.c.right X a):=by
 rw [P.old_cut,P.old_cut, ← P.cut_right]
 exact congrArg (P.cut (X:=X ⊗ Y)) (funext fun v ↦ v.t.right_old X a)
lemma cut_rect (A:P.Family X) (B:P.Family Y):
  P.cut (fun v ↦ v.t.c.rect (A v) (B v))=P.cyl.rect (P.cut A) (P.cut B):=by
 simp only [Cyl.rect,P.cut_inf,P.cut_left,P.cut_right]
lemma rect_old (a:P.LC X) (b:P.Cut Y):
  size (P.cyl.rect a (P.old b))=size a*size b:=by
 obtain ⟨A,rfl⟩:=P.onto a
 rw [P.old_cut, ← P.cut_rect]
 refine tendsto_nhds_unique (P.tends _) ?_
 refine ((P.tends A).mul_const _).congr ?_
 intro v
 rw [Trial.Q,Trial.Q,Trial.rect_old,mul_assoc]
lemma tight (x:P.Mark X):
  SlopeTight P.u P.w (fun v ↦ v.t.d x):=by
 obtain ⟨r,-,h⟩:=Trial.bounds x
 refine ⟨-r,r,tendsto_const_nhds.congr fun v ↦ ?_,tendsto_const_nhds.congr fun v ↦ ?_⟩
 · rw [(h v.t).1,mul_zero]
 · rw [(h v.t).2,mul_zero]
lemma system_ex:
  ∃ s:Scheme P.D P.J, ∀ {X} (x:P.Mark X),
   Relaxed P.w (P.J.obj X) (fun v ↦ v.t.d x) (s.degree x):=
 Scheme.exists_relaxed P.lands (fun v ↦ v.t.scheme) P.scaled (fun x ↦ (P.tight x).ui)
def system:=P.system_ex.choose
abbrev δ (x:P.Mark X):Degree (P.LC X):=P.system.degree x
lemma relaxed (x:P.Mark X):
  Relaxed P.w (P.J.obj X) (fun v ↦ v.t.d x) (P.δ x):=
 P.system_ex.choose_spec x
lemma δ_top (x:P.Mark X):(P.δ x).val ⊤=(P.d x).val ⊤:=by
 refine tendsto_nhds_unique (P.relaxed x).tendsto_top ?_
 refine tendsto_const_nhds.congr fun v ↦ ?_
 rw [Trial.top,w,Trial.w_mul]
lemma lower (x:P.Mark X) (A:P.Family X)
  {f:Ballot P → ℝ} {r:ℝ} (h:Tendsto f P.u (𝓝 r))
  (le : ∀ᶠ v:Ballot P in P.u,(v.t.d x).Rat (A v)∧f v≤v.t.w*(v.t.d x).val (A v)):
  ↑r≤P.δ x (P.cut A):=
 (P.relaxed x).le A h le
lemma recover (x:P.Mark X) {a} (ha:(P.δ x).Rat a):
  ∃ A:P.Family X,P.cut A=a ∧
   (∀ᶠ v:Ballot P in P.u,(v.t.d x).Rat (A v)) ∧
   Tendsto (fun v:Ballot P ↦ v.t.w*(v.t.d x).val (A v)) P.u (𝓝 ((P.δ x).val a)):=
 (P.relaxed x).recover ha
lemma neutral (X:P.R) (a):P.δ (P.base X) a≤0:=by
 by_cases h:P.δ (P.base X) a=⊥
 · exact h.le.trans bot_le
 have hr:(P.δ (P.base X)).Rat a:=h
 obtain ⟨A,rfl,rat,t⟩:=P.recover _ hr
 rw [← hr.coe]
 apply WithBot.coe_le_coe.mpr
 have e:=P.error.mul (P.tends A)
 rw [zero_mul] at e
 refine le_of_tendsto_of_tendsto t e ?_
 filter_upwards [rat] with v hv
 rw [Trial.Q,mul_left_comm v.t.err]
 apply mul_le_mul_of_nonneg_left _ v.t.wnn
 exact ((Degree.support_iff.mp (v.t.base_support X)) (A v) hv).2
lemma δ_old (x:P.Mark X) (a:P.Cut X):
  P.d x a≤P.δ x (P.old a):=by
 by_cases h:P.d x a=⊥
 · exact h.le.trans bot_le
 have hr:(P.d x).Rat a:=h
 rw [← hr.coe,P.old_cut]
 apply P.lower _ _ tendsto_const_nhds
 exact .of_forall fun v ↦ ⟨v.t.rat_old x hr,by rw [v.t.val_old x hr,Trial.w_mul]⟩
lemma old_rat {x:P.Mark X} {a} (ha:(P.d x).Rat a):
  (P.δ x).Rat (P.old a):=
 ne_bot_of_le_ne_bot ha (P.δ_old x a)
lemma δ_left (x:P.Mark X) (y:P.Mark Y) {a} (ha:(P.δ x).Rat a):
  ↑((P.δ x).val a*P.m Y+size a*(P.δ y).val ⊤) ≤
   P.δ (P.mul x y) (P.cyl.left Y a):=by
 obtain ⟨A,rfl,rat,t⟩:=P.recover x ha
 rw [← P.cut_left,P.δ_top]
 apply P.lower _ _ ((t.mul_const _).add ((P.tends A).mul_const _))
 filter_upwards [rat] with v hv
 refine ⟨v.t.rat_left x y hv, ?_⟩
 rw [Trial.Q,v.t.val_left x y hv,mul_add, ← mul_assoc, ← mul_assoc]
lemma δ_right (x:P.Mark X) (y:P.Mark Y) {a} (ha:(P.δ y).Rat a):
  ↑((P.δ y).val a*P.m X+size a*(P.δ x).val ⊤) ≤
   P.δ (P.mul x y) (P.cyl.right X a):=by
 obtain ⟨A,rfl,rat,t⟩:=P.recover y ha
 rw [← P.cut_right,P.δ_top]
 apply P.lower _ _ ((t.mul_const _).add ((P.tends A).mul_const _))
 filter_upwards [rat] with v hv
 refine ⟨v.t.rat_right x y hv, ?_⟩
 rw [Trial.Q,v.t.val_right x y hv,mul_add, ← mul_assoc, ← mul_assoc]
lemma variation (x y:P.Mark X) {a b} (ha:(P.d x).Rat a) (hb:(P.δ x).Rat b):
  ∃ r:ℝ, ↑((P.δ x).val b-((P.d x).val a-(P.d y).val a)-r*dist b (P.old a)) ≤
   P.δ y b:=by
 obtain ⟨r,-,hr⟩:=Trial.variation x y
 have ha':=(P.ready.rat_iff x y a).mp ha
 obtain ⟨A,rfl,rat,t⟩:=P.recover x hb
 have d:Tendsto (fun v:Ballot P ↦ v.t.w*dist (A v) (v.t.old a)) P.u
   (𝓝 (dist (P.cut A) (P.old a))):=by
  rw [P.old_cut]
  exact P.scaled.tendsto_dist (P.J.obj X) A (fun v ↦ v.t.old a)
 refine ⟨r,P.lower _ _ ((t.sub_const _).sub (d.const_mul r)) ?_⟩
 filter_upwards [rat] with v hv
 refine ⟨((hr v.t).rat _).mp hv, ?_⟩
 have h:=mul_le_mul_of_nonneg_left
  (le_of_abs_le ((hr v.t).dist hv (v.t.rat_old x ha))) v.t.wnn
 rw [v.t.val_old x ha,v.t.val_old y ha', ← mul_sub,mul_sub,Trial.w_mul] at h
 linarith only [h]
lemma δ_rat (x y:P.Mark X) {b} (hb:(P.δ x).Rat b):
  (P.δ y).Rat b:=
 Degree.rat_of_le (P.variation x y (P.d x).rat_top hb).choose_spec
lemma δ_difference (x y:P.Mark X) {a} (ha:(P.d x).Rat a):
  (P.δ x).val (P.old a)-(P.δ y).val (P.old a)=(P.d x).val a-(P.d y).val a:=by
 have ha':=(P.ready.rat_iff x y a).mp ha
 have hx:=P.old_rat ha
 have hy:=P.old_rat ha'
 obtain ⟨_,h⟩:=P.variation x y ha hx
 obtain ⟨_,h'⟩:=P.variation y x ha' hy
 rw [← hy.coe,WithBot.coe_le_coe,dist_self] at h
 rw [← hx.coe,WithBot.coe_le_coe,dist_self] at h'
 linarith only [h,h']
end Setup
end Election
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Setup
variable (P:Setup) {X Y Z:P.R}
abbrev Profile (X:P.R):=Tilt (P.Family X)
def now (p:P.Profile X) (v:Ballot P):Tilt (v.t.Cut X):=
 p.via (fun A ↦ A v)
def later (p:P.Profile X):Tilt (P.LC X):=p.via P.cut
def pre (x:P.Mark X) (p:P.Profile X) (v:Ballot P):Degree (v.t.Cut X):=
 (v.t.d x).tilt (P.now p v)
def post (x:P.Mark X) (p:P.Profile X):Degree (P.LC X):=
 (P.δ x).tilt (P.later p)
lemma now_weight (p:P.Profile X) (v:Ballot P):(P.now p v).weight=p.weight:=
 Tilt.weight_via ..
lemma relax (x:P.Mark X) (p:P.Profile X):
  Relaxed P.w (P.J.obj X) (P.pre x p) (P.post x p):=
 (P.relaxed x).tilt (Tilt.fits_via P.scaled p fun _ ↦ rfl)
lemma call_lim (x:P.Mark X) (p:P.Profile X) (s:ℝ):
  Tendsto (fun v:Ballot P ↦ v.t.w*(P.pre x p v).call s)
   P.u (𝓝 ((P.post x p).call s)):=
 (P.relax x p).tendsto_call s
lemma support (x:P.Mark X) (p:P.Profile X):
  ∃ l h:ℝ,l≤h ∧ ∀ v,(P.pre x p v).Supported l h:=by
 obtain ⟨r,n,h⟩:=Trial.bounds x
 exact ⟨-r,r+p.weight,by linarith only [n,p.weight_nonneg],
  fun v ↦ P.now_weight p v ▸ (h v.t).tilt (P.now p v)⟩
lemma support_neutral (p:P.Profile X) (v:Ballot P):
  (P.pre (P.base X) p v).Supported (-v.t.err) (v.t.err+p.weight):=
 P.now_weight p v ▸ (v.t.base_support X).tilt (P.now p v)
lemma winner (x:P.Mark X) (p:P.Profile X) (s:ℝ):
  (P.post x p).Wins s (P.cut (fun v ↦ (P.pre x p v).level s)):=
 (P.relax x p).wins (.of_forall fun v ↦ (P.pre x p v).wins_level s)
lemma winner_recovery (x:P.Mark X) (p:P.Profile X) (s:ℝ) {a}
  (ha:(P.post x p).Wins s a):
  ∃ A,P.cut A=a∧(∀ᶠ v:Ballot P in P.u,(v.t.d x).Rat (A v)) ∧
   Tendsto (fun v:Ballot P ↦ v.t.score x (P.now p v) s (A v)) P.u
    (𝓝 ((P.post x p).call s)):=by
 obtain ⟨A,E,rat,t⟩:=(P.relax x p).recover ha.rat
 change P.cut A=a at E
 refine ⟨A,E,rat.mono (fun _ hv ↦ (Degree.tilt_rat ..).mp hv), ?_⟩
 subst a
 rw [← ha.2]
 refine (t.sub ((P.tends A).const_mul s)).congr (fun v ↦ ?_)
 rw [Trial.Q,Trial.score,pre,w]
 ring
lemma winner_pay (x:P.Mark X) (p:P.Profile X) (s:ℝ) (A:P.Family X)
  (h:Tendsto (fun v:Ballot P ↦ v.t.pay x (P.now p v) s (A v)) P.u
   (𝓝 ((P.post x p).call s))):
  (P.post x p).Wins s (P.cut A):=by
 have b : -1<(P.post x p).call s:=lt_of_lt_of_le (by norm_num) (Degree.call_nonneg ..)
 have k : ↑((P.post x p).call s+s*size (P.cut A))≤P.post x p (P.cut A):=by
  apply (P.relax x p).le A (h.add ((P.tends A).const_mul s))
  filter_upwards [h.eventually (lt_mem_nhds b)] with v hv
  obtain ⟨rat,e⟩:=v.t.good_pay hv
  refine ⟨rat.tilt _, ?_⟩
  rw [e,Trial.score,Trial.Q,pre,w]
  exact le_of_eq (by ring)
 obtain ⟨hr,hv⟩:=Degree.coe_le_iff.mp k
 exact Degree.wins_of_ge hr (le_sub_iff_add_le.mpr hv)
end Setup
variable {P:Setup} {X Y:P.R}
def Req.cut (i:Req P X):P.LC X:=P.cut (fun v ↦ v.get i)
def Aim.family (a:Aim P X):P.Family X:=fun v ↦ v.eval a
def Aim.cut (a:Aim P X):P.LC X:=P.cut a.family
namespace Aim
@[simp] theorem cut_old (a:P.Cut X):(old a).cut=P.old a:=
 (P.old_cut a).symm
@[simp] theorem cut_direct (i:Req P X):(direct i).cut=i.cut:=rfl
@[simp] theorem cut_left (Y:P.R) (i:Req P X):
  (left Y i).cut=P.cyl.left Y i.cut:=
 P.cut_left Y (fun v ↦ v.get i)
@[simp] theorem cut_pull (f:X ⟶ Y) (i:Req P Y):
  (pull f i).cut=i.cut.pull (P.J.map f):=
 P.cut_pull f (fun v ↦ v.get i)
end Aim
namespace Req
variable (i:Req P X)
def profile:P.Profile X:=i.refs.via Aim.family
lemma now (v:Ballot P):P.now i.profile v=v.q i:=
 Tilt.via_via ..
lemma later:P.later i.profile=i.refs.via Aim.cut:=
 Tilt.via_via ..
def degree:=P.post i.mark i.profile
lemma size_cut:size i.cut=i.ρ:=
 tendsto_nhds_unique (P.tends _) i.tendsto_secondary
lemma ξ_eq:i.ξ=i.degree.call i.price:=by
 have h:Tendsto (fun v:Ballot P ↦ v.call i) P.u (𝓝 (i.degree.call i.price)):=by
  refine (P.call_lim i.mark i.profile i.price).congr fun v ↦ ?_
  rw [Setup.pre,i.now,Ballot.call,Trial.call]
 exact le_antisymm (le_of_tendsto_of_tendsto' i.tendsto_primary h
  (fun v ↦ v.t.pay_le ..)) (i.le_ξ h (.of_forall fun _ ↦ le_rfl))
lemma wins:i.degree.Wins i.price i.cut:=by
 refine P.winner_pay i.mark i.profile i.price _ ?_
 have h:=i.tendsto_primary
 rw [i.ξ_eq] at h
 exact h.congr (fun v ↦ by rw [i.now,Ballot.primary])
lemma rat (x:P.Mark X):(P.δ x).Rat i.cut:=
 P.δ_rat i.mark x ((Degree.tilt_rat ..).mp i.wins.rat)
theorem size_le {a} (ha : i.degree.Wins i.price a) : size a ≤ size i.cut := by
 obtain ⟨A,rfl,rat,h⟩:=P.winner_recovery _ _ _ ha
 rw [i.size_cut]
 refine i.le_ρ A rat ?_ (P.tends A)
 rw [i.ξ_eq]
 exact h.congr (fun v ↦ by rw [i.now])
lemma cut_eq:i.cut=i.degree.level i.price:=
 eq_of_le_of_size_le i.wins.le_level (i.size_le (i.degree.wins_level _))
lemma form_degree (x:P.Mark X) (q) (s):
  (form x q s).degree=(P.δ x).tilt (q.via Aim.cut):=by
 rw [degree,Setup.post,later,form_refs,form_mark]
lemma form_wins (x:P.Mark X) (q) (s):
  ((P.δ x).tilt (q.via Aim.cut)).Wins s (form x q s).cut:=
 form_degree x q s ▸ (form x q s).wins
end Req
namespace Setup
variable (P) {Z:P.R}
def gap (a:P.LC X) (b:P.LC Y):=size (P.cyl.rect a b)-size a*size b
lemma gap_lim (A:P.Family X) (B:P.Family Y):
  Tendsto (fun v:Ballot P ↦ v.t.gap (A v) (B v)) P.u
   (𝓝 (P.gap (P.cut A) (P.cut B))):=by
 rw [gap, ← P.cut_rect]
 exact (P.tends _).sub ((P.tends A).mul (P.tends B))
lemma gap_comm (a:P.LC X) (b:P.LC Y):P.gap a b=P.gap b a:=by
 rw [gap,gap, ← P.cyl.rect_braid a b,size_push_of_mono,mul_comm]
lemma gap_top (X:P.R) (b:P.LC Y):P.gap (⊤:P.LC X) b=0:=by
 rw [P.gap_comm,gap,Cyl.rect_top,P.cyl_size,P.top_size,sub_self]
lemma gap_bot (X:P.R) (b:P.LC Y):P.gap (⊥:P.LC X) b=0:=by
 simp [gap]
lemma gap_old (a:P.Cut X) (b:P.LC Y):P.gap (P.old a) b=0:=by
 rw [P.gap_comm,gap,P.rect_old,P.old_size,sub_self]
lemma gap_left (a:P.LC X) (b:P.LC Y) (Z:P.R):
  P.gap (P.cyl.left Z a) b=P.gap a b*P.m Z:=by
 have k:=P.cyl.rect_assoc b a (⊤:P.LC Z)
 rw [Cyl.rect_top,Cyl.rect_top] at k
 rw [P.gap_comm,P.gap_comm a b,gap,gap, ← k,size_push_of_mono,P.cyl_size,P.cyl_size]
 ring
lemma gap_sum (a:P.LC X) (b:P.LC Y) (c:P.LC Z):
  P.gap (sumCut P.J a b) c=P.gap a c+P.gap b c:=by
 rw [P.gap_comm,P.gap_comm a,P.gap_comm b,gap,gap,gap,rect_split,pair_size,size_sum]
 ring
lemma left_cont (X Y:P.R):Continuous (P.cyl.left (X:=X) Y):=by
 apply LipschitzWith.continuous (K:=⟨P.m Y,P.nn Y⟩)
 refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq, ← Cyl.left_sup, ← Cyl.left_inf,
  P.cyl_size,P.cyl_size, ← sub_mul,mul_comm]
 exact le_rfl
lemma gap_cont (X:P.R) (b:P.LC Y):Continuous (fun a:P.LC X ↦ P.gap a b):=
 (continuous_size.comp
  ((LengthLattice.lip_inf_right _).continuous.comp (P.left_cont X Y))).sub
  (continuous_size.mul continuous_const)
lemma gap_super (a a':P.LC X) (b:P.LC Y):
  P.gap a b+P.gap a' b≤P.gap (a⊓a') b+P.gap (a⊔a') b:=by
 simp only [gap,sub_add_sub_comm, ← add_mul,size_inf_add_size_sup]
 rw [← size_inf_add_size_sup,Cyl.rect_inf_rect,inf_idem]
 exact sub_le_sub (add_le_add le_rfl (size_mono (sup_le
  (P.cyl.rect_mono le_sup_left le_rfl) (P.cyl.rect_mono le_sup_right le_rfl)))) le_rfl
open scoped NNReal
def bias (p:Tilt (P.LC X)) (b:P.LC Y):=
 (p.map fun i ↦ (i.2:ℝ)*P.gap i.1 b).sum
lemma bias_cons (p:Tilt (P.LC X)) (i) (b:P.LC Y):
  P.bias (i::p) b=i.2*P.gap i.1 b+P.bias p b:=by simp [bias]
lemma unit_bias (a:P.LC X) (b:P.LC Y):
  P.bias [(a,1)] b=P.gap a b:=by simp [bias]
lemma bias_zero (p:Tilt (P.LC X)) (b:P.LC Y)
  (h : ∀ i∈p,P.gap i.1 b=0):P.bias p b=0:=by
 apply List.sum_eq_zero
 intro r hr
 obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
 rw [h i hi,mul_zero]
private lemma trial_bias (t:Trial P) (p:Tilt (t.Cut X)) (i) (b:t.Cut Y):
  t.bias (i::p) b=i.2*t.gap i.1 b+t.bias p b:=by
 rw [Trial.bias,Trial.bias,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,top_inf_eq,
  inf_comm,Trial.gap,Cyl.rect,Trial.Q,Trial.Q,Trial.Q]
 ring
lemma bias_lim (p:P.Profile X) (B:P.Family Y):
  Tendsto (fun v:Ballot P ↦ v.t.bias (P.now p v) (B v)) P.u
   (𝓝 (P.bias (P.later p) (P.cut B))):=by
 induction p with
 | nil => simp [now,later,bias,Trial.bias]
 | cons i p ih =>
   rw [later,Tilt.via_cons,P.bias_cons]
   refine (((P.gap_lim i.1 B).const_mul _).add ih).congr fun v ↦ ?_
   rw [now,now,Tilt.via_cons,P.trial_bias]
end Setup
end Election
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
variable {P:Setup} {X Y B:P.R}
structure Scenario (b:P.Mark B) (p:P.Profile B) where
 d (v:Ballot P):v.t.Draw b (P.now p v)
 span:ℝ
 tends:Tendsto (fun v ↦ (d v).hi-(d v).lo) P.u (𝓝 span)
namespace Scenario
variable {b:P.Mark B} {p:P.Profile B} (S:Scenario b p)
def Prefix (a:P.LC B):Prop:=
 ∃ A,P.cut A=a ∧ ∀ v, ∃ n≤(S.d v).bins.n,(S.d v).bins.p n=A v
def Bounded:Prop:=
 ∃ l h, ∀ v j,l≤(S.d v).r j∧(S.d v).r j≤h
lemma exists_prefix (b:P.Mark B) (p:P.Profile B) (s:ℝ):
  ∃ S:Scenario b p,S.Bounded ∧ ∃ a,(P.post b p).Wins s a∧S.Prefix a:=by
 obtain ⟨l,h,le,bounds⟩:=P.support b p
 choose d hd using fun v ↦ Trial.Draw.exists_draw le (bounds v) s
 let S:Scenario b p:=
  ⟨d,h-l,tendsto_const_nhds.congr (fun v ↦ by rw [(hd v).1,(hd v).2.1])⟩
 refine ⟨S,⟨l,h,fun v j ↦ ?_⟩,_,P.winner b p s,_,rfl,(fun v ↦ (hd v).2.2)⟩
 exact ⟨(hd v).1 ▸ (d v).lower j,(hd v).2.1 ▸ (d v).upper j⟩
lemma neutral (p:P.Profile B):
  ∃ S:Scenario (P.base B) p,S.span=p.weight:=by
 have le (v:Ballot P) : -v.t.err≤v.t.err+p.weight:=by
  linarith only [v.t.err_pos,p.weight_nonneg]
 choose d hd using fun v ↦ Trial.Draw.exists_draw (le v) (P.support_neutral p v) 0
 refine ⟨⟨d,p.weight,?_⟩,rfl⟩
 have h:=(P.error.add_const p.weight).sub P.error.neg
 rw [zero_add,neg_zero,sub_zero] at h
 exact h.congr (fun v ↦ by rw [(hd v).1,(hd v).2.1])
abbrev Ix (v:Ballot P):=(S.d v).Ix
abbrev mix:Mixture P.u S.Ix where
 m:=P.m B
 w v:=(S.d v).μ
 nn v:=(S.d v).nneg
 total v:=(S.d v).sum
abbrev ballot (v:Ballot P) (j:S.Ix v):=v.after ((S.d v).step j)
abbrev Stable (k:Key P):=S.mix.Concentrated S.ballot k
lemma error:S.mix.Small (fun v j ↦ (S.ballot v j).t.err):=
 S.mix.small_simple (fun v ↦ v.t.err_pos.le) P.error
lemma gap_zero (i:Req P X) (st:S.Stable i.key) {a} (ha:S.Prefix a):
  P.gap a i.cut=0:=by
 obtain ⟨A,rfl,h⟩:=ha
 rw [← abs_nonpos_iff]
 have hit:S.mix.Hits (fun v j ↦ (S.ballot v j).secondary i) i.ρ:=st.sec
 apply le_of_tendsto_of_tendsto' (P.gap_lim A (fun v ↦ v.get i)).abs
  (hit.moving i.tendsto_secondary).2
 intro v
 obtain ⟨n,le,e⟩:=h v
 rw [← e]
 exact (S.d v).gap_bound (v.get i) _ le
lemma peak_limit (i:Req P X):
  ∃ a,S.Prefix a∧Tendsto (fun v ↦ (S.d v).peak (v.get i)) P.u (𝓝 (P.gap a i.cut)):=
 let A:P.Family B:=fun v ↦ (S.d v).bins.p ((S.d v).maxId (v.get i))
 ⟨P.cut A,⟨A,rfl,(fun v ↦ ⟨_,((S.d v).peak_max (v.get i)).1,rfl⟩)⟩,
  P.gap_lim A (fun v ↦ v.get i)⟩
theorem concentrate (i : Req P X) (early : ∀ k < i.key, S.Stable k)
  (h : ∀ a,S.Prefix a → S.span*P.gap a i.cut≤P.bias (P.later p) i.cut):
  S.Stable i.key∧P.bias (P.later p) i.cut=0:=by
 obtain ⟨a,ha,peak⟩:=S.peak_limit i
 have t:Tendsto (fun v:Ballot P ↦
   P.m B*v.primary i+v.t.bias (P.now p v) (v.get i) -
    ((S.d v).hi-(S.d v).lo)*(S.d v).peak (v.get i)) P.u
   (𝓝 (P.m B*i.ξ+P.bias (P.later p) i.cut-S.span*P.gap a i.cut)):=
  ((i.tendsto_primary.const_mul _).add (P.bias_lim p (fun v ↦ v.get i))).sub
   (S.tends.mul peak)
 obtain ⟨e,pri⟩:=Mixture.concentrate
  (S.mix.overshoot_primary S.ballot S.error i early) t
  (le_sub_iff_add_le.mpr (add_le_add le_rfl (h a ha)))
  (i.active.mono (fun v hv ↦ v.primary_bound i hv (S.d v)))
 obtain ⟨_,sec⟩:=Mixture.concentrate
  (S.mix.overshoot_secondary S.ballot S.error i early pri)
  (i.tendsto_secondary.const_mul (P.m B)) le_rfl
  (.of_forall fun v ↦ (v.secondary_eq i (S.d v)).ge)
 have st:S.Stable i.key:=⟨pri,sec⟩
 rw [S.gap_zero i st ha,mul_zero,sub_zero] at e
 change P.m B*i.ξ=_ at e
 exact ⟨st,by linarith only [e]⟩
end Scenario
namespace Setup
variable (P)
def Orth (I:Set (Key P)) (a:P.LC B):Prop:=
 ∀ k∈I,P.gap a k.req.cut=0
lemma orth_top (I) (B:P.R):P.Orth I (⊤:P.LC B):=
 fun _ _ ↦ P.gap_top ..
lemma orth_bot (I) (B:P.R):P.Orth I (⊥:P.LC B):=
 fun _ _ ↦ P.gap_bot ..
lemma orth_closed (I) (B:P.R):IsClosed {a:P.LC B | P.Orth I a}:=by
 simp only [Orth,Set.ofPred_forall]
 exact isClosed_iInter (fun _ ↦ isClosed_iInter (fun _ ↦
  isClosed_eq (P.gap_cont ..) continuous_const))
lemma exists_max {I} (b:P.LC X)
  (hs : ∀ c d:P.LC B,P.Orth I c → P.Orth I d →
   P.Orth I (c⊓d)∧P.Orth I (c⊔d)):
  ∃ a:P.LC B,P.Orth I a ∧ ∀ c:P.LC B,P.Orth I c → P.gap c b≤P.gap a b:=by
 classical
 let f:P.LC B → WithBot ℝ:=fun a ↦ if P.Orth I a then ↑(P.gap a b) else ⊥
 let D:Degree (P.LC B):={
  toFun:=f
  bot:=by simp [f,P.orth_bot,P.gap_bot]
  top:=by simp [f,P.orth_top]
  bounded:=by
   refine ⟨size (⊤:P.LC (B ⊗ X)),fun c ↦ ?_⟩
   unfold f
   split
   · exact WithBot.coe_le_coe.mpr
      ((sub_le_self _ (mul_nonneg (size_nonneg _) (size_nonneg _))).trans
       (size_mono le_top))
   · exact bot_le
  supermodular:=by
   intro c d
   by_cases hc:P.Orth I c
   · by_cases hd:P.Orth I d
     · obtain ⟨h,h'⟩:=hs c d hc hd
       simp only [f,ite_eq_left hc,ite_eq_left hd,ite_eq_left h,ite_eq_left h', ← WithBot.coe_add]
       exact WithBot.coe_le_coe.mpr (P.gap_super ..)
     · simp [f,hd]
   · simp [f,hc]
  closed:=by
   intro r
   convert (P.orth_closed I B).inter
    (isClosed_le (continuous_const (y:=r)) (P.gap_cont B b)) using 1
   ext a
   by_cases h:P.Orth I a <;> simp [f,h]
 }
 obtain ⟨a,h⟩ : ∃ a,D.Wins 0 a:=⟨_,D.wins_level 0⟩
 have ha:P.Orth I a:=by
  by_contra hn
  exact h.rat (ite_eq_right hn)
 refine ⟨a,ha,fun c hc ↦ ?_⟩
 have hc':D c = ↑(P.gap c b):=ite_eq_left hc
 have hr:=Degree.rat_of_le hc'.ge
 have le:=Degree.le_call hr 0
 rw [← h.2,zero_mul,zero_mul,sub_zero,sub_zero, ← WithBot.coe_le_coe,
  hr.coe,h.rat.coe,hc'] at le
 exact WithBot.coe_le_coe.mp (le.trans (show f a=_ from ite_eq_left ha).le)
lemma orth_mono {I I'} {a:P.LC B} (h:P.Orth I a) (sub:I'⊆I):
  P.Orth I' a:=
 fun k hk ↦ h k (sub hk)
def Quiet (I:Set (Key P)) (p:P.Profile B):Prop:=
 ∀ r∈P.later p,P.Orth I r.1
lemma quiet_mono {I I'} {p:P.Profile B} (h:P.Quiet I p) (sub:I'⊆I):
  P.Quiet I' p:=
 fun r hr ↦ P.orth_mono (h r hr) sub
structure Calm (k:Key P):Prop where
 nonpos {B:P.R} (a:P.LC B) (ha:P.Orth (Set.Iio k) a):
  P.gap a k.req.cut≤0
 close {B:P.R} (c d:P.LC B) (hc:P.Orth (Set.Iic k) c) (hd:P.Orth (Set.Iic k) d):
  P.gap (c⊓d) k.req.cut=0∧P.gap (c⊔d) k.req.cut=0
 stable {B:P.R} {b:P.Mark B} {p} (S:Scenario b p):P.Quiet (Set.Iic k) p → S.Stable k
section
variable {I:Set (Key P)} (down : ∀ k∈I,Set.Iic k⊆I)
 (calm : ∀ k∈I,P.Calm k)
include down calm
lemma orth_lattice (c d:P.LC B) (hc:P.Orth I c) (hd:P.Orth I d):
  P.Orth I (c⊓d)∧P.Orth I (c⊔d):=by
 have h (k) (hk:k∈I):=(calm k hk).close c d
  (P.orth_mono hc (down k hk)) (P.orth_mono hd (down k hk))
 exact ⟨fun k hk ↦ (h k hk).1,fun k hk ↦ (h k hk).2⟩
variable {b:P.Mark B} {p} (S:Scenario b p) (q:P.Quiet I p)
include q
lemma stable_segment (k) (hk:k∈I):S.Stable k:=
 (calm k hk).stable S (P.quiet_mono q (down k hk))
lemma orth_prefix {a} (ha:S.Prefix a):P.Orth I a:=
 fun k hk ↦ S.gap_zero k.req (P.stable_segment down calm S q k hk) ha
end
lemma calm (k:Key P):P.Calm k:=by
 induction k using WellFoundedLT.induction with
 | ind k ih =>
   have down : ∀ j∈Set.Iio k,Set.Iic j⊆Set.Iio k:=
    fun _ hj _ hx ↦ lt_of_le_of_lt hx hj
   have np {B} (a:P.LC B) (ha:P.Orth (Set.Iio k) a):P.gap a k.req.cut≤0:=by
    obtain ⟨z,hz,max⟩:=P.exists_max k.req.cut (P.orth_lattice (B:=B) down ih)
    obtain ⟨Z,rfl⟩:=P.onto z
    let p:P.Profile B:=[(Z,1)]
    have q:P.Quiet (Set.Iio k) p:=by
     intro r hr
     have e:r=(P.cut Z,1):=List.mem_singleton.mp hr
     rw [e]
     exact hz
    have bias:P.bias (P.later p) k.req.cut=P.gap (P.cut Z) k.req.cut:=
     P.unit_bias _ _
    obtain ⟨S,h⟩:=Scenario.neutral p
    have span:S.span=1:=h.trans (by simp [p])
    obtain ⟨-,zero⟩:=S.concentrate k.req (P.stable_segment down ih S q)
     (fun c hc ↦ by
      rw [span,one_mul,bias]
      exact max c (P.orth_prefix down ih S q hc))
    exact (max a ha).trans (bias.ge.trans zero.le)
   refine ⟨np, ?_, ?_⟩
   · intro B c d hc hd
     obtain ⟨hl,hu⟩:=P.orth_lattice down ih c d
      (P.orth_mono hc Set.Iio_subset_Iic_self) (P.orth_mono hd Set.Iio_subset_Iic_self)
     have h:=P.gap_super c d k.req.cut
     rw [hc k le_rfl,hd k le_rfl] at h
     constructor <;> linarith only [np _ hl,np _ hu,h]
   · intro B b p S q
     have q':=P.quiet_mono q Set.Iio_subset_Iic_self
     have nn:0≤S.span:=
      ge_of_tendsto' S.tends (fun v ↦ sub_nonneg.mpr (S.d v).le)
     refine (S.concentrate k.req (P.stable_segment down ih S q') (fun a ha ↦ ?_)).1
     rw [P.bias_zero _ _ (fun r hr ↦ q r hr k le_rfl)]
     exact mul_nonpos_of_nonneg_of_nonpos nn (np a (P.orth_prefix down ih S q' ha))
abbrev Free (a:P.LC B):=P.Orth Set.univ a
lemma free_lattice {c d:P.LC B} (hc:P.Free c) (hd:P.Free d):
  P.Free (c⊓d)∧P.Free (c⊔d):=
 P.orth_lattice (fun _ _ ↦ Set.subset_univ _) (fun k _ ↦ P.calm k) c d hc hd
lemma stable {b:P.Mark B} {p} (S:Scenario b p) (q:P.Quiet Set.univ p)
  (k:Key P):S.Stable k:=
 (P.calm k).stable S (P.quiet_mono q (Set.subset_univ _))
lemma free_winner (b:P.Mark B) {p} (q:P.Quiet Set.univ p) (s:ℝ):
  ∃ a,P.Free a∧(P.post b p).Wins s a:=by
 obtain ⟨S,-,a,w,h⟩:=Scenario.exists_prefix b p s
 exact ⟨a,(fun k _ ↦ S.gap_zero k.req (P.stable S q k) h),w⟩
lemma free_level (b:P.Mark B) {p} (q:P.Quiet Set.univ p) (s:ℝ):
  P.Free ((P.post b p).level s):=by
 choose a ha w using P.free_winner b q
 exact (P.orth_closed _ _).mem_of_tendsto ((P.post b p).lim_left w s) (.of_forall ha)
lemma old_graph (f:X ⟶ Y):
  P.old (graphCut P.F (P.F.map f))=graphCut P.J (P.J.map f):=by
 rw [old,graphCut,Subobject.fmap_image,P.lift.map_add,P.lift.map_comp]
 rfl
lemma free_old (a:P.Cut X):P.Free (P.old a):=
 fun _ _ ↦ P.gap_old ..
lemma free_left (Y:P.R) {a:P.LC X} (ha:P.Free a):
  P.Free (P.cyl.left Y a):=by
 intro k hk
 rw [P.gap_left,ha k hk,zero_mul]
lemma free_sum {a:P.LC X} {b:P.LC Y} (ha:P.Free a) (hb:P.Free b):
  P.Free (sumCut P.J a b):=by
 intro k hk
 rw [P.gap_sum,ha k hk,hb k hk,add_zero]
lemma free_pull (f:X ⟶ Y) {b:P.LC Y} (hb:P.Free b):
  P.Free (b.pull (P.J.map f)):=by
 have h:P.Free (sumCut P.J (b.pull (P.J.map f)) (⊤:P.LC Y)):=by
  rw [graph_pull, ← P.old_graph]
  exact (P.free_lattice (P.free_sum (P.orth_bot _ _) (P.orth_top _ _))
   (P.free_lattice (P.free_old _) (P.free_sum (P.orth_top _ _) hb)).1).2
 intro k hk
 have:=h k hk
 rwa [P.gap_sum,P.gap_top,add_zero] at this
lemma free_of_uses (a:Aim P X) (h : ∀ k,a.Uses k → P.Free k.req.cut):
  P.Free a.cut:=by
 cases a with
 | old => rw [Aim.cut_old]; exact P.free_old _
 | direct i => exact h i.key rfl
 | left _ i => rw [Aim.cut_left]; exact P.free_left _ (h i.key rfl)
 | pull _ i => rw [Aim.cut_pull]; exact P.free_pull _ (h i.key rfl)
lemma free (k:Key P):P.Free k.req.cut:=by
 induction k using WellFoundedLT.induction with
 | ind k ih =>
   rw [k.req.cut_eq]
   apply P.free_level
   intro r hr
   rw [k.req.later] at hr
   obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
   exact P.free_of_uses a.1 (fun j hj ↦ ih j (k.req.earlier ha hj))
end Setup
end Election
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Setup
variable (P:Setup) {X Y Z:P.R}
def profileOf (p:Tilt (Req P X)):P.Profile X:=
 p.via (fun i v ↦ v.get i)
lemma now_of (p:Tilt (Req P X)) (v:Ballot P):
  P.now (P.profileOf p) v=p.via v.get:=
 Tilt.via_via ..
lemma later_of (p:Tilt (Req P X)):
  P.later (P.profileOf p)=p.via Req.cut:=
 Tilt.via_via ..
lemma quiet_of (p:Tilt (Req P X)):P.Quiet Set.univ (P.profileOf p):=by
 intro r hr
 rw [P.later_of] at hr
 obtain ⟨a,-,rfl⟩:=List.mem_map.mp hr
 exact P.free a.1.key
def tilt (x:P.Mark X) (p:Tilt (Req P X)):=(P.δ x).tilt (p.via Req.cut)
lemma post_of (x:P.Mark X) (p:Tilt (Req P X)):
  P.post x (P.profileOf p)=P.tilt x p:=by rw [post,P.later_of,tilt]
def ask (x:P.Mark X) (p:Tilt (Req P X)) (s:ℝ):=
 Req.form x (p.via Aim.direct) s
lemma ask_deg (x:P.Mark X) (p) (s):
  (P.ask x p s).degree=P.tilt x p:=by
 rw [ask,Req.form_degree,Tilt.via_via]; rfl
lemma ask_win (x:P.Mark X) (p) (s):
  (P.tilt x p).Wins s (P.ask x p s).cut:=by
 rw [← P.ask_deg x p s]; exact Req.wins _
lemma ask_ξ (x:P.Mark X) (p) (s):
  (P.ask x p s).ξ=(P.tilt x p).call s:=by
 rw [Req.ξ_eq,P.ask_deg]; rfl
lemma ask_call (x:P.Mark X) (p) (s) (v:Ballot P):
  v.call (P.ask x p s)=v.t.call x (p.via v.get) s:=by
 rw [Ballot.call,Ballot.q,ask,Req.form_refs,Tilt.via_via]
 rfl
def product (p:P.Profile X) (q:P.Profile Y):P.Profile (X ⊗ Y):=
 p.via (fun A v ↦ v.t.c.left Y (A v)) ++ q.via (fun A v ↦ v.t.c.right X (A v))
lemma pre_product (x:P.Mark X) (y:P.Mark Y) (p) (q) (v:Ballot P):
  P.pre (P.mul x y) (P.product p q) v =
   (v.t.axis x (P.now p v) y).tilt ((P.now q v).via (v.t.c.right X)):=by
 rw [Trial.axis,Degree.tilt_tilt]
 simp only [pre,product,now,Tilt.via_append,Tilt.via_via]
 rfl
lemma later_product (p:P.Profile X) (q:P.Profile Y):
  P.later (P.product p q)=(P.later p).via (P.cyl.left Y) ++
   (P.later q).via (P.cyl.right X):=by
 simp only [later,product,Tilt.via_append,Tilt.via_via,Function.comp_def,
  P.cut_left,P.cut_right]
lemma callLimit (x:P.Mark X) (p):
  Degree.CallLimit P.u P.w (P.pre x p) (P.post x p) where
 nonneg := .of_forall (fun v ↦ v.t.wnn)
 mass:=by
  rw [P.top_size]
  exact tendsto_const_nhds.congr fun v ↦ (v.t.scaled_top X).symm
 deg:=(P.relax x p).tendsto_top
 call:=P.call_lim x p
lemma conv_lim (x:P.Mark X) (p) (e:Degree (P.LC Y)) (s:ℝ):
  Tendsto (fun v:Ballot P ↦ v.t.w*(P.pre x p v).conv e s) P.u
   (𝓝 ((P.post x p).conv e s)):=by
 simpa only [mul_one,w] using (P.callLimit x p).conv (Degree.CallLimit.const _ e) s
end Setup
namespace Scenario
variable {P:Setup} {B X:P.R} {b:P.Mark B} {p:P.Profile B}
  (S:Scenario b p) (x:P.Mark X) (q:Tilt (Req P X))
def val (r:ℝ) (v:Ballot P) (j:S.Ix v):=
 (S.ballot v j).t.call x (q.via (S.ballot v j).get) r
lemma bound (s:ℝ) (v:Ballot P):
  v.t.w*(P.pre (P.mul b x) (P.product p (P.profileOf q)) v).call s ≤
   S.mix.mean (fun v j ↦ S.val x q (s-(S.d v).r j) v j) v:=by
 rw [P.pre_product,P.now_of]
 refine ((S.d v).product x (q.via v.get) s).trans ?_
 simp only [Trial.Draw.outDeg,Tilt.via_via]
 exact le_rfl
def loss (r:ℝ) (v:Ballot P) (j:S.Ix v):=
 max (S.val x q r v j-(P.tilt x q).call r) 0
lemma loss_small (orth:P.Quiet Set.univ p) (r:ℝ):
  S.mix.Small (S.loss x q r):=by
 have h:=S.mix.overshoot_call S.ballot S.error (P.ask x q r)
  (fun k _ ↦ P.stable S orth k)
 simp only [P.ask_call,P.ask_ξ] at h
 exact h
lemma loss_uniform (ε:ℝ) (he:0<ε):
  ∃ δ>(0:ℝ), ∀ r t,dist r t<δ → ∀ v j,
   S.loss x q r v j≤ε+S.loss x q t v j:=by
 have nn:=P.nn X
 have h:0<2*P.m X+1:=by positivity
 refine ⟨_,div_pos he h,fun r t hd v j ↦ ?_⟩
 have h₁:S.val x q r v j-S.val x q t v j≤P.m X*dist r t:=
  (le_abs_self _).trans (Trial.call_dist ..)
 have h₂:(P.tilt x q).call t-(P.tilt x q).call r≤P.m X*dist r t:=by
  rw [← P.top_size,dist_comm]
  exact (le_abs_self _).trans ((P.tilt x q).call_lipschitz.dist_le_mul ..)
 refine max_le ?_ (add_nonneg he.le (le_max_right ..))
 apply le_trans _ (add_le_add le_rfl (le_max_left ..))
 linarith only [h₁,h₂,(lt_div_iff₀ h).mp hd,dist_nonneg (x:=r) (y:=t)]
lemma loss_moving (orth:P.Quiet Set.univ p) (bd:S.Bounded) (s:ℝ):
  S.mix.Small (fun v j ↦ S.loss x q (s-(S.d v).r j) v j):=by
 obtain ⟨l,h,k⟩:=bd
 exact S.mix.small_moving (S.loss_small x q orth) (S.loss_uniform x q)
  (K:=Set.Icc (s-h) (s-l)) isCompact_Icc (.of_forall fun v j ↦
   ⟨sub_le_sub_left (k v j).2 _,sub_le_sub_left (k v j).1 _⟩)
lemma upper (orth:P.Quiet Set.univ p) (bd:S.Bounded) (s:ℝ):
  (P.post (P.mul b x) (P.product p (P.profileOf q))).call s ≤
   (P.post b p).conv (P.tilt x q) s:=by
 have t:=(S.loss_moving x q orth bd s).2.add (P.conv_lim b p (P.tilt x q) s)
 rw [zero_add] at t
 apply le_of_tendsto_of_tendsto' (P.call_lim ..) t
 intro v
 apply (S.bound x q s v).trans
 have k:S.mix.mean (fun v' j ↦ (P.tilt x q).call (s-(S.d v').r j)) v ≤
   v.t.w*(P.pre b p v).conv (P.tilt x q) s:=
  (S.d v).conv (P.tilt x q) s
 apply le_trans _ (add_le_add le_rfl k)
 rw [← S.mix.add]
 exact S.mix.mono _ _ v (fun _ ↦ sub_le_iff_le_add.mp (le_max_left ..))
end Scenario
namespace Setup
variable (P:Setup) {X Y:P.R}
lemma upper (x:P.Mark X) (y:P.Mark Y)
  (p:Tilt (Req P X)) (q:Tilt (Req P Y)) (s:ℝ):
  ((P.δ (P.mul x y)).tilt ((p.via Req.cut).via (P.cyl.left Y) ++
   (q.via Req.cut).via (P.cyl.right X))).call s ≤
  (P.tilt x p).conv (P.tilt y q) s:=by
 obtain ⟨S,bd,-⟩:=Scenario.exists_prefix x (P.profileOf p) s
 have h:=S.upper y q (P.quiet_of p) bd s
 rwa [P.post_of,post,P.later_product,P.later_of,P.later_of] at h
end Setup
end Election
end BSD.H.Bundles
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual Set
namespace BSD.P2.Film.Step
variable {F:Level}
variable {m:Mesh} (s t:Step F m) {u:Finset (Index F)}
def pair:Step F m where
 h i:=s.h i*t.h i
 nn i:=mul_nonneg (s.nn i) (t.nn i)
 finite:=s.finite.subset fun _ hi => pos_of_mul_pos_left hi (t.nn _)
@[simp] lemma pair_h (i):(s.pair t).h i=s.h i*t.h i:=rfl
@[simp] lemma pair_prof:(s.pair t).prof=s.prof.pair t.prof:=by
 apply Profile.ext; intro z
 simp only [Profile.pair_apply,prof_apply,pair_h]
lemma mu_summation (h:s.supp⊆u):s.prof.mu = ∑ i∈u,s.h i*(m.stripe i).κ:=by
 rw [s.prof_eq_sum h]
 simp [Stripe.mu_packet]
lemma pair_lower (h:s.supp⊆u):
  (s.pair t).lower = ∑ i∈u,s.h i*t.h i*(Real.exp (m.stripe i).x*(m.stripe i).κ):=by
 have h':(s.pair t).supp⊆u:=by
  intro i hi; rw [mem_supp,pair_h] at hi
  exact h ((mem_supp ..).mpr (pos_of_mul_pos_left hi (t.nn i)))
 rw [lower,Finset.sum_subset h' (by intro i _ hi; rw [h_zero _ hi,zero_mul])]
 rfl
end BSD.P2.Film.Step
namespace BSD.P2.Tape.Pack
open H SharedCat Film
variable {ι κ:Type}
section
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
def saving [Fintype ι] (y:ι → L):ℝ:=
 (∑ i,size (y i))-size (Finset.univ.sup y)
lemma saving_mono [Fintype ι] {c y:ι → L} (h : ∀ i,c i≤y i):
  saving c ≤ saving y := by
 have d:=dirDist_finset_sup_le Finset.univ y c
 simp only [dirDist,inf_eq_right.mpr (Finset.sup_mono_fun fun i (_:i∈Finset.univ) => h i),
  inf_eq_right.mpr (h _),Finset.sum_sub_distrib] at d
 unfold saving
 linarith only [d]
private lemma thin_row (s:Finset ι) (c:ι → L)
  (h : ∀ i∈s,c i≠⊥ → ∀ j∈s,c j≠⊥ → i=j):
  size (s.sup c) = ∑ i∈s,size (c i):=by
 apply size_sup_indep_eq
 intro t ht i hi hn
 by_cases e:c i=⊥
 · simp [e]
 · suffices t.sup c=⊥ by rw [this]; simp
   refine bot_unique (Finset.sup_le fun j hj => ?_)
   exact le_of_eq (by_contra fun ne => hn (h i hi e j (ht hj) ne ▸ hj))
variable {ρ:Type} [Fintype κ]
 (s:Finset ρ) {x:ρ → L} {c:ρ → ι×κ → L}
private lemma thin_rows (hx:s.SupIndep x) (hcx : ∀ b∈s, ∀ j,c b j≤x b)
  (t:Finset ι)
  (thin : ∀ b∈s, ∀ j j',j.1∈t → j'.1∈t →
   c b j≠⊥ → c b j'≠⊥ → j=j'):
  size (s.sup fun b => (t ×ˢ Finset.univ).sup (c b)) =
   ∑ b∈s, ∑ i∈t, ∑ k,size (c b (i,k)):=by
 rw [size_sup_indep_eq (hx.mono (fun b hb => Finset.sup_le fun _ _ => hcx b hb _))]
 refine Finset.sum_congr rfl fun b hb => ?_
 rw [thin_row,Finset.sum_product]
 exact fun _ hi ei _ hj ej => thin _ hb _ _ (Finset.mem_product.mp hi).1
  (Finset.mem_product.mp hj).1 ei ej
lemma row_bound [Fintype ι] (hx:s.SupIndep x)
  (hcx : ∀ b∈s, ∀ j,c b j≤x b)
  {y:ι → L} (hcy : ∀ b∈s, ∀ j,c b j≤y j.1)
  (free:Finset ι → Prop) (hone : ∀ i,free {i})
  (thin : ∀ t,free t → ∀ b∈s, ∀ j j',j.1∈t → j'.1∈t →
   c b j≠⊥ → c b j'≠⊥ → j=j'):
  (∑ b ∈ s, saving (c b)) ≤ saving y ∧
   ∀ t, free t → ∑ i ∈ t, ∑ k, ∑ b ∈ s, size (c b (i,k)) ≤ size (t.sup y) := by
 let V t:=s.sup fun b => (t ×ˢ Finset.univ).sup (c b)
 have val t (ht:free t):size (V t) = ∑ b∈s, ∑ i∈t, ∑ k,size (c b (i,k)):=
  thin_rows s hx hcx _ (thin _ ht)
 have hi t:V t≤t.sup y:=
  Finset.sup_le fun _ hb => Finset.sup_le fun _ hj =>
   (hcy _ hb _).trans (Finset.le_sup (Finset.mem_product.mp hj).1)
 constructor
 case right =>
  intro t ht
  refine le_trans ?_ (size_mono (hi _))
  rw [val t ht,Finset.sum_comm (s:=s)]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
 refine le_trans ?_ (saving_mono (c:=fun i => V {i}) (fun i => by simpa using hi {i}))
 unfold saving
 rw [Finset.sum_sub_distrib]
 apply sub_le_sub
 · simp_rw [Fintype.sum_prod_type,fun i => val _ (hone i),Finset.sum_singleton]
   exact le_of_eq Finset.sum_comm
 · refine (size_mono ?_).trans (size_finset_sup_le ..)
   exact Finset.sup_le fun _ _ => Finset.sup_le fun _ hb =>
    le_trans (Finset.sup_mono (Finset.subset_univ _)) (Finset.le_sup (f:=fun b => Finset.univ.sup (c b)) hb)
end
variable {A:Arith}
lemma saving_dual {X:A.C} [Torsion X] [Fintype ι] (x:ι → Subobject X):
  saving (fun i => toDual (x i)) =
   (∑ i,colen (x i))-colen (Finset.univ.inf x):=by
 change (∑ i,size (toDual (x i)))-size (toDual (Finset.univ.inf x))=_
 simp only [size_toDual,colen_eq]
variable {F:Level}
structure Spaced (p:ι → Profile) (L:ℝ) (t:ι → Set ℝ):Prop where
 on (i):Amplification.On (p i) (t i)
 free (i):Amplification.DeckFree L (t i)
def Clear (L:ℝ) (t:ι → Set ℝ) (r:Finset ι):Prop:=
 (r:Set ι).Pairwise (fun i j => Disjoint (t i) (t j)) ∧
  Amplification.DeckFree L (⋃ i∈r,t i)
def lift (v:FPlace F):TimeAxis:=F.liftTime (F.jump v 1)
lemma lift_pow (v:FPlace F) (k:ℤ):F.resTime (lift v^k)=F.jump v k:=by
 rw [lift,map_zpow,Level.resTime_liftTime]
 apply TimeType.ext <;> simp
lemma lift_t (v:FPlace F):(lift v).t=logPeriod v.p:=by
 simp [lift]
private lemma apart (m:Mesh) (i j:Index F) (ne:i≠j):
  Disjoint (m.stripe i).band (m.stripe j).band ∨
   (m.stripe i).band=(m.stripe j).band∧(m.stripe i).g≠(m.stripe j).g:=by
 by_cases h:i.1=j.1
 · refine Or.inr ⟨?_,fun e => ne (Prod.ext h e)⟩
   simp [Stripe.band,Mesh.stripe_x,Mesh.stripe_y,h]
 · exact Or.inl <| disjoint_left.mpr fun _ hi hj =>
    h (((m.floor_eq ..).mpr hi).symm.trans ((m.floor_eq ..).mpr hj))
open Real Filter Amplification
variable {p:ι → Profile} {t:ι → Set ℝ} {v:FPlace F}
 (S:Sheets F (lift v) p) {m:Mesh}
private lemma band (q:S.Index → Step F m)
  (le : ∀ j,(q j).prof≤S.f j) {b:Index F} {j:S.Index}
  (hb:b∈(q j).supp):
  (m.stripe b).band⊆Ico S.x (S.x+logPeriod v.p):=by
 rw [← lift_t]
 intro x hx
 obtain ⟨u,hu⟩:=(m.stripe b).nonempty_set
 let y:TimeAxis:=⟨x,u.g⟩
 have pos:0<(q j).prof y:=by
  rw [(q j).prof_on (z:=y) (i:=b) ⟨hx,hu.2⟩]
  exact (Step.mem_supp ..).mp hb
 exact S.window _ y (pos.trans_le (le j y)).ne'
private lemma thin (q:S.Index → Step F m)
  (le : ∀ j,(q j).prof≤S.f j) (sp:Spaced p (logPeriod v.p) t)
  {r:Finset ι} (free:Clear (logPeriod v.p) t r) (b:Index F)
  (i j:S.Index) (hi:i.1∈r) (hj:j.1∈r)
  (pi:0<(q i).h b) (pj:0<(q j).h b):
  i=j:=by
 obtain ⟨u,hu⟩:=(m.stripe b).nonempty_set
 have active a (pa:0<(q a).h b):u.t+S.k a*logPeriod v.p∈t a.1:=by
  let z:=lift v^S.k a
  have pos:0<S.f a u:=
   pa.trans_le (((q a).prof_on hu).symm.trans_le (le a u))
  have pos':0<(S.f a).right z (u*z):=by simpa using pos
  have nz:=(pos'.trans_le (S.le_right a.1 a.2 (u*z))).ne'
  simpa [z,lift_t] using sp.on _ _ nz
 have ti:=active i pi
 have tj:=active j pj
 have eq:=free.2 _ (mem_iUnion₂.mpr ⟨_,hi,ti⟩) _ (mem_iUnion₂.mpr ⟨_,hj,tj⟩)
  (S.k i-S.k j) (by push_cast; ring)
 have ks:S.k i=S.k j:=by
  exact_mod_cast mul_right_cancel₀ (logPeriod_pos _).ne' (add_left_cancel eq)
 rw [eq] at ti
 exact Prod.ext (by_contra fun ne => disjoint_left.mp (free.1 hi hj ne) ti tj)
  (Subtype.ext ks)
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
def eta (v:FPlace F) (I:Stripe F) (k:ℤ):=
 exp I.x*(F.jump v k).R*logPeriod v.p
def cell (v:FPlace F) (I:Stripe F) (w D:ℝ) (k:ℤ) (a:ℝ):=
 toDual ((A.shiftAt F (.finite v) D).spec (T.K w (I.shift (F.jump v k)) a))
def bounty [Fintype ι] (v:FPlace F) (I:Stripe F) (k:ι → ℤ) (a:ι → ℝ):=
 F.mass (.finite v)*I.κ *
  ∑ i, ∑ j,if k i<k j then eta v I (k i)*a i*a j else 0
private lemma row_area [Fintype ι] (v:FPlace F) (I:Stripe F)
  (k:ι → ℤ) (a:ι → ℝ)
  (hu:F.Unram v.p) (hk : ∀ i,k i≤0) (ha : ∀ i,0≤a i)
  {w D:ℝ}
  (hw:(∑ i,a i)*logPeriod v.p≤w)
  (hd : ∑ i,eta v I (k i)*a i≤D):
  bounty v I k a ≤ saving (fun i => cell T v I w D (k i) (a i)) := by
 unfold cell
 rw [saving_dual]
 exact T.packet_deficit v hu I Finset.univ k (fun i _ => hk i) a (fun i _ => ha i) w hw D hd
omit [H.Good A] in
private lemma into_box (hu:F.Unram v.p)
  {I:Stripe F} {k:ℤ} (hk:k≤0)
  {w D C a:ℝ} (hw:C*logPeriod v.p≤w)
  (ha:0≤a) (hac:a≤C) (hd:D≤eta v I k*(C-a)):
  cell T v I w D k a≤toDual ((A.shiftAt F (.finite v) D).spec (T.K w I C)):=by
 have hp:=logPeriod_pos v.p
 let J:=I.shift (F.jump v k)
 have e:J.shift (F.jump v (-k))=I:=by simp [J]
 have lo:J.x≤I.x:= add_le_of_nonpos_right (show (F.jump v k).t≤0 from

   mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) hp.le)
 have he:exp J.x*logPeriod v.p=eta v I k:=by
  simp [J,eta,exp_add,TimeType.R]
 change (A.shiftAt F (.finite v) D).spec (T.K w I C) ≤
  (A.shiftAt F (.finite v) D).spec (T.K w J a)
 rw [← e]
 refine T.K_cross J hu _ ha hac hw (Shift.monotone _ ?_)
 rwa [e,min_eq_left (exp_le_exp.mpr lo),he]
variable [Fintype ι]
private lemma headroom:
  ∃ D C:ℝ,0≤D∧0≤C ∧ ∀ (I:Stripe F),
   I.band⊆Ico S.x (S.x+logPeriod v.p) →
   ∀ (a:S.Index → ℝ),(∀ j, ∃ z,a j≤S.f j z) →
    (∑ j,eta v I (S.k j)*a j≤D) ∧
    (∑ j,a j≤C) ∧
    (∀ j,a j≤C∧D≤eta v I (S.k j)*(C-a j)):=by
 choose h hh using fun j => (S.f j).bounded
 let r j:=(F.jump v (S.k j)).R
 have rp j:0<r j:=exp_pos _
 have hp:=logPeriod_pos v.p
 let hi j:=exp (S.x+logPeriod v.p)*r j*logPeriod v.p
 let lo j:=exp S.x*r j*logPeriod v.p
 have pos j:0<lo j:=by have:=rp j; unfold lo; positivity
 have nn j:0≤h j:=(abs_nonneg _).trans (hh j 1)
 let D := ∑ j,hi j*h j
 have hD:0≤D:=Finset.sum_nonneg fun j _ =>
  mul_nonneg (by have:=rp j; unfold hi; positivity) (nn j)
 let gap j:=D/lo j
 have gn j:0≤gap j:=div_nonneg hD (pos j).le
 let C := ∑ j,(h j+gap j)
 have pay j:0≤h j+gap j:=add_nonneg (nn j) (gn j)
 refine ⟨D,C,hD,Finset.sum_nonneg fun _ _ => pay _, ?_⟩
 intro I band a ha
 obtain ⟨l,u⟩:=band (left_mem_Ico.mpr I.xy)
 have al j:a j≤h j:=by
  obtain ⟨z,hz⟩:=ha j
  exact hz.trans ((le_abs_self _).trans (hh j z))
 have high j:eta v I (S.k j)≤hi j:=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr u.le) (rp j).le) hp.le
 have low j:lo j≤eta v I (S.k j):=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr l) (rp j).le) hp.le
 refine ⟨Finset.sum_le_sum ?_,Finset.sum_le_sum ?_, ?_⟩
 · exact fun j _ => (mul_le_mul_of_nonneg_left (al j)
    ((pos j).le.trans (low j))).trans (mul_le_mul_of_nonneg_right (high j) (nn j))
 · exact fun j _ => (al j).trans (le_add_of_nonneg_right (gn j))
 · intro j
   have hC:h j+gap j≤C:=Finset.single_le_sum (fun i _ => pay i) (Finset.mem_univ j)
   have gap_room:gap j≤C-a j:=by linarith only [hC,al j]
   refine ⟨sub_nonneg.mp ((gn j).trans gap_room),
    ((div_le_iff₀' (pos j)).mp gap_room).trans ?_⟩
   exact mul_le_mul_of_nonneg_right (low j) ((gn j).trans gap_room)
def stepBounty (q:S.Index → Step F m):ℝ:=
 F.mass (.finite v)*logPeriod v.p*(∑ i, ∑ j,
  if S.k i<S.k j then (lift v^S.k i).R*((q i).pair (q j)).lower else 0)
private lemma stepBounty_eq (q:S.Index → Step F m) {s:Finset (Index F)}
  (h : ∀ j,(q j).supp⊆s):
  stepBounty S q = ∑ b∈s,bounty v (m.stripe b) S.k (fun j => (q j).h b):=by
 unfold stepBounty bounty
 simp only [Finset.mul_sum]
 rw [Finset.sum_comm (s:=s)]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Finset.sum_comm (s:=s)]
 refine Finset.sum_congr rfl fun j _ => ?_
 by_cases lt:S.k i<S.k j
 · have hz:(lift v^S.k i).R=(F.jump v (S.k i)).R:=by rw [← lift_pow]; rfl
   simp only [ite_eq_left lt,(q i).pair_lower _ (h i),Finset.mul_sum,eta,hz]
   exact Finset.sum_congr rfl fun _ _ => by ring
 · simp [lt]
lemma step_bound
  (sp:Spaced p (logPeriod v.p) t) (hu:F.Unram v.p):
  ∃ D:ℝ,0≤D ∧ ∀ᶠ w in atTop,
   (∀ i,Rational (T.kernel w (p i))) →
   ∀ {m:Mesh} (q:S.Index → Step F m),
   (∀ j,(q j).prof≤S.f j) →
   let d:=A.shiftAt F (.finite v) D
   let y i:=toDual (d.spec (T.kernel w (p i)))
   stepBounty S q ≤ saving y ∧
   ∀ r,Clear (logPeriod v.p) t r →
    ∑ i ∈ r, ∑ k, (q (i,k)).prof.mu * d.cost ≤ size (r.sup y) := by
 classical
 obtain ⟨D,C,hD,hC,cap⟩:=headroom S
 refine ⟨D,hD,?_⟩
 filter_upwards [eventually_ge_atTop (C*logPeriod v.p)] with w hw
 intro rat m q le d y
 have hp:=logPeriod_pos v.p
 let s:=Finset.univ.biUnion (fun j => (q j).supp)
 have incl j:(q j).supp⊆s:=fun _ hb =>
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hb⟩
 have fit b (hb:b∈s):(m.stripe b).band⊆Ico S.x (S.x+logPeriod v.p):=by
  obtain ⟨_,_,hq⟩:=Finset.mem_biUnion.mp hb
  exact band S q le hq
 let a b j:=(q j).h b
 have ha b j:0≤a b j:=(q j).nn _
 have hk j:S.k j≤0:=S.le _
 have point b j : ∃ z,a b j≤S.f j z:=by
  obtain ⟨u,hu⟩:=(m.stripe b).nonempty_set
  exact ⟨_,((q j).prof_on hu).symm.trans_le (le j u)⟩
 have room b hb:=cap _ (fit b hb) _ (point b)
 let x (b:Index F):=toDual (d.spec (T.K w (m.stripe b) C))
 let c b j:=cell T v (m.stripe b) w D (S.k j) (a b j)
 have hx:s.SupIndep x:=
  T.periodPack hu (A.shiftAt_le_shiftP F v _) hC hw s _ _ fit
   (fun _ _ _ _ => apart m _ _)
 have toX b (hb:b∈s) j:c b j≤x b:=
  into_box T hu (hk j) hw (ha ..)
   (room b hb |>.2.2 j).1 (room b hb |>.2.2 j).2
 have toY b (_:b∈s) j:c b j≤y j.1:=by
  refine d.spec_mono (rat _) (T.K_rat _ _ (ha b j)) ?_
  rw [← T.kernel_packet _ _ (ha b j)]
  refine T.kernel_antitone _ (Stripe.packet_nonneg _ (ha b j)) ?_
  rw [← lift_pow, ← Stripe.right_packet]
  refine le_trans ?_ (S.le_right j.1 j.2)
  exact (Profile.right_le_right ..).mpr (((q j).packet_le b).trans (le j))
 have pos b j (hc:c b j≠⊥):0<a b j:=by
  refine (ha b j).lt_of_ne fun h => hc ?_
  simp [c,cell, ← h]
 have one i:Clear (logPeriod v.p) t {i}:=by
  simpa [Clear] using sp.free i
 obtain ⟨save,sz⟩:=row_bound s hx toX toY _ one
  (fun _ fr b _ i j hi hj ci cj =>
   thin S q le sp fr b i j hi hj (pos _ _ ci) (pos _ _ cj))
 constructor
 · rw [stepBounty_eq _ _ incl]
   refine le_trans (Finset.sum_le_sum fun b hb => ?_) save
   exact row_area T _ _ _ _ hu hk (ha b)
    ((mul_le_mul_of_nonneg_right (room b hb).2.1 hp.le).trans hw)
    (room b hb).1
 · have len b (hb:b∈s) j:size (c b j)=(q j).h b*(m.stripe b).κ*d.cost:=by
    have act:a b j*logPeriod v.p≤w:=
     (mul_le_mul_of_nonneg_right (room b hb |>.2.2 j).1 hp.le).trans hw
    unfold c cell
    rw [size_toDual, ← colen_eq,T.K_spec_colen_of_active _ _ (ha b j) act,Stripe.shift_κ]
   intro r fr
   refine le_trans (le_of_eq ?_) (sz r fr)
   refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
   rw [Step.mu_summation _ (incl _),Finset.sum_mul]
   exact Finset.sum_congr rfl fun _ hb => (len _ hb _).symm
end BSD.P2.Tape.Pack
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual Filter Topology MeasureTheory
namespace BSD.P2.Tape.Pack
open SharedCat H Film
variable {ι:Type} [Fintype ι] {F:Level} {A:Arith}
def bill (v:FPlace F) (g:Profile):ℝ:=
 F.mass (.finite v)*logPeriod v.p * ∑' j,overlap (lift v) j g g
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
 {p:ι → Profile} {v:FPlace F} {t:ι → Set ℝ}
lemma sector (hp : ∀ i,(p i).Phase F)
  (sp:Spaced p (logPeriod v.p) t) (hu:F.Unram v.p):
  ∃ D:ℝ,0≤D ∧ ∀ᶠ w in atTop,
   (∀ i,Rational (T.kernel w (p i))) →
   let d:=A.shiftAt F (.finite v) D
   let y i:=toDual (d.spec (T.kernel w (p i)))
   bill v (∑ i, p i) ≤ saving y ∧
   ∀ r,Clear (logPeriod v.p) t r →
    ∑ i ∈ r, (p i).mu * d.cost ≤ size (r.sup y) := by
 have pos:0<(lift v).t:=by rw [lift_t]; exact logPeriod_pos _
 obtain ⟨S⟩:=sheets _ pos hp
 choose g gl gF gle ge using fun j => (S.phase j).exists_lower
 let q n j:=(gl j).toBasic.inner F (Mesh.test n)
 have le n j:(q n j).prof≤S.f j:=
  ((gl j).toBasic.inner_le _ _).trans (gle j)
 have rise j:(g j).Rises (fun n => (q n j).prof):=
  (gl j).rises_inner (gF j) Mesh.tendsto_test
 have pair i j:
   Tendsto (fun n => ((q n i).pair (q n j)).lower)
    atTop (𝓝 ((S.f i).pair (S.f j)).nu):=by
  have eq:((g i).pair (g j)).nu=((S.f i).pair (S.f j)).nu:=
   Edges.nu_congr ((ge i).mul (ge j))
  rw [← eq]
  refine Step.tendsto_lower Mesh.tendsto_test _ ?_
  simp_rw [Step.pair_prof]
  exact ((rise i).pair (rise j)).nu
 obtain ⟨D,hD,h⟩:=step_bound S T sp hu
 refine ⟨D,hD,?_⟩
 filter_upwards [h] with w hw
 intro rat d y
 constructor
 · refine le_of_tendsto (x:=atTop) ?_ (Eventually.of_forall (fun n => (hw rat _ (le n)).1))
   rw [bill,(S.score pos).tsum_eq]
   refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ?_)
   by_cases lt:S.k i<S.k j
   · simpa only [ite_eq_left lt] using (pair i j).const_mul ((lift v^S.k i).R)
   · simp [lt]
 · intro r fr
   refine le_of_tendsto (x:=atTop) ?_ (Eventually.of_forall (fun n => (hw rat _ (le n)).2 r fr))
   refine tendsto_finsetSum _ fun i _ => ?_
   rw [S.mu,Finset.sum_mul]
   refine tendsto_finsetSum _ fun k _ => ?_
   rw [← Edges.mu_congr (ge _)]
   exact (rise _).mu.mul_const _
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
open SharedCat H Common
variable {F:Level} {l:Nat.Primes}
section Arithmetic
open Real
lemma aboveData (v:AbovePrime F l):v.1.p=l:=
 v.1.below_rat.symm.trans v.2
private lemma point (h:F.Unram l) (v:AbovePrime F l) (n:ℤ):
  v.1.frobDist ℚ n=Law.point (v.1.frobOver ℚ ^ n):=by
 classical
 have hbot:v.1.inertiaOver ℚ=⊥:=by
  rw [← Subgroup.card_eq_one,FPlace.card_inertiaOver, ← Level.unram_iff_ramificationIdx]
  rwa [aboveData]
 rw [FPlace.frobDist,hbot]
 apply Law.ext; intro g
 simp [Law.coset_apply,Law.point_apply,inv_mul_eq_one]
 simp [eq_comm]
private lemma mass_v (v:AbovePrime F l):
  F.mass (.finite v.1)=(Nat.card (AbovePrime F l):ℝ)⁻¹:=by
 have h:(Place.finite v.1).below ℚ=Place.finite (ratPlace l):=
  congrArg Place.finite v.2
 rw [Level.mass_eq_card,h]
 rw [← Nat.card_congr (Place.finiteFiberEquiv F (ratPlace l))]
private lemma term (hu:F.Unram l) {g:Profile} (hg:g.Phase F) (j:ℕ+):
  primeBand F l j g g =
   ∑ v:AbovePrime F l,F.mass (.finite v.1)*logPeriod v.1.p *
    overlap (lift v.1) j g g:=by
 rw [primeBand,expect_frobLaw,smul_eq_mul, ← mul_assoc,Finset.mul_sum]
 refine Finset.sum_congr rfl fun v _ => ?_
 have hj:F.jump v.1 j=(⟨(j:ℕ)*log l,v.1.frobOver ℚ ^ (j:ℤ)⟩:F.Time):=
  TimeType.ext (by simp [aboveData,logPeriod]) rfl
 have hl:=hg.level.pair (hg.level.right (lift v.1^(j:ℤ))⁻¹)
 rw [point hu,Law.expect_point,aboveData,mass_v,mul_comm (log _),overlap,hl.nu_eq]
 refine congrArg₂ _ rfl (MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_))
 change x.R*_*_=x.R*(g.down F x*(g.right _).down F x)
 rw [hg.level.down_right,map_inv,lift_pow,inv_inv,hj,mul_assoc]
private lemma sum_overlap {g:Profile} (hg:g.Phase F) (v:FPlace F):
  Summable (fun j => overlap (lift v) j g g):=by
 have pos:0<(lift v).t:=by rw [lift_t]; exact logPeriod_pos _
 obtain ⟨s⟩:=sheets (p:=fun _:Unit => g) _ pos (fun _ => hg)
 simpa using (s.score pos).summable
lemma sum_bill (hu:F.Unram l) {g:Profile} (hg:g.Phase F):
  primeSum F l Set.univ g g/2 = ∑ v:AbovePrime F l,bill v.1 g:=by
 rw [primeSum_univ]
 simp_rw [← two_mul]
 rw [tsum_mul_left,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)]
 simp_rw [term hu hg]
 apply HasSum.tsum_eq
 exact hasSum_sum fun v _ => (sum_overlap hg v.1).hasSum.mul_left _
end Arithmetic
variable {A:Arith}
def Claims (A:Arith) [Shifts A] (F:Level) (l:Nat.Primes)
  (f:Depth A → ℝ) (r:ℝ):Prop:=
 ∃ D:AbovePrime F l → ℝ,r ≤ ∑ v,f (A.shiftAt F (.finite v.1) (D v))
lemma Claims.mono [Shifts A] {f:Depth A → ℝ} {r s:ℝ}
  (h:Claims A F l f r) (hs:s≤r):Claims A F l f s:=
 let ⟨D,hD⟩:=h; ⟨D,hs.trans hD⟩
def Budget (f:Depth A → ℝ) (r:ℝ):Prop:=
 ∀ {ι:Type} [Fintype ι] (d:ι → Depth A),
  Pairwise (fun i j => (d i).Coprm (d j)) → ∑ i,f (d i)≤r
lemma sumClaims [Shifts A]
  {P:Set Nat.Primes} (f:ℝ → Depth A → ℝ) {r:ℝ} {g:P → ℝ}
  (budget : ∀ᶠ w in atTop,Budget (f w) r)
  (claims : ∀ l:P, ∀ᶠ w in atTop,Claims A F l (f w) (g l)):
  (∑' l,g l)≤r:=by
 suffices h : ∀ s:Finset P, ∑ l∈s,g l≤r by
  by_cases h':Summable g
  · exact h'.tsum_le_of_sum_le h
  · simpa [tsum_eq_zero_of_not_summable h'] using h ∅
 intro s
 obtain ⟨w,hb,hc⟩:=(budget.and (eventually_all.mpr (fun l:s => claims l.1))).exists
 choose D hD using hc
 let ι:=Σ l:s,AbovePrime F l.1
 let v (i:ι):=i.2.1
 have inj:Function.Injective v:=by
  rintro ⟨l,x⟩ ⟨l',y⟩ h
  change x.1=y.1 at h
  have:l=l':=Subtype.ext (Subtype.ext ((aboveData x).symm.trans (h.symm ▸ aboveData y)))
  subst l'
  cases Subtype.ext h; rfl
 let d (i:ι):=A.shiftAt F (.finite (v i)) (D i.1 i.2)
 refine le_trans ?_ (hb d (fun _ _ ne => A.shiftAt_finite_coprm F (inj.ne ne) _ _))
 rw [Fintype.sum_sigma, ← Finset.sum_attach]
 exact Finset.sum_le_sum fun i _ => hD i
abbrev Retained (F:Level):={l | F.Unram l}
def Agreement (T:Tape A) (F:Level) (E:Profile → ℝ):Prop:=
 ∀ {p:Profile},p.Phase F → T.AffineSlot p (E p)
def atom (T:Tape A) (w:ℝ) (d:Depth A) (p:Profile):=
 toDual (d.spec (T.kernel w p))
namespace Agreement
variable {T:Tape A} {E:Profile → ℝ} (h:Agreement T F E)
include h
variable [Shifts A] [T.Good]
lemma atom_mono {p q:Profile} (hp:p.Phase F) (hq:q.Phase F) (le:p≤q) (w d):
  atom T w d p≤atom T w d q:=
 d.spec_mono ((h hq).rational _) ((h hp).rational _) (T.kernel_antitone _ hp.nonneg le)
lemma size_atom {p:Profile} (hp:p.Phase F)
  {w:ℝ} (hw:p.mu≤w) (d:Depth A):
  size (atom T w d p)=p.mu*d.cost:=by
 rw [atom,size_toDual,← colen_eq,d.colen_spec ((h hp).rational _),
  T.size_kernel _ hp.nonneg,posPart_of_nonneg (sub_nonneg.mpr hw),T.mass_obj,
  posPart_of_nonneg (hp.mu_nonneg.trans hw),sub_sub_cancel]
lemma book [H.Good A]
  {ι:Type} [Fintype ι] {p:ι → Profile} {t:ι → Set ℝ}
  (hp : ∀ i,(p i).Phase F)
  (hu:F.Unram l) (sp:Spaced p (logPeriod l) t):
  ∃ D:AbovePrime F l → ℝ, ∀ᶠ w in atTop,
   let g := ∑ i,p i
   let atV:=fun v:AbovePrime F l =>
    atom T w (A.shiftAt F (.finite v.1) (D v))
   primeSum F l Set.univ g g/2 ≤ ∑ v,saving (fun i => atV v (p i)) ∧
    ∀ v r,Clear (logPeriod l) t r →
     atV v (∑ i∈r,p i)=r.sup (fun i => atV v (p i)):=by
 choose D _ hD using (fun v:AbovePrime F l =>
  sector T (v:=v.1) hp (by rwa [aboveData]) (by rwa [aboveData]))
 refine ⟨D,?_⟩
 filter_upwards [eventually_all.mpr hD,eventually_all.mpr
  (fun r:Finset ι => eventually_ge_atTop (∑ i∈r,p i).mu)] with w hh hw
 have hh v:=hh v (fun i => (h (hp i)).rational _)
 intro g atV
 constructor
 · rw [sum_bill hu (show g.Phase F from .sum fun i _ => hp i)]
   exact Finset.sum_le_sum (fun v _ => (hh v).1)
 · intro v r hc
   have hr:(∑ i∈r,p i).Phase F := .sum fun i _ => hp i
   have le:r.sup (fun i => atV v (p i))≤atV v (∑ i∈r,p i):=
    Finset.sup_le fun i hi => h.atom_mono (hp i) hr
     (Finset.single_le_sum (fun j _ => (hp j).nonneg) hi) _ _
   symm
   refine eq_of_le_of_size_eq le (le_antisymm (size_mono le) ?_)
   unfold atV
   rw [h.size_atom hr (hw r),Profile.mu_sum,Finset.sum_mul]
   exact (hh v).2 r (by rwa [aboveData])
end Agreement
lemma score_add {p q:Profile} (hp:p.Phase F) (hq:q.Phase F)
  (l:Nat.Primes):
  primeSum F l Set.univ (p+q) (p+q)/2 =
  primeSum F l Set.univ p p/2+primeSum F l Set.univ p q +
   primeSum F l Set.univ q q/2:=by
 have e:=fun {r:Profile} (hr:r.Phase F) =>
  primeSum_add_left F l Set.univ hp.compact hq.compact hr.compact
 rw [e (hp.add hq),primeSum_comm F l _ p (p+q),primeSum_comm F l _ q (p+q),
  e hp,e hq,primeSum_comm F l _ q p]
 ring
end BSD.P2.Tape.Pack
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
open Polynomial NumberField IntermediateField
def Splits (F:Level) (p:FPlace ℚ):Prop:=
 ∀ w:Place F,w.below ℚ = .finite p → ∀ g:F.G,g•w=w → g=1
private structure Form (c:ℕ) where
 F:Level
 two:F.degree=2
 x:𝓞 F
 eq:x^2-x+c=0
 gen : ∀ g:F.G,g•x=x → g=1
private lemma formMonic (R:Type*) [CommRing R] [Nontrivial R] (c:ℕ):
  (X^2-X+(c:R[X])).Monic:=by
 monicity!
private lemma form {c:ℕ} (hc:0<c):Nonempty (Form c):=by
 let P:ℚ[X]:=X^2-X+(c:ℚ[X])
 have m:=formMonic ℚ c
 have d:P.natDegree=2:=by unfold P; compute_degree!
 have irr:Irreducible P:=by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [d])
  intro r hr
  simp [P,IsRoot] at hr
  nlinarith [sq_nonneg (r-1/2),show (1:ℚ)≤c by exact_mod_cast hc]
 obtain ⟨z,hz⟩:=IsAlgClosed.exists_aeval_eq_zero Qbar P (by
  rw [degree_eq_natDegree m.ne_zero,d]; norm_num)
 have int:IsIntegral ℚ z:=⟨P,m,hz⟩
 let K:=ℚ⟮z⟯
 have fd:Module.finrank ℚ K=2:=by
  rw [adjoin.finrank int, ← minpoly.eq_of_irreducible_of_monic irr hz m,d]
 let y:K:=⟨z,mem_adjoin_simple_self ℚ z⟩
 have eq:y^2-y+c=0:=by
  apply K.val.injective
  simpa [P,y] using hz
 have tc:IsTotallyComplex K:=by
  constructor
  intro v
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  let f:=InfinitePlace.embedding_of_isReal hv
  have e:=congrArg f eq
  rw [map_add,map_sub,map_pow,map_natCast,map_zero] at e
  nlinarith [sq_nonneg (f y-1/2),show (1:ℝ)≤c by exact_mod_cast hc]
 have:Algebra.IsQuadraticExtension ℚ K:=⟨fd⟩
 have:IsGalois ℚ K:={}
 let F:Level:=⟨{ toIntermediateField:=K,isGalois:=this },tc⟩
 have yi:IsIntegral ℤ y:=
  ⟨_,formMonic ℤ c,by simpa using eq⟩
 let x:𝓞 F:=⟨y,yi⟩
 refine ⟨F,fd,x,Subtype.ext eq, ?_⟩
 intro g hg
 have e:g.toAlgHom=AlgHom.id ℚ _:=by
  apply adjoin_algHom_ext ℚ
  rintro _ rfl
  exact congrArg (fun x:𝓞 F => (x:F)) hg
 exact AlgEquiv.ext (fun a => by exact (DFunLike.congr_fun e a:g.toAlgHom a=_))
namespace Form
variable {c:ℕ} (T:Form c)
private lemma other {g:T.F.G} (ne:g≠1):g•T.x=1-T.x:=by
 have eq:=congrArg (MulSemiringAction.toRingHom _ _ g) T.eq
 have swapped:(g•T.x)^2-g•T.x+c=0:=by
  rw [map_add,map_sub,map_pow,map_natCast,map_zero] at eq
  exact eq
 have prod:(g•T.x-T.x)*(g•T.x-(1-T.x))=0:=by
  linear_combination swapped-T.eq
 exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
  (fun e => ne (T.gen g (sub_eq_zero.mp e))))
private lemma split (p:FPlace ℚ) (dvd:(p.p:ℕ)∣c):Splits T.F p:=by
 rintro (v | _) e g hg
 swap; · cases e
 replace e:=Place.finite.inj e
 have pv:v.p=p.p:=by rw [← e,v.p_below ℚ]
 have h:g•v.asIdeal=v.asIdeal:=
  FPlace.mem_decompOver.mpr (Place.finite.inj hg)
 by_contra ne
 have xy:T.x*(1-T.x)=c:=by linear_combination-T.eq
 have mem:T.x*(1-T.x)∈v.asIdeal:=by rwa [xy,v.natCast_mem,pv]
 have prime:v.asIdeal.IsPrime:=inferInstance
 have move {x} (hx:x∈v.asIdeal):g•x∈v.asIdeal:=by
  rw [← h]
  exact Ideal.smul_mem_pointwise_smul _ _ _ hx
 apply prime.ne_top
 rw [Ideal.eq_top_iff_one, ← sub_add_cancel (1:𝓞 T.F) T.x]
 rcases prime.mem_or_mem mem with m|m
 · exact v.asIdeal.add_mem (T.other ne ▸ move m) m
 · refine v.asIdeal.add_mem m ?_
   simpa [smul_sub,T.other ne] using move m
private lemma inertAt (v:FPlace T.F)
  (no : ∀ a:ZMod v.p,a-a^2≠c):inert v:=by
 let k:=𝓞 T.F ⧸ v.asIdeal
 let:Field k:=Ideal.Quotient.field _
 let f:𝓞 T.F →+* k:=Ideal.Quotient.mk _
 have:CharP k v.p:=⟨fun n => by
  rw [← map_natCast f]
  exact Ideal.Quotient.eq_zero_iff_mem.trans (v.natCast_mem _)⟩
 have:Fact (Nat.Prime v.p):=⟨v.p.2⟩
 let z:ZMod v.p →+* k:=ZMod.castHom dvd_rfl k
 have ne:(f T.x)^(v.p:ℕ)≠f T.x:=by
  intro eq
  have m:f T.x∈z.fieldRange:=
   SetLike.le_def.mp bot_le ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr eq)
  obtain ⟨a,ha⟩:=m
  apply no a
  apply z.injective
  rw [map_sub,map_pow,ha,map_natCast]
  have b:=congrArg f T.eq
  rw [map_add,map_sub,map_pow,map_natCast,map_zero] at b
  linear_combination -b
 have e:f (v.frobOver ℚ•T.x)=(f T.x)^(v.p:ℕ):=by
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  simpa [v.below_rat] using! v.frobOver_pow ℚ 1 T.x
 have fn:v.frobOver ℚ≠1:=by
  intro h
  rw [h,one_smul] at e
  exact ne e.symm
 refine ⟨le_bot_iff.mp ?_,fn⟩
 intro g hg
 rw [Subgroup.mem_bot]
 by_contra gn
 apply ne
 rw [← e,T.other fn, ← T.other gn]
 exact Ideal.Quotient.eq.mpr (hg T.x)
end Form
private lemma coefficient (p q:FPlace ℚ) (ne:p≠q):
  ∃ c:ℕ,0<c∧(p.p:ℕ)∣c ∧ ∀ a:ZMod q.p,a-a^2≠c:=by
 have:Fact (Nat.Prime q.p):=⟨q.p.2⟩
 obtain ⟨d,no⟩ : ∃ d, ∀ a:ZMod q.p,a-a^2≠d:=by
  by_contra! h
  have inj:Function.Injective fun a:ZMod q.p => a-a^2:=Finite.injective_iff_surjective.mpr h
  exact zero_ne_one (inj (by simp))
 have nz:((p.p:ℕ):ZMod q.p)≠0:=by
  intro eq
  have dvd:=(ZMod.natCast_eq_zero_iff ..).mp eq
  have qp:q.p=p.p:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.p.2 p.p.2).mp dvd)
  apply ne
  rw [← p.below_self, ← q.below_self,FPlace.below_rat,FPlace.below_rat,qp]
 let r:=d/p.p
 use p.p*(r.val+q.p),Nat.mul_pos p.p.2.pos (Nat.add_pos_right _ q.p.2.pos),dvd_mul_right ..
 simpa [r,mul_div_cancel₀ d nz] using no
lemma split_test (p:FPlace ℚ) (u:Place ℚ) (ne:Place.finite p≠u):
  ∃ (F:Level) (w:Place F),Glass w∧w.below ℚ=u∧Splits F p:=by
 cases u with
 | finite q =>
   obtain ⟨c,hc,dvd,no⟩:=coefficient p q (ne∘congrArg Place.finite)
   obtain ⟨T⟩:=form hc
   obtain ⟨v,hv⟩:=FPlace.below_surjective ℚ T.F q
   have pv:v.p=q.p:=by rw [← hv,v.p_below ℚ]
   exact ⟨T.F,.finite v,.prime v T.two (T.inertAt v (by rwa [pv])),congrArg _ hv,T.split p dvd⟩
 | infinite r =>
   obtain ⟨T⟩:=form p.p.2.pos
   obtain ⟨v,hv⟩:=IPlace.below_surjective ℚ T.F r
   exact ⟨T.F,.infinite v,.arch v T.two,congrArg _ hv,T.split p dvd_rfl⟩
lemma some_test (u:Place ℚ):
  ∃ (F:Level) (w:Place F),Glass w∧w.below ℚ=u:=by
 obtain ⟨p,ne⟩ : ∃ p,Place.finite p≠u:=by
  cases u with
  | finite q =>
    obtain ⟨p,h⟩:=exists_ne q
    exact ⟨p,h∘Place.finite.inj⟩
  | infinite _ => exact ⟨Classical.ofNonempty,by simp⟩
 obtain ⟨F,w,g,h,-⟩:=split_test p u ne
 exact ⟨F,w,g,h⟩
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
def beat (w:FPlace F) (n:ℕ):=tick (w.below ℚ) n
lemma beat_eq (w:FPlace F) (n):beat w n=n*Real.log w.p:=by
 simp [beat,tick]
lemma beat_pos (w:FPlace F) {n} (hn:0<n):0<beat w n:=tick_pos _ hn
lemma beat_mem (w:FPlace F) {n} (hn:0<n):
  beat w n∈window ((Place.finite w).below ℚ):=mem_bells _ hn
lemma box_gamma (w:FPlace F) {n} (hn:0<n):
  gamma F (.finite w) (box F {beat w n})=ENNReal.ofReal (Real.log w.p):=by
 simpa [box,beat_eq] using gamma_finite_time_singleton_pos w (Int.natCast_pos.mpr hn)
variable {w:FPlace F}
variable {n:ℕ}
lemma box_comp (S:C.Scene ω) {t u:ℝ} (ht:0<t) (hu:0<u):
  min (C.xi F ω (box F {t})) (C.xi F ω (box F {u}))≤C.xi F ω (box F {t+u}):=by
 have eq:box F {t}*box F {u}⊆box F {t+u}:=by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change x.t+y.t=t+u
  exact congrArg₂ (· + ·) (show x.t=t from hx) (show y.t=u from hy)
 have i:Good (box F {t}):=box_good isCompact_singleton ht.ne
 have j:Good (box F {u}):=box_good isCompact_singleton hu.ne
 have dis:Disjoint (box F {t}) (box F {t}*box F {u}):=by
  apply disjoint_left.mpr
  intro x hx hy
  exact (lt_add_of_pos_right t hu).ne ((show x.t=t from hx).symm.trans (eq hy))
 have k:=(box_good isCompact_singleton (add_pos ht hu).ne).mono (i.1.mul j.1) eq
 have h:=S.composes F _ _ 1 i j k dis one_pos (fun x hx =>
  Real.one_le_exp ((show x.t=t from hx).symm ▸ ht.le))
 rw [ENNReal.ofReal_one,one_mul] at h
 exact h.trans (measure_mono eq)
lemma grow (S:C.Scene ω) (hn:0<n):
  C.xi F ω (box F {beat w 1})≤C.xi F ω (box F {beat w n}):=by
 induction n,hn using Nat.le_induction with
 | base => exact le_rfl
 | succ n hn ih =>
   rw [show beat w (n+1)=beat w n+beat w 1 by simp [beat_eq,add_mul]]
   exact (le_min ih le_rfl).trans (box_comp S (beat_pos w hn) (beat_pos w one_pos))
namespace Glass
variable (g:Glass (.finite w))
include g
lemma beat_paid (hn:0<n):
  Paid C.P (fun ω => C.xi F ω (box F {beat w n})) (ENNReal.ofReal (Real.log w.p)):=by
 rw [← box_gamma w hn, ← g.total.apply (box_mono (singleton_subset_iff.mpr (beat_mem w hn)))]
 exact C.paid_xi (box_meas (measurableSet_singleton _))
lemma coefficient (h:C.Law):
  ∃ c,UnitPaid C.P c ∧ ∀ n:ℕ,0<n →
   ∀ᵐ ω ∂C.P,C.xi F ω (box F {beat w n}) =
    ENNReal.ofReal (c ω)*ENNReal.ofReal (Real.log w.p):=by
 let I:=box F {beat w 1}
 let b:=ENNReal.ofReal (Real.log w.p)
 have bp:b≠0:=(ENNReal.ofReal_pos.mpr (log_pos w)).ne'
 have bf:b ≠ ∞ := ENNReal.ofReal_ne_top
 have i:Good I:=box_good isCompact_singleton (beat_pos w one_pos).ne
 let c ω:=(C.xi F ω I*b⁻¹).toReal
 have eq ω:ENNReal.ofReal (c ω)=C.xi F ω I*b⁻¹:=
  ENNReal.ofReal_toReal (ENNReal.mul_ne_top (C.xi_finite ω i).ne (ENNReal.inv_ne_top.mpr bp))
 have paid:Paid C.P (fun ω => C.xi F ω I) b:=g.beat_paid one_pos
 refine ⟨c,⟨fun _ => ENNReal.toReal_nonneg,
  (((C.xi F).measurable_coe i.1.measurableSet).mul_const _).ennreal_toReal, ?_⟩,
  fun n hn => ?_⟩
 · simp_rw [eq]
   simpa only [ENNReal.mul_inv_cancel bp bf] using paid.mul b⁻¹
 · filter_upwards [paid.saturate (g.beat_paid hn) bf (h.scene.mono fun _ S => grow S hn)]
    with ω e
   rw [eq,mul_assoc,ENNReal.inv_mul_cancel bp bf,mul_one]
   exact e.symm
omit g in
private lemma packed {μ:Measure F.Time} {I:Set F.Time} (x:F.Time) (i:MeasurableSet I)
  (null:μ (I \ {x})=0):
  μ.restrict I=μ I•Measure.dirac x:=by
 have h : ∀ᵐ y ∂μ.restrict I,y=x:=
  (ae_restrict_iff' i).mpr (by rw [ae_iff]; convert null using 1; congr 1; grind)
 calc
  _=(μ.restrict I).map (fun y => y):=Measure.map_id.symm
  _=(μ.restrict I).map (fun _ => x):=Measure.map_congr h
  _=_:=by rw [Measure.map_const,Measure.restrict_apply_univ]
lemma at_beat (hn:0<n):
  ∀ᵐ ω ∂C.P, ∀ r:ℝ≥0∞,
   C.xi F ω (box F {beat w n})=r*ENNReal.ofReal (Real.log w.p) →
   Agree (C.xi F ω) (r•gamma F (.finite w)) (box F {beat w n}):=by
 let I:=box F {beat w n}
 let x:=atom w n (w.frobOver ℚ ^ (n:ℤ))
 have i:MeasurableSet I:=box_meas (measurableSet_singleton _)
 have null:gamma F (.finite w) (I \ {x})=0:=by
  refine measure_mono_null ?_ (ae_iff.mp (ae_gamma_unram w (g.at_prime w rfl).1))
  rintro _ hy ⟨j,-,rfl⟩
  have e:(atom w j _).t=beat w n:=hy.1
  rw [atom_t,beat_eq,mul_left_inj' (log_pos w).ne'] at e
  have:j=n:=by exact_mod_cast e
  subst j
  exact hy.2 rfl
 have e:=g.total.apply (sdiff_subset (t:={x}) |>.trans
  (box_mono (singleton_subset_iff.mpr (beat_mem w hn))))
 have p:=C.paid_xi (i.diff (measurableSet_singleton x))
 filter_upwards [(lintegral_eq_zero_iff' p.meas).mp (p.mean.trans (e.trans null))]
  with ω hz r eq
 rw [Agree,packed x i hz,Measure.restrict_smul,packed x i null,smul_smul]
 congr 1
 exact eq.trans (congrArg (r * ·) (box_gamma w hn).symm)
lemma clears_finite (h:C.Law):C.Clears (.finite w):=by
 obtain ⟨c,hc,s⟩:=g.coefficient h
 use c,hc
 let N:={n:ℕ // 0<n}
 filter_upwards [ae_all_iff.mpr fun n:N => (g.at_beat n.2).and (s n n.2)]
  with ω hω
 apply (Agree.iUnion (fun n => (hω n).1 _ (hω n).2)).mono
 rintro x ⟨n,hn,t⟩
 exact mem_iUnion.mpr ⟨⟨n,hn⟩,t.symm⟩
lemma detect_finite:Detect (.finite w):=by
 refine ⟨{beat w 1},isCompact_singleton,singleton_subset_iff.mpr (beat_mem w one_pos),?_⟩
 rw [inter_comm, ← Measure.restrict_apply' (box_meas (measurableSet_singleton _))]
 have e:box F {beat w 1}={x:F.Time | x.t=Real.log w.p}:=by simp [box,beat_eq]
 rw [e,gamma_unram_log w (g.at_prime w rfl).1]
 simp [(g.at_prime w rfl).2,(ENNReal.ofReal_pos.mpr (log_pos w)).ne']
end Glass
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
open Sun
variable (w:IPlace F)
private def color:Bool → F.G
 | false => 1
 | true => w.conjOver ℚ
private def slice (i:Bool) (t:ℝ):F.Time:=⟨t,color w i⟩
private lemma embed (i):MeasurableEmbedding (slice w i):=
 (isClosedEmbedding_slice _).measurableEmbedding
private lemma good (i) {s} (hs:IsCompact s) (hne:0∉s):Good (slice w i '' s):=by
 apply (box_good hs hne).mono (hs.image (isClosedEmbedding_slice _).continuous)
 rintro _ ⟨t,ht,rfl⟩
 exact ht
private lemma mul_slice (i j) (t u:ℝ):
  slice w i t*slice w j u=slice w (i ^^ j) (t+u):=by
 refine TimeType.ext rfl ?_
 cases i <;> cases j <;> simp [slice,color,← sq,IPlace.conjOver_sq]
private lemma gamma_slice (i s):gamma F (.infinite w) (slice w i '' s)=ideal i s:=by
 rw [gamma_infinite_apply,ideal,withDensity_apply']
 have e (g:F.G):
   {t | (⟨t,g⟩:F.Time)∈slice w i '' s}={t | t∈s∧color w i=g}:=by
  ext; simp [slice]
 rw [e,e]
 cases i <;> simp [rate,color,conj_distinct,(conj_distinct w).symm]
private def bit (C:Casting) (ω:Sample) (i:Bool):Measure ℝ:=
 Measure.comap (slice w i) (C.xi F ω)
private lemma bit_apply (i s):bit w C ω i s=C.xi F ω (slice w i '' s):=
 (embed w i).comap_apply _ _
private lemma scaled {s} (hs:MeasurableSet s) (i c):
  Scaled s i (bit w C ω i) c ↔
  Agree (C.xi F ω) (ENNReal.ofReal c•gamma F (.infinite w)) (slice w i '' s):=by
 rw [Scaled,← Measure.restrict_smul,← Agree]
 constructor
 · intro h
   apply Agree.ext ((embed w i).measurableSet_image' hs)
   intro x _ sub
   obtain ⟨y,ys,rfl⟩:=subset_image_iff.mp sub
   rw [Measure.smul_apply,gamma_slice,← bit_apply]
   exact h.apply ys
 · intro h
   apply Agree.ext hs
   intro x _ sub
   rw [bit_apply,h.apply (image_mono sub),Measure.smul_apply,gamma_slice]
   rfl
private lemma comp_bit (S:C.Scene ω):Sun.Compose (bit w C ω):=by
 intro i j a b c d ab cd n m p dis
 rw [bit_apply,bit_apply,bit_apply]
 have e:(slice w i '' Icc a b)*(slice w j '' Icc c d) =
   slice w (i ^^ j) '' Icc (a+c) (b+d):=by
  rw [← Icc_add_Icc ab cd]
  symm
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,mul_slice ..⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,(mul_slice ..).symm⟩
 rw [← e]
 refine S.composes F _ _ _ (good w _ isCompact_Icc n) (good w _ isCompact_Icc m)
  (e.symm ▸ good w _ isCompact_Icc p) ?_ (Real.exp_pos _) ?_
 · rw [e]
   apply Set.disjoint_left.mpr
   rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
   have:y=x:=congrArg TimeType.t eq
   subst y
   exact Set.disjoint_left.mp dis hx hy
 · rintro _ ⟨x,hx,rfl⟩
   exact Real.exp_le_exp.mpr hx.1
private def morning (h:C.Law) (g:Glass (.infinite w)):Sun.Tint C.P where
 clean:=clean
 clean_meas:=clean_meas
 clean_pos:=sdiff_subset
 clean_full:=clean_full
 clean_near:=clean_near
 μ:=bit w C
 loc ω i:=by
  constructor
  · intro s hs n
    rw [bit_apply]
    exact C.xi_finite ω (good w _ hs n)
  · rw [bit_apply,image_singleton]
    by_cases e:slice w i 0=1
    · rw [e,C.xi_one]; simp
    exact C.xi_finite ω (Good.singleton e)
 meas i s hs:=by
  simp_rw [bit_apply]
  exact (C.xi F).measurable_coe ((embed w i).measurableSet_image' hs)
 finite i s hs n:=by
  have b:=good w i hs n
  simp_rw [bit_apply]
  rw [C.lintegral_xi _ b.1.measurableSet]
  exact (gammaTotal_lt_top F b.1 b.2).ne
 mean i s hs sub:=by
  simp_rw [bit_apply]
  rw [C.lintegral_xi _ ((embed w i).measurableSet_image' hs),g.total.apply,gamma_slice]
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx
 comp:=h.scene.mono fun _ S => comp_bit w S
 reflect:=by
  filter_upwards [h.scene] with ω S c
  rw [scaled w clean_meas,scaled w clean_meas.neg]
  intro e
  apply ((S.inverts F).flip (.gamma_smul _ _)
   ((embed w false).measurableSet_image' clean_meas) e).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,hx,TimeType.ext rfl (inv_one.symm)⟩
lemma Law.sun (h:C.Law) (g:Glass (.infinite w)):C.Clears (.infinite w):=by
 obtain ⟨c,hc,s⟩:=(morning w h g).colors
 use c,hc
 filter_upwards [s] with ω hω
 apply (Agree.iUnion (fun i => (scaled w clean_meas i _).mp (hω i))).mono
 intro x hx
 rcases g.pair (conj_distinct w) x.g with e|e
 · exact mem_iUnion.mpr ⟨false,x.t,hx,TimeType.ext rfl e.symm⟩
 · exact mem_iUnion.mpr ⟨true,x.t,hx,TimeType.ext rfl e.symm⟩
lemma detect_arch:Detect (.infinite w):=by
 obtain ⟨δ,pos,sub⟩:=clean_near
 obtain ⟨a,b,hab,ab⟩ : ∃ a b,a<b∧Icc a b⊆Ioo 0 δ:=
  ⟨δ/3,δ/2,by linarith,fun _ hx => by constructor <;> linarith [hx.1,hx.2]⟩
 use Icc a b,isCompact_Icc,ab.trans sub
 intro z
 have ze:ideal true (Icc a b)=0:=by
  rw [← gamma_slice w]
  refine measure_mono_null ?_ z
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hx,conj_distinct w⟩
 rw [ideal,rate,withDensity_apply _ measurableSet_Icc] at ze
 refine (pos_iff_ne_zero.mp ((setLIntegral_pos_iff
  continuous_conjDensity.measurable.ennreal_ofReal).mpr ?_)) ze
 rw [inter_eq_self_of_subset_right]
 · simpa
 · exact fun x _ => (ENNReal.ofReal_pos.mpr (conjDensity_pos x)).ne'
end CurveBSD.BSD.P2.Wild.Casting
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
open scoped NNReal
namespace BSD.H2
open Raw CAT
variable {P:Places} {G:Rig} {A B C D:G}
namespace HeightSystem
variable (S:HeightSystem P G) (s:SumFrame A B C)
def Toll (x:S.gen.pt C) (c:P → ℝ):Prop:=
 ∀ v,Tendsto (fun t => (S.solar C v).defect x (Raw.blk _ s 0 (shift t 0)))
  atTop (𝓝 (c v))
variable {S s} {x:S.gen.pt C} {c:P → ℝ}
lemma Toll.nonneg (H:S.Toll s x c) (v:P):0≤c v:=
 ge_of_tendsto (H v) (Eventually.of_forall fun _ => (S.solar C v).defect_nonneg ..)
private lemma Toll.bound (H:S.Toll s x c) (v:P):
  ∀ᶠ t in atTop,(S.solar C v).defect x (Raw.blk _ s 0 (shift t 0))≤c v+1:=
 ((tendsto_order.mp (H v)).2 _ (lt_add_one _)).mono fun _ h => h.le
private lemma render_free (s:SumFrame A B C) (x:S.gen.pt C) (v:P) (t:ℝ):
  (S.solar C v).defect (render s x) (Raw.blk _ s 0 (shift t 0))=0:=by
 simp [render,S.defect_blk]
lemma Toll.right (H:S.Toll s x c) (y:S.gen.pt D):
  S.Toll (s.right D) ((Device.ten _ x y)) c:=by
 intro v
 apply (H v).congr
 intro t
 have e:(Device.ten _ ((Raw.blk _ s 0 (shift t 0))) (0:S.gen.pt D))=(Raw.blk _ (s.right D) 0 (shift t 0)):=by
  rw [Raw.blk_ten,Raw.shift_ten,Raw.ten_zero_zero,Raw.ten_zero_zero]
 rw [← e,S.defect_ten,Solar.defect_zero_right,add_zero]
lemma Toll.limit (H:S.Toll s x c) (v:P)
  (u:S.gen.pt A) (w:S.gen.pt B):
  Tendsto (fun t => (S.solar C v).defect x (Raw.blk _ s u (shift t w)))
   atTop (𝓝 (share A B*(S.solar A v).defect ((Raw.proj _) s x) u +
    share B A*(S.solar B v).defect ((Raw.restr _) s x) w+c v)):=by
 have h:=(S.solar C v).defect_increment (separation s x) (H.bound v)
  (C₂:=0) (Eventually.of_forall fun t => (render_free s x v t).le)
  (Eventually.of_forall fun t => (flag_dist s u w t).le)
 rw [← zero_add (c v), ← add_assoc]
 apply ((h.const_add _).add (H v)).congr
 intro t
 rw [render_free,render,S.defect_blk,Solar.defect_shift_right]
 ring
lemma Toll.J_le (H:S.Toll s x c) (v:P)
  (u:(S.loc v).pt A) (w:(S.loc v).pt B):
  (S.solar C v).J x (Raw.blk _ s u w) ≤
   share A B*(S.solar A v).J ((Raw.proj _) s x) u +
   share B A*(S.solar B v).J ((Raw.restr _) s x) w+c v:=by
 have r (t:ℝ):S.solar C v (Raw.blk _ s 0 (shift t 0))=(Raw.blk _ s 0 (shift t 0)):=by simp
 have h:=(S.solar C v).increment (separation s x) (H.bound v)
  (C₂:=0) (Eventually.of_forall fun t => (render_free s x v t).le)
  (p:=fun t => (Raw.blk _ s u (shift t w)))
  (r:=dist (Raw.blk _ s u w) 0)
  (Eventually.of_forall fun t => by rw [r,flag_dist])
 rw [← zero_add (c v), ← add_assoc]
 apply ge_of_tendsto ((h.const_add _).add (H v))
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 have lo:=(S.solar C v).J_along (flag_ray s u w)
  (d:=(Raw.blk _ s 0 (shift 1 0))) (r:=dist (Raw.blk _ s u w) 0) (by
   filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
   rw [scale_flag _ _ ha,r,flag_dist]) x ht
 rw [shift_zero, ← pair_scale_right ht,scale_flag _ _ ht] at lo
 simp only [Solar.defect,r,render,J_blk,Solar.J_shift_right,Solar.J_zero]
 linarith only [lo]
lemma Toll.Q_limit (H:S.Toll s x c) (T:Finset P)
  (u:S.gen.pt A) (w:S.gen.pt B):
  Tendsto (fun t => S.Q T x (Raw.blk _ s u (shift t w)))
   atTop (𝓝 (share A B*S.Q T ((Raw.proj _) s x) u +
    share B A*S.Q T ((Raw.restr _) s x) w + ∑ v∈T,P.weight v*c v)):=by
 simp only [Q,Finset.mul_sum,← Finset.sum_add_distrib]
 apply tendsto_finsetSum
 intro v _
 convert (H.limit v u w).const_mul (P.weight v) using 2
 ring
lemma Toll.Jsum_le (H:S.Toll s x c) (T:Finset P)
  (u : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B):
  Jsum P.weight (S.solar C) T (fun v => (Raw.blk _ s (u v) (w v))) x ≤
   share A B*Jsum P.weight (S.solar A) T u ((Raw.proj _) s x) +
   share B A*Jsum P.weight (S.solar B) T w ((Raw.restr _) s x) +
   ∑ v∈T,P.weight v*c v:=by
 simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v _
 apply (mul_le_mul_of_nonneg_left (H.J_le ..) (P.pos v).le).trans
 exact le_of_eq (by ring)
lemma Toll.cost_grade (H:S.Toll s x c) (T:Finset P):
  shareN A B•S.cost ((Raw.proj _) s x)+shareN B A•S.cost ((Raw.restr _) s x) +
   ↑(∑ v∈T,P.weight v*c v)≤S.cost x:=by
 let fee := ∑ v∈T,P.weight v*c v
 refine Cost.upper fun d hd => ?_
 suffices shareN A B•S.cost ((Raw.proj _) s x)+shareN B A•S.cost ((Raw.restr _) s x) ≤
   ↑(d-fee) by
  apply (add_le_add this le_rfl).trans
  rw [← WithTop.coe_add,sub_add_cancel]
 refine Cost.lower_lin fun a b ha hb => ?_
 obtain ⟨U,hU,m,n,hm,hn⟩:=S.cost_pair ha hb T
 have hh:=le_of_tendsto (H.Q_limit U (m.eval S.gen) (n.eval S.gen)) (b:=d)
  (Eventually.of_forall fun t => by
   have h:=S.le_cost U x (.blk s m (.shift t n))
   rw [hd] at h
   exact WithTop.coe_le_coe.mp h)
 rw [WithTop.coe_le_coe,le_sub_iff_add_le,coe_shareN,coe_shareN]
 refine (add_le_add (add_le_add
  (mul_le_mul_of_nonneg_left hm (share_pos ..).le)
  (mul_le_mul_of_nonneg_left hn (share_pos ..).le)) ?_).trans hh
 exact Finset.sum_le_sum_of_subset_of_nonneg hU
  fun v _ _ => mul_nonneg (P.pos v).le (H.nonneg v)
end HeightSystem
namespace HSystem
variable (S:HSystem P G) (s:SumFrame A B C)
lemma exists_toll (x:S.gen.pt C) (hx:S.h x≠⊤):
  ∃ c,S.Toll s x c:=by
 obtain ⟨a,ha⟩:=Cost.get hx
 have lim (v:P) : ∃ c,Tendsto (fun t => (S.solar C v).defect x (Raw.blk _ s 0 (shift t 0)))
   atTop (𝓝 c):=by
  obtain ⟨c,hc⟩:=(S.solar C v).defect_scale_limit
   (x:=x) (d:=(Raw.blk _ s 0 (shift 1 0))) (C:=a/P.weight v) (fun t ht => by
    rw [scale_flag _ _ ht]
    exact S.defect_test_le v ha.le (.blk s (.zero _) (.shift t (.zero _))))
  refine ⟨c,hc.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [scale_flag _ _ ht]
 choose c hc using lim
 exact ⟨c,hc⟩
lemma grade_with_toll {x:S.gen.pt C} {c:P → ℝ} (H:S.Toll s x c)
  (T:Finset P):
  shareN A B•S.h ((Raw.proj _) s x)+shareN B A•S.h ((Raw.restr _) s x) +
   ↑(∑ v∈T,P.weight v*c v)≤S.h x:=by
 rw [← S.orbHeight_orb, ← S.orbHeight_orb, ← S.orbHeight_orb]
 apply S.price.grade S.toSystem.demand (add_shareN ..) (cnt_pos A) (cnt_pos B)
 · rw [← Nat.cast_add,← s.cnt_eq,s.cnt_shareN]
 · refine Orbit.induction fun D y => ?_
   simp only [← orb_ten,HeightSystem.floorCost_orb]
   simpa using (H.right y).cost_grade T
lemma h_grade (x:S.gen.pt C):
  shareN A B•S.h ((Raw.proj _) s x)+shareN B A•S.h ((Raw.restr _) s x)≤S.h x:=by
 by_cases hx:S.h x=⊤
 · simp [hx]
 obtain ⟨_,H⟩:=S.exists_toll s x hx
 simpa using S.grade_with_toll s H ∅
lemma aug_grade (T:Finset P) (u : ∀ v,(S.loc v).pt A)
  (w : ∀ v,(S.loc v).pt B) (x:S.gen.pt C):
  shareN A B•aug P.weight (S.solar A) S.h T u ((Raw.proj _) s x) +
   shareN B A•aug P.weight (S.solar B) S.h T w ((Raw.restr _) s x) ≤
   aug P.weight (S.solar C) S.h T (fun v => (Raw.blk _ s (u v) (w v))) x:=by
 unfold aug
 by_cases hx:S.h x=⊤
 · simp [hx]
 obtain ⟨_,H⟩:=S.exists_toll s x hx
 apply le_trans _ (add_le_add (S.grade_with_toll s H T) le_rfl)
 rw [smul_add,smul_add,add_add_add_comm, add_assoc _ (↑(∑ v∈T,P.weight v*_):WithTop ℝ)]

 apply add_le_add le_rfl
 rw [Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add, ← WithTop.coe_add,WithTop.coe_le_coe,
  coe_shareN,coe_shareN]
 linarith only [H.Jsum_le T u w]
private lemma share_le_total (s:SumFrame A B C) {x y z:WithTop ℝ}:
  z ≤ shareN A B • x + shareN B A • y ↔
   (cnt C:ℝ≥0)•z≤(cnt A:ℝ≥0)•x+(cnt B:ℝ≥0)•y:=by
 have hn:(cnt C:ℝ≥0)≠0:=(Nat.cast_pos.mpr (cnt_pos C)).ne'
 rw [← Cost.smul_le_iff hn,smul_add,← mul_smul,← mul_smul,s.cnt_shareN,s.swap.cnt_shareN]
lemma h_blk (x:S.gen.pt A) (y:S.gen.pt B):
  S.h (Raw.blk _ s x y)=shareN A B•S.h x+shareN B A•S.h y:=by
 refine le_antisymm ?_ (by simpa using S.h_grade s (Raw.blk _ s x y))
 rw [share_le_total s]
 refine Raw.padding (fun {A} z a => (cnt A:ℝ≥0)•S.h z≤a)
  ?_ ?_ ?_ ?_ s le_rfl le_rfl
 · intro; simp
 · intro A B e x a h
   rwa [h_act,← cnt_iso e]
 · intro A B D t y a h
   have k:=Cost.smul_le (S.h_grade t (Raw.blk _ t 0 y)) (cnt D:ℝ≥0)
   rw [Raw.proj_blk,Raw.restr_blk,h_zero,smul_zero,zero_add,← mul_smul,t.swap.cnt_shareN] at k
   exact k.trans h
 · intro A D t x y a b h k
   exact ((share_le_total t).mp (S.h_double_le ..)).trans (add_le_add h k)
lemma aug_blk (T:Finset P) (u : ∀ v,(S.loc v).pt A)
  (w : ∀ v,(S.loc v).pt B) (x:S.gen.pt A) (y:S.gen.pt B):
  aug P.weight (S.solar C) S.h T (fun v => (Raw.blk _ s (u v) (w v))) (Raw.blk _ s x y) =
   shareN A B•aug P.weight (S.solar A) S.h T u x +
   shareN B A•aug P.weight (S.solar B) S.h T w y:=by
 unfold aug
 rw [h_blk,HeightSystem.Jsum_blk,smul_add,smul_add]
 symm
 rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN,
  mul_neg,mul_neg,neg_add]
lemma aug_act (T:Finset P) (e:A ≅ B) (u : ∀ v,(S.loc v).pt A)
  (x:S.gen.pt A):
  aug P.weight (S.solar B) S.h T (fun v => (Device.act _ e (u v))) ((Device.act _ e x)) =
   aug P.weight (S.solar A) S.h T u x:=by
 rw [aug,aug,h_act,HeightSystem.Jsum_act]
lemma aug_submod (T:Finset P) (u : ∀ v,(S.loc v).pt A)
  (x y:S.gen.pt A):
  aug P.weight (S.solar A) S.h T u (x⊓y) +
   aug P.weight (S.solar A) S.h T u (x⊔y) ≤
   aug P.weight (S.solar A) S.h T u x +
   aug P.weight (S.solar A) S.h T u y:=by
 obtain ⟨_,⟨s⟩⟩:=(Gd.refl A).sum
 obtain ⟨r,p⟩:=shear_id_grade s x y
 have f:(fun v => (Raw.blk _ s.swap (u v) (u v))) =
   fun v => (Device.act _ (s.shearIso (𝟙 A)) ((Raw.blk _ s (u v) (u v)))):=by
  funext v
  rw [blk_swap,Raw.shear_id _ _ le_rfl]
 have h:=S.aug_grade s.swap T u u ((Device.act _ (s.shearIso (𝟙 A)) (Raw.blk _ s x y)))
 rw [r,p,f,aug_act,aug_blk,← smul_add,← smul_add,Cost.smul_le_iff (shareN_ne A A)] at h
 rwa [add_comm]
lemma h_submod (x y:S.gen.pt A):
  S.h (x⊓y)+S.h (x⊔y)≤S.h x+S.h y:=by
 simpa using S.aug_submod ∅ 0 x y
private lemma h_scale_small {t:ℝ} (ht:0<t) (ht':t≤1)
  (x:S.gen.pt A):
  S.h (scale t x)=t.toNNReal•S.h x:=by
 refine S.minimal_scaled t.toNNReal (Real.toNNReal_pos.mpr ht).ne'
  (fun y => S.h (scale t y)) ?_ ?_ ?_ x
 · intro B y
   have seg:t∈Set.Icc 0 1:=⟨ht.le,ht'⟩
   have h:=mix_convex_cost S.h 0 (S.lsc_h _) S.h_submod
    (by simp) (near 0 y) seg
   simpa [mix_zero_eq_scale seg] using h
 · intro B C y z
   rw [← Raw.ten_scale,h_ten]
 · intro T B y m
   rw [Cost.nn_smul_coe ht.le, ← S.toSystem.Q_scale _ ht.le]
   exact S.maximal.bound ..
lemma h_scale {t:ℝ} (ht:0≤t) (x:S.gen.pt A):
  S.h (scale t x)=t.toNNReal•S.h x:=by
 rcases ht.eq_or_lt with rfl|hp
 · simp
 rcases le_total t 1 with h | h
 · exact S.h_scale_small hp h x
 have e:=S.h_scale_small (inv_pos.mpr hp) (inv_le_one_of_one_le₀ h) (scale t x)
 rw [scale_scale (inv_nonneg.mpr ht) ht,inv_mul_cancel₀ hp.ne',scale_one] at e
 rw [e,← mul_smul, ← Real.toNNReal_mul ht,mul_inv_cancel₀ hp.ne',Real.toNNReal_one,one_smul]
lemma isAR (A:G):IsAR P.weight (S.solar A) S.h where
 wt_pos:=P.pos
 zero:=S.h_zero _
 nonneg:=S.h_nonneg
 lsc:=S.lsc_h _
 map_scale:=S.h_scale
 map_shift:=S.h_shift
 aug_submod:=S.aug_submod
lemma h_mix {t:ℝ} (ht:t∈Set.Icc 0 1) (x y:S.gen.pt A):
  S.h (mix t x y)≤(1-t).toNNReal•S.h x+t.toNNReal•S.h y:=
 mix_convex_cost S.h 0 (S.lsc_h _) S.h_submod (by simp) (near x y) ht
lemma h_plus (x y:S.gen.pt A):S.h (plus x y)≤S.h x+S.h y:=by
 rw [plus,h_scale _ (by norm_num),mid]
 apply (Cost.smul_le (S.h_mix in_half x y) _).trans
 rw [smul_add,← mul_smul,← mul_smul,
  ← Real.toNNReal_mul (by norm_num),← Real.toNNReal_mul (by norm_num)]
 norm_num
lemma finite_grade {x:S.gen.pt C} (hx:S.h x≠⊤):
  S.h ((Raw.proj _) s x)≠⊤∧S.h ((Raw.restr _) s x)≠⊤:=by
 rw [← not_or,← Cost.shareN_top A B]
 exact ne_top_of_le_ne_top hx (S.h_grade s x)
lemma finite_blk {x:S.gen.pt A} {y:S.gen.pt B}:
  S.h (Raw.blk _ s x y)≠⊤ ↔ S.h x≠⊤∧S.h y≠⊤:=by
 rw [h_blk,Ne,Cost.shareN_top,not_or]
lemma finite_lattice {x y:S.gen.pt A} (hx:S.h x≠⊤) (hy:S.h y≠⊤):
  S.h (x⊓y)≠⊤∧S.h (x⊔y)≠⊤:=by
 have h:S.h x+S.h y≠⊤:=by simp [hx,hy]
 simpa using ne_top_of_le_ne_top h (S.h_submod x y)
lemma finite_scale {x:S.gen.pt A} (hx:S.h x≠⊤) (t:ℝ):
  S.h (scale t x)≠⊤:=by
 have h:=S.h_scale (le_max_right t 0) x
 simpa [Cost.smul_eq_top,hx] using mt (congrArg (· = ⊤) h).mp (by simp [Cost.smul_eq_top,hx])
end HSystem
namespace HeightSystem.Admissible
variable {S:HeightSystem P G} {L : ∀ {A},S.gen.pt A → ℝ → Prop}
 (H:S.Admissible L)
def extend:HSystem P G where
 toSystem:=S
 h:=H.exists_maximal.choose
 maximal:=H.exists_maximal.choose_spec.1
lemma extend_le {x:S.gen.pt A} {a} (h:L x a):
  H.extend.h x ≤ ↑a:=
 H.exists_maximal.choose_spec.2 h
end HeightSystem.Admissible
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
local instance:IsZariskiLocalAtTarget (@IsFinite:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _
  IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
local instance:IsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0})
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K L:Type} [Field K] [Field L]
namespace GS
variable (G:GS R) [G.FiniteFree]
lemma character_order_base (χ:G ⟶ Gm R) (x:G.pts R):
  χ.onPts R (G.finOrder•x)=0:=by
 let a:Rˣ:=(χ.onPts R x).toMul
 let u:G.Funcˣ:=(χ.onPts G.Func G.gpt).toMul
 let e:=Sch.funcEquiv (G.translateIso x)
 have he:e u=u*algebraMap R G.Func a:=by
  let y:G.pts G.Func:=G.gpt+G.map (algebraMap R G.Func) (g:=algebraMap R G.Func) rfl x
  have ev:e u=G.eval y u:=by
   have he:=Sch.eval_pullFun (G.translate x) G.gpt (u:G.Func)
   rw [Sch.eval_gpt] at he
   unfold e
   rw [Sch.funcEquiv_apply]
   exact he
  have h:=χ.naturality (G.eval y) (eval_over y) G.gpt
  rw [map_eval_gpt] at h
  dsimp only [y] at h
  rw [map_add,χ.naturality] at h
  exact ev.trans (congrArg (fun z => z.toMul.val) h.symm)
 have hn:=Algebra.norm_eq_of_algEquiv e u
 rw [he,map_mul,Algebra.norm_algebraMap] at hn
 rw [map_nsmul]
 apply Additive.toMul.injective
 apply Units.ext
 change (a:R)^G.finOrder=1
 exact (u.isUnit.map (Algebra.norm R)).mul_left_cancel (by rw [mul_one]; exact hn)
lemma point_order (f:R →+* S) (x:G.pt f):G.finOrder•x=0:=by
 obtain ⟨H,P,_, -, hp⟩:=Bichar.exists_perfect G (Module.Free.chooseBasis _ _)
 apply (hp.flip.represents f).injective
 rw [map_zero]
 apply hom_ext
 intro T _ g y
 let a:=g.comp f
 change P.app a y (G.map g rfl (G.finOrder•x))=0
 rw [map_nsmul]
 cases subsingleton_or_nontrivial T
 · apply Additive.toMul.injective; apply Units.ext; exact Subsingleton.elim ..
 rw [← finOrder_bc G a, ← P.char_onBase]
 exact character_order_base (G.bc a) _ _
lemma nsmul_finOrder:G.finOrder•𝟙 G=0:=
 hom_ext fun _ _ ↦ G.point_order _ _
end GS
namespace Sch
lemma pt_finite (X:Sch R) [X.FiniteFree] (f:R →+* K):Finite (X.pt f):=
 letI:=f.toAlgebra
 Finite.of_equiv _ (X.ptsEquiv K).symm
section
variable [IsAlgClosed K] (X:Sch K) [LocallyOfFiniteType X.scheme.hom]
lemma support_bijective_of_finite (h:Finite (X.pts K)):
  Function.Bijective (X.support (f:=RingHom.id K)):=by
 have hc:IsClosed (Set.range (X.support (f:=RingHom.id K))):=by
  rw [Set.range_eq_iUnion]
  apply isClosed_iUnion_of_finite
  intro x
  exact range_support.le (Set.mem_range_self x)
 exact ⟨support_injective,Set.range_eq_univ.mp (hc.closure_eq.symm.trans dense_support.closure_eq)⟩
lemma finiteFree_of_finite_ac (h:Finite (X.pts K)):X.FiniteFree:=by
 have hs:=(X.support_bijective_of_finite h).2
 have:=Finite.of_surjective _ hs
 have:T1Space X.scheme.left:=
  ⟨fun x ↦ range_support.le (hs x)⟩
 have:LocallyQuasiFinite X.scheme.hom:=
  locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
   (fun _ => isDiscrete_iff_discreteTopology.mpr inferInstance)
 exact (X.finiteFree_iff_finite).mpr (IsFinite.of_locallyQuasiFinite _)
lemma map_bijective_finite_ac (h:Finite (X.pts K)) (i:K →+* L):
  Function.Bijective (X.map i (f:=RingHom.id K) (g:=i) rfl):=by
 refine ⟨X.map_injective_ff (ff_field i) _,fun y ↦ ?_⟩
 obtain ⟨x,hx⟩:=(X.support_bijective_of_finite h).2 (X.support y)
 have:IsClosedImmersion (X.probe x):=isClosedImmersion_of_comp_eq_id X.scheme.hom _
  (by rw [probe_over,spMap_id])
 obtain ⟨g,hg⟩:=lift_closed_scheme (X.probe x) (X.probe y) (by
  rintro _ ⟨z,rfl⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint L)]
  exact ⟨_,hx⟩)
 have e:=congrArg (· ≫ X.scheme.hom) hg
 rw [Category.assoc,probe_over,probe_over,spMap_id,Category.comp_id] at e
 exact ⟨x,X.probe_injective (by rw [probe_map, ← e,hg])⟩
end
lemma finiteFree_iff_pt_finite (X:Sch K) [LocallyOfFiniteType X.scheme.hom]
  [IsAlgClosed L] (a:K →+* L):
  X.FiniteFree ↔ Finite (X.pt a):=by
 have:LocallyOfFiniteType (X.bc a).scheme.hom:=
  MorphismProperty.of_isPullback (X.isPullback_bc a) inferInstance
 exact ⟨fun _ ↦ X.pt_finite _,fun h ↦
  (X.finiteFree_iff_finite).mpr (descend_hom _ (ff_field a) <| ((X.bc a).finiteFree_iff_finite).mp
   ((X.bc a).finiteFree_of_finite_ac h))⟩
lemma map_bijective_ac [IsAlgClosed K] (X:Sch R) [X.FiniteFree]
  {a:R →+* K} {b:R →+* L} (i:K →+* L) (h:i.comp a=b):
  Function.Bijective (X.map i h):=by
 subst b
 have:=FiniteFree.isFinite (X.bc a)
 exact (X.bc a).map_bijective_finite_ac ((X.bc a).pt_finite _) i
lemma finrank_order (X:Sch R) [X.FiniteFree] (x:Spec (.of R)):
  X.scheme.hom.finrank x=X.finOrder:=by
 have:=FiniteFree.isFinite X
 have:=FiniteFree.flat X
 rw [← Scheme.Hom.finrank_comp_left_of_isIso (inv X.funcProbe),
  ← X.funcProbe_over,IsIso.inv_hom_id_assoc]
 refine (Scheme.Hom.finrank_SpecMap_algebraMap R X.Func x).trans ?_
 change PrimeSpectrum R at x
 rw [Module.rankAtStalk_eq_finrank_of_free,Pi.natCast_apply,Nat.cast_id]
 rfl
end Sch
namespace GS
lemma pt_finite (G:GS R) [G.FiniteFree] (f:R →+* K):Finite (G.pt f):=
 G.space.pt_finite _
lemma finiteFree_iff_pt_finite (G:GS K) [G.LocallyFiniteType]
  [IsAlgClosed L] (a:K →+* L):
  G.FiniteFree ↔ Finite (G.pt a):=
 G.space.finiteFree_iff_pt_finite a
lemma map_bijective_ac [IsAlgClosed K] (G:GS R) [G.FiniteFree]
  {a:R →+* K} {b:R →+* L} (i:K →+* L) (h:i.comp a=b):
  Function.Bijective (G.map i h):=
 G.space.map_bijective_ac i h
namespace FpqcExact
variable {A G H:GS R} {i:A ⟶ G} {p:G ⟶ H}
  (h:FpqcExact i p) [A.FiniteFree]
include h
lemma finite_flat:IsFinite p.scheme.left∧Flat p.scheme.left:=
 ⟨h.prop (@IsFinite) (Sch.FiniteFree.isFinite _),
  h.prop (@Flat) (Sch.FiniteFree.flat _)⟩
lemma finrank (y:H.scheme.left):p.scheme.left.finrank y=A.finOrder:=by
 obtain ⟨x,rfl⟩:=h.surjective.1 y
 obtain ⟨_,_⟩:=h.finite_flat
 have:=Sch.FiniteFree.isFinite A.space
 have:=Sch.FiniteFree.flat A.space
 exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ h.torsor.scheme x).symm.trans
  ((Scheme.Hom.finrank_of_isPullback _ _ _ _ (Sch.isPullback_prod A.space G.space) x).trans
   (Sch.finrank_order _ _))
lemma quasi_inverse:
  ∃ q:H ⟶ G,p ≫ q=A.finOrder•𝟙 G∧q ≫ p=A.finOrder•𝟙 H:=by
 obtain ⟨q,hq⟩:=h.desc (A.finOrder•𝟙 G) (by
  rw [Preadditive.comp_nsmul,Category.comp_id,
   ← Category.id_comp i, ← Preadditive.nsmul_comp,nsmul_finOrder,zero_comp])
 have:=h.epi
 exact ⟨q,hq,(cancel_epi p).mp (by
  rw [← Category.assoc,hq,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
   Category.id_comp,Category.comp_id])⟩
lemma isIsogeny [Nontrivial R]:p.IsIsogeny:=
 ⟨_,A.finOrder_pos,h.quasi_inverse⟩
end FpqcExact
lemma card_pt_ac (G:GS K) [G.FiniteFree] [IsAlgClosed L] (a:K →+* L):
  Nat.card (G.pt a)=Nat.card (G.pts (AlgebraicClosure K)):=by
 let:=a.toAlgebra
 let i:AlgebraicClosure K →ₐ[K] L:=IsAlgClosed.lift
 exact (Nat.card_congr (Equiv.ofBijective _ (G.map_bijective_ac _ i.comp_algebraMap))).symm
namespace FpqcExact
variable {A G H:GS K} {i:A ⟶ G} {p:G ⟶ H}
  (h:FpqcExact i p) [A.FiniteFree]
include h
lemma card_fiber [IsAlgClosed L] {a:K →+* L} (y:H.pt a):
  Nat.card {x // p.space.app a x=y}=Nat.card (A.pt a):=by
 obtain ⟨hf,-⟩:=h.finite_flat
 have:=h.surjective
 obtain ⟨x,hx⟩:=Sch.surjective_app_ac p.space _ y
 change G.pt a at x
 change p.app a x=y at hx
 change Nat.card {z // p.app a z=y}=_
 symm
 refine Nat.card_congr (Equiv.ofBijective (fun w ↦ ⟨i.app a w+x, ?_⟩) ⟨?_,?_⟩)
 · rw [map_add,(h.exact a _).mpr ⟨w,rfl⟩,zero_add,hx]
 · exact fun _ _ e ↦ h.injective _ (add_right_cancel (Subtype.mk.inj e))
 · rintro ⟨z,hz⟩
   obtain ⟨w,hw⟩:=(h.exact a (z-x)).mp (by rw [map_sub,hz,hx,sub_self])
   exact ⟨w,Subtype.ext (eq_sub_iff_add_eq.mp hw)⟩
variable [AlgebraicGeometry.IsIntegral G.scheme.left] [AlgebraicGeometry.IsIntegral H.scheme.left]
lemma genericDegree [IsDominant p.scheme.left]:p.space.genericDegree=A.finOrder:=by
 obtain ⟨_,_⟩:=h.finite_flat
 exact p.space.finrank_generic.symm.trans (h.finrank _)
lemma card_pt_mul [IsAlgClosed L] (a:K →+* L) (q:ℕ) [ExpChar K q]:
  ∃ n:ℕ,Nat.card (A.pt a)*q^n=A.finOrder:=by
 obtain ⟨_, -⟩:=h.finite_flat
 have:=h.surjective
 let j:=algebraMap H.space.ff (AlgebraicClosure H.space.ff)
 have:=expChar_of_injective_ringHom (j.comp (algebraMap K _)).injective q
 obtain ⟨n,e⟩:=p.space.card_fiber_generic_mul (H.space.generic_eta.map j rfl) q
 rw [h.genericDegree,h.card_fiber,A.card_pt_ac] at e
 exact ⟨n,by rwa [A.card_pt_ac]⟩
lemma card_pt_eq [IsAlgClosed L] [FormallyUnramified p.scheme.left] (a:K →+* L):
  Nat.card (A.pt a)=A.finOrder:=by
 obtain ⟨_, -⟩:=h.finite_flat
 have:=h.surjective
 let j:=algebraMap H.space.ff (AlgebraicClosure H.space.ff)
 have e:=p.space.card_fiber_generic_eq (H.space.generic_eta.map j rfl)
 rw [h.genericDegree,h.card_fiber,A.card_pt_ac] at e
 rwa [A.card_pt_ac]
end FpqcExact
structure NatHom.IsFiniteIsogeny {G H:GS R} (u:G ⟶ H):Prop where
 finite:IsFinite u.scheme.left
 flat:Flat u.scheme.left
 surjective:Surjective u.scheme.left
namespace NatHom.IsFiniteIsogeny
section
variable {G H J:GS R} {u:G ⟶ H} (h:u.IsFiniteIsogeny)
include h
lemma dominant:IsDominant u.scheme.left:=
 have:=h.surjective
 inferInstance
lemma exact:FpqcExact (kerι u) u:=by
 obtain ⟨_,_,_⟩:=h
 exact FpqcExact.ker (Sch.fpqcEpi_flat u.space (.inl inferInstance))
lemma comp {v:H ⟶ J} (k:v.IsFiniteIsogeny):(u ≫ v).IsFiniteIsogeny:=by
 obtain ⟨_,_,_⟩:=h
 obtain ⟨_,_,_⟩:=k
 constructor <;> rw [scheme_comp,Over.comp_left] <;> infer_instance
lemma surjective_app [IsAlgClosed K] (f:R →+* K):Function.Surjective (u.app f):=by
 obtain ⟨_,_,_⟩:=h
 exact Sch.surjective_app_ac u.space f
lemma finiteFree [IsLocalRing R]:(ker u).FiniteFree:=
 finiteFree_ker_of_finite_flat _ h.finite h.flat
lemma isIsogeny [IsLocalRing R]:u.IsIsogeny:=
 have:=h.finiteFree
 h.exact.isIsogeny
omit h in
lemma of_bc_ff {a:R →+* S} (ha:a.FaithfullyFlat) (h:(u.bc a).IsFiniteIsogeny):
  u.IsFiniteIsogeny:=
 ⟨descend_left _ ha _ h.finite,descend_left _ ha _ h.flat,descend_left _ ha _ h.surjective⟩
end
variable {G H J:GS K} {u:G ⟶ H} (h:u.IsFiniteIsogeny)
lemma of_bc {a:K →+* L} (h:(u.bc a).IsFiniteIsogeny):u.IsFiniteIsogeny:=
 of_bc_ff (ff_field a) h
lemma of_dom [H.IsSmooth] (hf:IsFinite u.scheme.left) (hd:IsDominant u.scheme.left):
  u.IsFiniteIsogeny:=by
 have:LocallyOfFiniteType G.scheme.hom:=by rw [← Over.w u.scheme]; infer_instance
 have:G.LocallyFiniteType:=⟨G.model,this⟩
 exact ⟨hf,(flat_surj_dom_qc u).1,(flat_surj_dom_qc u).2⟩
section
variable [AlgebraicGeometry.IsIntegral G.scheme.left] [AlgebraicGeometry.IsIntegral H.scheme.left]
include h
lemma genericDegree [IsDominant u.scheme.left]:
  u.space.genericDegree=(ker u).finOrder:=
 have:=h.finiteFree
 h.exact.genericDegree
lemma card_ker_mul [IsAlgClosed L] (a:K →+* L) (q:ℕ) [ExpChar K q]:
  ∃ n:ℕ,Nat.card ((ker u).pt a)*q^n=(ker u).finOrder:=
 have:=h.finiteFree
 h.exact.card_pt_mul a q
lemma card_ker_eq [FormallyUnramified u.scheme.left] [IsAlgClosed L] (a:K →+* L):
  Nat.card ((ker u).pt a)=(ker u).finOrder:=
 have:=h.finiteFree
 h.exact.card_pt_eq a
end
end NatHom.IsFiniteIsogeny
lemma FiniteType.of_closed {G H:GS R} (i:G ⟶ H)
  [H.FiniteType] [IsClosedImmersion i.scheme.left]:G.FiniteType:=
 have:LocallyOfFiniteType G.scheme.hom:=by rw [← Over.w i.scheme]; infer_instance
 have:QuasiCompact G.scheme.hom:=by rw [← Over.w i.scheme]; infer_instance
 ⟨G.model,inferInstanceAs (LocallyOfFiniteType G.scheme.hom),this⟩
lemma ker_ft {G H:GS K} [G.FiniteType] (u:G ⟶ H):(ker u).FiniteType:=
 have:=H.separated_field
 have:=isClosedImmersion_kerι u
 FiniteType.of_closed (kerι u)
namespace NatHom.IsFiniteIsogeny
variable {G H:GS K} [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
  [H.IsSmooth] [H.GeomConnected] {u:G ⟶ H}
omit [G.FiniteType] in
lemma of_finite (hf:IsFinite u.scheme.left) (hd:H.dim≤G.dim):
  u.IsFiniteIsogeny:=
 have:=G.integral_of_smooth_conn
 have:=H.integral_of_smooth_conn
 of_dom hf (u.space.dominant_of_dim hd)
lemma of_ker (hf:(ker u).FiniteFree) (hd:H.dim≤G.dim):
  u.IsFiniteIsogeny:=
 of_finite (finite_of_ker u ((finiteFree_iff_finite _).mp hf)) hd
lemma of_ker_pt [IsAlgClosed L] (a:K →+* L) (hf:Finite ((ker u).pt a))
  (hd:H.dim≤G.dim):u.IsFiniteIsogeny:=
 have:=ker_ft u
 of_ker (((ker u).finiteFree_iff_pt_finite a).mpr hf) hd
end NatHom.IsFiniteIsogeny
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
local instance:IsZariskiLocalAtTarget (@IsFinite:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _
  IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
local instance:IsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0})
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
lemma ker_prop {G H:GS R} (u:G ⟶ H) (P:MorphismProperty Scheme.{0})
  [P.IsStableUnderBaseChange] (h:P u.scheme.left):P (ker u).scheme.hom:=
 (prop_to_trivial P (0:ker u ⟶ trivial R)).mp (P.of_isPullback (kerSquare u).scheme h)
lemma tors_etale (G:GS R) [G.IsSmooth] {n:ℕ} (hn:IsUnit (n:R)):
  Etale (G.tors n).scheme.hom:=
 ker_prop (n•𝟙 G) _ (G.nsmul_etale n hn)
variable {K L:Type} [Field K] [Field L] {G H:GS K} {n:ℕ}
lemma NatHom.finite_lqf (u:G ⟶ H) [G.IsSmooth] [G.FiniteType] [H.LocallyFiniteType]
  (hu:LocallyQuasiFinite u.scheme.left):IsFinite u.scheme.left:=
 have hf:=ker_ft u
 have hc:QuasiCompact (ker u).scheme.hom:=
  (GS.FiniteType.onModel (ker u) (ker u).model).2
 have:=ker_prop u _ hu
 finite_of_ker u (IsFinite.of_locallyQuasiFinite _)
lemma nsmul_finite (G:GS K) [G.IsSmooth] [G.FiniteType] (hn:(n:K)≠0):
  IsFinite (n•𝟙 G).scheme.left:=
 have:=G.nsmul_etale n (isUnit_iff_ne_zero.mpr hn)
 NatHom.finite_lqf _ (Krull.lqf_unramified _)
lemma finiteFree_tors (G:GS K) [G.IsSmooth] [G.FiniteType] (hn:(n:K)≠0):
  (G.tors n).FiniteFree:=
 finiteFree_ker_of_finite _ (G.nsmul_finite hn)
lemma nsmul_finiteIsogeny (G:GS K) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
  (hn:(n:K)≠0):(n•𝟙 G).IsFiniteIsogeny:=
 .of_finite (G.nsmul_finite hn) le_rfl
namespace FiniteHeight
lemma iff:G.FiniteHeight ↔ ∀ n:ℕ,0<n → (n•𝟙 G).IsFiniteIsogeny:=
 ⟨fun h n hn ↦ ⟨(h n hn).1,(h n hn).2.1,(h n hn).2.2⟩,
  fun h n hn ↦ ⟨(h n hn).finite,(h n hn).flat,(h n hn).surjective⟩⟩
lemma finiteIsogeny (h:G.FiniteHeight) (hn:0<n):(n•𝟙 G).IsFiniteIsogeny:=
 iff.mp h n hn
lemma finiteFree (h:G.FiniteHeight) (hn:0<n):(G.tors n).FiniteFree:=
 (h.finiteIsogeny hn).finiteFree
lemma ntors (h:G.FiniteHeight) (hn:0<n) (a:K →+* L):
  Finite (ntors (G.pt a) n):=
 have:=h.finiteFree hn
 (G.tors n).pt_finite a
lemma of_bc {a:K →+* L} (h:(G.bc a).FiniteHeight):G.FiniteHeight:=
 iff.mpr fun _ hn ↦ .of_bc (a:=a) (h.finiteIsogeny hn)
variable [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
lemma iff_ntors [IsAlgClosed L] (a:K →+* L):
  G.FiniteHeight ↔ ∀ n:ℕ,0<n → Finite (Common.ntors (G.pt a) n):=
 ⟨fun h _ hn ↦ h.ntors hn a,
  fun h ↦ iff.mpr fun n hn ↦ .of_ker_pt a (h n hn) le_rfl⟩
end FiniteHeight
section Exact
variable {X Y Z X' Y' Z':GS R}
  {i:X ⟶ Y} {p:Y ⟶ Z} {i':X' ⟶ Y'} {p':Y' ⟶ Z'}
  {u:X ⟶ X'} {v:Y ⟶ Y'} {w:Z ⟶ Z'}
lemma FpqcExact.compare (h:FpqcExact i p) (h':FpqcExact i' p')
  (hu:i ≫ v=u ≫ i') (hw:p ≫ w=v ≫ p')
  (he:FpqcEpi u):
  FpqcExact (kerι u ≫ i) (fiberLift p v hw) where
 injective _ _ _ e:=Subtype.ext (h.injective _ e)
 exact a y:=by
  constructor
  · intro e
    have e₁:=congrArg (fun t => t.val.1) e
    obtain ⟨x,rfl⟩:=(h.exact a y).mp e₁
    have e₂:=(congrArg (fun φ:GS.NatHom _ _ => φ.app a x) hu)
    have ex:u.app a x=0:=h'.injective a
     ((e₂.symm.trans (congrArg (fun t => t.val.2) e)).trans (map_zero _).symm)
    exact ⟨⟨x,ex⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    refine Subtype.ext (Prod.ext ((h.exact a _).mpr ⟨x.val,rfl⟩) ?_)
    exact (congrArg (fun φ:GS.NatHom _ _ => φ.app a x.val) hu) |>.trans
     ((congrArg (i'.app a) x.property).trans (map_zero _))
 fpqcEpi:=by
  rintro S _ a ⟨⟨z,y'⟩,e⟩
  change w.app a z=p'.app a y' at e
  obtain ⟨T,_,b,hb,y,hy⟩:=h.fpqcEpi z
  change Y.pt _ at y
  change p.app _ y=Z.map b rfl z at hy
  have hwy:w.app _ (p.app _ y)=p'.app _ (v.app _ y):=(congrArg (fun φ:GS.NatHom _ _ => φ.app _ y) hw)
  obtain ⟨x',hx'⟩:=(h'.exact _ (Y'.map b rfl y'-v.app _ y)).mp
   (by rw [map_sub,p'.naturality, ← hwy,hy,w.naturality,e,sub_self])
  obtain ⟨U,_,c,hc,x,hx⟩:=he x'
  change X.pt _ at x
  change u.app _ x=X'.map c rfl x' at hx
  have hux:v.app _ (i.app _ x)=i'.app _ (u.app _ x):=(congrArg (fun φ:GS.NatHom _ _ => φ.app _ x) hu)
  refine ⟨U,_,c.comp b,ff_comp hb hc,i.app _ x+Y.map c rfl y,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change p.app _ (i.app _ x+Y.map c rfl y)=Z.map (c.comp b) rfl z
    rw [map_add,(h.exact _ _).mpr ⟨x,rfl⟩,zero_add,p.naturality,hy,Z.map_map]
  · change v.app _ (i.app _ x+Y.map c rfl y)=Y'.map (c.comp b) rfl y'
    rw [map_add,v.naturality,hux,hx,i'.naturality,hx',map_sub,sub_add_cancel,Y'.map_map]
lemma FpqcExact.finiteIsogeny (h:FpqcExact i p) (h':FpqcExact i' p')
  (hu:i ≫ v=u ≫ i') (hw:p ≫ w=v ≫ p')
  (f:u.IsFiniteIsogeny) (g:w.IsFiniteIsogeny):v.IsFiniteIsogeny:=by
 have hc:=h.compare h' hu hw f.exact.fpqcEpi
 have f':(fiberLift p v hw).IsFiniteIsogeny:=
  ⟨hc.prop _ (GS.ker_prop u _ f.finite),hc.prop _ (GS.ker_prop u _ f.flat),hc.surjective⟩
 have sq:=(fiberSquare w p').scheme
 exact f'.comp (v:=fiberSnd w p')
  ⟨MorphismProperty.of_isPullback sq g.finite,
   MorphismProperty.of_isPullback sq g.flat,
   MorphismProperty.of_isPullback sq g.surjective⟩
abbrev kerMap (i:X ⟶ Y) (i':X' ⟶ Y') (hu:i ≫ v=u ≫ i'):
  ker u ⟶ ker v:=
 kerLift (kerι u ≫ i) (by rw [Category.assoc,hu]; simp)
lemma kerMap_ι (hu:i ≫ v=u ≫ i'):
  kerMap i i' hu ≫ kerι v=kerι u ≫ i:=rfl
lemma kerMap_ι_assoc (hu:i ≫ v=u ≫ i')
  {BXZ} (BXw:_ ⟶ BXZ):
  kerMap i i' hu ≫ kerι v ≫ BXw=kerι u ≫ i ≫ BXw:=by
 apply BX.Follow.two
 apply kerMap_ι <;> assumption
end Exact
lemma FpqcExact.finiteHeight {J:GS K} {i:G ⟶ H} {p:H ⟶ J}
  (h:FpqcExact i p) (hG:G.FiniteHeight) (hJ:J.FiniteHeight):H.FiniteHeight:=
 FiniteHeight.iff.mpr fun _ hn ↦ h.finiteIsogeny h (by simp) (by simp)
  (hG.finiteIsogeny hn) (hJ.finiteIsogeny hn)
lemma IsTorus.finiteHeight (G:GS K) [h:G.IsTorus]:G.FiniteHeight:=by
 let L:=AlgebraicClosure K
 let a:=algebraMap K L
 refine (FiniteHeight.iff_ntors a).mpr fun n hn ↦ ?_
 have:NeZero n:=⟨hn.ne'⟩
 obtain ⟨d,⟨e⟩⟩:=h.geometric_split a
 let u:=e.hom.app (RingHom.id L)
 have hu:Function.Injective u:=(mono_iff_app _).mp inferInstance _
 refine Finite.of_injective
  (fun x i ↦ (⟨(u x.val i).toMul,?_⟩:rootsOfUnity n L)) ?_
 · change n•(u x.val i)=0
   exact congrFun ((map_nsmul u n x.val).symm.trans
    ((congrArg u x.property).trans (map_zero _))) i
 · exact fun x y h ↦ Subtype.ext (hu (funext fun i ↦
    congrArg (fun z ↦ Additive.ofMul z.val) (congrFun h i)))
lemma FpqcEpi.of_comp {X Y Z:GS R} {u:X ⟶ Y} {v:Y ⟶ Z}
  (h:FpqcEpi (u ≫ v)):FpqcEpi v:=by
 intro S _ a z
 obtain ⟨T,_,b,hb,x,hx⟩:=h z
 exact ⟨T,_,b,hb,u.app _ x,hx⟩
lemma NatHom.separated_field (u:G ⟶ H):IsSeparated u.scheme.left:=
 have:=G.separated_field
 have:IsSeparated (u.scheme.left ≫ H.scheme.hom):=by rw [Over.w]; infer_instance
 IsSeparated.of_comp _ H.scheme.hom
namespace NatHom.IsIsogeny
lemma fpqc {u:G ⟶ H} (h:u.IsIsogeny) (hH:H.FiniteHeight):
  FpqcExact (kerι u) u:=by
 obtain ⟨n,hn,v,-,e⟩:=h
 have h':(v ≫ u).IsFiniteIsogeny:=e.symm ▸ hH.finiteIsogeny hn
 exact .ker (FpqcEpi.of_comp (u:=v) h'.exact.fpqcEpi)
lemma finite {u:G ⟶ H} (h:u.IsIsogeny) (hG:G.FiniteHeight):
  IsFinite u.scheme.left:=by
 obtain ⟨n,hn,v,e,-⟩:=h
 have:IsFinite (u.scheme.left ≫ v.scheme.left):=by
  rw [← Over.comp_left, ← scheme_comp,e]
  exact (hG.finiteIsogeny hn).finite
 have:=v.separated_field
 exact IsFinite.of_comp _ v.scheme.left
lemma finiteIsogeny {u:G ⟶ H} (h:u.IsIsogeny) (hG:G.FiniteHeight)
  (hH:H.FiniteHeight):u.IsFiniteIsogeny:=
 ⟨h.finite hG,(h.fpqc hH).flat,(h.fpqc hH).surjective⟩
end NatHom.IsIsogeny
lemma exists_divisor {X Y:GS R} (he:FpqcEpi (n•𝟙 X)) (u:X ⟶ Y):
  (∃ v,n•v=u) ↔ torsMap n u=0:=by
 rw [← cancel_mono (Y.torsι n),torsMap_ι,zero_comp]
 constructor
 · rintro ⟨v,rfl⟩
   rw [Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,torsι_nsmul,zero_comp]
 · intro hu
   obtain ⟨v,hv⟩:=(FpqcExact.ker he).desc u hu
   exact ⟨v,by simpa using hv⟩
lemma hom_ext_ac [G.IsSmooth] [H.LocallyFiniteType] [IsAlgClosed L] {a:K →+* L}
  {u v:G ⟶ H} (h : ∀ x,u.app a x=v.app a x):u=v:=by
 apply bc_injective_ff (ff_field a)
 apply (forgetSpace L).map_injective
 have:=(H.bc a).separated_field
 haveI:AlgebraicGeometry.Smooth (G.bc a).space.scheme.hom:=
  GS.IsSmooth.onModel (G.bc a) (G.bc a).model
 have:=SmoothIntegral.reduced (G.bc a).space.scheme.hom
 change (u.bc a).space=(v.bc a).space
 haveI:LocallyOfFiniteType (H.bc a).space.scheme.hom:=
  GS.LocallyFiniteType.onModel (H.bc a) (H.bc a).model
 haveI:IsSeparated (H.bc a).space.scheme.hom:=
  GS.Separated.onModel (H.bc a) (H.bc a).model
 exact Sch.hom_ext_ac h
section Divisor
variable [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
  [H.LocallyFiniteType] [IsAlgClosed L]
lemma exists_divisor_ac (hn:(n:K)≠0) (u:G ⟶ H) (a:K →+* L):
  (∃ v,n•v=u) ↔ ∀ x:G.pt a,n•x=0 → u.app a x=0:=by
 rw [exists_divisor (G.nsmul_finiteIsogeny hn).exact.fpqcEpi u,
  ← cancel_mono (H.torsι n),torsMap_ι,zero_comp]
 have:=G.tors_etale (isUnit_iff_ne_zero.mpr hn)
 have:(G.tors n).IsSmooth:=⟨(G.tors n).model,inferInstanceAs (Smooth (G.tors n).scheme.hom)⟩
 exact ⟨fun e x hx ↦ congrArg (fun φ:GS.NatHom (G.tors n) H => φ.app a ⟨x,hx⟩) e,fun h ↦
  hom_ext_ac (a:=a) (fun x ↦ h _ x.property)⟩
end Divisor
lemma hom_mod_finite (G H:GS K) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
  [H.IsSmooth] [H.FiniteType] (hn:(n:K)≠0):
  ∃ S:Set (G ⟶ H),S.Finite ∧ ∀ u, ∃ s∈S, ∃ v,n•v=u-s:=by
 let a:=algebraMap K (AlgebraicClosure K)
 have:=G.finiteFree_tors hn
 have:=H.finiteFree_tors hn
 have:=(G.tors n).pt_finite a
 have:=(H.tors n).pt_finite a
 let f (u:G ⟶ H):(G.tors n).pt a → (H.tors n).pt a:=(torsMap n u).app a
 let g (r:Set.range f):=r.property.choose
 refine ⟨Set.range g,Set.finite_range _,fun u ↦ ?_⟩
 let r:Set.range f:=⟨_,u,rfl⟩
 refine ⟨_,⟨r,rfl⟩,(exists_divisor_ac hn _ a).mpr (fun x hx ↦ ?_)⟩
 change u.app a x-(g r).app a x=0
 exact sub_eq_zero.mpr
  (congrArg Subtype.val (congrFun r.property.choose_spec.symm ⟨x,hx⟩))
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K L:Type} [Field K] [Field L]
namespace GS
variable {G H X:GS K}
structure ReducedComponent (i:H ⟶ G):Prop where
 smooth:H.IsSmooth
 closed:IsClosedImmersion i.scheme.left
 range:Set.range i.scheme.left=connectedComponent G.origin
variable (G) [G.LocallyFiniteType]
lemma component_ι_range:
  Set.range G.component.ι.scheme.left=connectedComponent G.origin:=
 G.originComp.range_ι.trans G.originComp_set
lemma component_closed:IsClosedImmersion G.component.ι.scheme.left:=
 ⟨⟨G.component.ι.scheme.left.isOpenEmbedding.isEmbedding,by
  rw [component_ι_range]; exact isClosed_connectedComponent⟩⟩
lemma exists_reducedComponent [PerfectField K]:
  ∃ (H:GS K) (i:H ⟶ G),ReducedComponent i:=by
 obtain ⟨H,i,hs,_,_⟩:=G.component.obj.exists_reduction
 have:=G.component_closed
 refine ⟨H,i ≫ G.component.ι,hs, ?_, ?_⟩
 · rw [scheme_comp,Over.comp_left]
   infer_instance
 · rw [scheme_comp,Over.comp_left]
   exact (i.scheme.left.surjective.range_comp _).trans G.component_ι_range
variable {G}
namespace ReducedComponent
variable {i:H ⟶ G} (h:ReducedComponent i)
include h
omit [G.LocallyFiniteType] in
lemma geomConnected:H.GeomConnected:=by
 have:=h.closed
 have:PreconnectedSpace H.space.scheme.left:=by
  rw [preconnectedSpace_iff_univ,
   ← i.scheme.left.isClosedEmbedding.isInducing.isPreconnected_image,Set.image_univ,
   h.range]
  exact isPreconnected_connectedComponent
 exact ⟨H.model,H.space.geomConnected_of_rat (0:H.pts K)⟩
omit [G.LocallyFiniteType] in
lemma finiteType [G.FiniteType]:H.FiniteType:=
 have:=h.closed
 FiniteType.of_closed i
omit [G.LocallyFiniteType] in
lemma mono:Mono i:=
 have:=h.closed
 (mono_scheme_iff i).mp inferInstance
lemma range_app {a:K →+* S} [IsReduced S] (x:G.pt a):
  x∈Set.range (i.app a) ↔ G.originComp.contains x:=by
 have:=h.closed
 refine (Sch.range_app_closed i.space x).trans ?_
 rw [Sch.OpenSub.contains_iff,originComp_set, ← h.range]
omit [G.LocallyFiniteType] in
lemma finite_quotient [G.FiniteType] (a:K →+* L):
  Finite (G.pt a ⧸ (i.app a).range):=
 G.finite_quotient_component a _ (fun x hx ↦ (h.range_app x).mpr hx)
omit [G.LocallyFiniteType] in
lemma pt_finite_iff [G.FiniteType] (a:K →+* L):
  Finite (G.pt a) ↔ Finite (H.pt a):=by
 refine ⟨fun _ ↦ Finite.of_injective _ ((mono_iff_app _).mp h.mono a),fun _ ↦ ?_⟩
 have:=h.finite_quotient a
 have:Finite (i.app a).range:=(Set.finite_range (i.app a)).to_subtype
 exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  (s:=(i.app a).range)).symm
omit [G.LocallyFiniteType] in
lemma finiteFree_iff [G.FiniteType]:G.FiniteFree ↔ H.FiniteFree:=
 have:=h.smooth
 ((G.finiteFree_iff_pt_finite _).trans (h.pt_finite_iff
  (algebraMap K (AlgebraicClosure K)))).trans (H.finiteFree_iff_pt_finite _).symm
end ReducedComponent
omit [G.LocallyFiniteType] in
lemma finiteFree_of_zero_id [G.FiniteType] (h:𝟙 G=0):G.FiniteFree:=by
 let a:=algebraMap K (AlgebraicClosure K)
 apply (G.finiteFree_iff_pt_finite a).mpr
 have e (x:G.pt a):x=0:=(congrArg (fun φ:GS.NatHom _ _ => φ.app a x) h)
 have:Subsingleton (G.pt a):=⟨fun x y ↦ (e x).trans (e y).symm⟩
 infer_instance
omit [G.LocallyFiniteType] in
lemma finiteFree_iff_isZero [G.FiniteType] [G.IsSmooth] [G.GeomConnected]:
  G.FiniteFree ↔ IsZero G:=by
 rw [IsZero.iff_id_eq_zero]
 refine ⟨fun h ↦ ?_,finiteFree_of_zero_id⟩
 have h':(0:G ⟶ G).IsFiniteIsogeny := .of_ker inferInstance le_rfl
 have:=h'.exact.epi
 exact (cancel_epi (0:G ⟶ G)).mp (by simp)
omit [G.LocallyFiniteType] in
lemma ReducedComponent.finiteFree_iff_zero [G.FiniteType] {i:H ⟶ G} (h:ReducedComponent i):
  G.FiniteFree ↔ i=0:=by
 have:=h.mono
 have:=h.smooth
 have:=h.finiteType
 have:=h.geomConnected
 rw [h.finiteFree_iff,finiteFree_iff_isZero,IsZero.iff_id_eq_zero]
 simpa using (cancel_mono i (g:=𝟙 H) (h:=0)).symm
omit [G.LocallyFiniteType] in
lemma finiteFree_of_no_subgroup [PerfectField K] [G.FiniteType]
  (h : ∀ (X:GS K) [X.IsSmooth] [X.GeomConnected] [X.FiniteType] (i:X ⟶ G),
   IsClosedImmersion i.scheme.left → i=0):
  G.FiniteFree:=by
 obtain ⟨X,i,hi⟩:=G.exists_reducedComponent
 have:=hi.smooth
 have:=hi.geomConnected
 have:=hi.finiteType
 exact hi.finiteFree_iff_zero.mpr (h X i hi.closed)
omit [G.LocallyFiniteType] in
lemma finiteFree_ker_of_no_subgroup [PerfectField K] [G.FiniteType] (u:G ⟶ H)
  (h : ∀ (X:GS K) [X.IsSmooth] [X.GeomConnected] [X.FiniteType] (i:X ⟶ G),
   IsClosedImmersion i.scheme.left → i ≫ u=0 → i=0):
  (ker u).FiniteFree:=by
 have:=ker_ft u
 have:=H.separated_field
 have:=isClosedImmersion_kerι u
 apply finiteFree_of_no_subgroup
 intro X _ _ _ i hi
 apply (cancel_mono (kerι u)).mp
 rw [zero_comp]
 exact h X _ (by rw [scheme_comp,Over.comp_left]; infer_instance) (by simp)
end GS
end BSD.Common
end CurveBSD
end
end
