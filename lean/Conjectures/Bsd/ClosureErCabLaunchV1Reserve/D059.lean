import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D058
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
private lemma gpin73:gS≤ VF.pin:=
 QS_strictMono.monotone (by decide:1000000≤ 30000000)
private lemma gup73 (z:Archive):gS≤ z.main.u:=
 QS_strictMono.monotone (by decide:1000000≤ 200000000)
private lemma gmain73 (z:Archive):gS≤ z.main.G:=
 (show gS≤ z.main.r from QS_strictMono.monotone (by decide:1000000≤ 300000000)).trans
  (z.main.gaps.2.2.2.2.1.trans z.main.gaps.2.2.2.2.2).le
private lemma step73 {s:Slot} {g k:Scale} (h:s.Good g) (e:g≤ k):s.Good k:=
 ⟨⟨h.1.1.mono e,h.1.2.1.mono e,h.1.2.2.mono e⟩,h.2.1.mono e,h.2.2.mono e⟩
private lemma live73 (z:Archive) {s:Slot} (h:s.Good gS):z.main.Live s:=
 z.main.live (step73 h (gup73 z)).1
namespace Assembly.Cab
variable {ε:(NSA.fixed ℝ)} {p:HParam} {s t:Slot}
set_option synthInstance.maxSize 2048 in
private lemma via_link (h:Spot ε p s) {f:(HX.Hom (z.main.X s) (z.main.X t))}
  (l:CabinLink z f)
  (P:(z.main.rampX s).Via f (z.main.rampX t))
  (y: ∀ u,(HX.LeAt (NSA.Scale.eye (gS) _) (f.image ((F.lamp s p).cut u)) ((F.lamp t p).cut u))):
  Stage.Link gS (F.stage ε p s) f (F.stage ε p t) where
 ys:=by
  change Hears _ (F.base _ _ _) _ (F.base _ _ _)
  rw [F.base_eq h.eps,F.base_eq h.eps]
  have fit:=dawn_fits (F.dawn_ret h.ns)
  exact (hears_of_cut (gmain73 z) (fit s) (fit t) (fun u=> (y u).tiny)).scale h.eps.2.2
 Ps:= .via P
 turn:=fun _ _=> F.turn_across l _
 mask:=fun _=> l.seat ((LoadsMat.of_limited (by rw [zHt_mask]; exact Grow.zero _)).inf F.air.mix)
set_option synthInstance.maxSize 2048 in
private lemma stableLamp (h:Spot ε p s) (u):
  z.main.Stable s gS ((F.lamp s p).cut u):=
 ((F.dawn_ret h.ns).stable (step73 h.good gpin73) _).weaken gpin73
set_option synthInstance.maxSize 2048 in
lemma stage_rad (h:Spot ε p s) (r):
  Stage.Link gS (F.stage ε p s) (z.main.rad s r) (F.stage ε p s):=
 have hs:z.main.Live s:=live73 z h.good
 via_link F h (link_rad z hs r) (z.main.rampX_rad hs r)
  (fun u=> (stableLamp F h u).split r)
set_option synthInstance.maxSize 2048 in
lemma stage_scalar (h:Spot ε p s) {c}
  (hc:gS.Mod (z.main.price (z.main.scalar c))):
  Stage.Link gS (F.stage ε p s) (z.main.ver s (z.main.scalar c)) (F.stage ε p s):=
 have hs:z.main.Live s:=live73 z h.good
 have ha:z.main.Cheap (z.main.scalar c):=hc.mono ((gup73 z).trans z.main.gaps_d.1.le)
 via_link F h ⟨hs,hs,fun hb=> (z.main.br_scalar_comm hs ha hb).symm⟩
  (z.main.rampX_ver hs ha) (fun u=> (stableLamp F h u).scalar c hc)
set_option synthInstance.maxSize 2048 in
private lemma lamp_res (h:Spot ε p s) (ht:t.Good gS) (e:t≤ s) (u):
  (z.main.res s t).image ((F.lamp s p).cut u)= (F.lamp t p).cut u:=
 (F.dawn_ret h.ns).res (step73 h.good gpin73) (step73 ht gpin73) e _
set_option synthInstance.maxSize 2048 in
lemma stage_res (h:Spot ε p s) (ht:t.Good gS) (e:t≤ s):
  Stage.Link gS (F.stage ε p s) (z.main.res s t) (F.stage ε p t):=
 have hs:z.main.Live s:=live73 z h.good
 via_link F h (link_res z hs e) (z.main.rampX_res hs e)
  (fun u=> .of_le (lamp_res F h ht e u).le)
set_option synthInstance.maxSize 2048 in
lemma stage_inc (h:Spot ε p s) (ht:t.Good gS) (e:Piece z.main t s):
  Stage.Link gS (F.stage ε p t) e.inc (F.stage ε p s):=by
 refine via_link F ⟨h.eps,h.ns,ht⟩ ⟨e.live.mono e.le,e.live,e.inc_br⟩ e.inc_ramp ?_
 intro u
 rw [← lamp_res F h ht e.le, ← Hom.image_comp,e.inc_res]
 exact (stableLamp F h u).split.slice_le _ _
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
open Flow (Deck)
variable {L:Type} {k:Kit K}
abbrev Rod (K:Type) [Field K] [NumberField K] (L:Type):=L→ 𝓞 K
def Fits (k:Kit K) (w:ℝ) (a:Rod K L):Prop:=
 ∀ i, |(k.coord L a i:ℝ)| ≤ exp w
def Bounds (k:Kit K) (u v:ℝ) (a:Rod K L× Rod K L):Prop:=
 Fits k u a.1∧ Fits k v a.2
variable {u v d:ℝ}
lemma fits_sum {J:Type} [Fintype J] (hd:Fintype.card J≤ exp d)
  {a:J→ Rod K L} (h: ∀ j,Fits k u (a j)):
  Fits k (u+d) (∑ j,a j):=by
 intro i
 rw [map_sum,Finset.sum_apply,Int.cast_sum,add_comm,exp_add]
 calc
  _≤ ∑ _j:J,exp u:=(Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun j _=> h j i)
  _= Fintype.card J* exp u:=by simp
  _≤ _:=by gcongr
variable [Fintype L] [Grading P]
lemma trim_cap {f:α→ Rod K L} (h:Trim k u f) (hu:0≤ u) (x:Desk P α):
  x.H f≤ ((((finrank ℚ K:ℝ))* Nat.card L))* (u+2):=by
 let d:=Deck.mk x.ctx 0 f
 have:=d.support_nonempty.coe_sort
 have:=d.support_finite.to_subtype
 have inj:Function.Injective (fun y:d.support=> k.coord L y.val):=
  (k.coord L).injective.comp Subtype.val_injective
 have hs: ∀ y:d.support, ∀ i, |(k.coord L y.val i:ℝ)| ≤ exp u:=by
  intro y
  obtain ⟨a,m⟩:=y
  obtain ⟨j,rfl⟩:=m
  exact h j
 have t:=d.ent_le_log.trans (Tin.log_card_le hu inj hs)
 unfold d at t
 rw [Deck.ent_mk] at t
 apply t.trans_eq
 simp [Arch,Embeddings.card,mul_comm]
def cap (n:ℕ) (s:Stamp) (b u v overhead:ℝ):=
 u+2+ (max 0 (v- n* (s.t*s.ell))+ slush n b 1 v overhead)
variable [PrismAPI] [IsGalois ℚ K] [Harvest P] {n:ℕ} {s:Stamp}
 {a:Gal(K/ℚ)→ Matrix L L K} {b:ℝ}
lemma cap_inj (hu:0≤ u) (hv:0≤ v) (hb:s.t≤ b) (x:Desk P α)
  {f:α→ Rod K L× Rod K L} (inj:Function.Injective f)
  (bound: ∀ i,Bounds k u v (f i)) (tag:(dyeMask P n s a).check x f):
  x.e≤ ((((finrank ℚ K:ℝ))* Nat.card L))* cap n s b u v k.surcharge:=by
 let r:=x.reveal (Prod.fst∘ f)
 have tag' :=(dyeMask P n s a).carry tag (r.kernel.carry.comp f)
 have tagged:=(dyeMask_vanish (v:=Prod.snd∘ f) r.kernel.vanish).mp tag'
 have l:r.k.e≤ r.k.H (Prod.snd∘ f):=by
  rw [← r.k.H_inj inj, ← zero_add (r.k.H (Prod.snd∘ f)), ← r.kernel.trivial]
  exact r.k.ctx.ent_pair_le _ _
 rw [cap,mul_add,show x.e= x.H (Prod.fst∘ f)+ r.k.e by rw [r.kernel.e]; ring]
 refine add_le_add (trim_cap (k:=k) (fun i=> (bound i).1) hu x) (l.trans ?_)
 simpa using ceiling (k:=k) (f:=Prod.snd∘ f) (fun _:Unit=> s) n r.k
  (fun _ _ ne=> (ne rfl).elim) (fun _=> hb) hv (fun i=> (bound i).2) (fun _=> tagged)
lemma masked_cap (hu:0≤ u) (hv:0≤ v) (hb:s.t≤ b) (x:Desk P α)
  {f:α→ Rod K L× Rod K L} (bound: ∀ i,Bounds k u v (f i))
  (tag:(dyeMask P n s a).check x f):
  x.H f≤ ((((finrank ℚ K:ℝ))* Nat.card L))* cap n s b u v k.surcharge:=by
 obtain ⟨y,h⟩:=Grading.image x f
 rw [← h.e]
 apply cap_inj hu hv hb _ Subtype.val_injective _ ((dyeMask ..).carry tag h.carry)
 rintro ⟨_,i,rfl⟩
 exact bound i
lemma coat (hu:0≤ u+d) (hv:0≤ v+d) (hb:s.t≤ b)
   {M:ℕ} (hd:(M:ℝ)+ 1≤ exp d):
   Envelope (dyeMask P n s a) (Bounds k u v) M
     (((((finrank ℚ K:ℝ))* Nat.card L))* cap n s b (u+d) (v+d) k.surcharge):=by
 intro J _ h α x f tag bound
 refine masked_cap hu hv hb x ?_ ((dyeMask ..).sum _ _ tag)
 intro i
 rw [Finset.sum_apply]
 have hj:Fintype.card J≤ exp d:=le_trans (by exact_mod_cast h) hd
 constructor
 · rw [Prod.fst_sum]
   exact fits_sum hj (fun j=> (bound j i).1)
 · rw [Prod.snd_sum]
   exact fits_sum hj (fun j=> (bound j i).2)
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {ι:Type} {P}
variable (X Y:P.Lattice)
lemma lanes_le [Nonempty ι]:lanes ι X≤ lanes ι Y↔ X≤ Y:=
 ⟨fun h x m=> mem_lanes.mp (h ((mem_lanes (x:=fun _=> x)).mpr (fun _=> m)))
    Classical.ofNonempty,
   lanes_mono _⟩
lemma lanes_inj [Nonempty ι]:lanes ι X= lanes ι Y↔ X= Y:=by simp [le_antisymm_iff,lanes_le]
lemma lanes_sup:lanes ι X⊔ lanes ι Y= lanes ι (X⊔ Y):=by
 refine le_antisymm (sup_le (lanes_mono _ le_sup_left) (lanes_mono _ le_sup_right))
  (fun r m=> ?_)
 choose x hx y hy e using (fun i=> Submodule.mem_sup.mp (mem_lanes.mp m i))
 exact Submodule.mem_sup.mpr ⟨_,mem_lanes.mpr hx,_,mem_lanes.mpr hy,funext e⟩
lemma lanes_inf:lanes ι X⊓ lanes ι Y= lanes ι (X⊓ Y):=by
 ext; simp [mem_lanes,forall_and]
lemma lanes_shift (u:P.Fˣ):
   (lanes ι X).map ((u:P.F)• LinearMap.id)= lanes ι ((WPrism.move u X)):=by
 refine le_antisymm ?_ (fun r m=> ?_)
 · rintro _ ⟨x,h,rfl⟩; exact mem_lanes.mpr (fun i=> in_shift u (mem_lanes.mp h i))
 choose x hx e using (fun i=> mem_shift.mp (mem_lanes.mp m i))
 exact ⟨_,mem_lanes.mpr hx,funext e⟩
lemma lanes_unshift (u:P.Fˣ):
  (lanes ι X).comap ((u:P.F)• LinearMap.id)= lanes ι ((WPrism.move u⁻¹ X)):=by
 ext
 rw [Submodule.mem_comap,mem_lanes,mem_lanes]
 refine forall_congr' (fun _=> ?_)
 symm
 rw [← cancel_shift u, ← shift_mul,mul_inv_cancel,shift_one]
 rfl
variable [Fintype ι]
def penNib (A:Matrix ι ι P.F):(ι→ P.F)→ₗ[P.T] (ι→ P.F):=
 (Matrix.mulVecLin A).restrictScalars _
lemma penNib_le (A:Matrix ι ι P.F):
   lanes ι X≤ (lanes ι Y).comap (penNib A)↔
    ∀ i j,(WPrism.scale (A i j) X)≤ Y:=by
 classical
 constructor
 · intro h i j
   refine scale_le.mpr (fun x hx=> ?_)
   have m:A.mulVec (Pi.single j x)∈ lanes ι Y:=
    h (mem_lanes.mpr (by intro k; simp [Pi.single_apply]; split<;> simp [hx]))
   simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using mem_lanes.mp m i
 · exact fun h _ m=> mem_lanes.mpr fun i=>
    sum_mem (fun j _=> h i j (in_scale _ (mem_lanes.mp m j)))
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
def sep:= ⨅ σ,P.lat (P.B j m σ)
variable {a b:P.F}
lemma mem_sep:a∈ P.sep j m↔ ∀ σ,a∈ P.lat (P.B j m σ):=
 Submodule.mem_iInf _
lemma lat_sep:P.lat (P.X j^ m)≤ P.sep j m:=
 le_iInf fun σ=> P.lat_mono (P.B_dvd _ _ σ)
lemma on_sep:P.On (P.X j^ m) (P.sep j m):=
 (P.on_lat _).mono (P.lat_sep ..)
lemma stitch_sep {a} (h: ∀ σ,a σ∈ P.lat (P.B j m σ)):
  P.stitch j m a∈ P.sep j m:=
 (P.mem_sep j m).mpr fun σ=> (P.on_lat _).of_eq (P.stitch_at ..) (h σ)
lemma sep_iff:a∈ P.sep j m↔
   ∃ r:Gal(K/ℚ)→ P.T,
    P.atX (P.X j^ m) a= P.atX (P.X j^ m) (P.stitch j m (fun σ=> P.ι (r σ))):=by
 constructor
 · simp only [mem_sep,mem_lat]
   intro h
   choose r hr using h
   exact ⟨r,P.combine_B _ _ fun σ=> by rw [P.stitch_at,hr]⟩
 · rintro ⟨r,e⟩
   exact (P.on_sep ..).of_eq e (P.stitch_sep _ _ (fun _=> P.ι_lat _ _))
lemma sep_scale (ha:a∈ P.sep j m):(WPrism.scale a (P.sep j m))≤ P.sep j m:=by
 rw [scale_le]
 intro b hb
 rw [mem_sep] at*
 exact fun _=> P.lat_mul (ha _) (hb _)
lemma sep_pad {n:ℕ} (h:m≤ n):
   P.sep j n⊔ P.I (P.X j^ m)= P.sep j m:=by
 apply le_antisymm
 · refine sup_le ?_ (P.on_sep ..)
   exact iInf_mono fun _=> P.lat_mono (pow_dvd_pow _ h)
 · intro a ha
   simp only [mem_sep,mem_lat] at ha
   choose r hr using ha
   exact P.mem_pad.mpr
    ⟨_,P.stitch_sep _ n (a:=fun σ=> P.ι (r σ)) (fun _=> P.ι_lat _ _),
      P.combine_B _ _ fun σ=> (hr σ).trans
       (P.atX_mono (pow_dvd_pow _ h) (P.stitch_at j n (fun σ=> P.ι (r σ)) σ)).symm⟩
def Represents (a:P.F) (y:Gal(K/ℚ)→ K):=
 ∀ σ,P.atX (P.B j m σ) a= P.atX (P.B j m σ) (P.κ (y σ))
def portray (y:Gal(K/ℚ)→ K):P.F:=
 P.stitch j m (fun σ=> P.κ (y σ))
lemma represents_portray (y):P.Represents j m (P.portray j m y) y:=
 fun σ=> P.stitch_at _ _ _ σ
variable [PrismAPI]
lemma κ_lat_beta {i y} (hy:IntegralNode v i y):
  P.κ y∈ P.lat (P.β i^ m):=by
 obtain ⟨r,h⟩:=P.interpolate (s:={i}) (g:=id) (y:=fun _=> y)
  (Set.injOn_id _) (by simpa) (by intros; rfl) (fun _=> m)
 exact P.mem_lat.mpr ⟨r,(h i (Finset.mem_singleton_self i)).symm⟩
variable {P j m} {y:Gal(K/ℚ)→ K}
lemma Represents.mem_sep (ha:P.Represents j m a y)
  (hy: ∀ σ,IntegralNode v (j,σ) (y σ)):
  a∈ P.sep j m:=
 (P.mem_sep ..).mpr (fun σ=> (P.on_lat _).of_eq (ha σ) (P.κ_lat_beta _ (hy _)))
lemma Represents.mem_lat (ha:P.Represents j m a y)
  (hy: ∀ σ,IntegralNode v (j,σ) (y σ))
  (co: ∀ σ τ,0< P.c (j,σ) (j,τ)→ y σ= y τ):
  a∈ P.lat (P.X j^ m):=by
 obtain ⟨r,h⟩:=P.interpolate (s:=Finset.univ)
  (fun _ _ _ _ e=> congrArg Prod.snd e) (g:=fun σ=> (j,σ)) (fun σ _=> hy σ)
   (fun _ _ _ _=> co _ _) (fun _=> m)
 exact P.mem_lat.mpr ⟨r,P.combine_B _ _ (fun σ=> (ha σ).trans
  (h σ (Finset.mem_univ σ)).symm)⟩
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
section Basic
variable {X:Type}
def bump (d:ℝ) (p:Pair X):Pair X:=⟨p.site,p.score+d⟩
lemma bump_zero (p:Pair X):bump 0 p= p:=by simp [bump]
variable {A:Book X} {t:Finset (Pair X)} {p q:Pair X} {a b:ℝ}
lemma Under.weaken (h:Under p t) (g:q.Fits p):Under q t:=
 let ⟨r,hr,f⟩:=h
 ⟨r,hr,fits_trans g f⟩
lemma Under.site (h:Under p A.pairs):p.site∈ A.sites:=
 let ⟨r,hr,f⟩:=h
 ⟨r,hr,f.1.symm⟩
lemma score_le (h:p∈ A.pairs):p.score≤ A.row.score:=by
 rw [Book.pairs] at h
 rcases Finset.mem_insert.mp h with rfl|h
 · exact le_rfl
 · exact (A.strict p h).le
lemma Under.score_le (h:Under p A.pairs):p.score≤ A.row.score:=
 let ⟨_,hr,f⟩:=h
 f.2.trans (Virtual.score_le hr)
structure Round (t:Finset (Pair X)) (a b:ℝ) (A:Book X):Prop where
 low {p:Pair X}:p∈ t→ Under (bump a p) A.pairs
 high {p:Pair X}:p∈ A.pairs→ ∃ q∈ t,p.Fits (bump b q)
lemma round_book (hne:t.Nonempty) (hab:a< b): ∃ A,Round t a b A:=by
 obtain ⟨p,hp,h⟩:=t.exists_max_image Pair.score hne
 let A:Book X:={
   row:=bump b p
   other:=t.image (bump a)
   strict:=by
     intro q hq
     obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
     exact add_lt_add_of_le_of_lt (h r hr) hab
 }
 refine ⟨A,?_,?_⟩
 · exact fun hq=> ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq),fits_refl _⟩
 · intro q hq
   rcases Finset.mem_insert.mp hq with rfl|hm
   · exact ⟨p,hp,fits_refl _⟩
   · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hm
     exact ⟨r,hr,rfl,add_le_add le_rfl hab.le⟩
def spots (t:Finset (Pair X)):=Pair.site '' (↑t:Set (Pair X))
lemma Round.sites (h:Round t a b A):A.sites= spots t:=by
 apply Subset.antisymm
 · rintro _ ⟨p,hp,rfl⟩
   obtain ⟨q,hq,f⟩:=h.high hp
   exact ⟨q,hq,f.1.symm⟩
 · rintro _ ⟨p,hp,rfl⟩
   exact (h.low hp).site
lemma Round.under (h:Round t a 0 A) (hp:p∈ A.pairs):Under p t:=by
 simpa only [Under,bump_zero] using h.high hp
lemma Round.over (h:Round t a b A) (ha:0≤ a) (hp:p∈ t):Under p A.pairs:=
 (h.low hp).weaken ⟨rfl,le_add_of_nonneg_right ha⟩
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
lemma bump_profile (a) (p:Pair X) (k):(bump a p).profile k= p.profile k+ a:=by
 simp only [bump,Pair.profile]; ring
lemma fits_profile (f:p.Fits q) (k):p.profile k≤ q.profile k:=by
 rw [Pair.profile,Pair.profile,f.1]; exact add_le_add f.2 le_rfl
lemma Under.profile_le (h:Under p A.pairs) (k):p.profile k≤ A.profile k:=
 let ⟨_,hq,f⟩:=h
 (fits_profile f k).trans (Finset.le_sup' (fun r=> r.profile k) hq)
lemma Round.below (h:Round t a b A) (hp:p∈ t) (k):
  p.profile k+ a≤ A.profile k:=by
 rw [← bump_profile]
 exact (h.low hp).profile_le k
lemma Round.above (h:Round t a b A) (k):
  ∃ p∈ t,A.profile k≤ p.profile k+ b:=by
 rw [Book.profile]
 obtain ⟨q,hq,eq⟩:=A.pairs.exists_mem_eq_sup' A.pairs_nonempty (fun r=> r.profile k)
 obtain ⟨p,hp,f⟩:=h.high hq
 exact ⟨p,hp,by rw [eq,← bump_profile]; exact fits_profile f k⟩
lemma pair_cont (p:Pair X):Continuous p.profile:=by
 unfold Pair.profile; fun_prop
lemma book_cont (A:Book X):Continuous A.profile:=by
 unfold Book.profile Pair.profile; fun_prop
end Basic
lemma axis_profile (F:Frame S) (x a n k):
  (axis F x a n).profile k= a+x*k.fst:=by
 simp only [axis,rod,Pair.profile,real_inner_smul_left,Frame.inner_H]
lemma to_level {X:Type} {T:Finset (Line X)} {p} (hp:p∈ T) (n):p n∈ level T n:=
 Finset.mem_image_of_mem _ hp
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
def bound (k:Kit K) (u:J→ ℝ) (v:ℝ) (p:Letter K L J):Prop:=
 (∀ j,Frost.Fits k (u j) (p.1 j))∧ Frost.Fits k v p.2
theorem fits_mono {k:Kit K} {u v:ℝ} {x:Rod K L}
  (h:Frost.Fits k u x) (l:u≤ v):Frost.Fits k v x:=
 fun i=> (h i).trans (exp_le_exp.mpr l)
theorem bound_mono {k:Kit K} {u u' :J→ ℝ} {v v' :ℝ} {p:Letter K L J}
   (h:bound k u v p) (l: ∀ j,u j≤ u' j) (l' :v≤ v'):bound k u' v' p:=
 ⟨fun j=> fits_mono (h.1 j) (l j),fits_mono h.2 l'⟩
variable [PrismAPI] [IsGalois ℚ K] [Fintype L] [Fintype J]
variable (P)
def mark (n:ℕ) (s:Stamp) (A:Cols K L J) (d:𝓞 K):
  Mark P (Letter K L J):=
 Mark.all fun σ=> Mark.all fun i=>
  (hue P n s σ).pull ((Pi.evalAddMonoidHom _ i).comp (form A d σ))
abbrev Batch (k:Kit K) (n:ℕ) (s:Stamp) (A:Cols K L J) (d:𝓞 K)
  (u:J→ ℝ) (v:ℝ):=
 Load (mark P n s A d) (bound k u v)
end Rect
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
section
open Filter NSA.ShelfModel NSA.Transfer.Prog
private theorem data73.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→ Type v} {f: ∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ} {I:NSA.Obj.{v}} {h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→ Γ} {T:Sample→ Type v} {y: ∀ i,T i}
  (t:Models J e s) (eq:GermKit.pay J (fun i=> f (s i))= GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
end
open NSA.Pin21 in
set_option maxHeartbeats 1700000 in
private theorem castPrice73 (k:NF) (S:NSA.Obj.{0}) (P:zMat S)
  (f:HFinite S) (h:zHt P= 0):
  NF.price (show k.mat S S from by
   refine (im (ad (ad (ad start k) S) P) _).pick ?_
   rintro ⟨⟨⟨_,k⟩,S⟩,P⟩
   exact icast k.K P)= 0:=by
 revert f h
 refine (ask (ad (ad (ad start k) S) P) _).use ?_
 rintro ⟨⟨⟨_,k⟩,S⟩,P⟩ f h
 letI:=f
 letI:=Fintype.ofFinite S
 apply le_antisymm ((integral_icast _ _).rowPrice_le.trans ?_) (rowPrice_nonneg _)
 exact le_of_eq ((icast_zHeight ..).trans h)
private theorem branch73 {G M:Type} [MulOneClass M] (d:G→ Bool)
   (a:M) (b:G→ M)
   (h:(fun _:G=> a)* b= b* (fun _:G=> a)):
   (fun σ=> if d σ then a else 1)* b= b* (fun σ=> if d σ then a else 1):=by
 funext σ
 change (if d σ then a else 1)* b σ= b σ* (if d σ then a else 1)
 split
 · exact congrFun h σ
 · exact (one_mul _).trans (mul_one _).symm
open Classical NSA.ShelfModel NSA.Transfer.Prog Filter in
set_option maxHeartbeats 2400000 in
private theorem gate73 {z:Params} {J:Stage} {k:Sample→ StationField} {l:Sample→ Type}
  (hk:Rep J z.k k) (hl:Rep J z.L l) (fin: ∀ i,Finite (l i))
  (bit: ∀ i,((k i).K≃ₐ[ℚ] (k i).K)→ Bool) {P:z.mat} {D B:z.branch}
  {p: ∀ i,Matrix (l i) (l i) (k i).K}
  (hp:Rep J P p)
  (hd:Rep J D (fun i σ=> if bit i σ then p i else 1))
  (h:z.vert P* B= B* z.vert P):D* B= B* D:=by
 classical
 have hv:Rep J (z.vert P) (fun i (_:((k i).K≃ₐ[ℚ] (k i).K))=> p i):=
  rep_iconst (NF.rep_Gal hk) (NF.rep_mat hk hl hl) hp
 obtain ⟨t,b,u⟩:=(rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hl hl)).exists_rep B
 have m {X Y:z.branch} {x y: ∀ i,((k (t i)).K≃ₐ[ℚ] (k (t i)).K)→ Matrix (l (t i)) (l (t i)) (k (t i)).K}
    (hx:Rep t.stage X x) (hy:Rep t.stage Y y):
    Rep t.stage (X* Y) (fun i=> letI:=fin (t i); letI:=Fintype.ofFinite (l (t i)); x i* y i):=
  FlightRep.mulB (hk.reidx t) (hl.reidx t) hx hy z.finite.out (fun i=> fin (t i))
 have a:=hv.reidx t
 have d:=hd.reidx t
 have q:=((m a u).eq_iff (m u a)).mp h
 apply ((m d u).eq_iff (m u d)).mpr
 filter_upwards [q] with i hi
 letI:=fin (t i)
 letI:=Fintype.ofFinite (l (t i))
 exact branch73 (bit (t i)) (p (t i)) (b i) hi
open NSA.Transfer.Prog NSA.ShelfModel Igneous in
set_option maxHeartbeats 750000 in
private theorem mainL73 (z:Archive) {j:NSA.ShelfModel.Stage}
  {y3:Sample→ EC.Job z.E} {y5:Sample→ Type} {y7:Sample→ Igneous.Rack}
  {y9 y11 y13:Sample→ ℕ}
  (h4:Rep j (Igneous.job z.E) y3) (h6:Rep j z.Spect y5) (h8:Rep j Igneous.rack y7)
  (h10:Rep j (Igneous.extraCopies z.E) y9) (h12:Rep j Igneous.scratchCopies y11)
  (h14:Rep j Igneous.radixCopies y13):
  Rep j z.main.L (fun i=> ((y5 i)×((((Fin (Igneous.Rack.tileCount (y7 i)))×(((((Fin (Igneous.Rack.levels (y7 i)))×(Bool×(Fin (Igneous.Rack.copies (y7 i)))))×(Igneous.Rack.Col (y7 i)))→EC.Grid (EC.Job.d (y3 i)))×(Igneous.Rack.Pod (y7 i) (y3 i))))×Unit)×(((Arch (Square.StationField.K (Igneous.Job.nf (y3 i))))×((Fin (y9 i))×(Fin (y11 i))))×(Fin (y13 i)))))):=by
 have tile:Rep j Igneous.tileCount (fun i=> (y7 i).tileCount):=
  by
    apply data73
    · exact models_push _ _ _ _ _ _ _ models_empty h8
    · rfl
 have n:Rep j (Igneous.masterN z.E) (fun i=> (y3 i).d):=
  by
    apply data73
    · exact models_push _ _ _ _ _ _ _ models_empty h4
    · rfl
 have k:Rep j (Igneous.field z.E) (fun i=> Igneous.Job.nf (y3 i)):=
  by
    apply data73
    · exact models_push _ _ _ _ _ _ _ models_empty h4
    · rfl
 have col:Rep j Igneous.Col (fun i=> (y7 i).Col):=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h8)
 have pod:Rep j (Igneous.Pod z.E) (fun i=> (y7 i).Pod (y3 i)):=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty h8) h4)
 have row:Rep j Igneous.Row (fun i=> (y7 i).Row):=rep_prod (rep_hfin (NSA.Lift.rep_map Igneous.Rack.levels h8))
  (rep_prod (rep_std j Bool) (rep_hfin (NSA.Lift.rep_map Igneous.Rack.copies h8)))
 have reg:Rep j (Igneous.Registry z.E) (fun i=> (y7 i).Registry (y3 i)):=rep_arr (rep_prod row col) (EC.rep_hgrid n)
 have active:Rep j (Igneous.Active z.E) (fun i=> (y7 i).Actor (y3 i)× Unit):=rep_prod (rep_prod (rep_hfin tile) (rep_prod reg pod)) (rep_std j Unit)
 have pack:Rep j (Igneous.Pack z.E) (fun i=> (Arch (Job.nf (y3 i)).K× Fin (y9 i)× Fin (y11 i))× Fin (y13 i)):=rep_prod (rep_prod (NF.rep_arch k) (rep_prod (rep_hfin h10) (rep_hfin h12))) (rep_hfin h14)
 exact rep_prod h6 (rep_prod active pack)
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
private theorem dye_comm {P:z.main.mat} {B:z.main.branch}
   (h:z.main.vert P* B= B* z.main.vert P):
   dye z P* B= B* dye z P:=by
 classical
 refine doneClose _ _ (fun j2=> dischargeFixed _ _ _ (Igneous.job (Filing.E (Archive.toFiling z))) _ (rep_std _ (EC.Job (Filing.E (Archive.toFiling z))))
   (fun y3 h4=> dischargeFixed _ _ _ ((Archive.toFiling z).3) _ (rep_std _ Type)
   (fun y5 h6=> dischargeFixed _ _ _ Igneous.rack _ (rep_std _ Igneous.Rack)
   (fun y7 h8=> dischargeFixed _ _ _ (Igneous.extraCopies (Filing.E (Archive.toFiling z))) _ (rep_std _ ℕ)
   (fun y9 h10=> dischargeFixed _ _ _ Igneous.scratchCopies _ (rep_std _ ℕ)
   (fun y11 h12=> dischargeFixed _ _ _ Igneous.radixCopies _ (rep_std _ ℕ)
   (fun y13 h14=> doneBase j2 _ ?_)))))))
 have hk:Rep j2 z.k (fun i=> Igneous.Job.nf (y3 i)):=by
   apply data73
   · exact models_push _ _ _ _ _ _ _ models_empty h4
   · rfl
 have hl:=mainL73 z h4 h6 h8 h10 h12 h14
 obtain ⟨r,p,hp⟩:=(NF.rep_mat hk hl hl).exists_rep P
 obtain ⟨t,_,fin⟩:=reindex_of_eventually ((NSA.rep_finite (hl.reidx r)).mp z.main.finite.out)
 let a:=fun i=> y3 (r (t i))
 have hd:Rep t.stage (dye z P)
     (fun i σ=> if Sign.bit (a i) σ then p (t i) else 1):=by
   apply data73
   · exact models_push _ _ _ _ _ _ _
       (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ models_empty ((h4.reidx r).reidx t))
        ((hl.reidx r).reidx t)) (hp.reidx t)
   · congr 1
     funext i σ
     dsimp only [a]
     split
     · rfl
     · congr 4<;> exact Subsingleton.elim _ _
 refine gate73 (z:=z.main.toParams) ((hk.reidx r).reidx t) ((hl.reidx r).reidx t)
   fin (fun i σ=> Sign.bit (a i) σ) (hp.reidx t) ?_ h
 convert hd using 1
 funext i σ
 split
 · rfl
 · congr 4<;> exact Subsingleton.elim _ _
namespace Assembly.Cab
variable {s t:Slot} {ε:(NSA.fixed ℝ)} {p:HParam}
set_option synthInstance.maxSize 2048 in
theorem twist_commute (d q j) (hj:0< j∨ d.rank= true)
  (he:Eps ε) (hs:z.main.Live s) (χ):
  Commute (F.twist χ s) (F.mark d q j ε s):=by
 have safe:=(F.word_load d q j ε he).safe_flag F.torch
 have a:=(F.ink_ready χ).cheap
 have b:=safe.cheap F.torch
 let u:=uniform (F.torch.flag (F.word d q j ε))
 apply Iso.hom_injective
 change (F.twist χ s).hom.comp (F.torch.cold s u).hom= (F.torch.cold s u).hom.comp _
 rw [F.twist_hom hs,F.torch.cold_hom hs safe,
  ← z.main.br_mul hs a b, ← z.main.br_mul hs b a]
 exact congrArg _ (dye_comm
  (F.torch.branch_hawser _ u u ((F.batonZ_fit (active χ) d q j ε hj).harmonic_flag F.torch)))
set_option synthInstance.maxSize 2048 in
theorem twist_across {f:(HX.Hom (z.main.X s) (z.main.X t))} (l:CabinLink z f) (χ):
  Across f (F.twist χ s) (F.twist χ t):=
 l.pilot _
set_option synthInstance.maxSize 2048 in
theorem twist_bill (k:SQ.Setup z.main) (hs:s.Mod z.main.u) (χ):
  (k.body s 0).Budget z.main.u (k.body s 0) (F.twist χ s).hom (6*z.main.tax s):=by
 rw [F.twist_hom (z.main.live hs)]
 exact (F.batonOk _).bill k hs
open NSA.Transfer.Prog in
set_option synthInstance.maxSize 2048 in
private theorem vert_lamp (hs:s.Good gS) (hp:NS p) (b t):
  (HX.LeAt (NSA.Scale.eye (gS) _) ((z.main.ver s (F.batonMat b)).image ((F.lamp s p).cut t)) ((F.lamp s p).cut t)):=by
 refine ((F.dawn_ret hp).spectator (s:=s) (step73 hs gpin73) _ ?_ t).weaken_eye gpin73
 refine (show ∀ x:(NSA.fixed ℝ),x= 0→ pin.Mod (x/ z.main.n) by intro x e; rw [e,zero_div]; exact pin.mod_zero) _ ?_
 exact castPrice73 z.k z.Spect (F.batonZ b) inferInstance (F.batonZ_ht b)
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
lemma twist_lamp (hs:s.Good gS) (hp:NS p) (χ t):
  (HX.LeAt (NSA.Scale.eye (gS) _) ((F.twist χ s).hom.image ((F.lamp s p).cut t)) ((F.lamp s p).cut t)):=by
 rw [F.twist_hom (live73 z hs)]
 exact (F.batonOk _).sticks (F.dawn_ret hp) hs t (vert_lamp F hs hp _ t)
set_option synthInstance.maxSize 2048 in
lemma twist_hears (h:Spot ε p s) (χ):
  Hears gS (F.base ε p s) (F.twist χ s).hom (F.base ε p s):=by
 rw [F.base_eq h.eps]
 have fits:(F.lamp s p).Fits gS:=dawn_fits (F.dawn_ret h.ns) s
 exact (hears_of_cut (gmain73 z) fits fits
  (fun t=> (F.twist_lamp h.good h.ns χ t).tiny)).scale h.eps.2.2
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
variable {L:Type}
open Sharp
def duty (s:Stamp) (n:ℕ) (c g w diff:ℝ):=
 s.m n* s.mu*
  (w+ s.m n* (diff+ c* log (2/ s.ell))+ c* g^6/ s.ell)
def bill (s:Stamp) (n:ℕ) (g colors:ℝ):=
 s.m n* s.ell+ colors* s.m n* exp (-g)
structure Swatch (k:Kit K) (w:ℝ) (s:Stamp) (n:ℕ) (σ:(Gal(K/ℚ)))
  (b:Batch P K):Prop where
 mem (a i j):Tin.In w (k.b.repr (b.signal a i) j)
 tag (i):b.desk.Tagged (entry n s σ) (fun a=> b.signal a i)
lemma rad_le (k:Kit K) {w:ℝ} (hw:10≤ w):
  HR.rad K≤ exp (k.surcharge+ w):=by
 apply (HR.rad_bound k.b k.nonneg (fun i σ=> k.arch_bound σ i)).trans
 rw [Kit.surcharge,add_assoc,add_comm _ (1+w),exp_add,exp_add _ k.cost,
  exp_log (Nat.cast_pos.mpr Module.finrank_pos),mul_assoc]
 exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1+w)]) (by positivity)
variable {c:ℝ} (pack:Packets P c) (k:Kit K) (s:Stamp) {n:ℕ}
variable {w g:ℝ}
include pack
lemma mono_paint (hn:0< s.m n) (hw:10≤ w) (hg:1≤ g) (σ:(Gal(K/ℚ))):
  ∃ b:Batch P K,Swatch k w s n σ b∧
   ((finrank ℚ K:ℝ))*w- bill s n g ((finrank ℚ K:ℝ))≤ b.e∧
   b.h≤ duty s n c g (k.surcharge+ w) (discFactor (s.m n)* (rdLog K/ 2)):=by
 classical
 let e:=k.b.equivFun.toAddEquiv
 let cube:=Finset.univ.map (⟨Tin.embed e w,Tin.injective ..⟩:
  (Arch K→ Tin.X w) ↪ 𝓞 K)
 have good (a) (h:a∈ cube):Tin.Box e w a:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact Tin.box_embed e w i
 obtain ⟨b,color,mem,en,ht⟩:=pack.branch σ.toAlgHom.toRingHom _ s.b_le _ hn
  _ (rad_le k hw) cube Finset.univ_nonempty.map
  (fun a h=> k.size_fwd (fun i=> (good a h i).abs.le)) _ hg
 refine ⟨b,⟨fun a i=> good _ (mem a i),color⟩, ?_,ht⟩
 simp only [cube,Finset.card_map,Finset.card_univ,Fintype.card_fun,
  Arch,Embeddings.card,Tin.X] at en
 rw [Fintype.card_fin,Nat.cast_pow,log_pow] at en
 rw [bill, ← sub_sub]
 apply le_trans _ en
 gcongr
 exact Tin.log_side_lo w
lemma all_paint (hn:0< s.m n) (hw:0≤ w) (hg:1≤ g):
  ∃ b:Batch P K,(∀ σ,Swatch k w s n σ b)∧
   ((finrank ℚ K:ℝ))* (w- bill s n g 1)≤ b.e∧
   b.h≤ ((finrank ℚ K:ℝ))* duty s n c g w 0:=by
 let cube:=Finset.univ.map (⟨Tin.put,Tin.inj_put w⟩:Tin.X w ↪ ℤ)
 have good (a) (h:a∈ cube):Tin.In w a:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h; exact Tin.in_put i
 obtain ⟨b,color,mem,en,ht⟩:=pack.allColors _ s.b_le _ hn k.b _ hw
  cube Finset.univ_nonempty.map (fun a h=> (good a h).abs.le) _ hg
 refine ⟨b,fun _=> ⟨fun a i j=> good _ (mem a i j),color _⟩, ?_,
  by rw [duty,zero_add, ← mul_assoc]; exact ht⟩
 simp only [cube,Finset.card_map,Finset.card_univ,Tin.X,Fintype.card_fin] at en
 rw [bill,one_mul,← sub_sub]
 apply le_trans _ en
 gcongr
 exact Tin.log_side_lo w
omit pack
variable {k s} [PrismAPI] [IsGalois ℚ K]
lemma Swatch.copy {a b:Batch P K} {σ:(Gal(K/ℚ))} (h:Swatch k w s n σ a)
  (e:a.Copy b):Swatch k w s n σ b where
 mem x i j:=by
  obtain ⟨_,_,l⟩:=e.support x i
  rw [l]
  apply h.mem
 tag i:=by
  obtain ⟨j,l⟩:=e.carries i
  exact (hue P n s σ).carry (h.tag j) l
variable [Grading P] (L) [Fintype L] [Nonempty L]
omit [PrismAPI] [IsGalois ℚ K] in
lemma align {T:Type} [Fintype T] (a:T→ Batch P K):
  ∃ (I:Type) (_:Fintype I) (_:Nonempty I) (b:T→ Batch.On P K (I× L)),
   ∀ t,(a t).Copy (b t).batch:=by
 classical
 let d (t:T):=Equiv.piSplitAt t (fun t=> (a t).I)
 exact ⟨(∀ t,(a t).I),inferInstance,inferInstance,fun t=> (a t).spread
  ((Equiv.prodCongr (d t) (Equiv.refl L)).trans (Equiv.prodAssoc ..)),
  fun _=> Batch.copy_spread ..⟩
omit [PrismAPI] [IsGalois ℚ K] [Grading P] in
lemma batch_units {I:Type} [Fintype I] [Nonempty I] (b:Batch.On P K (I× L))
  (x:ℝ):x/ Nat.card I= Nat.card L* (x/ b.batch.N):=by
 change x/ _= _* (x/ Fintype.card (I× L))
 simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul]
 have:(0:ℝ)< Fintype.card L:=by positivity
 field_simp
variable (k s)
include pack
lemma direct_load (hn:0< s.m n) (hw:0≤ w) (hg:1≤ g)
   (a:(Gal(K/ℚ))→ Matrix L L K):
   ∃ p:Load (dyeMask P n s a) (Bounds k 0 w),
    ((((finrank ℚ K:ℝ))* Nat.card L))* (w- bill s n g 1)≤ p.floor∧ p.price≤ ((((finrank ℚ K:ℝ))* Nat.card L))* duty s n c g w 0:=by
 obtain ⟨a',sw,en,ht⟩:=all_paint pack k s hn hw hg
 let b:=a'.spread (Equiv.refl (a'.I× L))
 have copy:a'.Copy b.batch:=a'.copy_spread _
 have sw' (σ):=(sw σ).copy copy
 let f (x:b.α) (i:a'.I):Rod K L× Rod K L:=(0,fun j=> b.signal x (i,j))
 have inj:Function.Injective f:=fun _ _ h=> b.inj
   (funext fun i=> congrFun (congrArg Prod.snd (congrFun h i.1)) i.2)
 refine ⟨⟨a'.I,b.α,b.desk,f,?_,?_⟩,?_,?_⟩
 · intro i
   unfold f
   apply (dyeMask_vanish (b.desk.vanish_const _)).mpr
   exact fun σ j=> (sw' σ).tag (i,j)
 · intro i x
   exact ⟨by simp [f,Fits],fun j=> ((sw' 1).mem x (i,j.1) j.2).abs.le⟩
 · change _≤ b.desk.H f/ Nat.card a'.I
   rw [b.desk.H_inj inj,batch_units L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc]
   exact mul_le_mul_of_nonneg_left (en.trans_eq copy.e.symm) (by positivity)
 · change b.desk.ht/ Nat.card a'.I≤ _
   rw [batch_units L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc (Nat.card L:ℝ) ((finrank ℚ K:ℝ))]
   exact mul_le_mul_of_nonneg_left (copy.h.trans ht) (by positivity)
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def clearance (K:Type) [Field K] [NumberField K] (p:Nat.Primes):ℕ:=
 ⌈diffLog K p/ Real.log p.val⌉₊
variable (j:Shift J) (m:ℕ)
lemma conduct_c (σ:Gal(K/ℚ)):
  (∑ τ,P.c (j,σ) (j,τ))≤ P.e j* clearance K p:=by
 rw [← Nat.cast_le (α:=ℝ), ← mul_le_mul_iff_left₀ P.μ_pos,Nat.cast_sum,P.c_sum,
  Nat.cast_mul,mul_right_comm (P.e j:ℝ),P.e_mul,mul_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 rw [mul_comm]
 exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast p.property.one_lt))).mp (Nat.le_ceil _)
open Classical
lemma conduct_single (σ):
  P.pi^ clearance K p∈ box (P.β (j,σ)) (P.other j 1 σ):=by
 let x:=P.β (j,σ)
 have h:P.U^ (∑ τ,P.c (j,σ) (j,τ))∈ box x (P.other j 1 σ):=by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),P.c_self,zero_add,
   ← Finset.prod_pow_eq_pow_sum]
  apply box_prod
  intro τ hτ
  have ne:(j,σ)≠ (j,τ):=fun e=> (Finset.mem_erase.mp hτ).1 (congrArg Prod.snd e.symm)
  rw [B,pow_one]
  change _∈ box (P.β (j,σ)) _
  rw [P.box_beta ne]
  exact box_right _ _
 have h' :P.pi∈ box x (P.U^ P.e j):=by
  have u:=P.box_switch (P.beta_dvd_X (j,σ))
  exact u ▸ box_right _ _
 apply box_le (box_left x _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U (P.conduct_c j σ)) h)
 simpa only [pow_one,← pow_mul] using
  box_pow h' (show 1+ clearance K p≤ clearance K p+ 1 by omega)
lemma conduct_many (σ):
  P.pi^ (2*m*clearance K p)∈ box (P.B j m σ) (P.other j m σ):=by
 rw [mul_comm,pow_mul,
  show P.other j m σ= P.other j 1 σ^ m by simp [other,B,Finset.prod_pow]]
 exact box_pow (P.conduct_single j σ) (by omega)
lemma conduct:
  (WPrism.move (P.pp^ (2*m*clearance K p)) (P.sep j m))≤ P.lat (P.X j^ m):=by
 rw [← unit_scale,P.pp_pow,scale_le]
 intro a ha
 obtain ⟨r,e⟩:=(P.sep_iff j m).mp ha
 refine (P.on_lat _).of_eq (b:=P.ι (P.pi^ (2*m*clearance K p))*
  P.stitch j m (fun σ=> P.ι (r σ))) (by rw [map_mul,e,← map_mul]) ?_
 rw [P.stitch_eq,Finset.mul_sum]
 apply Submodule.sum_mem
 intro σ _
 rw [← P.mul_other j m σ,mul_left_comm]
 apply (P.fork_other j m σ).lands.mpr
 rw [← map_mul,P.ι_cut (P.clean_B ..)]
 exact Ideal.mul_mem_right _ _ (P.conduct_many j m σ)
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma crate_cross (j d e:ℕ):
   P.crate j (d+e)⊓ ((WPrism.move (P.uu^d) P.O))= (WPrism.move (P.uu^d) (P.crate j e)):=by
 have le:=shift_mono (P.uu^d) (P.crate_O j e)
 have test (x:P.T):
    (↑(P.uu^d):P.F)* P.ι x∈ P.crate j (d+e)↔
     (↑(P.uu^d):P.F)* P.ι x∈ (WPrism.move (P.uu^d) (P.crate j e)):=by
   rw [cancel_shift,P.uu_pow,← map_mul,P.crate_ι,P.crate_ι]
   unfold Pane.slab; dsimp
   rw [pow_add]
   exact (P.axes.powers ..).box_cancel
 ext x
 by_cases h:x∈ (WPrism.move (P.uu^d) P.O)
 · obtain ⟨_,⟨y,rfl⟩,rfl⟩:=mem_shift.mp h
   rw [Submodule.mem_inf,and_iff_left h]; exact test y
 · exact iff_of_false (fun m=> h m.2) (fun m=> h (le m))
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
def rat:=P.pp* P.uu^ (-(P.e j:ℤ))
def ratio:P.Lattice:= ⨆ k:ℤ,(WPrism.move (P.rat j^ k) (P.sep j m))
lemma ratio_base (k:ℤ):(WPrism.move (P.rat j^ k) (P.sep j m))≤ P.ratio j m:=
 le_iSup (fun k:ℤ=> (WPrism.move (P.rat j^ k) (P.sep j m))) k
lemma sep_ratio:P.sep j m≤ P.ratio j m:=by
 simpa [shift_one] using P.ratio_base j m 0
lemma on_ratio:P.On (P.X j^ m) (P.ratio j m):=
 (P.on_sep j m).mono (P.sep_ratio j m)
lemma shift_iSup {A:Type} (u:P.Fˣ) (L:A→ P.Lattice):
  (WPrism.move u ((⨆ i,L i)))= ⨆ i,(WPrism.move u (L i)):=
 scale_iSup (u:P.F) _
lemma ratio_rat (k:ℤ):
  (WPrism.move (P.rat j^ k) (P.ratio j m))≤ P.ratio j m:=by
 rw [ratio,P.shift_iSup]
 exact iSup_le fun i=> by rw [← shift_mul, ← zpow_add]; exact P.ratio_base j m _
lemma ratio_clear:
  (WPrism.move (P.pp^ m) (P.ratio j m))≤ P.sep j m:=by
 rw [ratio,P.shift_iSup]
 refine iSup_le fun i=> ?_
 rw [← shift_mul,rat,mul_zpow,← zpow_mul, ← mul_assoc, ← zpow_natCast P.pp m,
  ← zpow_add]
 exact P.pp_uu (P.on_sep j m) (by rw [mul_add,neg_mul,add_neg_cancel_right])
lemma ratio_scale {a:P.F} (ha:a∈ P.sep j m):
  (WPrism.scale a (P.ratio j m))≤ P.ratio j m:=by
 rw [ratio,scale_iSup]
 refine iSup_mono fun k=> ?_
 rw [scale_shift]
 exact shift_mono _ (P.sep_scale _ _ ha)
lemma ratio_pad {n} (h:m≤ n):
   P.ratio j n⊔ P.I (P.X j^ m)= P.ratio j m:=by
 apply le_antisymm
 · refine sup_le ?_ (P.on_ratio ..)
   unfold ratio
   exact iSup_mono fun k=> shift_mono _ (le_sup_left.trans_eq (P.sep_pad j m h))
 · rw [ratio, ← P.sep_pad j m h]
   exact iSup_le fun k=> by rw [shift_sup,P.I_shift]; exact sup_le_sup (P.ratio_base ..) le_rfl
lemma ratio_pp_uu {a b:ℤ} (h:0≤ (P.e j:ℤ)*a+ b):
  (WPrism.move ((P.pp^ a* P.uu^ b)) (P.ratio j m))≤ P.ratio j m:=by
 rw [show P.pp^ a* P.uu^ b= P.rat j^ a* P.uu^ ((P.e j:ℤ)*a+ b) by
  rw [rat,mul_zpow, ← zpow_mul,mul_assoc, ← zpow_add,neg_mul,neg_add_cancel_left],shift_mul]
 refine le_trans (shift_mono _ ?_) (P.ratio_rat ..)
 rw [← Int.toNat_of_nonneg h,zpow_natCast]
 exact P.uu_le _ _
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
def contact (s:Finset (Gal(K/ℚ))):=
 ∑ σ∈ s, ∑ τ∈ s,P.c (j,σ) (j,τ)
open Classical
variable {s:Finset (Gal(K/ℚ))} {σ:Gal(K/ℚ)}
lemma contact_insert (h:σ∉ s):
  P.contact j (insert σ s)= (∑ τ∈ s,P.c (j,σ) (j,τ))* 2+ P.contact j s:=by
 unfold contact
 simp only [Finset.sum_insert h,P.c_self,zero_add,Finset.sum_add_distrib]
 rw [show (∑ τ∈ s,P.c (j,τ) (j,σ))= ∑ τ∈ s,P.c (j,σ) (j,τ) from
  Finset.sum_congr rfl (fun _ _=> P.c_symm ..)]
 ring
lemma mult_rest (h:σ∉ s):
  mult (P.B j m σ) (∏ τ∈ s,P.B j m τ)=
   P.q^ ((∑ τ∈ s,P.c (j,σ) (j,τ))* (m*m)):=by
 have d {τ} (ht:τ∈ s):(j,σ)≠ (j,τ):=by rintro e; cases e; contradiction
 rw [mult_prod (fun _ ht=> (P.beta_beta (d ht)).powers _ _),Finset.sum_mul,
  ← Finset.prod_pow_eq_pow_sum]
 apply Finset.prod_congr rfl
 intro τ ht
 rw [(P.beta_beta (d ht)).mult_powers,P.mult_beta_beta (d ht),← pow_mul]
lemma sep_sq:
  rix (P.lat (P.X j^ m)) (P.sep j m)^ 2=
   P.q^ (P.contact j Finset.univ* (m*m)):=by
 rw [sep, ← P.prod_B]
 suffices ∀ s:Finset (Gal(K/ℚ)),
   rix (P.lat (∏ σ∈ s,P.B j m σ)) (⨅ σ∈ s,P.lat (P.B j m σ))^ 2=
    P.q^ (P.contact j s* (m*m)) by
  simpa using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty=> simp [P.lat_one,rix_of_le,contact]
 | insert σ s h ih=>
  have k:P.lat (∏ σ∈ s,P.B j m σ)≤ ⨅ σ∈ s,P.lat (P.B j m σ):=
   le_iInf₂ (fun _ h=> P.lat_mono (Finset.dvd_prod_of_mem _ h))
  rw [Finset.prod_insert h,Finset.iInf_insert,(P.fork_B j m h).rix_relax k,
   mul_pow,P.mult_rest j m h,ih, ← pow_mul, ← pow_add,P.contact_insert j h]
  ring_nf
lemma linked_sep:Linked (P.lat (P.X j^ m)) (P.sep j m):=by
 apply linked_of_le (P.lat_sep ..)
 exact pow_ne_zero_iff (by decide:2≠ 0) |>.mp (P.sep_sq j m ▸ pow_ne_zero _ P.q_ne)
variable [IsGalois ℚ K]
lemma contact_mass:
  P.contact j Finset.univ* P.μ=
   Module.finrank ℚ K* ((p.val:ℝ)^(-j.val)* diffLog K p):=by
 rw [contact,Nat.cast_sum,Finset.sum_mul]
 simp_rw [Nat.cast_sum,P.c_sum]
 rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ, ← Nat.card_eq_fintype_card,
  IsGalois.card_aut_eq_finrank]
lemma gap_sep:
  P.gap (P.lat (P.X j^ m)) (P.sep j m)=
   m^2* Module.finrank ℚ K* ((p.val:ℝ)^(-j.val)* diffLog K p)/ 2:=by
 rw [P.gap_eq (P.lat_sep ..),len]
 have e:=congrArg (fun a:ℕ=> Real.log a* P.factor) (P.sep_sq j m)
 simp only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at e
 have f:Real.log P.q* P.factor= P.μ:=
  mul_div_cancel₀ _ P.log_q_pos.ne'
 linear_combination e/2+ (P.contact j Finset.univ:ℝ)* (m:ℝ)^2/2* f+
  (m:ℝ)^2/2* P.contact_mass j
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {P} {ι:Type} [Fintype ι]
 (A B:Matrix ι ι P.F)
lemma penNib_mul:penNib (A*B)= (penNib A).comp (penNib B):=
 LinearMap.ext (fun x=> (Matrix.mulVec_mulVec x A B).symm)
lemma penNib_add:penNib (A+B)= penNib A+ penNib B:=
 LinearMap.ext (Matrix.add_mulVec A B)
lemma penNib_sub:penNib (A-B)= penNib A- penNib B:=
 LinearMap.ext (Matrix.sub_mulVec A B)
lemma penNib_smul (a:P.F):penNib (a• A)= a• penNib A:=
 LinearMap.ext (fun _=> Matrix.smul_mulVec ..)
lemma penNib_one [DecidableEq ι]:penNib (1:Matrix ι ι P.F)= .id:=
 LinearMap.ext Matrix.one_mulVec
variable (P)
def float (A:Matrix ι ι K):Matrix ι ι P.F:=A.map P.κ
lemma float_mul (A B:Matrix ι ι K):P.float (A*B)= P.float A* P.float B:=
 Matrix.map_mul
omit [Fintype ι] in
lemma float_one [DecidableEq ι]:P.float (1:Matrix ι ι K)= 1:=
 Matrix.map_one _ (map_zero _) (map_one _)
def mast (q:Nat.Primes) (e:ℤ):P.Fˣ:=
 ((P.κ.isUnit_map (isUnit_iff_ne_zero.mpr
  (show (q.val:K)^e≠ 0 from zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero))))).unit
lemma mast_val (q e):(P.mast q e:P.F)= P.κ ((q.val:K)^e):=rfl
omit [Fintype ι] in
lemma float_pow [DecidableEq ι] (q:Nat.Primes) (e:ℤ):
  P.float ((q.val:K)^e• (1:Matrix ι ι K))=
   (P.mast q e:P.F)• (1:Matrix ι ι P.F):=by
 rw [← P.float_one,mast_val]
 ext i j; exact map_mul P.κ _ _
lemma mast_add (q e f):P.mast q (e+f)= P.mast q e* P.mast q f:=by
 apply Units.ext
 simp [mast_val,zpow_add₀ (by exact_mod_cast q.prop.ne_zero:(q.val:K)≠ 0)]
lemma mast_as (q e) (u:P.Fˣ) (h:(u:P.F)= q.val):P.mast q e= u^ e:=by
 let f:ℤ →+ Additive P.Fˣ:=
  AddMonoidHom.mk' (fun e=> Additive.ofMul (P.mast q e)) (fun e n=> P.mast_add q e n)
 have l:P.mast q e= P.mast q 1^ e:=by
  have m:=map_zsmul f e 1
  rw [zsmul_eq_mul,mul_one,Int.cast_id] at m
  exact m
 rw [l,show P.mast q 1= u by apply Units.ext; simp [mast_val,h]]
lemma mast_p (e):P.mast p e= P.pp^ e:=
 P.mast_as p e P.pp (by simp [pp_val,pi])
lemma mast_off {q} (hq:q≠ p) (e) (L:P.Lattice):
  (WPrism.move (P.mast q e) L)= L:=by
 have unit:IsUnit (q.val:P.T):=by
  have h:=P.nat_unit q.val
   ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).not.mpr (fun e=> hq (Subtype.ext e.symm)))
  simpa using h.map (Over.ofL K)
 rw [P.mast_as q e (Units.map P.ι.toMonoidHom unit.unit) (by simp), ← map_zpow]
 generalize unit.unit^ e= b
 let g:=Units.map P.ι.toMonoidHom
 change (WPrism.move (g b) L)= L
 refine le_antisymm (scale_ι (b:P.T) L) ?_
 rw [← shift_le_shift ((g b)⁻¹),shift_inv, ← map_inv]
 exact scale_ι ((b⁻¹:P.Tˣ):P.T) L
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip MeasureTheory Momentum
variable {F:Frame S}
def gapMass (c m:Pair F.M):ℝ:= ‖m.site-c.site‖/(c.score-1-m.score)
structure Craft (F:Frame S) (c m:Pair F.M) (t v:Finset (Pair F.M)):Prop where
 low:m.score< c.score- 1
 center:c∈ t
 subset:t⊆ v
 new {p} (hp:p∈ v) (hn:p∉ t) (k):
  min (p.profile k) (m.profile k)≤ c.profile k
 sites (A:Book F.M) (s:Split F.M)
  (h:A.sites= spots t) (g:s.B.sites= spots v) (l:s.lo= m):
  SplitSites F A s
namespace Craft
variable {c m:Pair F.M} {t v:Finset (Pair F.M)}
 (C:Craft F c m t v)
 {d ε:ℝ} {A B:Book F.M}
include C
lemma gapMass_nonneg:0≤ gapMass c m:=by
 unfold gapMass; exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr C.low.le)
lemma diff_bound (hd:0≤ d) (he:0< ε)
   (hA:Round t (-ε) 0 A) (hB:Round v d (d+ε) B) (k):
   min (B.profile k) (m.profile k)- A.profile k≤ d+2*ε:=by
 obtain ⟨p,hp,E⟩:=hB.above k
 by_cases hn:p∈ t
 · linarith only [E,hA.below hn k,min_le_left (B.profile k) (m.profile k)]
 · have h:=C.new hp hn k
   have l:=hA.below C.center k
   rcases le_total (p.profile k) (m.profile k) with h'|h'
   · rw [min_eq_left h'] at h
     linarith only [h,l,E,min_le_left (B.profile k) (m.profile k)]
   · rw [min_eq_right h'] at h
     linarith only [h,l,hd,he,min_le_right (B.profile k) (m.profile k)]
lemma price_bound (hd:0≤ d) (he:0< ε) (he1:ε≤ 1)
  (hA:Round t (-ε) 0 A) (hB:Round v d (d+ε) B):
  ∫ k,max 0 (min (B.profile k) (m.profile k)- A.profile k) ∂Λ F.M≤
   (d+2*ε)*gapMass c m:=by
 let U:={k | c.score-1-m.score< ⟪m.site-c.site,k⟫}
 have meas:MeasurableSet U:=measurableSet_halfspace _ _
 have mass:Λ F.M U= ENNReal.ofReal (gapMass c m):=
  Λ_halfspace _ (sub_pos.mpr C.low)
 have real:(Λ F.M).real U= gapMass c m:=by
  rw [Measure.real,mass,ENNReal.toReal_ofReal C.gapMass_nonneg]
 calc
  _≤ ∫ k,U.indicator (fun _=> d+2*ε) k ∂Λ F.M:=by
   refine integral_mono_of_nonneg (Eventually.of_forall fun _=> le_max_left ..)
     ((integrable_indicator_iff meas).mpr (integrableOn_const (by simp [mass])))
     (Eventually.of_forall fun k=> ?_)
   by_cases hk:k∈ U
   · rw [indicator_of_mem hk]
     exact max_le (by positivity) (C.diff_bound hd he hA hB k)
   · rw [indicator_of_notMem hk]
     have g:=hA.below C.center k
     simp only [Pair.profile] at g ⊢
     simp only [U,mem_ofPred_eq,inner_sub_left,not_lt] at hk
     apply max_le le_rfl
     exact sub_nonpos.mpr ((min_le_right _ _).trans (by linarith only [g,hk,he1]))
  _= _:=by rw [integral_indicator meas,setIntegral_const,real,smul_eq_mul,mul_comm]
lemma make (hd:0≤ d) {b} (hb:d*gapMass c m< b):
  ∃ (A:Book F.M) (s:Split F.M),
   (SplitGood F A s∧ splitBill F A s≤ b)∧
   (∀ p∈ A.pairs,Under p t)∧
   (∀ p∈ v,Under (bump d p) s.B.pairs)∧
   s.lo= m:=by
 obtain ⟨ε,he,he1,budget⟩: ∃ ε> (0:ℝ),ε≤ 1∧ (d+2*ε)*gapMass c m≤ b:=by
  have f:Continuous fun ε=> (d+2*ε)*gapMass c m:=by fun_prop
  have: ∀ᶠ ε in 𝓝[>] (0:ℝ),(d+2*ε)*gapMass c m< b:=
   (f.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hb))
  obtain ⟨ε,hε,h⟩:=((eventually_mem_set.mpr
   (Ioc_mem_nhdsGT (show (0:ℝ)< 1 by norm_num))).and this).exists
  exact ⟨ε,hε.1,hε.2,h.le⟩
 obtain ⟨A,hA⟩:=round_book ⟨_,C.center⟩ (neg_neg_of_pos he)
 obtain ⟨B,hB⟩:=round_book ⟨_,C.subset C.center⟩ (lt_add_of_pos_right d he)
 have low:m.score< A.row.score:=C.low.trans_le
  ((show c.score- 1≤ c.score+ -ε by linarith only [he1]).trans (hA.low C.center).score_le)
 let s:Split F.M:=⟨B,m,C.low.trans_le
  ((show c.score-1≤ c.score by linarith).trans (hB.over hd (C.subset C.center)).score_le)⟩
 refine ⟨A,s,⟨?_,(C.price_bound hd he he1 hA hB).trans budget⟩,
  fun _=> hA.under,fun _=> hB.low,rfl⟩
 refine ⟨?_,low,C.sites A s hA.sites hB.sites rfl,_,C.diff_bound hd he hA hB⟩
 intro p hp
 obtain ⟨q,hq,f⟩:=hA.under hp
 exact (hB.over hd (C.subset hq)).weaken f
end Craft
def slack (n:ℕ):ℝ:=1/ (n+ 1:ℝ)
lemma slack_pos (n):0< slack n:=by unfold slack; positivity
lemma slack_small {ε} (h:0< ε): ∀ᶠ n in atTop,slack n≤ ε:=
 tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h)
variable {T V:Lines F} {d:ℕ→ ℝ} {c m:Line F.M}
structure Promise (V:Lines F) (d:ℕ→ ℝ) (m:Line F.M) (R:Recipe F T):Prop where
 lo: ∀ᶠ n in atTop,(m n).Fits (R.s n).lo
 row (p) (hp:p∈ V): ∀ᶠ n in atTop,Under (bump (d n) (p n)) (R.s n).B.pairs
lemma eventual_choice {X:Type*} {P:ℕ→ X→ Prop}
  (h: ∀ᶠ n in atTop, ∃ x,P n x): ∃ a:ℕ→ X, ∀ᶠ n in atTop,P n (a n):=by
 obtain ⟨_,x,-⟩:=h.exists
 exact ⟨fun n=> if g: ∃ x,P n x then g.choose else x,h.mono fun _ hn=> by
  beta_reduce; rw [dite_eq_left hn]; exact hn.choose_spec⟩
lemma promising
  (h: ∀ᶠ n in atTop,Craft F (c n) (m n) (level T n) (level V n)∧
   0≤ d n∧ d n* gapMass (c n) (m n)< slack n):
  ∃ R:Recipe F T,Promise V d m R:=by
 have ex:=h.mono fun _ hn=> hn.1.make hn.2.1 hn.2.2
 obtain ⟨A,hA⟩:=eventual_choice ex
 obtain ⟨s,hs⟩:=eventual_choice hA
 let R:Recipe F T:={
  A:=A
  s:=s
  good:=hs.mono fun _ hn=> ⟨hn.1.1,hn.2.1⟩
  bill:=fun _ he=> (hs.and (slack_small he)).mono fun _ hn=>
   hn.1.1.2.trans (by simpa using hn.2)
 }
 exact ⟨R,hs.mono (fun n hn=> by
  change (m n).Fits (s n).lo
  rw [hn.2.2.2]; exact fits_refl _),
  fun _ hp=> hs.mono fun _ hn=> hn.2.2.1 _ (to_level hp _)⟩
lemma gap_small (p:Pair F.M) (x:F.M) (d ε:ℝ) (he:0< ε):
  ∃ a< p.score-1,d* gapMass p ⟨x,a⟩< ε:=by
 obtain ⟨b,hb⟩:=exists_gt (max 0 (d* ‖x-p.site‖/ε))
 refine ⟨p.score- 1- b,by exact sub_lt_self _ (lt_of_le_of_lt (le_max_left _ _) hb),?_⟩
 change d* (‖x-p.site‖/(p.score-1-(p.score-1-b)))< ε
 rw [sub_sub_cancel,← mul_div_assoc]
 have b0:=(max_lt_iff.mp hb).1
 have b1:=(div_lt_iff₀ he).mp (max_lt_iff.mp hb).2
 exact (div_lt_iff₀ b0).mpr (by linarith only [b1])
lemma promise_error (hc:c∈ T) (u:ℕ→ F.M):
  ∃ (a:ℕ→ ℝ) (R:Recipe F T),
   Promise T (fun n=> n) (fun n=> ⟨u n,a n⟩) R:=by
 choose a ha hb using fun n=> gap_small (c n) (u n) n _ (slack_pos n)
 refine ⟨a,promising (c:=c) (Eventually.of_forall fun n=> ?_)⟩
 refine ⟨⟨ha n,to_level hc _,le_rfl,fun h g=> (g h).elim,?_⟩,Nat.cast_nonneg _,hb n⟩
 exact fun _ _ h g _=> .inr (.inl (g.trans h.symm))
variable {x h:ℝ} {f:Fence F}
def Allowed (T:Lines F) (x h:ℝ) (f:Fence F):=
 (∃ a:ℕ→ ℝ,(fun n=> (⟨f.loc x n,a n⟩:Pair F.M))∈ T)∨
  (T= {axis F x h}∧ ∃ r,f= east F r)
lemma spots_level_insert (T:Lines F) (p:Line F.M) (n):
  spots (level (insert p T) n)= insert (p n).site (spots (level T n)):=by
 simp [level,spots,Set.image_insert_eq]
lemma exact_craft (hc:axis F x h∈ T) (hf:0≤ f.b) (ok:Allowed T x h f)
   (n) (hn:0< n):
   Craft F (axis F x h n) (f.line x (h-2) n) (level T n)
     (level (insert (f.flip.line x (h-2)) T) n):=by
 refine ⟨?_,to_level hc _,?_,?_,?_⟩
 · change h- 2- n*f.b< h-1
   linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hf]
 · simp [level]
 · intro p hp hnot k
   rw [level,Finset.image_insert] at hp
   rcases Finset.mem_insert.mp hp with rfl|h'
   · rw [Fence.line_profile,Fence.line_profile,axis_profile]
     simp only [Fence.flip,inner_neg_left]
     apply min_le_iff.mpr; by_cases h:0≤ (n:ℝ)*(⟪f.u,k⟫ - f.b); · left; linarith
     · right; linarith
   · exact (hnot h').elim
 · intro A s hA hB hm
   rcases ok with ⟨a,ha⟩ | ⟨rfl,r,rfl⟩
   · left
     rw [hA,hm]
     exact ⟨_,to_level ha n,rfl⟩
   · rw [spots_level_insert,← hA] at hB
     have spotsA:A.sites= {Scene.xy x 0}:=by
       simp [hA,spots,level,axis,rod]
     right; right
     refine ⟨-(n:ℝ)+x,x,n+x,by linarith only [Nat.cast_pos (α:=ℝ) |>.mpr hn],by linarith only [Nat.cast_pos (α:=ℝ) |>.mpr hn],spotsA,?_,?_⟩
     · change s.B.sites= insert ((west F r).loc x n) A.sites at hB
       rw [hB,west_loc,core_xy,spotsA,Set.pair_comm]
     · rw [hm]; exact (east_loc ..).trans (core_xy ..)
lemma promise_exact (hc:axis F x h∈ T) (hf:0≤ f.b) (ok:Allowed T x h f):
  ∃ R:Recipe F T,Promise (insert (f.flip.line x (h-2)) T) (fun _=> 0) (f.line x (h-2)) R:=
 promising ((eventually_gt_atTop 0).mono fun n hn=>
  ⟨exact_craft hc hf ok n hn,le_rfl,by rw [zero_mul]; exact slack_pos n⟩)
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype L] [Fintype J] [PrismAPI] [IsGalois ℚ K]
variable {n:ℕ} {s:Stamp} {A:Cols K L J} {d:𝓞 K} {x:Desk P α}
 {f:α→ Letter K L J} {k:Kit K} {b:ℝ}
 {u:J→ ℝ} {v:ℝ}
theorem rightward (hd:d≠ 0) (h:(mark P n s A d).check x f)
  (e:x.Vanish (Prod.fst∘ f)) (σ:(Gal(K/ℚ))) (i:L):
  x.Tagged (entry n s σ) (fun a=> (f a).2 i):=by
 let m:=hue P n s σ
 have mark:m.check x (fun a=> form A d σ (f a) i):=h σ i
 have gone:m.check x (fun a=> columns A d σ (f a).1 i):=
  m.vanish (e.comp (fun a=> columns A d σ a i))
 apply (m.mul hd (f:=fun a=> (f a).2 i)).mp
 convert m.add mark gone using 1
 funext a
 simp [form]
def utility (n:ℕ) (s:Stamp) (b:ℝ) (u:J→ ℝ) (v overhead:ℝ):=
 (∑ j,u j)+ Nat.card J* 2+
  (max 0 (v- n* (s.t* s.ell))+ slush n b 1 v overhead)
variable [Grading P] [Harvest P]
theorem guest_inj (hd:d≠ 0) (hu: ∀ j,0≤ u j) (hv:0≤ v) (hb:s.t≤ b)
   (bd: ∀ a,bound k u v (f a))
   (tag:(mark P n s A d).check x f) (inj:Function.Injective f):
   x.e≤ ((((finrank ℚ K:ℝ))* Nat.card L))* utility n s b u v k.surcharge:=by
 let r:=x.reveal (Prod.fst∘ f)
 have tag' :=(mark P n s A d).carry tag (r.kernel.carry.comp f)
 have tagged:=rightward hd tag' r.kernel.vanish
 have l:r.k.e≤ r.k.H (Prod.snd∘ f):=by
   rw [← r.k.H_inj inj, ← zero_add (r.k.H (Prod.snd∘ f)), ← r.kernel.trivial]
   exact r.k.ctx.ent_pair_le _ _
 rw [utility,mul_add,show x.e= x.H (Prod.fst∘ f)+ r.k.e by rw [r.kernel.e]; ring]
 refine add_le_add ?_ (l.trans ?_)
 · rw [← show (∑ j,(u j+ 2))= (∑ j,u j)+ Nat.card J* 2 by
    simp [Finset.sum_add_distrib],Finset.mul_sum]
   exact (subarray ..).trans (Finset.sum_le_sum fun j _=>
    trim_cap (k:=k) (fun a=> (bd a).1 j) (hu j) x)
 · simpa using ceiling (k:=k) (f:=Prod.snd∘ f) (fun _:Unit=> s) n r.k
    (fun _ _ ne=> (ne rfl).elim) (fun _=> hb) hv (fun a=> (bd a).2) (fun _=> tagged)
theorem guest (hd:d≠ 0) (hu: ∀ j,0≤ u j) (hv:0≤ v) (hb:s.t≤ b)
  (bd: ∀ a,bound k u v (f a))
  (tag:(mark P n s A d).check x f):
  x.H f≤ ((((finrank ℚ K:ℝ))* Nat.card L))* utility n s b u v k.surcharge:=by
 obtain ⟨y,h⟩:=Grading.image x f
 rw [← h.e]
 exact guest_inj hd hu hv hb (by rintro ⟨_,a,rfl⟩; exact bd a)
  ((mark ..).carry tag h.carry) Subtype.val_injective
theorem guest_batch (hd:d≠ 0) (hu: ∀ j,0≤ u j) (hv:0≤ v) (hb:s.t≤ b)
  {u' :J→ ℝ} {v'} (l: ∀ j,u' j≤ u j) (l' :v'≤ v)
  (B:Batch P k n s A d u' v'):
  B.floor≤ ((((finrank ℚ K:ℝ))* Nat.card L))* utility n s b u v k.surcharge:=by
 rw [Load.floor,div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos)]
 apply (subarray ..).trans
 simpa using (Finset.sum_le_sum (s:=Finset.univ) fun i _=>
  guest hd hu hv hb (fun a=> bound_mono (B.bound i a) l l') (B.tag i))
end Rect
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable {k:Kit K} {d:𝓞 K} {g q v:ℝ}
set_option maxHeartbeats 1000000 in
theorem fits_scalar {x:Rod K L} (h:Frost.Fits k v x):
  Frost.Fits k (v+ Square.house (d:K)+ 2*k.surcharge) (d• x):=by
 rintro ⟨i,j⟩
 rw [show v+ Square.house (d:K)+ 2*k.surcharge=
  k.surcharge+ (Square.house (d:K)+ (k.surcharge+ v)) by ring]
 have hx (σ:Arch K): ‖σ (x i:K)‖ ≤ exp (k.surcharge+ v):=
  k.size_fwd (x:=x i) (w:=v) (fun r=> h ⟨i,r⟩) σ
 have hd (σ:Arch K): ‖σ ((d* x i:𝓞 K):K)‖ ≤
   exp (Square.house (d:K)+ (k.surcharge+ v)):=by
  change ‖σ ((d:K)* (x i:K))‖ ≤ _
  rw [map_mul,norm_mul,exp_add]
  exact mul_le_mul (Square.le_house σ (d:K)) (hx σ) (norm_nonneg _) (exp_nonneg _)
 exact k.size_bwd (x:=d* x i) (w:=Square.house (d:K)+ (k.surcharge+ v)) hd j
structure Room (a:Cols K L J) (d:𝓞 K) (u:J→ ℝ) (v q:ℝ):Prop where
 ok:Coherent a d
 nn:0≤ q
 left (j σ):u j+ rowHt ((d:K)• a j σ)≤ q
 right:v+ Square.house (d:K)≤ q
def curtain (k:Kit K) (J:Type) (q g:ℝ):=
 q+ 2*k.surcharge+ log (Nat.card J+ 1)+ g+ 10
theorem curtain_ge:q+ g+ 10≤ curtain k J q g:=by
 unfold curtain
 linarith [k.surcharge_nonneg,log_nonneg
  (show 1≤ (Nat.card J:ℝ)+ 1 by simp)]
variable [Fintype J] [Fintype L] {a:Cols K L J} {u:J→ ℝ}
theorem Room.size (h:Room a d u v q) {p:Letter K L J}
  (bd:bound k u v p) (σ:(Gal(K/ℚ))):
  Frost.Fits k (curtain k J q g- g- 4) (form a d σ p):=by
 intro i
 let t:=q+ 2*k.surcharge
 have left j:Frost.Fits k t (Track.act ((d:K)• a j σ) (p.1 j)):=
  fits_mono (k.size_act (h.ok.2 j σ) (bd.1 j)) (add_le_add (h.left ..) le_rfl)
 have right:Frost.Fits k t (d• p.2):=
  fits_mono (fits_scalar bd.2) (add_le_add h.right le_rfl)
 change |(k.coord L (d• p.2- ∑ j,Track.act ((d:K)• a j σ) (p.1 j)) i:ℝ)| ≤ _
 rw [map_sub,Pi.sub_apply,Int.cast_sub,map_sum,Finset.sum_apply,Int.cast_sum]
 calc
  _≤ exp t+ ∑ _j:J,exp t:=
   (abs_sub ..).trans (add_le_add (right i) ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun j _=> left j i)))
  _= exp (t+ log (Nat.card J+ 1)):=by
   rw [exp_add t,exp_log (by positivity)]
   simp; ring
  _≤ _:=exp_le_exp.mpr (by unfold curtain t; linarith)
end Rect
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Collision
set_option synthInstance.maxSize 2048 in
abbrev gR:=QS 700000
set_option synthInstance.maxSize 2048 in
def Rad (ε:(NSA.fixed ℝ)):Prop:=
 0< ε∧ (OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1))∧ gR.Mod ε⁻¹
end Collision
namespace Assembly.Cab
variable (d:Recipe) (q:Strip) (j:d.Run) (ε:(NSA.fixed ℝ))
set_option synthInstance.maxSize 2048 in
def page (s:Slot):=(F.stage ε y₀ s).vote d q (j.val+ 1) ε (iid lane)
set_option synthInstance.maxSize 2048 in
structure Wavy (χ:Window.Color) (A:(z.main.X (q.slot ε)).Flag):Prop where
 near:A.Nudged (F.lamp (q.slot ε) y₀) (ε* std (q.D d)/ 4)
 steady (u):z.main.Stable (q.slot ε) gR (A.cut u)
 replay (m:z.main.G.Mod ε⁻¹):Dark gR (A.scale ε⁻¹ m)
  ((F.twist χ (q.slot ε))• F.page d q j ε (q.slot ε))
set_option synthInstance.maxSize 2048 in
def ideal (χ:Window.Color):(z.main.X (q.slot ε)).Flag:=
 @Classical.epsilon _ ⟨0⟩ (F.Wavy d q j ε χ)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
variable {L:Type}
open Sharp
structure Wheel (P:Setup K S) (L:Type) where
 I:Type
 [finite:Fintype I]
 [nonempty:Nonempty I]
 α:Type
 x:Desk P α
 rods:α→ I→ Rod K L× Rod K L
 pads:α→ I→ (Gal(K/ℚ))→ Rod K L
 inj: ∀ a b,rods a= rods b→ pads a= pads b→ a= b
instance cabLaunchInst0416x1:(fun {t:Sort _} (_:t)=> t) (@Wheel.finite):= @Wheel.finite
instance cabLaunchInst0416x2:(fun {t:Sort _} (_:t)=> t) (@Wheel.nonempty):= @Wheel.nonempty
def dutyB (k:Kit K) (s:Stamp) (n:ℕ) (c g w:ℝ):=
 duty s n c g (k.surcharge+w) (discFactor (s.m n)* (rdLog K/ 2))
structure Wheel.Ready (r:Wheel P L) (k:Kit K) (s:Stamp) (n:ℕ)
  (c g u v w:ℝ):Prop where
 tag (i σ j):r.x.Tagged (entry n s σ) (fun a=> r.pads a i σ j)
 pad (a i σ):Tin.Box (k.coord L) w (r.pads a i σ)
 bound (a i):Bounds k u v (r.rods a i)
 ent:((((finrank ℚ K:ℝ))* Nat.card L))* (u+ v+ (((finrank ℚ K:ℝ))*w- bill s n g ((finrank ℚ K:ℝ))))≤ r.x.e/ Nat.card r.I
 ht:r.x.ht/ Nat.card r.I≤ ((((finrank ℚ K:ℝ))* Nat.card L))* dutyB k s n c g w
variable [Grading P] (k:Kit K) {I:Type} [Fintype I] [Nonempty I]
 [Fintype L] [Nonempty L]
lemma rod_block (w:ℝ):
  ∃ (α:Type) (x:Desk P α) (f:α→ I→ Rod K L),
   Function.Injective f∧ (∀ a i,Fits k w (f a i))∧
   ((((finrank ℚ K:ℝ))* Nat.card L))* w≤ x.e/ Nat.card I∧ x.ht≤ 0:=by
 obtain ⟨x,e,h⟩:=Grading.fresh (P:=P) (I→ L× Arch K→ Tin.X w)
 refine ⟨_,x,fun a i=> Tin.embed (k.coord L) w (a i),
  fun _ _ eq=> funext fun i=> Tin.injective _ _ (congrFun eq i),
  fun a i j=> (Tin.box_embed _ w (a i) j).abs.le,?_,h.le⟩
 rw [e,Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,
  log_pow,log_pow,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Nat.card_pos).ne']
 simp only [Tin.X,Fintype.card_prod,Fintype.card_fin,Arch,Nat.card_eq_fintype_card,Embeddings.card,
  Nat.cast_mul]
 rw [mul_comm ((finrank ℚ K:ℝ))]
 exact mul_le_mul_of_nonneg_left (Tin.log_side_lo w) (by positivity)
variable [PrismAPI] [IsGalois ℚ K]
lemma spin (s:Stamp) {n:ℕ} (hn:0< s.m n) {c:ℝ} (pack:Packets P c)
   (u v:ℝ) {w g:ℝ} (hw:10≤ w) (hg:1≤ g):
   ∃ r:Wheel P L,r.Ready k s n c g u v w:=by
 classical
 choose a sw en ht using fun σ=> mono_paint pack k s hn hw hg σ
 obtain ⟨J,fJ,nJ,b,copy⟩:=align L a
 have sw' (σ):=(sw σ).copy (copy σ)
 obtain ⟨α,x,l,il,bl,el,hl⟩:=rod_block (P:=P) (I:=J) (L:=L) k u
 obtain ⟨β,y,r,ir,br,er,hr⟩:=rod_block (P:=P) (I:=J) (L:=L) k v
 let z σ:=(b σ).desk
 let X:=x.pair y
 let Y:=Desk.pi z
 let wheel:Wheel P L:={
   I:=J
   α:=_
   x:=X.pair Y
   rods:=fun a i=> (l a.1.1 i,r a.1.2 i)
   pads:=fun a i σ j=> (b σ).signal (a.2 σ) (i,j)
   inj:=fun _ _ e h=> Prod.ext (Prod.ext
    (il (funext fun i=> congrArg Prod.fst (congrFun e i)))
    (ir (funext fun i=> congrArg Prod.snd (congrFun e i))))
    (funext fun σ=> (b σ).inj (funext fun ij=>
     congrFun (congrFun (congrFun h ij.1) σ) ij.2))
 }
 have tot (p:ℝ):((((finrank ℚ K:ℝ))* Nat.card L))* p= ∑ _:(Gal(K/ℚ)),Nat.card L* p:=by
   rw [Finset.sum_const,Finset.card_univ, ← Nat.card_eq_fintype_card (α:=(Gal(K/ℚ))),
    IsGalois.card_aut_eq_finrank,nsmul_eq_mul,mul_assoc]
 refine ⟨wheel,⟨?_,(fun _ i σ j=> (sw' σ).mem _ (i,j.1) _),
   (fun _ _=> ⟨bl _ _,br _ _⟩), ?_,?_⟩⟩
 · intro i σ j
   let f a:=(b σ).signal a (i,j)
   let m:=hue P n s σ
   exact m.carry (m.carry ((sw' σ).tag (i,j)) ((Desk.carry_pi z σ).comp f))
    ((X.carry_snd Y).comp (fun y=> f (y σ)))
 · change _≤ ((x.pair y).pair (Desk.pi z)).e/ Nat.card J
   rw [Desk.e_pair,Desk.e_pair,add_div,add_div,mul_add,mul_add]
   refine add_le_add (add_le_add el er) ?_
   rw [Desk.e_pi,Finset.sum_div,tot]
   refine Finset.sum_le_sum fun σ _=> ?_
   rw [batch_units L (b σ)]
   exact mul_le_mul_of_nonneg_left ((en σ).trans_eq (copy σ).e.symm) (by positivity)
 · have high:(X.pair Y).ht≤ ∑ σ,(z σ).ht:=
    (X.ht_pair Y).trans ((add_le_of_nonpos_left
     ((x.ht_pair y).trans (add_nonpos hl hr))).trans (Desk.ht_pi z))
   change (X.pair Y).ht/ Nat.card J≤ _
   apply (div_le_div_of_nonneg_right high (by positivity)).trans
   rw [Finset.sum_div,tot]
   refine Finset.sum_le_sum fun σ _=> ?_
   rw [batch_units L (b σ)]
   exact mul_le_mul_of_nonneg_left ((copy σ).h.trans (ht σ)) (by positivity)
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
set_option synthInstance.maxSize 2048 in
structure Cabin (_:WPrism v J) where
 j:Shift J
 m:ℕ
namespace Cabin
variable {P} (X:Cabin P)
def code:=P.X X.j^ X.m
def beta:=P.B X.j X.m
def ghost:=P.I X.code
def lat:=P.lat X.code
def sep:=P.sep X.j X.m
def ratio:=P.ratio X.j X.m
def rack (i:Fin 3):=if i= 0 then X.lat else if i= 1 then X.sep else X.ratio
def berth (a:Gauge):=(WPrism.move (P.pp^ a.shift) (X.rack a.shape))
lemma rack_mono:Monotone X.rack:=by
 intro i j h
 rcases h.eq_or_lt with rfl|l
 · exact le_rfl
 fin_cases i<;> fin_cases j<;> try contradiction
 · exact P.lat_sep ..
 · exact (P.lat_sep ..).trans (P.sep_ratio ..)
 · exact P.sep_ratio ..
lemma on (i):P.On X.code (X.rack i):=
 (P.on_lat X.code).mono (X.rack_mono (Fin.zero_le _))
lemma on_berth (a):P.On X.code (X.berth a):=
 (X.on _).shift _
lemma ghost_shift (u):(WPrism.move u X.ghost)= X.ghost:=P.I_shift ..
lemma berth_zero (i):X.berth ⟨i,0⟩= X.rack i:=by simp [berth,shift_one]
lemma berth_twist (a:Gauge) (e:ℤ):
  X.berth ⟨a.shape,a.shift+ e⟩= (WPrism.move (P.pp^ e) (X.berth a)):=by
 rw [add_comm]; simp [berth,zpow_add,shift_mul]
lemma scale_sep {x} (hx:x∈ X.sep) {i:Fin 3} (h:1≤ i):
   (WPrism.scale x (X.rack i))≤ X.rack i:=by
 rcases show i= 1∨ i= 2 by omega with rfl|rfl
 · exact P.sep_scale _ _ hx
 · exact P.ratio_scale _ _ hx
lemma code_off (h:X.m= 0):X.code= 1:=by simp [code,h]
lemma ghost_off (h:X.m= 0):X.ghost= ⊤ :=by
 rw [ghost,X.code_off h]
 ext
 simp [mem_I,atX_zero]
lemma top_off {L} (h:X.m= 0) (k:X.ghost≤ L):L= ⊤ :=
 top_unique (by rwa [← X.ghost_off h])
def Part (Y:Cabin P):=X.m= 0∨ X.j= Y.j∧ X.m≤ Y.m
variable {X} {Y:Cabin P}
lemma Part.code (h:X.Part Y):X.code∣ Y.code:=by
 rcases h with l|⟨e,l⟩
 · rw [X.code_off l]; exact one_dvd _
 · unfold Cabin.code; rw [e]; exact pow_dvd_pow _ l
lemma Part.beta (h:X.Part Y) (σ):X.beta σ∣ Y.beta σ:=by
 unfold Cabin.beta
 rcases h with l|⟨e,l⟩
 · simp [B,l]
 · rw [e]; exact pow_dvd_pow _ l
lemma Part.ghost (h:X.Part Y):Y.ghost≤ X.ghost:=P.I_mono h.code
lemma Part.rack (h:X.Part Y) (i):
   Y.rack i⊔ X.ghost= X.rack i:=by
 rcases h with l|⟨e,l⟩
 · rw [X.top_off l (X.on i),X.ghost_off l,sup_top_eq]
 simp only [Cabin.rack,lat,sep,ratio,Cabin.ghost,Cabin.code,e]
 split
 · exact P.lat_pad (pow_dvd_pow _ l)
 split
 · exact P.sep_pad _ _ l
 · exact P.ratio_pad _ _ l
lemma Part.berth (h:X.Part Y) (a):
  Y.berth a⊔ X.ghost= X.berth a:=by
 rw [Cabin.berth,Cabin.berth,← h.rack,shift_sup,X.ghost_shift]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {T V:Lines F} {p m:Line F.M} {x y h a:ℝ}
lemma Tapped.sub (hz:W.Tapped F z T) (hw:W.Tapped F w T):W.Tapped F (z-w) T:=
 fun _ hp=> (hz _ hp).sub (hw _ hp)
lemma tapped_insert:
 W.Tapped F z (insert p T)↔ W.Tap z (plot F p)∧ W.Tapped F z T:=by simp [Tapped]
lemma tapped_union:
 W.Tapped F z (T∪ V)↔ W.Tapped F z T∧ W.Tapped F z V:=by simp [Tapped,or_imp,forall_and]
lemma tapped_singleton:
 W.Tapped F z {p}↔ W.Tap z (plot F p):=by simp [Tapped]
lemma Tapped.on_axis (hz:W.Tapped F z T) (h:axis F x a∈ T):
 W.Tap z (rod (S.core x) a):=plot_axis F x a ▸ hz _ h
lemma Tapped.with_axis (hz:W.Tapped F z T) (h:W.Tap z (rod (S.core x) a)):
  W.Tapped F z (Insert.insert (Virtual.axis F x a) T):=
 hz.insert (by rwa [plot_axis])
variable {r:Row S L} {R:Recipe F T} {d:ℕ→ ℝ}
abbrev HasRecipe (W:World S v α) (r z) (R:Recipe F T):=
 W.Exposes r z (design F R.s)
lemma Tapped.recipe (hz:W.Tapped F z T) (R:Recipe F T):
 ∃ r,W.HasRecipe r z R:=(hz.ready R).get
lemma HasRecipe.tapped (hr:W.HasRecipe r z R)
  (pr:Promise V d m R) (hd: ∀ n,0≤ d n):
  W.Tapped F (variableAt r) V:=by
 intro p hp
 exact hr.row_line ((pr.row p hp).mono fun n hu=> hu.weaken ⟨rfl,le_add_of_nonneg_right (hd n)⟩)
structure Substitute (W:World S v α) (T:Lines F) (p:Line F.M) (z w:Sig S L α):Prop where
 tapped:W.Tapped F w (insert p T)
 val {y a:ℝ}:axis F y a∈ T→ W.val y w= W.val y z
lemma HasRecipe.substitute (hr:W.HasRecipe r z R) (pr:Promise T (fun n=> n) m R)
  (hz:W.Tapped F z T):W.Substitute T m z (z- variableAt r):=by
 have hv:=hr.tapped pr (fun _=> Nat.cast_nonneg _)
 refine ⟨(hz.sub hv).insert (hr.lo_line pr.lo),fun {y a} ha=> ?_⟩
 have he:=(hv.on_axis ha).eval
 rw [(hz.on_axis ha).eval.val_sub he]
 apply sub_eq_self.mpr
 apply he.zero_iff.mpr
 intro b
 rw [← plot_axis F]
 apply hr.row_line
 filter_upwards [pr.row _ ha,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-a))]
  with n h hn
 exact h.weaken ⟨rfl,by change b≤ a+n; linarith only [hn]⟩
structure Branch (W:World S v α) (T:Lines F) (x h:ℝ) (f:Fence F)
  (z l r:Sig S L α):Prop where
 left:W.Tapped F l T
 left_line:W.Tap l (plot F (f.line x (h-2)))
 right:W.Tapped F r T
 right_line:W.Tap r (plot F (f.flip.line x (h-2)))
 add {y a:ℝ}:axis F y a∈ T→ W.val y l+ W.val y r= W.val y z
variable {f:Fence F}
lemma HasRecipe.branch (hr:W.HasRecipe r z R)
  (pr:Promise (insert (f.flip.line x (h-2)) T) (fun _=> 0) (f.line x (h-2)) R)
  (hz:W.Tapped F z T):W.Branch T x h f z (z-variableAt r) (variableAt r):=by
 obtain ⟨ha,hb⟩:=tapped_insert.mp (hr.tapped pr (fun _=> le_rfl))
 exact ⟨hz.sub hb,hr.lo_line pr.lo,hb,ha,fun g=> by
  rw [(hz.on_axis g).eval.val_sub (hb.on_axis g).eval,sub_add_cancel]⟩
lemma split_exact (hz:W.Tapped F z T) (hc:axis F x h∈ T)
  (hf:0≤ f.b) (ok:Allowed T x h f):
  ∃ l r,W.Branch T x h f z l r∧ z= l+r:=by
 obtain ⟨R,pr⟩:=promise_exact hc hf ok
 obtain ⟨r,hr⟩:=hz.recipe R
 exact ⟨_,_,hr.branch pr hz,(sub_add_cancel ..).symm⟩
abbrev spare (f:Fence F) (x:ℝ) (b:ℕ→ ℝ):Line F.M:=fun n=> ⟨f.loc x n,b n⟩
lemma substitute (hz:W.Tapped F z T) (hc:axis F x h∈ T) (f:Fence F):
  ∃ b w,W.Substitute T (spare f x b) z w:=by
 obtain ⟨b,R,pr⟩:=promise_error hc (f.loc x)
 obtain ⟨r,hr⟩:=hz.recipe R
 exact ⟨b,_,hr.substitute pr hz⟩
section
variable {l r:Sig S L α}
lemma Substitute.branch (s:W.Substitute T m z w)
   (b:W.Branch (insert m T) x h f w l r):W.Branch T x h f z l r:=
 ⟨(tapped_insert.mp b.left).2,b.left_line,(tapped_insert.mp b.right).2,b.right_line,
   fun g=> (b.add (Finset.mem_insert_of_mem g)).trans (s.val g)⟩
lemma Branch.left_steep (b:W.Branch T x h f z l r):W.Steep l x f:=⟨_,b.left_line⟩
lemma Branch.right_steep (b:W.Branch T x h f z l r):W.Steep r x f.flip:=⟨_,b.right_line⟩
lemma Branch.flip (b:W.Branch T x h f.flip z l r):W.Branch T x h f z r l:=
 ⟨b.right,by simpa using b.right_line,b.left,b.left_line,fun g=> (add_comm ..).trans (b.add g)⟩
end
lemma split_pos (hz:W.Tapped F z T) (hc:axis F x h∈ T) (hf:0≤ f.b):
  ∃ l r,W.Branch T x h f z l r:=by
 obtain ⟨a,w,s⟩:=substitute hz hc f
 obtain ⟨l,r,b,-⟩:=split_exact s.tapped (Finset.mem_insert_of_mem hc) hf
  (.inl ⟨a,Finset.mem_insert_self ..⟩)
 exact ⟨l,r,s.branch b⟩
lemma split (hz:W.Tapped F z T) (hc:axis F x h∈ T) (f:Fence F):
   ∃ l r,W.Branch T x h f z l r:=by
 rcases le_total 0 f.b with hf|hf
 · exact split_pos hz hc hf
 obtain ⟨l,r,b⟩:=split_pos hz hc (show 0≤ f.flip.b from neg_nonneg.mpr hf)
 exact ⟨_,_,b.flip⟩
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype J] [Fintype L] [Nonempty L] [Grading P] (k:Kit K)
 {I:Type} [Fintype I] [Nonempty I]
theorem fresh (u:J→ ℝ):
   ∃ (α:Type) (x:Desk P α) (f:α→ I→ J→ Rod K L),
    Function.Injective f∧ (∀ a i j,Frost.Fits k (u j) (f a i j))∧
    ((((finrank ℚ K:ℝ))* Nat.card L))* ∑ j,u j≤ x.e/ Nat.card I∧ x.ht≤ 0:=by
 choose α x f inj bd e h using fun j=>
   rod_block (P:=P) (I:=I) (L:=L) k (u j)
 refine ⟨_,Desk.pi x,fun a i j=> f j (a j) i,
   fun _ _ q=> funext fun j=> inj j
    (funext fun i=> congrFun (congrFun q i) j),
   fun _ _ j=> bd j _ _,?_,?_⟩
 · rw [Desk.e_pi,Finset.mul_sum,Finset.sum_div]
   exact Finset.sum_le_sum fun j _=> e j
 · exact (Desk.ht_pi x).trans (Finset.sum_nonpos fun j _=> h j)
variable [PrismAPI] [IsGalois ℚ K]
omit [PrismAPI] [IsGalois ℚ K] [Fintype L] [Nonempty L] [Fintype J] in
theorem coherent_zero:Coherent (0:Cols K L J) 1:=
 ⟨one_ne_zero,fun _ _=> by simp; exact integral_zero⟩
omit [PrismAPI] [IsGalois ℚ K] [Nonempty L] in
theorem form_zero (σ) (p:Letter K L J) (i):
  form 0 1 σ p i= p.2 i:=by
 ext
 rw [form_value σ coherent_zero]
 simp
theorem cube_walk (n:ℕ) (s:Stamp) (u:J→ ℝ) (v:ℝ):
   ∃ B:Batch P k n s (0:Cols K L J) 1 u v,
    ((((finrank ℚ K:ℝ))* Nat.card L))* ∑ j,u j≤ B.floor∧ B.price≤ 0:=by
 obtain ⟨α,x,f,inj,bd,e,h⟩:=fresh (P:=P) (I:=Unit) (L:=L) k u
 let r (a) (i):Letter K L J:=(f a i,0)
 refine ⟨⟨Unit,α,x,r,?_,?_⟩,?_,?_⟩
 · intro i σ b
   change (hue P n s σ).check x (fun a=> form 0 1 σ (r a i) b)
   simp_rw [form_zero]
   exact (hue P n s σ).zero
 · exact fun i a=> ⟨bd a i,fun _=> by simp [r]; positivity⟩
 · change _≤ x.H r/ _
   rw [x.H_inj (fun _ _ q=> inj (funext fun i=> congrArg Prod.fst (congrFun q i)))]
   exact e
 · exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
theorem direct_walk {n:ℕ} {s:Stamp} {c g v:ℝ}
   (pack:Sharp.Packets P c) (hn:0< s.m n) (hv:0≤ v) (hg:1≤ g)
   (u:J→ ℝ):
   ∃ B:Batch P k n s (0:Cols K L J) 1 u v,
    ((((finrank ℚ K:ℝ))* Nat.card L))* ((∑ j,u j)+ (v- bill s n g 1))≤ B.floor∧
    B.price≤ ((((finrank ℚ K:ℝ))* Nat.card L))* duty s n c g v 0:=by
 obtain ⟨a',sw,en,ht⟩:=all_paint pack k s hn hv hg
 let b:=a'.spread (Equiv.refl (a'.I× L))
 have copy:a'.Copy b.batch:=a'.copy_spread _
 have sw' (σ):=(sw σ).copy copy
 obtain ⟨α,x,l,il,bl,el,hl⟩:=fresh (P:=P) (I:=a'.I) (L:=L) k u
 let f (t:α× b.α) (i:a'.I):Letter K L J:=
   (l t.1 i,fun j=> b.signal t.2 (i,j))
 have inj:Function.Injective f:=fun _ _ h=> Prod.ext
   (il (funext fun i=> congrArg Prod.fst (congrFun h i)))
   (b.inj (funext fun i=> congrFun (congrArg Prod.snd (congrFun h i.1)) i.2))
 refine ⟨⟨a'.I,_,x.pair b.desk,f,?_,?_⟩,?_,?_⟩
 · intro i σ j
   let m:=hue P n s σ
   change m.check (x.pair b.desk) (fun t=> form 0 1 σ (f t i) j)
   simp_rw [form_zero]
   exact m.carry ((sw' σ).tag (i,j))
    ((x.carry_snd b.desk).comp (fun a=> b.signal a (i,j)))
 · intro i t
   exact ⟨bl _ _,fun j=> ((sw' 1).mem _ (i,j.1) j.2).abs.le⟩
 · change _≤ (x.pair b.desk).H f/ Nat.card a'.I
   rw [Desk.H_inj _ inj,Desk.e_pair,add_div,mul_add]
   refine add_le_add el ?_
   rw [batch_units L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc]
   exact mul_le_mul_of_nonneg_left (en.trans_eq copy.e.symm) (by positivity)
 · change (x.pair b.desk).ht/ Nat.card a'.I≤ _
   apply (div_le_div_of_nonneg_right ((x.ht_pair _).trans (add_le_of_nonpos_left hl))
    (Nat.cast_nonneg _)).trans
   rw [batch_units L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc (Nat.card L:ℝ) ((finrank ℚ K:ℝ))]
   exact mul_le_mul_of_nonneg_left (copy.h.trans ht) (by positivity)
end Rect
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Square Igneous Freeze VF ScaleSeq Assembly Por
set_option synthInstance.maxSize 2048 in
def airspace (z:Archive):={p:Nat.Primes | p∉ z.E.bad}
set_option synthInstance.maxSize 2048 in
def Light (x:(NSA.fixed ℝ)):=
 0< x∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x) (1))∧ (QS 10000).Mod x⁻¹
variable [PlaceAPI]
variable {z:Archive}
set_option synthInstance.maxSize 2048 in
structure Compass (F:Cab z) (ξ ε:(NSA.fixed ℝ)) where
 arc:Light ξ
 tangent:Light ε
 sharp: ∀ p,p∉ z.E.bad→ Real.sin (z.E.θ p)≠ 0
 table:Por.Table (F.ret y₀) (fun s w=> F.move s w y₀) ξ ε (tangent.2.2.mono ((QS_strictMono.monotone (by decide:10000≤ 1000000)).trans (gmain73 z)))
set_option synthInstance.maxSize 2048 in
lemma Compass.rad {F:Cab z} {ξ ε} (R:Compass F ξ ε):Rad ε:=
 ⟨R.tangent.1,R.tangent.2.1.grow,
   R.tangent.2.2.mono (QS_strictMono.monotone (by decide:10000≤ 700000))⟩
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Layout
open NSA HX HX.Obj Growth
open Square Igneous Freeze SQ Eng
variable {I E:Type} (L:Layout I E) (z:Archive)
set_option synthInstance.maxSize 2048 in
def board (j:L.d.Reg) (ε:(NSA.fixed ℝ)):Board z.main (I× Bool) where
 s i:=(L.slot i).slot ε
 d i:=ε* std (L.d.radius (L.slot i) j)
 p _:=std (L.d.pulse j)
variable (j:L.d.Reg) (ε:(NSA.fixed ℝ))
set_option synthInstance.maxSize 2048 in
lemma board_s (i):(L.board z j ε).s i= (L.slot i).slot ε:=rfl
set_option synthInstance.maxSize 2048 in
lemma board_d (i):(L.board z j ε).d i= ε* std (L.d.radius (L.slot i) j):=rfl
set_option synthInstance.maxSize 2048 in
lemma board_p (i):(L.board z j ε).p i= std (L.d.pulse j):=rfl
set_option synthInstance.maxSize 2048 in
lemma board_α (i):(L.board z j ε).α i= std (L.d.alpha (L.slot i) j)/ ε:=by
 rw [Board.α,board_d,board_p,Recipe.alpha,std_div,std_mul,std_ofNat]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
variable {ε} {S:Set Nat.Primes}
private lemma std73 {x:ℝ} (p:0< x):Grow 2 (std x) 1∧ Grow 2 1 (std x):=
 ⟨grow_std x,(trop_std x).2.resolve_left (show 0< std x from std_strictMono p).ne'⟩
private lemma mul73 (e:NSA.fixed ℝ) {x:ℝ} (p:0< x):
  Grow 2 (e* std x) e∧ Grow 2 e (e* std x):=by
 have r:=Grow.refl (g:=(2:NSA.fixed ℝ)) e
 exact ⟨by simpa only [mul_one] using r.mul (std73 p).1,
  by simpa only [mul_one] using r.mul (std73 p).2⟩
set_option synthInstance.maxSize 2048 in
lemma board_fair (leg:L.Legal S) (he:0< ε):(L.board z j ε).Fair ε where
 freq i:=by
  rw [board_s,Strip.slot_a]
  exact std73 (L.slot i).s_pos
 broad i:=by
  rw [board_s,Strip.slot_ell]
  exact (std73 (L.slot i).pos).2
 thickness i:=by
  rw [board_s,Strip.slot_t _ he]
  exact mul73 ε (L.slot i).amp_pos
 apart _ _:=L.stamps_apart leg ε _ _
 radius i:=by
  rw [board_d]
  have h:=L.d.radius_pos (L.slot i) j
  exact ⟨mul_pos he (std_strictMono h),mul73 ε h⟩
 active i:=by
  rw [board_p]
  have h:=L.d.pulse_range j
  exact ⟨std_strictMono h.1,by
   have t:=std_le.mpr h.2
   rwa [std_div,std_one,std_ofNat] at t,(std73 h.1).2⟩
variable [PlaceAPI] {z}
set_option synthInstance.maxSize 2048 in
abbrev center (F:Cab z) (j:L.d.Reg) (ε:(NSA.fixed ℝ)):(L.board z j ε).Flags:=
 fun i=> F.lamp ((L.slot i).slot ε) y₀
set_option synthInstance.maxSize 2048 in
abbrev ideals (F:Cab z) (j:L.d.Run) (ε:(NSA.fixed ℝ)) (χ:Window.Color):(L.board z j ε).Flags:=
 fun i=> F.ideal L.d (L.slot i) j ε χ
end OAI.NumberTheory.RankCircuits.Assembly.Layout
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Collision
omit [PlaceAPI]
variable {ε:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem unscale {G} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {a b:(NSA.fixed ℝ)} {ma mb} (pa:0< a)
  (pb:0< b) (e:b* a= 1) (X:V.Flag):
  (X.scale a ma).scale b mb= X:=by
 apply HX.Obj.Flag.ext
 intro t
 rw [Flag.cut_scale pb,Flag.cut_scale pa,← div_mul_eq_div_div,e,div_one]
set_option synthInstance.maxSize 2048 in
lemma Rad.good (h:Rad ε) (q:Strip):(q.slot ε).Good gR:=
 q.slot_good h.1 h.2.1.weaken h.2.2
set_option synthInstance.maxSize 2048 in
lemma Rad.spot (h:Rad ε) (q:Strip):Spot ε y₀ (q.slot ε):=
 have r:gR≤ gS:=QS_strictMono.monotone (by decide:700000≤ 1000000)
 have k:=h.good q
 ⟨⟨h.1,h.2.1,h.2.2.mono r⟩,ns_std _,
   ⟨⟨k.1.1.mono r,k.1.2.1.mono r,k.1.2.2.mono r⟩,k.2.1.mono r,k.2.2.mono r⟩⟩
set_option synthInstance.maxSize 2048 in
lemma width (d:Recipe) (q:Strip):
  0< std (halfWidth d q)∧
  gS.v⁻¹+ 3/2* std (halfWidth d q)≤ std (q.D d)/ 4:=by
 have a:0< halfWidth d q∧ 10* halfWidth d q< q.D d:=
  ⟨half_pos _ _,by
    change 10* (q.δ d* (2*q.C))< q.b* q.δ d
    simpa [mul_comm,mul_assoc,mul_left_comm] using
     mul_lt_mul_of_pos_right (show 10* (2*q.C)< q.b by linarith [q.bank,q.clip]) (q.δ_pos d)⟩
 have p:0< std (halfWidth d q):=std_strictMono a.1
 have c:=std_lt.mpr a.2
 rw [std_mul,std_ofNat] at c
 have u:(⊥ :Scale)< gS:=
  lt_of_le_of_lt bot_le (QS_strictMono (by decide:0< 1000000))
 have m:Much 2 1 gS.v:=by
  have r:=Scale.lt_def.mp u
  rwa [Scale.v_bot] at r
 have e:gS.v⁻¹≤ std (halfWidth d q):=by
  rw [inv_le_comm₀ (zero_lt_two.trans_le gS.two_le) p,← std_inv]
  apply le_of_not_gt
  intro t
  exact m (Grow.trans (Grow.of_abs_le (by
    rw [abs_of_pos (zero_lt_two.trans_le gS.two_le),abs_of_pos (std_strictMono (inv_pos.mpr a.1))]
    exact t.le)) (grow_std _))
 exact ⟨p,by linarith⟩
end Collision
namespace Assembly.Cab
variable (d:Recipe) (q:Strip) (j:d.Run) {ε:(NSA.fixed ℝ)}
variable {s t:Slot}
set_option synthInstance.maxSize 2048 in
lemma page_near (h:Spot ε y₀ s):
  (F.page d q j ε s).Nudged (F.base ε y₀ s) (3/ 2* std (halfWidth d q)):=
 (F.sound h).vote_nudged d q _ ε j.isLt _
set_option synthInstance.maxSize 2048 in
lemma page_hears (h:Spot ε y₀ s) (k:Spot ε y₀ t) (χ)
  {i:(HX.Hom (z.main.X s) (z.main.X t))}
  (link:Stage.Link gS (F.stage ε y₀ s) i (F.stage ε y₀ t))
  (cab:CabinLink z i):
  Hears gS (F.twist χ s• F.page d q j ε s) i
    (F.twist χ t• F.page d q j ε t):=
 (link.vote (F.sound h).toPrinted (F.sound k).toPrinted d q _ h.eps.2.1 _).smul
  (F.twist_across cab _)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma wavy [SQ.Passage] (h:Rad ε) (χ):
   F.Wavy d q j ε χ (F.ideal d q j ε χ):=by
 apply Classical.epsilon_spec
 let s:=q.slot ε
 have spot:Spot ε y₀ s:=h.spot q
 have good:s.Good gR:=h.good q
 have live:z.main.Live s:=live73 z spot.good
 have rs:gR< gS:=QS_strictMono (by decide:700000< 1000000)
 have dim:gR.Mod (z.main.X s).dim:=by
   rw [z.main.dim_X live]
   have m:gR.Mod s.mu:=good.1.2.2.mul (show gR.Mod s.ell by
    rw [show s= q.slot ε from rfl,Strip.slot_ell]
    exact gR.mod_std _)
   have l:=rs.le.trans (gmain73 z)
   have t:z.main.G.Tiny (s.mu- (z.main.G.res s.mu).val):=Scale.res_approx (m.mono l)
   simpa only [sub_sub_cancel] using m.sub (t.mono l).mod
 obtain ⟨A,n,dark,steady⟩:=castVote (g:=gS) rs (gmain73 z) dim
   ((F.page_near d q j spot).move (F.twist χ s))
   (Dark.of_smul _ (F.twist_hears spot χ))
   (mul_nonneg (by norm_num) (width d q).1.le)
   (by simpa only [std_mul,std_div,std_ofNat] using z.main.G.mod_std (3/ 2* halfWidth d q))
 have me:z.main.G.Mod ε:=h.2.1.weaken
 refine ⟨A.scale ε me, ?_, ?_, ?_⟩
 · have l:=(n.mono (width d q).2).scale ε me
   rw [F.base_eq spot.eps,unscale (inv_pos.mpr h.1) h.1 (mul_inv_cancel₀ h.1.ne'),max_eq_left h.1.le, ← mul_div_assoc] at l
   exact l
 · intro u
   rw [Flag.cut_scale h.1]
   refine ⟨fun r=> Sub.leAt_eye.mpr (steady _ (F.page_hears d q j spot spot χ
    (F.stage_rad spot r) (link_rad z live r)) _), ?_⟩
   intro c hc
   have m:gS.Mod (z.main.price (z.main.scalar c)):=hc.mono rs.le
   have cheap:z.main.Cheap (z.main.scalar c):=m.mono ((gup73 z).trans z.main.gaps_d.1.le)
   exact Sub.leAt_eye.mpr (steady _ (F.page_hears d q j spot spot χ (F.stage_scalar spot m)
    ⟨live,live,fun hb=> (z.main.br_scalar_comm live cheap hb).symm⟩) _)
 · intro m
   rw [unscale h.1 (inv_pos.mpr h.1) (inv_mul_cancel₀ h.1.ne')]
   exact dark
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm78:= @models_empty j
private abbrev zp78:= @models_push j G A I e x s y
private abbrev zt78:= @rep_readType j G A e s
private abbrev zr78 {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf78:= @Prog.fits j G A f e I s
private abbrev zd78 (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx78 (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb78:=doneBase j p
private abbrev zc78:=doneClose b p
private abbrev zs78 {C:Type u}:= @rep_std j C
private abbrev zi78 {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu78 (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za78 (u:Prog.Env G) (P:G→ Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv78 (u:Prog.Env G) (A:G→ Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zw78 (u:Prog.Env G) (P:G→ Prop):=Prog.readProp G P u
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF Pas
variable [PlaceAPI] {z:Archive}
variable {δ θ:(NSA.fixed ℝ)} {k:Steps z} {s:Slot}
open ScaleSeq
omit [PlaceAPI] in
private lemma jet78 (hk:LoadsRaw k) (j):Jet (k j):=by
 obtain ⟨n,e⟩:=hk j
 have p:0< shearBase:=(expU_large 5119).1
 have q:max 2 |pasFuel| ^ n≤ Q 26000000:=by
  apply le_of_not_gt
  intro t
  apply Q_gap (by decide:25000000< 26000000)
  refine ⟨n,?_⟩
  rw [abs_of_pos (Q_pos _),abs_one,mul_one]
  exact t.le
 rw [abs_of_pos p] at e
 unfold Jet
 rw [mul_comm shearBase]
 exact e.trans (mul_le_mul_of_nonneg_right q p.le)
namespace Igneous.Freeze.Torch
variable (T:Torch z)
omit [PlaceAPI]
open NSA.Transfer.Prog in
set_option maxHeartbeats 420000 in
private lemma select78:Legal T.select:=by
 refine legal_fun fun I x hx=> ?_
 unfold select encode
 apply plot_read
 apply plot_push
 · exact (legal_all _).plot
 · exact hx
open NSA.Transfer.Prog in
set_option maxHeartbeats 420000 in
private lemma mark78:Legal T.flagAt:=by
 refine legal_fun fun I c hc=> plot_fun fun J r k hk=> ?_
 have y:=hc.reindex r
 dsimp only [flagAt,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J) y) hk)
private lemma plot78:Legal T.coarse:=
 legal_fun fun _ _ h=> (mark78 T).map ((select78 T).map h)
open NSA.Transfer.Prog in
private lemma uniform78:Legal (@uniform z):=by
 apply legal_fun
 intro I v h
 unfold uniform iconst
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto empty I) (legal_auto z.k.Gal I)) (legal_auto (Vibe z) I)) h)
set_option synthInstance.maxSize 2048 in
def girder (s:Slot) (δ:(NSA.fixed ℝ)):Pas.Dial z.Spect (z.main.X s):=
 ⟨fun k=> T.cold s (uniform (T.coarse δ k)),legal_fun fun _ _ h=>
   (T.legal_cold.app (legal_auto s)).map (uniform78.map ((plot78 T).app (legal_auto δ) |>.map h))⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
theorem legal_girder:Legal T.girder:=by
 apply legal_fun
 intro I s hs
 apply plot_fun
 intro J r d hd
 change Plot (fun i=> fun k=> T.cold (s (r i)) (uniform (T.coarse (d i) k)))
 exact plot_fun fun _ q _ h=>
  (T.legal_cold.map ((hs.reindex r).reindex q)).app
   (uniform78.map (((plot78 T).map (hd.reindex q)).app h))
set_option synthInstance.maxSize 2048 in
lemma safe_girder (h:Kindling δ) (hk:LoadsRaw k):
  Safe (uniform (T.coarse δ k)):=
 T.coarse_safe h (jet78 hk)
variable (hs:z.main.Live s) (h:Kindling δ)
include hs h
set_option synthInstance.maxSize 2048 in
lemma girder_hom (hk:LoadsRaw k):
  (T.girder s δ k).hom= z.main.ver s (T.vertical (T.coarse δ k)):=
 T.cold_uniform_hom hs (T.safe_girder h hk)
set_option synthInstance.maxSize 2048 in
lemma tuned_girder:
   (z.helm s).Tuned (T.girder s δ):=
 ⟨(T.rigged hs).fuel,
   fun _ _ a b=> (T.rigged hs).commute (T.safe_girder h a) (T.safe_girder h b),
   fun p a b f=> (T.rigged hs).fits p (T.safe_girder h a) (T.safe_girder h b)
    (fun i j hij σ=> by
     rw [uniform_apply,uniform_apply,coarse_apply,coarse_apply,f i j hij])⟩
set_option synthInstance.maxSize 2048 in
lemma girder_gun:
  (T.girder s δ).Amity (T.gun s):=
 fun _ _ a b=> (T.rigged hs).commute (T.safe_girder h a) (b.safe_rock T)
set_option synthInstance.maxSize 2048 in
lemma girder_mast:
  (T.girder s δ).Amity (T.mast s):=
 fun _ _ a b=> (T.rigged hs).commute (T.safe_girder h a) (b.safe_flag T)
set_option synthInstance.maxSize 2048 in
lemma girder_yaw (hk:LoadsRaw k) (l):
  Commute (T.girder s δ k) (T.yaw s l):=
 (T.rigged hs).commute (T.safe_girder h hk) (T.pivot_safe _)
omit hs in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma girder_freight (hs:s.Mod gS) (ht:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (θ) (1))
  (hk: ∀ i, |phase s.a (k i)| ≤ θ):
  z.main.Freight s (T.girder s δ k).hom
    (std (coarseK z.E)* θ^2/ δ* s.mu):=by
 have g:=gS_u z
 have ms:s.Mod z.main.u:=
  ⟨hs.1.mono g,hs.2.1.mono g,hs.2.2.mono g⟩
 have d:0< δ:=(inv_pos.mpr (Q_pos _)).trans_le h.1
 let f:=QS 25000000
 have mt:f.Mod θ:=by
  have m:f.Mod pasFuel:=(QS_cmp 25000000).2
  have t:f.Mod 2:=by simpa only [one_add_one_eq_two] using f.mod_one.add f.mod_one
  exact Grow.mono_scale ht (t.max m.abs)
 have mi:f.Mod δ⁻¹:=by
  have q:f.Mod (Q 1600):=Scale.Mod.mono
    (show (QS 1600).Mod (Q 1600) from (QS_cmp 1600).2)
    (QS_strictMono.monotone (by decide:1600≤ 25000000))
  refine Grow.trans (Grow.of_abs_le ?_) q
  rw [abs_of_pos (inv_pos.mpr d),abs_of_pos (Q_pos _),inv_le_comm₀ d (Q_pos _)]
  exact h.1
 have ma:f.Mod s.a:=hs.1.mono (QS_strictMono.monotone (by decide:1000000≤ 25000000))
 have mr:f.Mod (std (coarseK z.E)* θ^2/ δ* s.a):=by
  rw [div_eq_mul_inv]
  exact (((f.mod_std _).mul (mt.pow 2)).mul mi).mul ma
 have price:std (coarseK z.E)* θ^2/ δ* s.a≤ Q 100000000:=by
  apply le_of_not_gt
  intro v
  apply Q_gap (by decide:25000000< 100000000)
  have r:f.Mod (Q 100000000):=by
    refine Grow.trans (Grow.of_abs_le ?_) mr
    rw [abs_of_pos (Q_pos _),abs_of_pos ((Q_pos _).trans v)]
    exact v.le
  exact Grow.mono_scale r (by
    unfold Growth.scale
    rw [abs_of_pos (zero_lt_two.trans_le f.two_le),max_eq_right f.two_le]
    exact (QS_cmp 25000000).1)
 apply ((T.coarse_signal h hk).freight_uniform T ms price).relax
 apply AlmostLE.of_le
 rw [mul_assoc,mul_comm s.a]
 exact mul_le_mul_of_nonneg_left ((le_div_iff₀ s.a_pos).mp s.nu_bounds.2)
  (div_nonneg (mul_nonneg (coarseK_standard z.E).le (sq_nonneg _)) d.le)
end Igneous.Freeze.Torch
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma Pas.Ramp.nd₁_le {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
   {S:NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
   {b:Board S V} {X Y:V.Flag} {u v:S→ V.Flag} {m:G.R}
   (hu:Ramp b X u) (hv:Ramp b Y v) (h: ∀ i,(u i).nd₁ (v i)≤ m):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res (Q 1000000)) (X.nd₁ Y) (m):=by
 refine AlmostLE.trans (AlmostEq.le (hu.parcel.d₁ hv.parcel)) (AlmostLE.of_le ?_)
 rw [← rexpect_const (HDist.unif S) m]
 unfold rexpect
 apply reval_mono
 · have h' (f g:S→ V.unitView.Pt) (lf:Legal f) (lg:Legal g):
      Legal (fun i=> (f i).d₁ (g i)):=
     legal_fun fun I _ l=>
      ((Arena.Pt.legal_d₁.map (legal_auto V.unitView I)).app (lf.map l)).app (lg.map l)
   exact h' _ _ hu.reg hv.reg
 · exact legal_fun fun I _ _=> legal_auto m I
 exact h
namespace Assembly.Cab
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma girder_nd₁ (F:Cab z) (hs:s.Good gS) (h:Kindling δ)
  {p:HParam} (hp:NS p) (hk:LoadsRaw k):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res (Q 1000000)) (
    (F.torch.mast s k• F.lamp s p).nd₁ (F.torch.girder s δ k• F.lamp s p)) (
    z.main.G.res (std (coarseK z.E)* (p.dome z.E).swap.charge* δ)):=by
 have live:=live_pin z (good_pin hs)
 have y:=(F.lamp_linen (s:=s) (good_pin hs) hp).ramp
 apply (y.smul ((F.torch.trio live).mast.route hk)).nd₁_le
  (y.smul ((F.torch.tuned_girder live h).route hk))
 intro i
 rw [Flag.nd₁_eq]
 exact (F.beacon hs).d₁_coarse live h (p.ns_dome _ hp) _ rfl (jet78 hk i)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
variable (z:Archive)
namespace HaloLights
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 ScaleSeq
open NumberField
section
variable {S I E P Q:Type}
set_option synthInstance.maxSize 2048 in
private def split:(S× E× P)× I≃ S× (I× E)× P where
 toFun:=fun ((s,e,p),i)=> (s,(i,e),p)
 invFun:=fun (s,(i,e),p)=> ((s,e,p),i)
 left_inv _:=rfl
 right_inv _:=rfl
variable {K:Type} [Field K] [NumberField K] [IsTotallyComplex K]
 [Finite S] [Finite I] [Finite E] [Finite P]
set_option synthInstance.maxSize 2048 in
def dot (κ:P→ Q) (F:InfinitePlace K→ I→ I)
  (i:InfinitePlace K× S× (I× E)× P):(InfinitePlace K× I)× Q:=
 ((i.1,F i.1 i.2.2.1.1),κ i.2.2.2)
set_option synthInstance.maxSize 2048 in
private lemma replicate {u δ ε:ℝ} (F:InfinitePlace K→ I→ I) (A:Matrix I I K)
  (M:Matrix (S× (I× E)× P) (S× (I× E)× P) K)
  (κ:P→ Q)
  (me:M= Pas.bundle (fun _=> Pas.strand P (Pas.strand E A)))
  (h: ∀ v,Lantern u δ ε (fun i j=> F v i= F v j) (A.map v.embedding)):
  Lantern (u+1) δ ε (fun i j=> dot κ F (InfinitePlace.mk i.2,i.1)=
    dot κ F (InfinitePlace.mk j.2,j.1)) (render M):=by
 classical
 apply lantern_render (P:=fun i j=> dot κ F i= dot κ F j)
 intro v
 have e:M.map v.embedding= Glaze.tile split (fun _=> A.map v.embedding):=by
  rw [me]
  apply tile_of
  · rintro ⟨s,e,p⟩ ⟨t,f,q⟩ i j h
    by_cases st:s=t
    · by_cases pq:p=q
      · have ef:e≠ f:=by rintro rfl; exact h (by rw [st,pq])
        simp [split,Pas.bundle_apply,Pas.strand_apply,st,pq,ef]
      simp [split,Pas.bundle_apply,Pas.strand_apply,st,pq]
    simp [split,Pas.bundle_apply,st]
  · rintro ⟨s,e,p⟩ i j; simp [split,Pas.bundle_apply,Pas.strand_apply]
 rw [e]
 refine lantern_tile split ?_
 rintro ⟨s,e,p⟩
 exact (h v).widen fun i j g=> Prod.ext (Prod.ext rfl g) rfl
end
set_option synthInstance.maxSize 2048 in
abbrev ScreenPoint:=(NSA.ProdObj (Pixel z.E) (Scratch))
private abbrev ctx78 (E:EC.Env):=ad (ad sx Igneous.rack) (Igneous.job E)
private lemma rule78 (E:EC.Env):Val (ctx78 E) (Glaze.Rule E)
 (fun t=>InfinitePlace t.2.K→t.1.2.Actor t.2→t.1.2.Actor t.2):=(im (ctx78 E) (Glaze.Rule E)).val
private lemma mat78 (E:EC.Env):Val (ctx78 E) (ActorMat E)
 (fun t=>t.1.2.Stage t.2):=(im (ctx78 E) (ActorMat E)).val
private abbrev rack78 (z:Archive):=
 ad (ad (ad (ad (ctx78 z.E) z.Spect ⟨_,constV⟩)
  (extraCopies z.E) ⟨_,constV⟩) scratchCopies ⟨_,constV⟩) radixCopies ⟨_,constV⟩
private lemma act78 (E:EC.Env):Val (ctx78 E) (Actor E)
 (fun t=>t.1.2.Actor t.2):=(im (ctx78 E) (Actor E)).val
private lemma fac78 (E:EC.Env):Val (ctx78 E) (Facade E)
 (fun t=>Arch t.2.K):=(im (ctx78 E) (Facade E)).val
private lemma hue78 (E:EC.Env):Val (ctx78 E) (Glaze.Hue E)
 (fun t=>InfinitePlace t.2.K):=(im (ctx78 E) (Glaze.Hue E)).val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 660000 in
private abbrev dest78 (z:Archive):=im (rack78 z) (Arr z.main.coords (ScreenPoint z))
 ⟨fun t=> (t.1.1.1.2× ((t.1.1.1.1.1.2.Actor t.1.1.1.1.2× Unit)×
   ((Arch t.1.1.1.1.2.K× Fin t.1.1.2× Fin t.1.2)× Fin t.2)))× Arch t.1.1.1.1.2.K→
   (InfinitePlace t.1.1.1.1.2.K× t.1.1.1.1.1.2.Actor t.1.1.1.1.2)× Fin t.1.2,
  ⟨fun h=>by
    have a:=(act78 z.E).get h.1.1.1.1
    have k:=(fac78 z.E).get h.1.1.1.1
    have v:=(hue78 z.E).get h.1.1.1.1
    have p:=rep_prod (rep_prod k (rep_prod (rep_hfin h.1.1.2) (rep_hfin h.1.2))) (rep_hfin h.2)
    exact rep_arr (rep_prod (rep_prod h.1.1.1.2 (rep_prod (rep_prod a (rep_std _ Unit)) p)) k)
     (rep_prod (rep_prod v a) (rep_hfin h.1.2))⟩⟩
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
def beam (F:Glaze.Rule z.E):(NSA.Arr (z.main.coords) (ScreenPoint z)):=by
 let T:=ad (rack78 z) F ⟨_,prev (prev (prev (prev (rule78 z.E))))⟩
 refine (im T _ ⟨_,prev (dest78 z).val⟩).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,S⟩,u⟩,b⟩,v⟩,f⟩
 exact fun i=>dot (fun p:(Arch J.K× Fin u× Fin b)× Fin v=>p.1.2.2) f (InfinitePlace.mk i.2,i.1)
open Station.Scope
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 ScaleSeq
open NSA.ShelfModel Filter
section
variable {j:NSA.ShelfModel.Stage} {K:Sample→StationField} {k:Square.NF}
 {I J:NSA.Obj.{0}} {U V:Sample→Type}
 {D:k.mat I I} {M:∀i,Matrix (U i) (U i) (K i).K}
private lemma strand78 (hk:Rep j k K) (hu:Rep j I U) (hv:Rep j J V)
  (hd:Rep j D M):Rep j (k.strand J D) (fun i=>Pas.strand (V i) (M i)):=by
 unfold Square.NF.strand Image.pick
 exact zr78 (zp78 (zp78 (zp78 (zp78 zm78 hk) hu) hv) hd)
private lemma ditto78 (hk:Rep j k K) (hu:Rep j I U) (hv:Rep j J V)
  (hd:Rep j D M):Rep j (k.ditto J D) (fun i=>Pas.bundle (fun _:V i=>M i)):=by
 have r:=rep_iconst hv (Square.NF.rep_mat hk hu hu) hd
 unfold Square.NF.ditto Square.NF.bundle Image.pick
 exact zr78 (zp78 (zp78 (zp78 (zp78 zm78 hk) hv) hu) r)
private lemma show78 {m:Station} {Y:m.mat} (hk:Rep j m.k K) (hu:Rep j m.L U)
  (hd:Rep j Y M):Rep j (m.exposed Y) (fun i=>Glaze.render (M i)):=by
 unfold Square.Station.exposed
 exact zr78 (zp78 (zp78 (zp78 zm78 hu) hk) hd)
end
set_option maxRecDepth 4500 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
theorem glow (F:Glaze.Rule z.E) (A:ActorMat z.E) (h:Spots F A):
  Glow (glazeCap+ 1) (1/(pencilWidthN:(NSA.fixed ℝ))) (-((pencilWidthN:(NSA.fixed ℝ))^2)/4)
   (beam z F) (z.main.exposed (z.mainLift (awaken z.E A))):=by
 classical
 have fa:IsHFinite (Actor z.E):=(inferInstance:HFinite (Actor z.E)).out
 have fs:IsHFinite z.Spect:=(inferInstance:HFinite z.Spect).out
 have fc:=z.main.toAmbient.complex
 let T:=ad (rack78 z) F ⟨_,prev (prev (prev (prev (rule78 z.E))))⟩
 let U:=ad T A ⟨_,prev (prev (prev (prev (prev (mat78 z.E)))))⟩
 let w:=ad (ad U pencilWidthN ⟨_,constV⟩) glazeCap ⟨_,constV⟩
 obtain ⟨j,H,o⟩:=w.ok
 have hw:=o.2
 have hn:=o.1.2
 have ha:=o.1.1.2
 have hf:=o.1.1.1.2
 have d:=o.1.1.1.1
 have vr:=d.2
 have br:=d.1.2
 have ur:=d.1.1.2
 have sr:=d.1.1.1.2
 have c:=d.1.1.1.1
 have jr:=c.2
 have rr:=c.1.2
 let S:=fun i=>(H i).1.1.1.1.1.1.1.2
 let J:=fun i=>(H i).1.1.1.1.1.1.1.1.2
 let R:=fun i=>(H i).1.1.1.1.1.1.1.1.1.2
 let N:=fun i=>(H i).1.2
 let W:=fun i=>(H i).2
 have k:Rep j z.main.k (fun i=>Igneous.Job.nf (J i)):=zr78 (zp78 zm78 jr)
 have a:Rep j (Actor z.E) (fun i=>(R i).Actor (J i)):=(act78 z.E).get c
 have v:=(hue78 z.E).get c
 have l:=(fac78 z.E).get c
 have pp:=rep_prod (rep_prod l (rep_prod (rep_hfin ur) (rep_hfin br))) (rep_hfin vr)
 have aa:=rep_prod a (rep_std j Unit)
 have bp:=rep_prod aa pp
 have seats:=rep_prod sr bp
 have pix:=rep_prod (rep_prod v a) (rep_hfin br)
 have mat:=ditto78 k bp sr (strand78 k aa pp (strand78 k a (rep_std j Unit) ha))
 have exp:=show78 (m:=z.main) (Y:=z.mainLift (awaken z.E A)) k seats mat
 have key:Rep j (beam z F) (fun i=>
   let P:=(Arch (J i).K× Fin (H i).1.1.1.1.1.1.2× Fin (H i).1.1.1.1.1.2)× Fin (H i).1.1.1.1.2
   fun x:(S i× ((R i).Actor (J i)× Unit)× P)× Arch (J i).K=>
     dot (fun p:P=>p.1.2.2) (H i).1.1.1.2 (InfinitePlace.mk x.2,x.1)):=by
  unfold beam Image.pick
  exact zr78 (T.sound o.1.1.1)
 have cp:∀ᶠ i in base j,IsTotallyComplex (J i).K:=
  (tr_readProp _ _ _ _ (zp78 zm78 k)).mp fc
 have spot:∀ᶠ i in base j,∀ x:InfinitePlace (J i).K,
   Lantern (W i) (1/(N i:ℝ)) (-((N i:ℝ)^2)/4)
    (fun m n=>(H i).1.1.1.2 x m=(H i).1.1.1.2 x n)
    ((H i).1.1.2.map x.embedding):=
  (tr_readProp _ _ _ _ (zp78 (zp78 (zp78 (zp78 (zp78 (zp78 zm78 rr) jr) hn) hw) hf) ha)).mp h
 have nb:Rep j (pencilWidthN:Hy ℝ) (fun i=>(N i:ℝ)):=Lift.rep_map (fun n:ℕ=>(n:ℝ)) hn
 have cap:Rep j (glazeCap+1) (fun i=>W i+1):=Lift.rep_map₂ (·+·) hw (rep_std j (1:ℝ))
 have dl:Rep j (1/(pencilWidthN:Hy ℝ)) (fun i=>1/(N i:ℝ)):=Lift.rep_map₂ (·/·) (rep_std j (1:ℝ)) nb
 have ep:Rep j (-((pencilWidthN:Hy ℝ)^2)/4) (fun i=>-((N i:ℝ)^2)/4):=
  Lift.rep_map₂ (·/·) (Lift.rep_map Neg.neg (Lift.rep_map (fun x:ℝ=>x^2) nb)) (rep_std j (4:ℝ))
 unfold Glow
 refine (tr_readProp _ _ _ _ (zp78 (zp78 (zp78 (zp78 (zp78 (zp78 (zp78 (zp78 zm78 seats) k) cap) dl) ep) pix) key) exp)).mpr ?_
 filter_upwards [(rep_finite sr).mp fs,(rep_finite a).mp fa,cp,spot] with i hs hi hc ht
 letI:Finite (S i):=hs
 letI:Finite ((R i).Actor (J i)):=hi
 letI:IsTotallyComplex (J i).K:=hc
 let P:=(Arch (J i).K× Fin (H i).1.1.1.1.1.1.2× Fin (H i).1.1.1.1.1.2)× Fin (H i).1.1.1.1.2
 exact replicate (S:=S i) (E:=Unit) (P:=P) (K:=(J i).K) (I:=(R i).Actor (J i))
  (H i).1.1.1.2 (H i).1.1.2 _ (fun p:P=>p.1.2.2) rfl ht
open Harp
open ScaleSeq
private lemma huge78 {i j:ℕ} (u:i<j):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (QS i).v 1 (Q j):=
 fun h=> Q_gap u (Grow.change h (QS_cmp _).1)
private lemma times78 {x y w:Hy ℝ} (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v x y) (p:0<w):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v (x*w) (y*w):=by
 intro a
 have u:=Grow.mul a (Grow.refl w⁻¹)
 rw [mul_inv_cancel_right₀ p.ne',mul_inv_cancel_right₀ p.ne'] at u
 exact h u
set_option maxHeartbeats 1000000 in
private lemma tilt78 (i:ℕ) (hi:i≤3000000):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v (tiltBudget* Q i) (pencilWidth* hiSlot.mu):=by
 have m:=(VF.N36.mq hi).mul (QS_cmp 3000000).2
 have h:(QS 3000000).Tiny wickRatio:=
  K36.inv (huge78 (by decide:3000000< 10000000))
 have t:=(h.mul_mod m).mono (QS_strictMono.monotone (by decide:1000000≤ 3000000))
 have e:=times78 t (mul_pos (mul_pos (Q_pos 1000000000) hiSlot.t_pos)
  (inv_pos.mpr (Q_pos 3000000)))
 rw [one_mul] at e
 unfold Slot.mu
 rw [Slot.ell,hiSlot_eq.2.1,← mul_assoc]
 have eq:tiltBudget* Q i=
  wickRatio* (Q i* Q 3000000)* (pencilWidth* hiSlot.t* (Q 3000000)⁻¹):=by
  unfold tiltBudget
  rw [hiSlot_eq.2.2]
  unfold wickRatio
  field_simp [(Q_pos 3000000).ne']
 rw [eq]
 exact e
private lemma tBounds78:hiSlot.t^ 2= wickRatio∧ hiSlot.t≤ 1:=by
 have w:hiSlot.t^2=wickRatio:=by
  rw [hiSlot_eq.2.2,(trop_hsqrt _).2,max_eq_left (inv_pos.mpr (Q_pos _)).le]
 have b:wickRatio≤ 1:=inv_le_one_of_one_le₀ (VF.N36.one _)
 exact ⟨w,by nlinarith only [w,b]⟩
set_option maxHeartbeats 760000 in
private lemma muBig78:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v 1 (pencilWidth* hiSlot.mu):=by
 have v:(QS 10000000).Mod (hiSlot.mu⁻¹):=by
  rw [Slot.mu,mul_inv]
  exact good_hi.2.1.mul good_hi.2.2
 have g:gS≤ QS 10000000:=QS_strictMono.monotone (by decide:1000000≤ 10000000)
 have u:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v hiSlot.mu⁻¹ pencilWidth:=
  fun e=> huge78 (by decide:10000000< 1000000000)
   (Grow.trans (Grow.change e (Scale.le_def.mp g)) v)
 have m:=times78 u hiSlot.mu_pos
 rw [inv_mul_cancel₀ hiSlot.mu_pos.ne'] at m
 exact m
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
lemma cost (a:Note z.E):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (gS.v) (z.main.price (z.mainLift (noteMat a))) (hiSlot.mu)):=by
 unfold Params.price
 rw [z.main_n,pencilWidthN_cast]
 have h:=z.mainLift_clone.price (noteMat a)
 have e:=Grow.trans_much (K36.rise (NF.price_nonneg _) h)
  (Grow.trans_much (Grow.weaken (price_note a).2.grow) (tilt78 1300 (by decide)))
 intro k
 have q:=Grow.mul k (Grow.refl pencilWidth)
 rw [div_mul_cancel₀ _ (Q_pos 1000000000).ne',mul_comm hiSlot.mu] at q
 exact e q
private lemma last78:
  -(pencilWidth^2)/4≤ -(2* (pencilWidth* hiSlot.mu)):=by
 have m:hiSlot.mu≤ 1:=
  (mul_le_of_le_one_right hiSlot.t_pos.le hiSlot.ell_lt.le).trans tBounds78.2
 have l:(8:Hy ℝ)≤ pencilWidth:=by
  have t:gS.Mod (2:Hy ℝ):=by simpa only [one_add_one_eq_two] using gS.mod_one.add gS.mod_one
  have h:=K36.cap (K36.pow t 3) (huge78 (by decide:1000000< 1000000000)) (Q_pos 1000000000)
  norm_num at h
  exact h.le
 have w:0< pencilWidth:=Q_pos _
 nlinarith only [mul_le_mul_of_nonneg_left (show 8*hiSlot.mu≤ pencilWidth by linarith only [m,l]) w.le]
private lemma cap78:0≤ glazeCap+1:=by
 have p:0< wickRatio:=inv_pos.mpr (Q_pos _)
 change 0≤ pencilWidth* (wickRatio* hsqrt wickRatio)* Q 2000+ 1
 rw [← hiSlot_eq.2.2]
 exact add_nonneg (mul_pos (mul_pos (Q_pos _) (mul_pos p hiSlot.t_pos)) (Q_pos _)).le zero_le_one
private lemma capMuch78:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v (glazeCap+1) z.scope.pay:=by
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much gS.v (glazeCap+1) (z.main.n* hiSlot.mu)
 rw [z.main_n,pencilWidthN_cast]
 exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add (tilt78 2000 (by decide)) muBig78
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
lemma dark (a:Note z.E) (F:Glaze.Rule z.E) (h:Spots F (icon a))
   {x:z.High.Pt} (k:z.Projected (beam z F) x):
   (z.walk x).leak (z.main.ver hiSlot (z.mainLift (noteMat a))) (z.walk x)= 0:=by
 have e:z.scope.pay= z.main.n* hiSlot.mu:=rfl
 refine z.walk_glow k (cost z a) ?_ ?_ ?_ ?_ (glow z F _ h)
 · exact cap78
 · exact capMuch78 z
 · rw [pencilWidthN_cast,one_div]
   exact K36.inv (huge78 (by decide:1000000< 1000000000))
 · rw [e,z.main_n,pencilWidthN_cast]
   exact last78
end HaloLights
end OAI.NumberTheory.RankCircuits.Archive
end
end
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
section
variable {G g:Scale}
private lemma gauges78 (hg:g≤ G):
  g.Mod (G.res g.v).val∧ OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v).val g.v 1:=by
 have q:G.Tiny (g.v- (G.res g.v).val):=Scale.res_approx (G:=G) (x:=g.v) hg
 have r:g.Tiny (g.v- (G.res g.v).val):=q.mono hg
 have t:g.Mod g.v:=(show g≤ g from le_rfl)
 have a:=t.sub r.mod
 rw [sub_sub_cancel] at a
 refine ⟨a,2,?_⟩
 have d:=(Scale.tiny_iff.mp r) 0
 rw [pow_zero,inv_one] at d
 have l:=(abs_lt.mp d).2
 rw [abs_one,mul_one,abs_of_pos g.v_pos]
 have e:=le_max_left (2:Hy ℝ) |(G.res g.v).val|
 have f:=le_trans (le_abs_self _) (le_max_right (2:Hy ℝ) |(G.res g.v).val|)
 nlinarith
set_option maxHeartbeats 2200000 in
private lemma residue78 (hg:g≤ G) {x:G.R}:
   g.Tiny x.val↔ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) x 0:=by
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero]
 change g.Tiny x.val↔ ¬ OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v).val 1 x.val
 have q:=gauges78 hg
 constructor
 · intro h r
   exact h (Grow.change r q.1)
 · intro h r
   apply h
   exact Grow.change r q.2
private lemma weight78 (hg:g≤ G) {x:Hy ℝ} (hx:g.Mod x):
  OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v).val x 1:=
 Grow.change hx (gauges78 hg).2
end
end OAI.NumberTheory.RankCircuits
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace HX.Obj.Flag
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
open Square
set_option synthInstance.maxSize 2048 in
lemma Fits.fine_leak (x:X.Fits g) (y:Y.Fits g) (hg:g≤ G)
   (f:(HX.Hom (V) (V))) (h: ∀ t,(HX.LeAt (NSA.Scale.eye (g) _) (f.image (X.cut t)) (Y.cut t))):
   g.Tiny (X.leak f Y):=by
 suffices OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (X.leak f Y) (0) by
   apply (residue78 hg).mpr
   apply AlmostLE.antisymm this
   exact AlmostLE.of_le (X.leak_nonneg f Y)
 rw [leak_layer]
 apply NSA.Piece.Layer.left
 intro t
 simp only [NSA.Piece.Layer.Rule.Goal,leakDensity_val,NSA.Piece.zero_val]
 by_cases m:g.Mod t
 · right
   have l:=(h t).tiny
   exact ⟨AlmostEq.le ((residue78 hg).mp l),weight78 hg m⟩
 · left
   rw [x.far m,y.far m,cut_zero]
   split<;> simp
set_option synthInstance.maxSize 2048 in
private lemma distance78 (hg:g≤ G) (a:X.Fits g) (b:Y.Fits g)
   (e: ∀ t,HX.EqAt (NSA.Scale.eye g _) (X.cut t) (Y.cut t)):
   g.Tiny (X.d₁ Y):=by
 suffices OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (X.d₁ Y) (0) by
   exact (residue78 hg).mpr this
 rw [HX.Obj.Flag.d₁,HX.Obj.Flag.over_layer,HX.Obj.Flag.over_layer, ← NSA.Piece.integral_add]
 apply NSA.Piece.Layer.left
 intro t
 simp only [NSA.Piece.Layer.Rule.Goal,NSA.Piece.add_val,HX.Obj.Flag.overDensity_val,NSA.Piece.zero_val]
 by_cases m:g.Mod t
 · right
   have h₁:=(residue78 hg).mp (e t).1.tiny
   have h₂:=(residue78 hg).mp (e t).2.tiny
   refine ⟨?_,weight78 hg m⟩
   have v:=AlmostEq.add h₁ h₂
   rw [add_zero] at v
   exact v
 · left; rw [a.far m,b.far m]; simp
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
private lemma dimension78 (gm:g≤ G) {u:NSA.fixed ℝ} (hu:0< u)
 (mu:g.Mod u) (mi:g.Mod u⁻¹) {x y:G.R}
 (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (x/G.res u) (y/G.res u)):
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v y.val x.val:=by
 have p:=mu.mono gm
 have j:=mi.mono gm
 have m:OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v) (G.res u) (1):=by
  obtain ⟨n,h⟩:=Scale.mod_iff.mp mu
  have vg:G.Mod g.v:=gm
  have t:=(Scale.res_le_iff p.abs (vg.pow n)).mpr (AlmostLE.of_le h)
  rw [Scale.res_abs p,Scale.res_pow vg] at t
  refine ⟨n,?_⟩
  rw [abs_one,mul_one]
  have nn:0≤ G.res g.v:=by
   rw [← G.res_zero]
   exact (Scale.res_le_iff G.mod_zero vg).mpr
    (AlmostLE.of_le (zero_le_two.trans g.two_le))
  exact t.trans (pow_le_pow_left₀ nn ((le_abs_self _).trans (le_max_right _ _)) _)
 have n:G.res u≠ 0:=by
  intro e
  have v:=Scale.res_mul p j
  rw [mul_inv_cancel₀ hu.ne',Scale.res_one,e,zero_mul] at v
  exact one_ne_zero v
 have q:=AlmostEq.mul_right l m
 rw [div_mul_cancel₀ _ n,div_mul_cancel₀ _ n] at q
 intro hq
 apply AlmostEq.le (AlmostEq.symm q)
 apply (NSA.RTrop.grow _ _ _).mpr
 exact Grow.change hq (gauges78 gm).2
end HX.Obj.Flag
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
variable [PlaceAPI]
namespace Ink
private lemma good78 {s:Slot} (r:Ready s):s.Good gS:=by
 have g:QS 200000≤ gS:=QS_strictMono.monotone (by decide:200000≤ 1000000)
 obtain ⟨⟨a,b,c⟩,d,e⟩:=r.1
 exact ⟨⟨a.mono g,b.mono g,c.mono g⟩,d.mono g,e.mono g⟩
private lemma amp78:gS.Mod amplitude:=
 Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp 1100).2)
  (QS_strictMono.monotone (by decide:1100≤ 1000000))
private lemma mu78 {s:Slot} (r:Ready s):VF.Regular s.mu:=by
 have m:=good78 r
 have ell:gS.Mod s.ell:=by
  refine ⟨0,?_⟩
  simpa only [abs_of_pos s.ell_pos,abs_one,pow_zero,one_mul] using s.ell_lt.le
 refine ⟨s.mu_pos,m.1.2.2.mul ell,?_⟩
 rw [Slot.mu,mul_inv_rev]
 exact m.2.2.mul m.2.1
private lemma double78 {s:Slot} (r:Ready s):VF.Regular (2*s.mu):=by
 have m:=mu78 r
 have two:gS.Mod 2:=by simpa only [one_add_one_eq_two] using gS.mod_one.add gS.mod_one
 have h:gS.Mod (2⁻¹):=by
  refine ⟨0,?_⟩
  rw [abs_of_pos (by positivity),pow_zero,abs_one,one_mul]
  exact inv_le_one_of_one_le₀ one_le_two
 refine ⟨mul_pos zero_lt_two m.1,two.mul m.2.1,?_⟩
 rw [mul_inv_rev]
 exact m.2.2.mul h
variable (F:Cab z) (r:Ready s) {p:HParam} (hp:NS p)
include r hp
set_option synthInstance.maxSize 2048 in
private lemma lamp_cut {b f} (h:Test z s b f) (t):
  (HX.LeAt (NSA.Scale.eye (pin) _) (f.image ((F.lamp s p).cut t)) ((F.lamp s p).cut t)):=by
 obtain ⟨p,i,m,_,rfl⟩:=h.rep r
 have a:=((F.dawn_ret hp).stable (s:=s) (good_pin (good78 r)) t).scalar
 refine a _ ?_
 change pin.Mod (z.main.price (z.main.powMat p i))
 refine Grow.trans (Grow.of_abs_le ?_) m.abs
 rw [abs_of_nonneg (z.main.price_nonneg _),abs_abs]
 exact z.main.price_powMat p i
set_option synthInstance.maxSize 2048 in
private lemma close_low:gS.Tiny (((F.ret p).K s.mu).d₁ (F.lamp s p)):=by
 let X:(z.main.X s).Flag:=(F.ret p).K s.mu
 let Y:=F.lamp s p
 have d:=F.dawn_ret hp
 have a:X.Fits gS:=(d.boxK _).fits amp78
 have b:Y.Fits gS:=(d.boxY _).fits amp78
 have gp:=good_pin (good78 r)
 have ms:=mu78 r
 have e (t):(HX.EqAt (NSA.Scale.eye (gS) _) (X.cut t) (Y.cut t)):=by
  have lo:=d.ev (s:=s) (x:=s.mu) gp ms.sized t
  have id:(z.main.ev s s.mu).image (X.cut t)= X.cut t:=by
   rw [z.main.ev_self (live_pin z gp)]
   apply Sub.ext
   intro y
   simp [Hom.mem_image]
  rw [id] at lo
  apply LeAt.eq_of_approx_dim (lo.weaken_eye gS_pin.le)
  have l:=d.lengthK (s:=s) (x:=s.mu) gp ms.wide t
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (_) ((X.cut t).dim/ _) ((Y.cut t).dim/ _) at l
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (_) (((Y.cut t).dim:(NSA.fixed ℝ))) (((X.cut t).dim:(NSA.fixed ℝ)))
  exact HX.Obj.Flag.dimension78 (gS_G z) ms.1 ms.2.1 ms.2.2
   (x:=(X.cut t).dim) (y:=(Y.cut t).dim) l
 exact HX.Obj.Flag.distance78 (gS_G z) a b e
set_option synthInstance.maxSize 2048 in
theorem lamp_floats:Floats z s (F.lamp s p):=by
 have d:=F.dawn_ret hp
 have gp:=good_pin (good78 r)
 have hs:=live_pin z gp
 have sm:=mu78 r
 have dm:=double78 r
 have amp:=amp78.mono gS_pin.le
 have a:=z.main.ev_surj (x:=2*s.mu) hs (dm.width z)
   (AlmostLE.of_le (by rw [two_mul]; exact le_add_of_nonneg_right s.mu_pos.le))
 let lo:(z.main.X s).Flag:=(F.ret p).K s.mu
 let hi:=a.push ((F.ret p).K (2*s.mu))
 have box:hi.box amplitude:=(d.boxK _).map a.cutMap
 have fits:(F.lamp s p).Fits pin:=(d.boxY _).fits amp
 refine Back.floats (x:=lo) (x' :=hi)
   ⟨⟨fits,fun f h=> fits.fine_leak fits (pin_G z) _ (lamp_cut F r hp h)⟩,
     ?_,?_,close_low F r hp,calm_eval F r hp hi box (fun _=> rfl)⟩
 · intro f h
   have lf:lo.Fits pin:=(d.boxK _).fits amp
   refine lf.fine_leak (box.fits amp) (pin_G z) _ ?_
   obtain ⟨q,i,m,c,rfl⟩:=h.rep r
   have pass:z.main.Pass s.mu (2*s.mu) (z.main.powMat q i):=
     ⟨sm.width z,dm.width z,z.main.ok_powMat q i,AlmostLE.of_le (by
       rw [two_mul]
       exact add_le_add_right ((z.main.ht_powMat q i).trans (c rfl)) _)⟩
   have e:=z.main.ev_vx hs pass
   rw [z.main.ev_self hs,Hom.comp_id] at e
   intro t
   rw [←e,Hom.image_comp,Hom.image_leAt]
   refine (d.vx (x:=s.mu) (y:=2*s.mu) sm.sized dm.sized _ pass t).trans ?_
   exact Hom.image_leAt.mp (LeAt.refl _)
 · intro f h
   refine (box.fits amp).fine_leak fits (pin_G z) _ ?_
   intro t
   have e:(HX.LeAt (NSA.Scale.eye (pin) _) (hi.cut t) ((F.lamp s p).cut t)):=
     d.ev (s:=s) (x:=2*s.mu) gp dm.sized t
   exact Hom.image_leAt.mpr (e.trans (Hom.image_leAt.mp (lamp_cut F r hp h t)))
end Ink
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Representation lemmas adapted from the merged Radio.Basic source in B044
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
private abbrev zu (F:G→ Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
variable {z:Archive} (T:Torch z) {p:HPrime}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {u w:Radio z p}
open NSA.ShelfModel Filter NF
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→ S→ Keys.Board J→ J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→ Sw44 J S
private def Bell44 {E:EC.Env} {J:EC.Job E} {P:Nat.Primes} {S:Type} (U:Ra44 J P S):Prop:=
 ∀ v σ i q, ‖verticalAt v σ (U v σ i q)‖=1
private abbrev ctx44 (z:Archive) (p:HPrime):=
 zu (fun _=>Type) (zu (fun _=>Nat.Primes) (zu (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
private abbrev withU44 (u:Radio z p):=zu channel44 (ctx44 z p) u
private abbrev withW44 (u w:Radio z p):=zu (fun r=>channel44 r.1) (withU44 u) w
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
private lemma fld44 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
private lemma sen44 (a:Rep j (job z.E) J):Rep j (Igneous.Freeze.Sensor z.E) (fun i=>Keys.Board (J i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 exact rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid r)
private lemma sw44 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Swarm z) (fun i=>Sw44 (J i) (S i)):=
 rep_arr (rep_Gal (fld44 a)) (rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a))))
private lemma rad44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>Ra44 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld44 a) b) (sw44 a c)
private lemma ctxRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx44 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private lemma uRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
  Models j (withU44 u) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
private lemma wRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):
  Models j (withW44 u w) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩,W i⟩):=
 models_push _ _ _ _ _ _ _ (uRep44 a b c d) e
set_option maxHeartbeats 450000 in
private lemma bell44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
 Tr j (Ringing u) (fun i=>Bell44 (U i)):=
by
 unfold Ringing
 have h:=tr_readProp (Sigma (@channel44 z.E)) (fun r=>Bell44 r.2) (withU44 u) _ (uRep44 a b c d)
 exact h
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
private lemma both44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j u U∧ Rep j w W:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 have t:=rad44 a b c
 obtain ⟨r,U,d⟩:=t.exists_rep u
 obtain ⟨s,W,e⟩:=(t.reidx r).exists_rep w
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,d.reidx s,e⟩
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 800000 in
private lemma keys44 (a:Rep j (job z.E) J) (l:Rep j (Rest z) L):
 Rep j (console z.E (Rest z)) (fun i=>Keys.Action (J i) (L i)):=
by
 let env:=Pin21.ad (Pin21.ad start (job z.E)) (Rest z)
 have e:env.valid j (fun i=>⟨⟨(),J i⟩,L i⟩):=⟨⟨rfl,a⟩,l⟩
 exact (Pin21.im env (console z.E (Rest z))).val.get e
set_option maxHeartbeats 850000 in
private lemma getT44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S L:Sample→Type) (F:∀i,Keys.Action (J i) (L i)) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j (Rest z) L∧
  Rep j T.keys F∧ Rep j u U∧ Rep j w W∧ (∀i,Finite (S i))∧ (∀i,Finite (L i)):=by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 obtain ⟨r,L,l⟩:=(rep_std j Type).exists_rep (Rest z)
 obtain ⟨s,F,f⟩:=(keys44 (a.reidx r) l).exists_rep T.keys
 have m:=(c.reidx r).reidx s
 have n:=l.reidx s
 obtain ⟨q,_,h⟩:=reindex_of_eventually (((rep_finite m).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite n).mp (inferInstance:HFinite (Rest z)).out))
 exact ⟨_,_,_,_,_,_,_,_,((a.reidx r).reidx s).reidx q,((b.reidx r).reidx s).reidx q,
  m.reidx q,n.reidx q,f.reidx q,((d.reidx r).reidx s).reidx q,((e.reidx r).reidx s).reidx q,
  fun i=>(h i).1,fun i=>(h i).2⟩
private abbrev rig44 (T:Torch z) (u:Radio z p):=
 zu (fun r=>Ra44 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2)
  (zu (fun r=>Keys.Action r.1.1.1.2 r.2) (zu (fun _=>Type) (ctx44 z p) (Rest z)) T.keys) u
set_option maxHeartbeats 700000 in
private lemma rigRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Models j (rig44 T u) (fun i=>⟨⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,L i⟩,F i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (ctxRep44 a b c) l) f) d
set_option maxHeartbeats 850000 in
private lemma tun44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Rep j (tuner T u) (fun i v σ=>bundle (fun x=>Keys.mat (F i) (U i v σ x))):=
 rep_read _ _ _ _ _ _ _ (rigRep44 T a b c l f d)
private abbrev airCtx44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 zu (fun _=>ℤ) (zu (fun r=>Sw44 r.1.1.2 r.2) (ctx44 z p) b) j
private lemma airRep44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):
  Models j (airCtx44 p b t) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y i⟩,n i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 a q c) l) e
set_option maxHeartbeats 850000 in
private lemma air44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):Rep j (broadcast p t b) (fun i (v:FinEmb (J i).K (P i)) σ=>Y i (tag v (n i) σ)):=
 rep_read _ _ _ _ _ _ _ (airRep44 a q c l e)
open scoped Radio
set_option maxHeartbeats 850000 in
private lemma br44 {b:Swarm z} (a:Rep j (job z.E) J) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j b Y):
  Rep j (T.branch b) (fun i σ=>bundle (fun x=>Keys.mat (F i) (Y i σ x))):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty a) c) l) f) d)
-- Local matrix part of OAI.NumberTheory.RankCircuits.Torque.Shade.Film
open Prism Prism.Rotor
variable {m:fixed ℕ} {D:Prism.Rotor z.Spect m} {t:fixed ℝ} {r:Prism.Shift z.Spect}
variable {M:Sample→ℕ} {Z:∀ i,Badge (S i) (M i)} {R:∀ i,S i→ℤ}
set_option maxHeartbeats 1350000 in
private lemma rockLink68 (g:Rep j (job z.E) J) (s:Rep j z.Spect S)
  (x:Rep j r R) (y:Rep j (T.rock r) Y):
  ∀ᶠ i in base j,∀ σ a b,R i a=R i b→Y i σ a=Y i σ b:=by
 have h:∀ σ a b,r a=r b→T.rock r σ a=T.rock r σ b:=by
  intro σ a b ab
  rw [T.rock_apply,T.rock_apply,ab]
 have f:=rep_Gal (fld44 g)
 have c:=rep_arr (sen44 g) (rep_K (fld44 g))
 apply (tr_all _ _ _ (fun i σ=>∀ a b,R i a=R i b→Y i σ a=Y i σ b) f ?_).mp h
 intro σ u σ' d
 have U:=rep_ieval (f.reidx u) ((rep_arr s c).reidx u) (y.reidx u) d
 apply tr_all _ _ _ (fun i a=>∀ b,R (u i) a=R (u i) b→Y (u i) (σ' i) a=Y (u i) (σ' i) b) (s.reidx u)
 intro a v A l
 apply tr_all _ _ _ (fun i b=>R (u (v i)) (A i)=R (u (v i)) b→
  Y (u (v i)) (σ' (v i)) (A i)=Y (u (v i)) (σ' (v i)) b) ((s.reidx u).reidx v)
 intro b w B k
 have S':=((s.reidx u).reidx v).reidx w
 have E:=((c.reidx u).reidx v).reidx w
 have F:=((x.reidx u).reidx v).reidx w
 have V:=(U.reidx v).reidx w
 apply tr_arrow _ _ _ _ ((rep_ieval S' (rep_std _ ℤ) F (l.reidx w)).eq_iff (rep_ieval S' (rep_std _ ℤ) F k))
 exact (rep_ieval S' E V (l.reidx w)).eq_iff (rep_ieval S' E V k)
private abbrev Bg68:=Σ q:(Σ _:(Σ _:Unit,Type),ℕ),Badge q.1.2 q.2
private abbrev Px68:=Σ _:(Σ q:Bg68,q.1.1.2→ℤ),Nat.Primes
set_option maxHeartbeats 1050000 in
private lemma periodic68 (s:Rep j z.Spect S) (m':Rep j m M) (d':Rep j D Z)
  (q:Rep j p P) (x:Rep j r R) (per:D.Periodic p r):
  ∀ᶠ i in base j,(Z i).rail.Periodic (Z i).k (R i) (P i):=
 (tr_readProp Px68 (fun q=>(Badge.rail q.1.1.2).Periodic (Badge.k q.1.1.2) q.1.2 q.2) _ _
  (models_push _ (fun _=>Nat.Primes) (fixed Nat.Primes) _ p _ P
   (models_push Bg68 (fun q=>q.1.1.2→ℤ) _ _ r _ R (gearRep68 s m' d') x) q)).mp per
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2900000 in
private lemma blackoutSample68 (v:D.Valid t) (w:D.Sized) (per:D.Periodic p r)
  (ok:z.main.OkLocal (z.main.atPrime p (T.branch (T.rock r))))
  (e:fixed ℕ) {c d:Swatch z.Spect}
  (low:∀ i j,c i=std true→d j=std true→hval (D.index j)+p.nat*e≤hval (D.index i))
  {C H:∀i,S i→Bool} {E W':Sample→ℕ} {FF:∀ i,Fintype (S i)} {DE:∀i,DecidableEq (S i)}
  (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S) (l:Rep j (Rest z) L)
  (f:Rep j T.keys F) (m':Rep j m M) (z':Rep j D Z) (x:Rep j r R) (y:Rep j (T.rock r) Y)
  (e':Rep j e E) (u:Rep j pencilWidthN W') (c':Rep j c C) (d':Rep j d H)
  (a:Rep j (idxFin (I:=z.Spect)) FF) (b':Rep j (idxDec (I:=z.Spect)) DE) (tl:∀ i,Finite (L i)):
  z.main.MatchTint e
    (z.hitch p (zMask c)*
     ((z.hitch p D.decode*z.main.atPrime p (T.branch (T.rock r))*z.hitch p D.encode)*
      z.hitch p (zMask d))) 0:=by
 have K:=fld44 g
 have n:=rep_prod s l
 have fi:∀i,Finite (S i×L i):=by
  intro i
  letI:=FF i
  letI:=tl i
  infer_instance
 have U:=rep_iconst (rep_fin K b) (rep_arr (rep_Gal K) (rep_mat K n n)) (br44 T g s l f y)
 have c₀:=hitchRep68 K s l b (maskRep68 s c' a b')
 have d₀:=hitchRep68 K s l b (maskRep68 s d' a b')
 have de:=hitchRep68 K s l b (deRep68 s m' z' u)
 have en:=hitchRep68 K s l b (enRep68 s m' z')
 have G:=FlightRep.loc K n b de U z.main.finite.out fi
 have B:=FlightRep.loc K n b G en z.main.finite.out fi
 have A:=FlightRep.loc K n b B d₀ z.main.finite.out fi
 have V:=FlightRep.loc K n b c₀ A z.main.finite.out fi
 apply (tintRep68 K n b V e').mpr
 filter_upwards [(FlightRep.ol K n b U).mp ok,rockLink68 T g s x y,periodic68 s m' z' b x per,
  affRep68 v s m' z',fitsRep68 v w s m' z' u,lowRep68 s m' z' b e' c' d' low] with i o h pp af ft lg
 intro place σ
 letI:=FF i
 letI:=DE i
 letI:=tl i
 letI:=Fintype.ofFinite (L i)
 classical
 exact Prism.Rail.blackout68 (w:=verticalAt place σ) (f:=@Fintype.ofFinite _ (fi i)) (Z i).rail ft af pp
  (fun x=>Keys.mat (F i) (Y i σ x)) (o place σ)
  (fun x y ht=>congrArg (Keys.mat (F i)) (h σ x y ht)) (E i) lg
end
end Pas
namespace Prism.Rotor
open Pas NSA.ShelfModel NF
open scoped Pas.Radio
variable {z:Archive} {p:HPrime} {m:(NSA.fixed ℕ)} {D:Prism.Rotor z.Spect m} {t:(NSA.fixed ℝ)} {r:Shift z.Spect}
set_option maxHeartbeats 2750000 in
set_option synthInstance.maxSize 2048 in
lemma blackout_local (v:D.Valid t) (w:D.Sized) (per:D.Periodic p r)
  (T:Torch z) (ok:z.main.OkLocal (z.main.atPrime p (T.branch (T.rock r))))
  (e:(NSA.fixed ℕ)) {c d:Swatch z.Spect}
  (low: ∀ i j,c i=std true→d j=std true→
   hval (D.index j)+p.nat*e≤hval (D.index i)):
  z.main.MatchTint e
   (z.hitch p (zMask c)*
    ((z.hitch p D.decode*z.main.atPrime p (T.branch (T.rock r))*z.hitch p D.encode)*
     z.hitch p (zMask d)))
   0:=by
 obtain ⟨j,J,P,S,L,F,U,W,g,b,s,l,f,_,_,_,n⟩:=getT44 T (1:Radio z p) 1
 obtain ⟨r1,M,m1⟩:=(rep_std j ℕ).exists_rep m
 obtain ⟨r2,Z,z1⟩:=(deckRep68 (s.reidx r1) m1).exists_rep D
 obtain ⟨r3,R,x⟩:=(rep_arr ((s.reidx r1).reidx r2) (rep_std _ ℤ)).exists_rep r
 obtain ⟨r4,Y,y⟩:=(sw44 (((g.reidx r1).reidx r2).reidx r3) (((s.reidx r1).reidx r2).reidx r3)).exists_rep (T.rock r)
 obtain ⟨r5,E,e1⟩:=(rep_std r4.stage ℕ).exists_rep e
 obtain ⟨r6,A,u⟩:=(rep_std r5.stage ℕ).exists_rep pencilWidthN
 obtain ⟨r7,C,c1⟩:=(rep_arr ((((((s.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (rep_std _ Bool)).exists_rep c
 obtain ⟨r8,H,d1⟩:=(rep_arr (((((((s.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7) (rep_std _ Bool)).exists_rep d
 obtain ⟨r9,FF,a⟩:=(rep_FintObj ((((((((s.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8)).exists_rep (idxFin (I:=z.Spect))
 obtain ⟨r10,DE,b1⟩:=(rep_DecEqObj (((((((((s.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9)).exists_rep (idxDec (I:=z.Spect))
 exact blackoutSample68 T v w per ok e low
  ((((((((((g.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((((((b.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((((((s.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((((((l.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((((((f.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  (((((((((m1.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((((z1.reidx r3).reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  (((((((x.reidx r4).reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((((y.reidx r5).reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  (((((e1.reidx r6).reidx r7).reidx r8).reidx r9).reidx r10)
  ((((u.reidx r7).reidx r8).reidx r9).reidx r10)
  (((c1.reidx r8).reidx r9).reidx r10)
  ((d1.reidx r9).reidx r10)
  (a.reidx r10)
  b1
  (fun i=>n (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 i)))))))))))
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
