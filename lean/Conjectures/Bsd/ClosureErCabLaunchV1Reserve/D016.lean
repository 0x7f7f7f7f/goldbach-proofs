import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D014
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D015
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open WPrism Wind Spectrum DeskTheory
open OAI.NumberTheory.RankCircuits.Flow (Ctx Test)
open NumberField
namespace Earshot
variable {ι:Type} [Fintype ι] {S:Scene} {p:Nat.Primes}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S} {C:Ctx G.flow} {v:FinEmb F p}
def Baffled (C:Ctx G.flow) (v:FinEmb F p) (a:Chart S ι) (k:Sector ι)
  {A:Type} (x:C.Ω→A):Prop:=
 ∀ ⦃t w⦄,Attest C v t w→
  ∀ ⦃U:Set (Space ι)⦄,IsCell U→PosBand U→
  ∀f∈k.faces,(∀q∈U,0< f (mom ι q))→
  ∀g:A→Ainf p,w.proj (frame a) U (g∘x)=0
variable {a:Chart S ι} {k:Sector ι} {b:Band} {m:ℕ} {h:ℝ}
variable {A:Type} {x:C.Ω→A} {g:A→Ainf p}
def coneLabel (a:Chart S ι) (k:Sector ι) (b:Band) (m:ℕ):WLabel S where
 F:=frame a
 U:=scope a k b
 cell:=cell ..
 pos:=ANG.slab_positive (frame a) Set.inter_subset_left
 k:=m
lemma hears_band (hv:Baffled C v a k x) {t w} (att:Attest C v t w)
   (hit:w.Hit (coneLabel a k b m) 0 h (g∘x)):
   w.Hit (bandLabel (frame a) b m) 0 h (g∘x):=by
 rw [hit_def] at hit ⊢
 intro V c s t d
 refine ANG.or_cone c k (fun q=>ANG.slab_away _ _ (s q))
   (fun U=>W.Deep m t (w.proj (frame a) U (g∘x))) ?_ ?_ ?_
 · intro _ _ _ _ cut l r
   erw [←ANG.proj_cut w (frame a) cut (g∘x)]
   exact l.add r
 · intro U u cu f mf out
   rw [hv att cu (ANG.slab_positive (frame a) (b:=b) (u.trans s)) _ mf out]
   exact W.deep_zero
 · intro U u cu cone
   exact hit U cu (fun q mq=>⟨s (u mq),cone q mq⟩) t (fun q mq=>d q (u mq))
lemma hears_cone {α:Type} {w:World S p α} {t} {f}
  (hit:w.Hit (bandLabel (frame a) b m) t h f):
  w.Hit (coneLabel a k b m) t h f:=by
 rw [hit_def] at*
 exact fun V c s=>hit V c (fun _ q=>(s q).1)
variable [Flow.Laws G.flow] [Probing G]
lemma pay_probe (hv:Baffled C v a k x) {t w} (att:Attest C v t w) {μ} (hn:0≤ μ)
  (pHit:w.Hit (bandLabel (frame a) b (m-1)) 0 h (g∘x))
  (uHit:w.Hit (bandLabel (frame a) b m) (-μ) h (g∘x)):
  Pays C v t (.probe h (bandLabel (frame a) b m) (g∘x)) (k.mass*(b.mu* μ)):=by
 let charge:=(m-(m-1):ℕ)*((frame a).mass (scope a k b)* μ)
 let localTest:Sheet S p C.Ω:= .probe h (coneLabel a k b m) (g∘x)
 have localPays:Pays C v t localTest charge:=by
  intro z
  have hp:=hears_cone (k:=k) pHit
  have hu:=hears_cone (k:=k) uHit
  simpa only [mul_zero,add_zero] using!
   att.add_probe z h (coneLabel a k b m) (g∘x) μ 0 (m-1) (Nat.sub_le ..)
    (fun _ _=>by simpa only [mul_zero,add_zero])
    (by rw [sub_zero];exact hp) (by simpa only [sub_zero])
 have low:charge≤k.mass*(b.mu* μ):=by
  have nn:0≤(frame a).mass (scope a k b):=MeasureTheory.measureReal_nonneg
  rw [←mul_assoc]
  refine (mul_le_of_le_one_left (mul_nonneg nn hn) ?_).trans
   (mul_le_mul_of_nonneg_right (mass a k b) hn)
  exact_mod_cast show m-(m-1)≤1 by omega
 refine (localPays.relax low).then_free ?_
 obtain ⟨w',att'⟩:=attest C v localTest
 exact Checks.probe.free att' (hears_band hv att' (Checks.probe.forces_self att'))
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
end
end
namespace OAI.NumberTheory.RankCircuits.WPrism
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
abbrev incl:=Algebra.linearMap P.T P.F
def O:P.Lattice:=P.incl.range
def lat (x:P.T):=P.O⊔P.I x
def cut (x y:P.T):=(WPrism.scale (P.ι y) P.O)⊔P.I x
variable {x y z:P.T} {a b:P.F} {L:P.Lattice}
lemma mem_O:a∈P.O↔∃x,P.ι x=a:=Iff.rfl
lemma ι_O (x:P.T):P.ι x∈P.O:=P.mem_O.mpr ⟨x,rfl⟩
lemma O_lat (x:P.T):P.O≤P.lat x:=le_sup_left
lemma ι_lat (x z:P.T):P.ι z∈P.lat x:=P.O_lat _ (P.ι_O z)
lemma on_lat (x:P.T):P.On x (P.lat x):=le_sup_right
lemma on_cut (x y:P.T):P.On x (P.cut x y):=le_sup_right
lemma lat_pad (d:x∣y):P.lat y⊔P.I x=P.lat x:=by
 rw [lat,lat,sup_assoc,sup_eq_right.mpr (P.I_mono d)]
lemma lat_mono (d:x∣y):P.lat y≤P.lat x:=by
 rw [←P.lat_pad d];exact le_sup_left
lemma mem_lat:a∈P.lat x↔∃t,P.atX x a=P.atX x (P.ι t):=by
 simp [lat,mem_pad,mem_O]
lemma lat_one:P.lat 1= ⊤ :=
 top_unique fun a _=>(P.on_lat 1).of_zero (P.atX_one a)
lemma On.scale_lat {P:WPrism v J} {x:P.T} {L:P.Lattice} {a:P.F}
  (h:P.On x L) (ha:a∈P.lat x):(WPrism.scale a L)≤L:=by
 obtain ⟨t,e⟩:=P.mem_lat.mp ha
 exact h.scale_le e (scale_ι _ _)
lemma lat_mul (ha:a∈P.lat x) (hb:b∈P.lat x):a*b∈P.lat x:=
 (P.on_lat x).scale_lat ha (in_scale _ hb)
lemma mem_cut:a∈P.cut x y↔∃t,P.atX x a=P.atX x (P.ι (y*t)):=by
 simp [cut,mem_pad,mem_scale,mem_O]
lemma cut_lat (x y:P.T):P.cut x y≤P.lat x:=
 sup_le_sup (scale_ι _ _) le_rfl
lemma cut_shift {u:P.Fˣ} (x:P.T) (e:(u:P.F)=P.ι y):
  P.cut x y=(WPrism.move u (P.lat x)):=by
 rw [cut,lat,shift_sup,P.I_shift,←e,unit_scale]
lemma ι_cut (h:P.Clean x):P.ι z∈P.cut x y↔z∈box x y:=by
 rw [mem_cut,mem_box]
 simp only [P.atX_ι h]
 constructor
 · rintro ⟨a,b,e⟩
   exact ⟨b,a,sub_eq_iff_eq_add.mp e⟩
 · rintro ⟨a,b,rfl⟩
   exact ⟨b,a,add_sub_cancel_right ..⟩
lemma scale_lat_cut (x y:P.T):
  (WPrism.scale (P.ι y) (P.lat x))≤P.cut x y:=by
 rw [lat,scale_sup]
 exact sup_le_sup le_rfl (scale_ι _ _)
lemma cut_le (h:P.On x L) (k:P.ι y∈L):P.cut x y≤L:=
 sup_le (scale_le.mpr (fun a ha=>mul_comm a _ ▸
  h.scale_lat (P.O_lat x ha) (in_scale a k))) h
lemma cut_order (e:y∈box x z):P.cut x y≤P.cut x z:=by
 refine P.cut_le (P.on_cut x z) ?_
 obtain ⟨a,b,rfl⟩:=mem_box.mp e
 exact P.mem_cut.mpr ⟨b,by simp [P.atX_self]⟩
lemma rix_cut (h:P.Clean x) (y:P.T):
  rix (P.cut x y) (P.lat x)= mult x y:=by
 symm
 refine rix_via P.incl (fun _ _=>(P.ι_cut h).symm) (fun z _=>P.ι_lat _ _) ?_
 intro a ha
 obtain ⟨t,e⟩:=P.mem_lat.mp ha
 exact ⟨t,trivial,(P.on_cut _ _).of_zero (by rw [map_sub,e];exact sub_self _)⟩
lemma step_of_mult (h:P.Clean x) {u:P.Fˣ} (e:(u:P.F)=P.ι y) {n:ℕ}
  (m:mult x y=P.q^n):StepCost u (P.lat x) (n*P.μ):=by
 rw [StepCost,←P.cut_shift x e,P.gap_eq (P.cut_lat _ _)]
 have r:=(P.rix_cut h y).trans m
 exact ⟨linked_of_le (P.cut_lat _ _) (r ▸ pow_ne_zero _ P.q_ne),P.len_pow r⟩
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {j:Shift J} {m:ℕ} {L:P.Lattice}
lemma pi_box {a b:ℕ} (h:P.e j*m+b≤P.e j*a):
  P.pi^a∈box (P.X j^m) (P.U^b):=by
 have l:m≤a:=le_of_mul_le_mul_left (by omega) (P.e_pos j)
 have e:P.e j*(a-m)+P.e j*m=P.e j*a:=by
  rw [←mul_add,Nat.sub_add_cancel l]
 apply box_mono dvd_rfl (pow_dvd_pow P.U (show b≤P.e j*(a-m) by omega))
 rw [pow_mul]
 exact box_pow (P.pi_in j) (by omega)
lemma U_box {a b:ℕ} (h:P.e j*(m+a)≤b):
  P.U^b∈box (P.X j^m) (P.pi^a):=by
 apply Ideal.mem_of_dvd _ (pow_dvd_pow P.U h)
 rw [pow_mul]
 exact box_pow (P.U_in j) (by omega)
lemma pp_uu {a b:ℤ} (onL:P.On (P.X j^m) L)
   (h:(P.e j:ℤ)*m≤(P.e j:ℤ)*a+b):
   (WPrism.move ((P.pp^a*P.uu^b)) L)≤L:=by
 have e:(0:ℤ)≤P.e j:=by positivity
 rcases a with a | a
 · rcases b with b|b
   · change (WPrism.move ((P.pp^(a:ℤ)*P.uu^(b:ℤ))) L)≤L
     rw [zpow_natCast,zpow_natCast,shift_mul]
     exact le_trans (shift_mono _ (P.uu_le _ _)) (P.pp_le _ _)
   · change (WPrism.move ((P.pp^(a:ℤ)*P.uu^(-((b+1:ℕ):ℤ)))) L)≤L
     rw [zpow_neg,zpow_natCast,zpow_natCast,←shift_le_shift (P.uu^(b+1)),
      ←shift_mul,mul_comm (P.pp^a),←mul_assoc,mul_inv_cancel,one_mul]
     rw [←unit_scale (P.pp^a),P.pp_pow]
     exact onL.scale_box (P.pi_box (by
      change _≤(P.e j:ℤ)*a+(-((b+1:ℕ):ℤ)) at h
      rw [←sub_eq_add_neg] at h
      exact_mod_cast (le_sub_iff_add_le.mp h)))
       (P.uu_pow _)
 · change _≤(P.e j:ℤ)*(-((a+1:ℕ):ℤ))+b at h
   have b0:0≤b:=by
     rw [mul_neg] at h
     have:(0:ℤ)≤P.e j*(m:ℤ):=by positivity
     have:(0:ℤ)≤P.e j*((a+1:ℕ):ℤ):=by positivity
     omega
   lift b to ℕ using b0
   rw [zpow_negSucc,zpow_natCast,←shift_le_shift (P.pp^(a+1)),
     ←shift_mul,←mul_assoc,mul_inv_cancel,one_mul]
   rw [←unit_scale (P.uu^b),P.uu_pow]
   refine onL.scale_box (P.U_box ?_) (P.pp_pow _)
   rw [mul_neg] at h
   rw [mul_add,←Int.ofNat_le,Int.natCast_add,Int.natCast_mul,Int.natCast_mul]
   omega
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
namespace Mesh
variable (g:Mesh p)
def shell (p:Nat.Primes):Band:=⟨1,p.val,zero_lt_one,prime_gt p⟩
lemma hit_shell {w:World S p α} {E:Frame S} {f:α→Ainf p} {k:ℕ} {h:ℝ}
  (hit:∀ i,w.Hit (bandLabel E (g.cell i) k) 0 h f):
  w.Hit (bandLabel E (shell p) k) 0 h f:=by
 have deep (n:ℕ) (hn:n≤ g.N) {U:Set E.M} (cell:IsCell U)
   (radial:U⊆ strip 1 (g.pt n)) (b:ℝ) (d:∀ q∈U,b≤0+q.fst*h):
   W.Deep k b (w.M.wact.e E U (w.x.wval f)):=by
  induction n generalizing U with
  | zero=>
   have e:U= ∅ :=by
    rw [Nat.cast_zero,g.pt_zero] at radial
    exact Set.eq_empty_of_forall_notMem fun q h=>lt_asymm (radial h).1 (radial h).2
   rw [e,Action.empty]
   exact W.deep_zero
  | succ n ih=>
   have ne:=(g.pt_pos n).ne'
   rw [←w.M.wact.hcut E cell ne]
   rw [Nat.cast_succ] at radial
   exact W.Deep.add
    (ih (by omega) (cell.inter (E.below_cell ne))
     (fun _ m=>⟨(radial m.1).1,m.2⟩) (fun _ m=>d _ m.1))
    (hit ⟨n,hn⟩ _ (cell.inter (E.above_cell ne))
     (fun _ m=>⟨m.2,(radial m.1).2⟩) b (fun _ m=>d _ m.1))
 exact fun _ cell sub=>deep g.N le_rfl cell (by rw [g.pt_N];exact sub)
end Mesh
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
def tone (P:WPrism ν J) (x:α→ι→ℤ) (r:ι→P.R):α→Ainf p:=
 fun a=>P.map (r ⬝ᵥ (fun i=>x a i))
lemma tone_zero (x:α→ι→ℤ):P.tone x 0=0:=by ext;simp [tone]
lemma tone_add (x:α→ι→ℤ) (r s):
 P.tone x (r+s)=P.tone x r+P.tone x s:=by funext;simp [tone,add_dotProduct]
lemma tone_smul (x:α→ι→ℤ) (c) (r):
  P.tone x (c•r)=P.map c•P.tone x r:=by
 funext;simp [tone,smul_dotProduct,smul_eq_mul]
structure Ray (P:WPrism ν J) (S:Scene) where
 D:P.Pane
 E:Frame S
 c:Band
namespace Ray
variable (R:Ray P S) {h:ℝ}
abbrev label:=bandLabel R.E R.c R.D.k
def Fits (h:ℝ):Prop:=R.c.b*h≤R.D.d*P.μ
def hears (h:ℝ) (w:World S p α) (x:α→ι→ℤ):Subspace P ι:={
 carrier:={r | w.Hit R.label 0 h (P.tone x r)}
 zero_mem':=by simp only [Set.mem_ofPred,tone_zero];exact hit_zero
,add_mem':=by simp only [Set.mem_ofPred,tone_add];exact fun {_ _}=>World.Hit.add
 smul_mem':=by
  simp only [Set.mem_ofPred,tone_smul]
  exact fun _ _ h=>hit_smul h _ }
lemma heard {w:World S p α} {x:α→ι→ℤ} {r}:
 r∈R.hears h w x↔w.Hit R.label 0 h (P.tone x r):=Iff.rfl
def imageTone (w:World S p α) (x:α→ι→ℤ) (i:ι):W p w.M.A:=
 w.proj R.label.F R.label.U (fun a=>x a i)
lemma proj_tone (w:World S p α) (x:α→ι→ℤ) (r):
  w.proj R.label.F R.label.U (P.tone x r)=
   (fun i=>(P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x:=by
 rw [show P.tone x r= ∑i,P.map (r i)•(fun a=>(x a i:Ainf p)) by
  funext;simp [tone,dotProduct]]
 rw [map_sum];simp_rw [proj_smul];rfl
lemma hear_of_proj (fit:R.Fits h) {w:World S p α} {x:α→ι→ℤ} {r}
   (mem:((fun i=>(P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x)∈
     R.D.ideal.map (P.wmap w.M.A)):r∈R.hears h w x:=by
 rw [R.heard]
 refine World.hit_of_deep (b:=R.D.d*P.μ) ?_ ?_
 · rw [R.proj_tone,W.deep_ideal (P.teich.power R.D.d)
     (by rw [map_pow,norm_pow,P.teich_norm,←Real.exp_nat_mul,mul_neg])]
   refine (Ideal.map_le_iff_le_comap.mpr (box_le ?_ ?_)) mem
   · rw [Ideal.mem_comap,map_pow,map_pow,map_natCast]
     exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   · rw [Ideal.mem_comap,map_pow,map_pow]
     exact Ideal.subset_span (Set.mem_insert _ _)
 · intro q hq
   rw [zero_add]
   by_cases s:0≤h
   · exact (mul_le_mul_of_nonneg_right hq.2.le s).trans fit
   exact (mul_nonpos_of_nonneg_of_nonpos (R.label.pos.fst_pos hq).le (not_le.mp s).le).trans
     (mul_nonneg (by positivity) P.μ_pos.le)
lemma hear_floor (fit:R.Fits h) (w:World S p α) (x:α→ι→ℤ):
  R.D.floor ι≤R.hears h w x:=
 fun _ m=>R.hear_of_proj fit (sum_mem fun i _=>
  Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_lanes.mp m i)))
end Ray
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def double (x y:P.T):=P.lat x⊓P.lat y
lemma lat_double (x y:P.T):P.lat (x*y)≤P.double x y:=
 le_inf (P.lat_mono (dvd_mul_right ..)) (P.lat_mono (dvd_mul_left ..))
lemma on_double (x y:P.T):P.On (x*y) (P.double x y):=
 (P.on_lat _).mono (P.lat_double x y)
variable {P} {x y:P.T} {a b:P.F} {L M:P.Lattice}
namespace Fork
variable (h:P.Fork x y)
include h
lemma goes (ha:a∈P.lat x):P.focusOn x y*a∈P.double x y:=
 ⟨(P.on_lat x).of_eq (by simp [h.focus]) ha,
   (P.on_lat y).of_zero (by simp [h.focus])⟩
lemma lands:P.focusOn x y*a∈P.lat (x*y)↔a∈P.cut x y:=by
 rw [mem_lat,mem_cut]
 constructor
 · rintro ⟨t,e⟩
   have ey:=P.atX_mono (dvd_mul_left y x) e.symm
   rw [map_mul,h.focus.2,zero_mul,P.atX_ι_zero h.right] at ey
   obtain ⟨t,rfl⟩:=ey
   exact ⟨t,by simpa only [map_mul,h.focus.1,one_mul]
    using P.atX_mono (dvd_mul_right x y) e⟩
 · rintro ⟨t,e⟩
   exact ⟨y*t,h.combine (by rw [map_mul,h.focus.1,one_mul,e])
    (by simp [h.focus,P.atX_self])⟩
lemma onto (ha:a∈P.double x y):
   ∃z∈P.lat x,a-P.focusOn x y*z∈P.lat (x*y):=by
 obtain ⟨t,e⟩:=P.mem_lat.mp ha.2
 refine ⟨a-P.ι t,sub_mem ha.1 (P.ι_lat _ _),P.mem_lat.mpr ⟨t,h.combine ?_ ?_⟩⟩
 · simp [h.focus]
 · rw [map_sub,map_mul,h.focus.2,zero_mul,sub_zero,e]
lemma rix_double:
  rix (P.lat (x*y)) (P.double x y)= mult x y:=by
 rw [←P.rix_cut h.left]
 symm
 exact rix_via ((P.focusOn x y)•LinearMap.id)
  (fun _ _=>h.lands.symm) (fun _=>h.goes) (fun _=>h.onto)
lemma joint:
   P.focusOn x y*a+P.focusOn y x*b∈P.lat (x*y)↔
    ∃z∈P.lat (x*y),P.atX x z=P.atX x a∧P.atX y z=P.atX y b:=by
 constructor
 · exact fun e=>⟨_,e,by simp [h.focus,h.symm.focus]⟩
 · rintro ⟨z,g,l,r⟩
   exact (P.on_lat _).of_eq (h.combine (by simp [h.focus,h.symm.focus,l])
    (by simp [h.focus,h.symm.focus,r])) g
lemma rix_relax (k:P.lat y≤L):
  rix (P.lat (x*y)) (P.lat x⊓L)= mult x y*rix (P.lat y) L:=by
 have m:=(P.on_lat y).mono k
 have i:rix (P.double x y) (P.lat x⊓L)=rix (P.lat y) L:=by
  refine rix_via LinearMap.id
   (fun _ e=>⟨fun g=>g.2,fun g=>⟨e.1,g⟩⟩) (fun _ e=>e.2) ?_
  intro z hz
  obtain ⟨w,l,r⟩:=h.glue 0 z
  refine ⟨w,⟨(P.on_lat _).of_eq l (zero_mem _),m.of_eq r hz⟩,(P.on_lat _).of_zero ?_⟩
  simp [r]
 rw [←i,←h.rix_double]
 exact (rix_mul (P.lat_double x y) (inf_le_inf le_rfl k)).symm
end Fork
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Module Pane
variable {K:Type} [Field K] {L ι:Type} [Fintype ι]
 (b:Basis ι ℤ (𝓞 K))
def stave:(L→𝓞 K) →+(L× ι→ℤ) where
 toFun x j:=b.repr (x j.1) j.2
 map_zero':=by ext;simp
 map_add' _ _:=by ext;simp
section Raw
variable {R:Type*} [CommRing R]
def xray:(L→Over K R)≃ₗ[R] (L× ι→R) where
 toFun x j:=Over.coord b j.2 (x j.1)
 invFun y i:=(Over.surj b (fun t=>y (i,t))).choose
 map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp
 left_inv x:=funext fun i=>
  Over.ext b ((Over.surj b (fun t=>Over.coord b t (x i))).choose_spec)
 right_inv y:=funext fun j=>(Over.surj b (fun t=>y (j.1,t))).choose_spec j.2
lemma xray_apply (x:L→Over K R) (j):
 xray b x j=Over.coord b j.2 (x j.1):=rfl
end Raw
variable [NumberField K] {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
abbrev Plane (P:WPrism ν J) (L:Type):=Submodule P.T (L→P.T)
def flat (X:Plane P L):Subspace P (L× ι):=
 (X.restrictScalars P.R).map (xray b).toLinearMap
lemma xray_flat {X:Plane P L} {x}:xray b x∈ flat b X↔x∈X:=
 ⟨fun ⟨_,m,e⟩=>((xray b).injective e) ▸ m,fun m=>⟨_,m,rfl⟩⟩
lemma flat_le {X Y:Plane P L}:flat b X≤ flat b Y↔X≤Y:=by
 constructor
 · intro h _ m
   exact (xray_flat b).mp (h ((xray_flat b).mpr m))
 · exact fun h=>Submodule.map_mono h
lemma flat_top:flat b (⊤ :Plane P L)= ⊤ :=by
 apply top_unique
 rintro y _
 obtain ⟨x,rfl⟩:=(xray b).surjective y
 exact (xray_flat b).mpr Submodule.mem_top
lemma rix_restrict {T:Type} [CommRing T] (R:Type) [CommRing R] [Algebra R T]
 {M:Type} [AddCommGroup M] [Module T M] [Module R M] [IsScalarTower R T M]
 (X Y:Submodule T M):
 rix (X.restrictScalars R) (Y.restrictScalars R)=rix X Y:=rfl
lemma rix_flat (X Y:Plane P L):rix (flat b X) (flat b Y)=rix X Y:=by
 rw [flat,flat,rix_map _ (xray b).injective,rix_restrict]
lemma len_flat (X Y:Plane P L):P.len (flat b X) (flat b Y)=P.len X Y:=by
 rw [len,rix_flat,len]
lemma colength_flat (X:Plane P L):P.len (flat b X) ⊤ =P.len X ⊤ :=by
 rw [←flat_top b,len_flat]
namespace Pane
variable (D:P.Pane)
def slab:=box (P.pi^D.k) (P.U^D.d)
lemma coord_slab {x:P.T}:
   x∈D.slab↔∀t,Over.coord b t x∈D.ideal:=by
 have e:Over.ofL K ((p.val:P.R)^D.k)=P.pi^D.k:=by rw [map_pow,map_natCast]
 have f:Over.ofL K (P.u^D.d)=P.U^D.d:=map_pow _ _ _
 constructor
 · intro m t
   obtain ⟨y,z,rfl⟩:=mem_box.mp m
   rw [←e,←f,map_add,Over.coord_ofL_mul,Over.coord_ofL_mul]
   exact mem_box.mpr ⟨_,_,rfl⟩
 · intro m
   have into:D.ideal≤D.slab.comap (Over.ofL K):=by
    apply box_le
    · rw [Ideal.mem_comap,e];exact box_left _ _
    · rw [Ideal.mem_comap,f];exact box_right _ _
   rw [←Over.expand b x]
   exact sum_mem (fun i _=>Ideal.mul_mem_right _ _ (into (m i)))
def plinth (L):Plane P L:=lanes L D.slab
lemma flat_plinth:flat b (D.plinth L)=D.floor (L× ι):=by
 ext y
 obtain ⟨x,rfl⟩:=(xray b).surjective y
 rw [xray_flat,plinth,mem_lanes,floor,mem_lanes,Prod.forall]
 simp_rw [D.coord_slab b,xray_apply]
end Pane
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
namespace Ray
variable (R:Ray P S) {h:ℝ}
lemma generators (D:P.Pane) {X:Subspace P ι} (hx:D.floor ι≤X):
  ∃s:Finset (ι→P.R),∀Y:Subspace P ι,D.floor ι≤Y→
   (X≤Y↔∀r∈ s,r∈Y):=by
 classical
 suffices ∃s:Finset (ι→P.R),∀Y:Subspace P ι,
   X≤Y↔(D.floor ι≤Y∧∀r∈ s,r∈Y) by
  obtain ⟨s,h⟩:=this
  exact ⟨s,fun Y k=>by rw [h];exact and_iff_right k⟩
 refine D.induct (fun A B=>∃ s:Finset (ι→P.R),∀Y:Subspace P ι,
  B≤Y↔(A≤Y∧∀r∈ s,r∈Y)) (fun _ _=>⟨∅,by simp⟩) ?_ le_rfl hx
 rintro A x B _ _ _ ⟨s,k⟩
 exact ⟨insert x s,fun Y=>by rw [k,annex_le];simp [and_assoc]⟩
def gens (D:P.Pane) (X:Subspace P ι):=
 (generators D (X:=D.floor ι⊔X) le_sup_left).choose
def radio (h:ℝ) (x:α→ι→ℤ) (X:Subspace P ι):Sheet S p α:=
 ∑r:(gens R.D X),Test.probe h R.label (P.tone x r.val)
lemma radio_pull {β:Type} (h:ℝ) (x:α→ι→ℤ) (X) (g:β→α):
  (R.radio h x X).pull g=R.radio h (x∘g) X:=by
 rw [radio,Test.sum_pull];rfl
lemma radio_shift (h:ℝ) (x:α→ι→ℤ) (X) (e:ℝ):
  (R.radio h x X).shift e=R.radio (h+e) x X:=by
 rw [radio,Test.sum_shift];rfl
lemma radio_bounded (h:ℝ) (x:α→ι→ℤ) (X):
 (R.radio h x X).Bounded h:=by simp [radio,Test.bounded_sum]
def toneHom [AddCommGroup α] (x:α →+(ι→ℤ)) (r:ι→P.R):α →+Ainf p where
 toFun:=P.tone x r
 map_zero':=by simp [tone,dotProduct]
 map_add' a b:=by
  simp [tone,dotProduct,mul_add,Finset.sum_add_distrib]
lemma radio_additive [AddCommGroup α] (h:ℝ) (x:α →+(ι→ℤ)) (X):
  (R.radio h x X).Additive:=
 Test.additive_sum (fun r _=>Test.additive_probe (P:=port S p) h R.label (toneHom x r.val))
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
lemma checks [Flow.Laws G.flow] (fit:R.Fits h) (x:C.Ω→ι→ℤ) (X):
  Checks C v (R.radio h x X) (fun w=>X≤R.hears h w x):=by
 refine (Checks.sum fun r=>Checks.probe).iff ?_
 intro w
 have g:=R.hear_floor fit w x
 have e:=(generators R.D (X:=R.D.floor ι⊔X) le_sup_left).choose_spec _ g
 rw [sup_le_iff,and_iff_right g] at e
 rw [e,Subtype.forall]
 rfl
end Ray
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
lemma Pane.turn (D:P.Pane) {X Y H:Subspace P ι}
   (x:D.floor ι≤X) (h:D.floor ι≤H) (a:P.R)
   (e:∀ z,z∈Y↔a•z∈X):
   D.dual Y≤H↔∀r∈D.dual X,a•r∈H:=by
 constructor
 · intro l r hr
   refine l (fun y hy=> ?_)
   rw [smul_dotProduct,←dotProduct_smul]
   exact hr _ ((e y).mp hy)
 · intro l
   rw [←D.dual_dual h,D.dual_flip]
   refine le_trans ?_ (D.dual_flip.mpr le_rfl:Y≤D.dual (D.dual Y))
   intro y hy
   rw [e,←D.dual_dual x]
   intro r hr
   rw [smul_dotProduct,←dotProduct_smul]
   exact hy _ (l _ hr)
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable {w:World S p α} {x:α→ι→ℤ}
lemma heard_u (d:ℕ) (r:ι→P.R):
  P.u^d•r∈R.hears h w x↔
   w.Hit R.label (0-d*P.μ) h (P.tone x r):=by
 rw [R.heard,tone_smul,map_pow,hit_teich (P.teich.power d)
  (by rw [map_pow,norm_pow,P.teich_norm,←Real.exp_nat_mul,mul_neg])]
variable {t:ℝ} {d:ℕ} {r:ι→P.R}
lemma played_lo (ht:0≤ t) (l:t*R.c.b≤d*P.μ):
  r∈R.hears (h-t) w x→P.u^d•r∈R.hears h w x:=by
 rw [R.heard_u,R.heard,hit_def,hit_def]
 intro hit V c s b k
 exact hit V c s b (fun q m=>by
  linarith [k q m,mul_le_mul_of_nonneg_left (s m).2.le ht])
lemma played_hi (ht:0≤ t) (l:d*P.μ≤ t*R.c.a):
  P.u^d•r∈R.hears h w x→ r∈R.hears (h-t) w x:=by
 rw [R.heard_u,R.heard,hit_def,hit_def]
 intro hit V c s b k
 exact hit V c s b (fun q m=>by
  linarith [k q m,mul_le_mul_of_nonneg_left (s m).1.le ht])
end Ray
end
noncomputable section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable (j:Shift J) (m:ℕ)
abbrev B (σ:Gal(K/ℚ)):=P.β (j,σ)^m
lemma prod_B: ∏σ,P.B j m σ=P.X j^m:=by
 rw [P.X_prod,←Finset.prod_pow]
lemma B_dvd (σ):P.B j m σ∣P.X j^m:=
 pow_dvd_pow_of_dvd (P.beta_dvd_X (j,σ)) _
lemma clean_B (σ):P.Clean (P.B j m σ):=(P.clean_beta _).pow _
variable {σ:Gal(K/ℚ)} {s:Finset (Gal(K/ℚ))}
lemma fork_B (h:σ∉ s):P.Fork (P.B j m σ) (∏τ∈ s,P.B j m τ):=
 fork_prod (P.clean_B ..) (fun τ e=>
  (P.fork_beta (fun f:(j,σ)=(j,τ)=>h ((show τ= σ from congrArg Prod.snd f.symm) ▸ e))).powers ..)
lemma combine_B {a b:P.F}
  (e:∀ σ,P.atX (P.B j m σ) a=P.atX (P.B j m σ) b):
  P.atX (P.X j^m) a=P.atX (P.X j^m) b:=by
 classical
 rw [←P.prod_B]
 generalize (Finset.univ:Finset (Gal(K/ℚ)))= s
 induction s using Finset.induction_on with
 | empty=>rw [Finset.prod_empty,P.atX_one,P.atX_one]
 | insert σ s h ih=>
  rw [Finset.prod_insert h]
  exact (P.fork_B j m h).combine (e _) ih
open Classical
def other (σ:Gal(K/ℚ)):P.T:=
 ∏τ∈Finset.univ.erase σ,P.B j m τ
def projector (σ:Gal(K/ℚ)):P.F:=P.focusOn (P.B j m σ) (P.other j m σ)
lemma fork_other (σ):P.Fork (P.B j m σ) (P.other j m σ):=
 P.fork_B _ _ (Finset.notMem_erase _ _)
lemma mul_other (σ):P.B j m σ*P.other j m σ=P.X j^m:=by
 rw [←P.prod_B]
 exact Finset.mul_prod_erase _ _ (Finset.mem_univ _)
def stitch:(Gal(K/ℚ)→P.F)→ₗ[P.F] P.F:=
 ∑σ,P.projector j m σ•LinearMap.proj σ
lemma stitch_eq (a):
 P.stitch j m a= ∑σ,P.projector j m σ*a σ:=by simp [stitch]
lemma stitch_at (a) (σ):
   P.atX (P.B j m σ) (P.stitch j m a)=P.atX (P.B j m σ) (a σ):=by
 rw [P.stitch_eq,map_sum,Finset.sum_eq_single σ]
 · rw [map_mul,projector,(P.fork_other j m σ).focus.1,one_mul]
 · intro τ _ ne
   have d:P.B j m σ∣P.other j m τ:=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
   rw [map_mul,projector,P.atX_mono_zero d (P.fork_other j m τ).focus.2,zero_mul]
 · simp
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def crate (k d:ℕ):P.Lattice:=
 (WPrism.move (P.pp^k) P.O)⊔(WPrism.move (P.uu^d) P.O)
lemma crate_O (k d):P.crate k d≤P.O:=
 sup_le (pp_le ..) (uu_le ..)
lemma crate_ι {k d} {x:P.T}:
   P.ι x∈P.crate k d↔x∈(⟨k,d⟩:P.Pane).slab:=by
 simp only [crate,Submodule.mem_sup,mem_shift,pp_pow,uu_pow,mem_O,Pane.slab,mem_box]
 constructor
 · rintro ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,e⟩
   exact ⟨y,z,P.inject (by rw [map_add,map_mul,map_mul,e])⟩
 · rintro ⟨y,z,rfl⟩
   exact ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,by rw [map_add,map_mul,map_mul]⟩
variable {L:Type}
abbrev Rack (L:Type):=Submodule P.T (L→P.F)
def push:(L→P.T)→ₗ[P.T] (L→P.F):=
 LinearMap.piMap fun _=>P.incl
def trace (X:P.Rack L):Plane P L:=X.comap P.push
lemma push_range:(P.push (L:=L)).range=lanes L P.O:=by
 ext x
 rw [mem_lanes]
 exact ⟨fun ⟨y,e⟩ i=>e ▸ P.ι_O _,fun h=>
  by choose y hy using h;exact ⟨y,funext hy⟩⟩
lemma rix_trace (X:P.Rack L):rix (P.trace X) ⊤ =rix X (lanes L P.O):=by
 rw [trace,rix_comap,Submodule.map_top,push_range]
lemma trace_crate (D:P.Pane):P.trace (lanes L (P.crate D.k D.d))=D.plinth L:=by
 ext x
 rw [trace,Submodule.mem_comap,mem_lanes,Pane.plinth,mem_lanes]
 exact forall_congr' (fun _=>P.crate_ι)
open Module
lemma rix_crate (k d):rix (P.crate k d) P.O=P.q^(k*d*finrank ℚ K):=by
 have:=P.rix_trace (lanes Unit (P.crate k d))
 rw [rix_lanes,Nat.card_unique,pow_one,P.trace_crate ⟨k,d⟩] at this
 rw [←this,←rix_flat (RingOfIntegers.basis K),Pane.flat_plinth,flat_top,
  Pane.rix_floor,finrank_eq_nat_card_basis (integralBasis K),
  Nat.card_prod,Nat.card_unique,one_mul]
lemma crate_link (k d):Linked (P.crate k d) P.O:=
 linked_of_le (P.crate_O ..) (by rw [rix_crate];exact pow_ne_zero _ P.q_ne)
lemma length_crate (k d):P.len (P.crate k d) P.O=k*d*finrank ℚ K*P.μ:=by
 rw [P.len_pow (P.rix_crate ..)]
 push_cast
 rfl
lemma Linked.lanes {R:Type} [CommRing R] {M:Type} [AddCommGroup M] [Module R M]
  {X Y:Submodule R M} (h:Linked X Y) (L:Type) [Finite L]:
  Linked (lanes L X) (lanes L Y):=by
 simp only [Linked,rix_lanes];exact ⟨pow_ne_zero _ h.1,pow_ne_zero _ h.2⟩
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
variable {L:Type}
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def extend (X:Plane P L) (A:Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]:
  Submodule (Over K (W p A)) (L→Over K (W p A)):=
 Submodule.span _ ((fun x=>P.overMap A∘x) '' (X:Set (L→P.T)))
variable {X Y:Plane P L} {x:L→P.T}
lemma extend_mono (h:X≤Y):extend X A≤extend Y A:=
 Submodule.span_mono (Set.image_mono h)
lemma extend_of (m:x∈X):P.overMap A∘x∈extend X A:=
 Submodule.subset_span ⟨x,m,rfl⟩
lemma oveR (P:WPrism ν J) (a:𝓞 K):
  P.overMap A (Over.ofR P.R a)=Over.ofR _ a:=by
 simp [P.overMap_eq]
lemma extend_induct (B:Submodule (W p A) (L→Over K (W p A)))
  (base:∀ x∈X,P.overMap A∘x∈B)
  {y} (hy:y∈extend X A):y∈B:=by
 suffices ∀a:Over K (W p A),a•y∈B from (one_smul (Over K (W p A)) y) ▸ this 1
 induction hy using Submodule.span_induction with
 | zero=>simp
 | add _ _ _ _ ih jh=>exact fun a=>by rw [smul_add];exact add_mem (ih a) (jh a)
 | smul _ _ _ ih=>exact fun a=>by rw [smul_smul];exact ih _
 | mem _ m=>
  rcases m with ⟨x,hx,rfl⟩
  intro a
  have act (u:W p A) (t:𝓞 K):
     (Over.ofL K u*Over.ofR _ t)•(P.overMap A∘x)∈B:=by
    have e:(Over.ofL K u*Over.ofR _ t)•(P.overMap A∘x)=
      u•(P.overMap A∘(Over.ofR P.R t•x)):=by
     funext
     simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,map_mul,P.oveR,
      Over.ofL,mul_assoc]
     exact (Algebra.smul_def _ _).symm
    rw [e]
    exact B.smul_mem _ (base _ (X.smul_mem _ hx))
  rw [←Over.expand (RingOfIntegers.basis K) a,Finset.sum_smul]
  exact sum_mem (fun _ _=>act _ _)
variable (b:Basis ι ℤ (𝓞 K))
lemma xray_over (x:L→P.T):
  xray b (P.overMap A∘x)=P.wmap A∘xray b x:=by
 funext i
 rw [xray_apply,Function.comp_apply,P.overMap_eq,Over.coord_map,Over.coord_map]
 rfl
variable [Fintype L]
lemma extended_dot (D:P.Pane) {y} (hy:y∈extend X A)
  {r} (hr:r∈D.dual (flat b X)):
  (P.wmap A∘r) ⬝ᵥ xray b y∈D.ideal.map (P.wmap A):=by
 let f:(L→Over K (W p A))→ₗ[W p A] W p A:=
  (dotProductBilin (W p A) (W p A) (P.wmap A∘r)).comp (xray b).toLinearMap
 let B:=Submodule.comap f (D.ideal.map (P.wmap A))
 refine extend_induct B (fun x hx=> ?_) hy
 change (P.wmap A∘r) ⬝ᵥ xray b (P.overMap A∘x)∈D.ideal.map (P.wmap A)
 have e:P.wmap A (r ⬝ᵥ xray b x)=(P.wmap A∘r) ⬝ᵥ (P.wmap A∘xray b x):=by
  simp [dotProduct]
 rw [xray_over,←e]
 exact Ideal.mem_map_of_mem _ (hr _ ((xray_flat b).mpr hx))
end
noncomputable section
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
namespace Ray
variable (R:Ray P S) {h:ℝ}
open MeasureTheory Momentum
open scoped RealInnerProductSpace
lemma slab_est (E:Frame S) (c:Band):E.mass (E.slab c)≤c.mu:=by
 have one: ‖E.H‖ =1:=by
  have e:=E.inner_H E.H
  rw [real_inner_self_eq_norm_sq] at e
  change ‖E.H‖ ^2=1 at e
  nlinarith [norm_nonneg E.H]
 let t (r:ℝ):={x | r< ⟪E.H,x⟫}
 have val {r} (hr:0<r):(Λ E.M).real (t r)=r⁻¹:=by
  rw [measureReal_def,Λ_halfspace _ hr,one,one_div,ENNReal.toReal_ofReal (by positivity)]
 have fin:Λ E.M (t c.a)< ⊤ :=by rw [Λ_halfspace _ c.pos];exact ENNReal.ofReal_lt_top
 have sub:t c.b⊆ t c.a:=fun _ h=>c.lt.trans h
 have in':E.slab c⊆ t c.a \ t c.b:=by
  intro x hx
  simp only [Set.mem_sdiff,t,Set.mem_ofPred,E.inner_H]
  exact ⟨hx.1,not_lt.mpr hx.2.le⟩
 refine (measureReal_mono in' ((measure_mono Set.sdiff_subset).trans_lt fin).ne).trans ?_
 rw [measureReal_sdiff sub (measurableSet_halfspace ..) fin.ne,val c.pos,
  val (c.pos.trans c.lt)]
 exact le_rfl
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
lemma pay_row {t w} (att:Attest C v t w) (x:C.Ω→ι→ℤ) (r)
  (pHit:(p.val:P.R)•r∈R.hears h w x)
  (uHit:P.u•r∈R.hears h w x):
  Pays C v t (.probe h R.label (P.tone x r)) (R.c.mu*P.μ):=by
 rw [R.heard,tone_smul,map_natCast,hit_p] at pHit
 rw [R.heard,tone_smul,hit_teich P.teich P.teich_norm,zero_sub] at uHit
 intro z
 refine (att.add_probe z h R.label _ P.μ 0 (R.label.k-1) (Nat.sub_le ..)
  (fun _ _=>by simpa using P.μ_pos.le) (by simpa only [sub_zero]) (by simpa)).trans
   (add_le_add le_rfl ?_)
 rw [mul_zero,add_zero]
 calc
  _≤_*(R.c.mu*P.μ):=
   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (slab_est R.E R.c)
    P.μ_pos.le) (by positivity)
  _≤_:=mul_le_of_le_one_left (mul_nonneg R.c.mu_pos.le P.μ_pos.le)
   (by exact_mod_cast show R.label.k-(R.label.k-1)≤1 by omega)
variable [Flow.Laws G.flow] [Probing G]
lemma pay_step (fit:R.Fits h) (x:C.Ω→ι→ℤ) {X r} (s:Step X r):
  Pays C v (R.radio h x X) (R.radio h x (annex X r)) (R.c.mu*P.μ):=by
 have old:=R.checks (v:=v) fit x X
 obtain ⟨w,att⟩:=attest C v (R.radio h x X)
 have hX:=old.forces_self att
 rw [←add_zero (R.c.mu*P.μ)]
 refine (R.pay_row att x r (hX s.p) (hX s.u)).step ?_
 exact (old.add Checks.probe).implies (R.checks fit x _)
  (fun _ ww=>annex_le.mpr ww)
lemma tune (fit:R.Fits h) (x:C.Ω→ι→ℤ) {X Y}
   (hx:R.D.floor ι≤X) (k:X≤Y):
   Pays C v (R.radio h x X) (R.radio h x Y) (R.c.mu*P.len X Y):=by
 refine R.D.induct (fun A B=>Pays C v (R.radio h x A) (R.radio h x B)
   (R.c.mu*P.len A B)) ?_ ?_ hx k
 · intro A _
   rw [P.len_zero le_rfl,mul_zero]
   exact Pays.free le_rfl
 · intro A r B m s b ih
   have a:A≤annex A r:=le_sup_left
   rw [←P.len_add (R.D.finite m B) a b,s.len_annex,mul_add]
   exact (R.pay_step fit x s).chain ih
end Ray
end
end OAI.NumberTheory.RankCircuits.WPrism
namespace OAI.NumberTheory.RankCircuits.Pas
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → aeq55, Much → mch55
section
noncomputable section
open NSA Growth ScaleSeq HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
lemma rank_add (f g:X.End):(f+g).rank≤ f.rank+g.rank:=by
 have h:(f+g).range≤ f.range⊔g.range:=by
  rw [Obj.Sub.le_iff]
  intro y hy;obtain ⟨x,rfl⟩:=Hom.mem_range.mp hy
  rw [Hom.add_apply]
  exact Obj.Sub.add_mem _
   (Obj.Sub.le_iff.mp le_sup_left (f.apply_mem_range _))
   (Obj.Sub.le_iff.mp le_sup_right (g.apply_mem_range _))
 apply (Obj.Sub.dim_mono h).trans
 rw [Hom.rank,Hom.rank, ←Obj.Sub.dim_inf_add_sup]
 exact le_add_of_nonneg_left (Obj.Sub.dim_nonneg _)
lemma rank_mul_left (f g:X.End):(f*g).rank≤ g.rank:=by
 have h:(f*g).range≤ f.image g.range:=by
  rw [Obj.Sub.le_iff]
  intro y hy;obtain ⟨x,rfl⟩:=Hom.mem_range.mp hy
  rw [Hom.mul_apply]
  exact Hom.mem_image.mpr ⟨_,g.apply_mem_range _,rfl⟩
 exact (Obj.Sub.dim_mono h).trans (f.dim_image_le _)
lemma rank_mul_right (f g:X.End):(f*g).rank≤ f.rank:=by
 apply Obj.Sub.dim_mono
 rw [Obj.Sub.le_iff]
 intro y hy;obtain ⟨x,rfl⟩:=Hom.mem_range.mp hy
 rw [Hom.mul_apply]
 exact f.apply_mem_range _
def Dust (f g:X.End):Prop:=
 mch55 (G.res (Q 1000000)) ((f-g).rank/X.dim) (1)
namespace Dust
variable {f g h f' g':X.End}
lemma refl (f:X.End):Dust f f:=by
 unfold Dust
 have h0:Hom.range (0:X.End)= ⊥ :=by
  apply Obj.Sub.ext
  intro x
  rw [Hom.mem_range]
  simp [eq_comm]
 rw [sub_self,Hom.rank,h0,Obj.Sub.dim_bot,zero_div]
 rintro ⟨n,h⟩
 simp at h
 exact (not_le.mpr zero_lt_one) h
lemma of_eq (e:f= g):Dust f g:=e ▸ refl _
lemma trans (h₁:Dust f g) (h₂:Dust g h):Dust f h:=by
 unfold Dust at*
 rw [←sub_add_sub_cancel f g h]
 apply Grow.trans_much _ (Much.add h₁ h₂)
 apply Grow.of_abs_le
 rw [←add_div]
 exact (abs_of_nonneg (div_nonneg (Hom.rank_nonneg _) X.dim_nonneg)).le.trans
  ((div_le_div_of_nonneg_right (rank_add (f-g) (g-h)) X.dim_nonneg).trans (le_abs_self _))
lemma mul_left (d:Dust f g) (h:X.End):Dust (h*f) (h*g):=by
 unfold Dust at*
 rw [←mul_sub]
 apply Grow.trans_much _ d
 apply Grow.of_abs_le
 exact (abs_of_nonneg (div_nonneg (Hom.rank_nonneg _) X.dim_nonneg)).le.trans
  ((div_le_div_of_nonneg_right (rank_mul_left h (f-g)) X.dim_nonneg).trans (le_abs_self _))
lemma mul_right (d:Dust f g) (h:X.End):Dust (f*h) (g*h):=by
 unfold Dust at*
 rw [←sub_mul]
 apply Grow.trans_much _ d
 apply Grow.of_abs_le
 exact (abs_of_nonneg (div_nonneg (Hom.rank_nonneg _) X.dim_nonneg)).le.trans
  ((div_le_div_of_nonneg_right (rank_mul_right (f-g) h) X.dim_nonneg).trans (le_abs_self _))
lemma symm (d:Dust f g):Dust g f:=by
 have h:=d.mul_left (-1)
 unfold Dust at*
 rwa [←mul_sub,neg_one_mul,neg_sub] at h
lemma mul (d:Dust f g) (d':Dust f' g'):Dust (f*f') (g*g'):=
 (d.mul_right _).trans (d'.mul_left _)
lemma add (d:Dust f g) (d':Dust f' g'):Dust (f+f') (g+g'):=by
 exact Dust.trans (g:=g+f')
  (by simpa only [Dust,add_sub_add_right_eq_sub] using d)
  (by simpa only [Dust,add_sub_add_left_eq_sub] using d')
lemma of_small (hG:G.Mod (Q 1000000)) {r:(fixed ℝ)}
   (h:f.rank=X.dim*G.res r)
   (hr:mch55 (Q 1000000) (r) (1)):
   Dust f 0:=by
 unfold Dust
 rw [sub_zero,h]
 have mr:G.Mod r:=Grow.change (Much.grow hr) hG
 have hr' :=((Foam.Matches.of_res G r mr).iff_much (Foam.Matches.one G)
   (Foam.Matches.of_res G _ hG) (fun z=>z (Grow.refl _))).mpr hr
 by_cases e:X.dim=0
 · rw [e,zero_mul,zero_div]
   rintro ⟨n,k⟩
   simp at k
   exact (not_le.mpr zero_lt_one) k
 rw [mul_comm,mul_div_cancel_right₀ _ e]
 exact hr'
lemma chain {a:X.End}
  (d:Dust (a*f) (g*a)) (d':Dust (a*f') (g'*a)):
  Dust (a*(f*f')) ((g*g')*a):=by
 rw [←mul_assoc,mul_assoc g]
 exact (d.mul_right _).trans (by rw [mul_assoc];exact d'.mul_left _)
end Dust
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {z:G.R} {X Y Z:V.Flag}
lemma unit_smul (X:V.Flag) (a:V.Aut):
  (a•X).unitPt=V.unitView.act a X.unitPt:=
 by rw [Arena.Obj.act_eq,Flag.smul_eq,Flag.unitPt,Flag.unitPt,Arena.Obj.move_project]
lemma unit_leak (X Y:V.Flag) (f:V.End):
  X.unitPt.leak f Y.unitPt=X.leak f Y/V.volumeUnit:=by
 rw [Flag.unitPt,Flag.unitPt,Arena.Obj.leak_project]
 unfold Chart.read Chart.rel
 rw [show (Arena.Obj.jointUnit V.unitView V.unitView).unit=V.unitView.unit from max_self _]
 exact V.read_unitView _
lemma nd_smul (X Y:V.Flag) (a:V.Aut):
  (a•X).nd (a•Y)=X.nd Y:=by
 rw [Flag.nd,unit_smul,unit_smul,(V.unitView.act a).d]
set_option synthInstance.maxSize 2048 in
def Mist (z:G.R) (X Y:V.Flag):=mch55 (z) (X.nd Y) (1)
namespace Mist
lemma refl (X:V.Flag):Mist z X X:=by
 unfold Mist Flag.nd
 rw [Pt.d_self]
 rintro ⟨n,h⟩
 simp at h
 exact (not_le.mpr zero_lt_one) h
lemma symm (h:Mist z X Y):Mist z Y X:=by
 unfold Mist Flag.nd
 rw [Pt.d_comm]
 exact h
lemma trans (h:Mist z X Y) (k:Mist z Y Z):Mist z X Z:=by
 unfold Mist Flag.nd at*
 apply Grow.trans_much _ (Much.add h k)
 apply Grow.of_abs_le
 exact (abs_of_nonneg (Pt.d_nonneg _ _)).le.trans
  ((Pt.d_triangle X.unitPt Y.unitPt Z.unitPt).trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
instance:Trans (Mist z) (Mist z) (Mist z (V:=V)):=⟨trans⟩
set_option synthInstance.maxSize 2048 in
lemma smul (a:V.Aut) (h:Mist z X Y):Mist z (a•X) (a•Y):=by
 unfold Mist;rw [nd_smul];exact h
set_option synthInstance.maxSize 2048 in
lemma mono (h:Mist z X Y) {w:G.R} (k:Grow (z) (w) (1)):Mist w X Y:=fun e=>h (Grow.change e k)
end Mist
structure Loft (X:V.Flag):Prop where
 le:(QS 1000000)≤ G
 eq:V.volumeUnit=V.dim
 box:X.box (Q 1200)
set_option synthInstance.maxSize 2048 in
def Bye (X:V.Flag) (f:V.End):=mch55 ((G.res (Q 1000000))) (X.unitPt.leak f X.unitPt) (1)
private lemma pm (h:QS 1000000≤ G):G.Mod (Q 1000000):=
 Scale.Mod.mono (G:=QS 1000000) (QS_cmp _).2 h
private lemma pq {w:fixed ℝ} (hw:Q 1200≤w):Grow w (Q 1200) 1:=
 Grow.base_of_le ((abs_of_pos (Q_pos _)).le.trans (hw.trans (le_abs_self _)))
private lemma pmod (h:QS 1000000≤ G):G.Mod (Q 1200):=
 Grow.change (pq (Q_strictMono.monotone (by decide:1200≤1000000))) (pm h)
private lemma pbound {w:fixed ℝ} (hw:Q 1200≤w) (mw:G.Mod w)
  (m:G.Mod (Q 1200)):Grow (G.res w) (G.res (Q 1200)) 1:=
 ((Foam.Matches.of_res G _ m).iff_grow (Foam.Matches.one G)
  (Foam.Matches.of_res G _ mw) (fun p=>p (Grow.refl _))).mpr (pq hw)
private lemma pdown (h:QS 1000000≤ G):
  Grow (G.res (Q 1000000)).val (Q 1200) 1:=by
 have z:Grow (G.res (Q 1000000)).val (Q 1000000) 1:=by
  have a:=Much.abs_lt (Scale.res_approx (pm h))
  have b:=Grow.add (Grow.of_abs_le a.le)
   (Grow.base_of_le (y:=(G.res (Q 1000000)).val) le_rfl)
  simpa only [sub_add_cancel] using b
 exact Grow.change (pq (Q_strictMono.monotone (by decide:1200≤1000000))) z
set_option maxHeartbeats 900000 in
lemma Bye.of_cut (hx:Loft X) (f:V.End)
   (h:∀ t,mch55 ((G.res (Q 1000000))) ((f.image (X.cut t)).leak (X.cut t)/V.volumeUnit) (1)):
   Bye X f:=by
 unfold Bye
 rw [unit_leak]
 suffices aeq55 ((G.res (Q 1000000))) (X.leak f X/V.volumeUnit) (0) by
   unfold aeq55 at this
   rwa [sub_zero] at this
 rw [Flag.leak_layer,←Piece.integral_div]
 apply Piece.Layer.left
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.div_val,Flag.leakDensity_val,Piece.zero_val]
 by_cases l:t≤ -Q 1200
 · left;simp [hx.box.low l]
 by_cases u:Q 1200< t
 · left;simp [hx.box.high u]
 right
 constructor
 · unfold aeq55
   rw [sub_zero]
   exact h t
 · apply Grow.trans _ (pdown hx.le)
   apply Grow.of_abs_le
   rw [abs_of_pos (Q_pos _)]
   exact abs_le.mpr ⟨(lt_of_not_ge l).le,le_of_not_gt u⟩
lemma Bye.of_dust (hx:Loft X) {f:V.End} (hd:Dust f 1):
  Bye X f:=by
 unfold Dust at hd
 unfold Bye
 have b:=X.unitPt.leak_add (f-1) X.unitPt 1
 rw [sub_add_cancel,show (1:V.End)=Hom.id V by rfl,Pt.leak_id] at b
 have ow:X.unitPt.owe X.unitPt 0=0:=by simp [Pt.owe]
 rw [ow,add_zero,show Hom.id V=1 by rfl,unit_leak X X (f-1)] at b
 have d:=div_le_div_of_nonneg_right
  (Flag.Within.leak_le_rank (f-1) hx.box hx.box (pmod hx.le).neg (pmod hx.le))
  V.volumeUnit_pos.le
 rw [mul_div_assoc] at d
 rw [←hx.eq] at hd
 have t:=pbound (Q_strictMono.monotone (by decide:1200≤1000000))
  (pm hx.le) (pmod hx.le)
 rw [Scale.res_neg,sub_neg_eq_add] at d
 have y:Grow (G.res (Q 1000000))
    (max (G.res (Q 1200)+G.res (Q 1200)) 0) 1:=by
  rcases max_choice (G.res (Q 1200)+G.res (Q 1200)) 0 with e|e
  · rw [e];exact t.add t
  · rw [e];exact Grow.zero _
 apply Grow.trans_much _ (Much.mul_bounded hd y)
 apply Grow.of_abs_le
 rw [abs_of_nonneg (X.unitPt.leak_nonneg f X.unitPt),mul_comm]
 exact (b.trans d).trans (le_abs_self _)
lemma Loft.move (hx:Loft X) (a:V.Aut):Loft (a•X):=
 ⟨hx.le,hx.eq,hx.box.move _⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma Mist.of_d₁ {w:(fixed ℝ)} (hw:Q 1300≤w) (mw:Grow (G.v) (w) (1))
  (hx:Loft X) (hy:Loft Y)
  (e:mch55 (G.res w) (X.nd₁ Y) (1)):Mist (G.res w) X Y:=by
 have m:=pmod hx.le
 have a:=pbound ((Q_strictMono.monotone (by decide:1200≤1300)).trans hw) mw m
 have q:=(hx.box.unitPt m).d_sq_le (hy.box.unitPt m)
 have r:=Much.mul_bounded e (a.add a)
 intro k
 have y:=Grow.pow k 2
 rw [one_pow] at y
 apply r
 apply Grow.trans y
 apply Grow.of_abs_le
 rw [abs_of_nonneg (sq_nonneg _),mul_comm]
 exact q.trans (le_abs_self _)
lemma move_nd₁ (a:V.Aut) (X:V.Flag):
  (a•X).nd₁ X=2*X.unitPt.leak a.hom X.unitPt:=by
 rw [Flag.nd₁,Pt.d₁,Arena.Obj.leak_eq_owe (V:=V.unitView) (W:=V.unitView) a rfl,unit_smul,Arena.Obj.act_eq]
 generalize Arena.Obj.move V.unitView V.unitView a rfl=u
 have h:=(u X.unitPt).owe_neg X.unitPt 0
 rw [u.tr,neg_zero] at h
 nlinarith [h]
lemma Bye.mist (hx:Loft X) {f:V.Aut} (h:Bye X f.hom):
  Mist (G.res (Q 1000000)) (f•X) X:=
 Mist.of_d₁ (Q_strictMono.monotone (by decide:1300≤1000000)) (pm hx.le) (hx.move f) hx (by
  unfold Bye at h
  rw [move_nd₁,mul_comm]
  exact Much.mul_bounded h (by simpa only [one_add_one_eq_two] using
   (Grow.add (g:=G.res (Q 1000000)) (Grow.refl (1:G.R)) (Grow.refl 1))))
set_option synthInstance.maxSize 2048 in
lemma dust_mist (hx:Loft X) {a b:V.Aut} (d:Dust a.hom b.hom):
  Mist (G.res (Q 1000000)) (a•X) (b•X):=by
 have e:Dust (b⁻¹*a).hom (b⁻¹*b).hom:=d.mul_left _
 rw [inv_mul_cancel,Iso.hom_one] at e
 simpa only [←mul_smul,mul_inv_cancel_left] using (Bye.mist hx (.of_dust hx e)).smul b
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S:NSA.Obj.{0}} [HIdx S]
structure Linen (b:Board S V) (Y:V.Flag):Prop extends Loft Y where
 fueled:b.Fueled
 log:PackLog (G.res (Q 1000000)) S
 seat:∀ ⦃P⦄,LoadsMat P→Bye Y (b.seat P)
variable {b:Board S V} {Y:V.Flag}
lemma Linen.wrapped (h:Linen b Y):
  Wrapped (G.res (Q 1000000)) b Y.unitPt where
 log:=h.log
 covers:=h.fueled.toCovers.slim
 bound:=⟨_,pbound (Q_strictMono.monotone (by decide:1200≤1000000))
  (pm h.le) (pmod h.le),h.box.unitPt (pmod h.le)⟩
 quiet _ hp:=h.seat (LoadsMat.of_limited (by rw [hp];exact Grow.zero _))
lemma Linen.shift (h:Linen b Y) {m:(fixed ℕ)} {x:HP S (HFin m)}
  (hv:Vol m) {k} (hk:LoadsRaw k) (hf:hpFree x k):
  Mist (G.res (Q 1000000)) (b.shift x k•Y) Y:=by
 apply Bye.mist h.toLoft
 rw [h.fueled.shift_seat_of_free hv hk hf]
 exact h.seat (hv.shift x hk)
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → palEq, Much → palMuch
noncomputable section
open NSA Growth
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.View g}
variable {z:g.R} {S I:Obj.{0}} [HIdx S]
variable {b:Board S V.carrier} {X:((Arr S I))→V.Pt}
namespace Packed
variable (hx:Packed z b X)
include hx
lemma rotate (σ:HPerm S) (d:(Arr S I)):
  (palMuch z ((V.act (b.rot σ) (X d)).d₁ (X (hrotate σ d))) 1):=by
 have k (τ:HPerm S) (e:(Arr S I)):
   (palMuch z ((V.act (b.rot τ) (X e)).owe (X (hrotate τ e)) 0) 1):=by
  rw [Arena.Obj.act_eq, ←Arena.Obj.leak_eq_owe,hx.covers.rot_hom]
  exact hx.follows (zHt_rot _) (fits_hrotate _ _)
 have l:=k σ⁻¹ (hrotate σ d)
 rw [hrotate_symm,hx.covers.rot_inv,Arena.Obj.act_inv,
  ←(V.act (b.rot σ)).owe] at l
 simp only [Arena.Obj.Iso.apply_inv_apply] at l
 unfold Arena.Pt.d₁
 exact Much.add (k σ d) l
private lemma sort_leak (P:zMat S) (k:zHt P=0)
   (d e d' e':(Arr S I)) (hd:Fits P d d') (he:Fits P e e'):
   (palMuch z ((X d⊓X e).leak (b.seat P) (X d'⊓X e')) 1)∧
   (palMuch z ((X d⊔X e).leak (b.seat P) (X d'⊔X e')) 1):=by
 have a:=Much.add (hx.follows k hd) (hx.follows k he)
 have b:=(X d).leak_sort (b.seat P) (X d') (X e) (X e')
 constructor
 · refine Grow.trans_much (Grow.of_abs_le ?_) a
   rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
   exact ((le_add_of_nonneg_right (Arena.Pt.leak_nonneg ..)).trans b).trans (le_abs_self _)
 · refine Grow.trans_much (Grow.of_abs_le ?_) a
   rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
   exact ((le_add_of_nonneg_left (Arena.Pt.leak_nonneg ..)).trans b).trans (le_abs_self _)
lemma splice (c:Swatch S) (d e:(Arr S I)):
  (palMuch z ((X d⊓X e).d₁ (X (hsplice c d e)⊓X (hsplice c e d))) 1)∧
  (palMuch z ((X d⊔X e).d₁ (X (hsplice c d e)⊔X (hsplice c e d))) 1):=by
 have sum {P Q:V.Pt}
   (h:(palMuch z (P.leak (b.mask c) Q) 1))
   (k:(palMuch z (P.leak (b.mask (toggle c)) Q) 1)):
   (palMuch z (P.owe Q 0) 1):=by
  rw [←Arena.Pt.leak_id,show HX.Hom.id _=_ from (hx.covers.mask_add_toggle c).symm]
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add h k)
  rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
  exact (P.leak_add (b.mask c) Q (b.mask (toggle c))).trans (le_abs_self _)
 have one (a b':(Arr S I)):
   (palMuch z ((X a⊓X b').owe (X (hsplice c a b')⊓X (hsplice c b' a)) 0) 1)∧
   (palMuch z ((X a⊔X b').owe (X (hsplice c a b')⊔X (hsplice c b' a)) 0) 1):=by
  have h:=hx.sort_leak _ (zHt_mask _) _ _ _ _
   (fits_splice c a b') (fits_splice c b' a)
  rw [inf_comm (X b'),sup_comm (X b')] at h
  have k:=hx.sort_leak _ (zHt_mask _) _ _ _ _
   (fits_toggle c a b') (fits_toggle c b' a)
  exact ⟨sum h.1 k.1,sum h.2 k.2⟩
 have k:=one (hsplice c d e) (hsplice c e d)
 rw [hsplice_twice,hsplice_twice] at k
 unfold Arena.Pt.d₁
 exact ⟨Much.add (one d e).1 k.1,Much.add (one d e).2 k.2⟩
omit hx in
private lemma const55 (A I:Obj.{0}):Legal (fun v:I=>iconst A v):=by
 open Transfer.Prog in
  exact legal_fun fun J _ h=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
   (legal_all _).plot (legal_auto A J)) (legal_auto I J)) h)
private lemma row55 (d:Arr S I):Legal (fun i=>X (iconst S (d i))):=
 legal_fun fun J _ h=>hx.reg.map ((const55 S I).map ((legal_ieval_const d).map h))
private lemma tr55 (d:Arr S I):Legal (fun i=>(X (iconst S (d i))).tr):=
 legal_fun fun J _ h=>(Arena.Pt.legal_tr.map (legal_auto V J)).app ((hx.row55 d).map h)
private lemma norm55 (d:Arr S I):Legal (fun i=>(X (iconst S (d i))).norm^2):=
 legal_fun fun J _ h=>(Scale.legal_pow _).map
  ((Arena.Pt.legal_norm.map (legal_auto V J)).app ((hx.row55 d).map h))
variable [Nonempty S] [Testable S]
omit hx in
private theorem close55 {p q r s a:g.R} (m:Grow z r 1) (n:Grow z s 1)
  (w:palMuch z a 1) (e:|p-q| ≤(1+|r|+|s|)*a):palEq z p q:=by
 have mr:Grow z |r| 1:=Grow.trans (Grow.of_abs_le (abs_abs r).le) m
 have ns:Grow z |s| 1:=Grow.trans (Grow.of_abs_le (abs_abs s).le) n
 refine Grow.trans_much (Grow.of_abs_le ?_) (Much.mul_bounded w ((Grow.add (Grow.refl 1) mr).add ns))
 rw [mul_comm]
 exact e.trans (le_abs_self _)
set_option maxHeartbeats 900000 in
theorem valuation (F:V.Pt→ g.R) (lf:Legal F)
   (mv:∀ (u:V.Aut) p,F (u p)= F p)
   (sort:∀ p q,F p+F q= F (p⊓q)+F (p⊔q))
   (lip:∀ {p q:V.Pt} {r s},p.box r→q.box s→
    |F p-F q| ≤(1+|r|+|s|)*p.d₁ q)
   (d:(Arr S I)):
   (palEq z (F (X d)) (rexpect (HDist.unif S) (fun i=>F (X (iconst S (d i)))))):=by
 have lx:=hx.reg
 refine pack (F:=fun e=>F (X e)) hx.log (legal_fun fun _ _ w=>lf.map (lx.map w)) ?_ ?_ d
 · intro σ e
   obtain ⟨r,m,k⟩:=hx.bound e
   obtain ⟨s,n,l⟩:=hx.bound (hrotate σ e)
   have h:=lip (((V.act (b.rot σ)).box _ _).mpr k) l
   rw [mv] at h
   exact AlmostEq.symm (close55 m n (hx.rotate σ e) h)
 · intro c a b'
   rw [sort,sort (X a)]
   have box (d e:(Arr S I)):∃ r,(Grow z r 1)∧
      (X d⊓X e).box r∧(X d⊔X e).box r:=by
    obtain ⟨r,m,k⟩:=hx.bound d
    obtain ⟨s,n,l⟩:=hx.bound e
    have u:=k.mono (le_max_left r s)
    have v:=l.mono (le_max_right r s)
    refine ⟨max r s,?_,⟨le_inf u.1 v.1,inf_le_left.trans u.2⟩,
      ⟨le_sup_of_le_left u.1,sup_le u.2 v.2⟩⟩
    rcases max_choice r s with h|h
    · rwa [h]
    · rwa [h]
   obtain ⟨r,m,hi,hs⟩:=box a b'
   obtain ⟨s,n,ki,ks⟩:=box (hsplice c a b') (hsplice c b' a)
   have w:=hx.splice c a b'
   exact AlmostEq.symm (AlmostEq.add (close55 m n w.1 (lip hi ki)) (close55 m n w.2 (lip hs ks)))
theorem tr (d:(Arr S I)):
   (palEq z ((X d).tr) (rexpect (HDist.unif S) (fun i=>(X (iconst S (d i))).tr))):=by
 refine hx.valuation Arena.Pt.tr (legal_fun fun J _ h=>(Arena.Pt.legal_tr.map (legal_auto V J)).app h) (by simp) ?_ ?_ d
 · exact fun p q=>(p.tr_inf_add_tr_sup q).symm
 · intros p q r s _ _
   exact (p.abs_tr_sub_le_d₁ q).trans (le_mul_of_one_le_left
    (p.d₁_nonneg q) (by linarith [abs_nonneg r,abs_nonneg s]))
theorem norm_sq (d:(Arr S I)):
   (palEq z ((X d).norm^2) (rexpect (HDist.unif S) (fun i=>(X (iconst S (d i))).norm^2))):=by
 refine hx.valuation (fun p=>p.norm^2)
   (legal_fun fun J _ h=>(Scale.legal_pow _).map ((Arena.Pt.legal_norm.map (legal_auto V J)).app h)) (by simp) ?_ ?_ d
 · intro p q
   let j:=p.joint q
   apply j.stat_eq (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y))
     (j.stat_add (j.stat_norm (j.rep_inf j.rep_X j.rep_Y)) (j.stat_norm (j.rep_sup j.rep_X j.rep_Y)))
   refine j.of_all fun x y=> ?_
   rcases le_total x y with e|e
   · rw [min_eq_left e,max_eq_right e]
   · rw [min_eq_right e,max_eq_left e,add_comm]
 · intro p q r s h k
   rw [abs_le]
   let j:=p.joint q
   have ab:=j.ae_and.mpr ⟨(j.rep_box r j.rep_X).mp h,(j.rep_box s j.rep_Y).mp k⟩
   have v (x y:g.R) (e: |x| ≤r∧ |y| ≤ s):|x^2-y^2| ≤(1+|r|+|s|)*|x-y| :=by
     rw [sq_sub_sq,abs_mul]
     apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
     exact (abs_add_le _ _).trans (by linarith only [e.1,e.2,le_abs_self r,le_abs_self s])
   have a:=j.stat_sub (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)
   have b:=j.stat_mul (1+|r|+|s|) (j.stat_d₁ j.rep_X j.rep_Y)
   constructor
   · apply j.stat_le (j.stat_neg b) a
     exact j.ae_mono ab fun x y e=>(abs_le.mp (v x y e)).1
   · apply j.stat_le a b
     exact j.ae_mono ab fun x y e=>(abs_le.mp (v x y e)).2
variable {Y:((Arr S I))→V.Pt} (hy:Packed z b Y)
include hy
theorem owe {t:g.R} (ht:(Grow z t 1)) (d:(Arr S I)):
  (palEq z ((X d).owe (Y d) t) (rexpect (HDist.unif S)
   (fun i=>(X (iconst S (d i))).owe (Y (iconst S (d i))) t))):=by
 have lx:=hx.reg;have ly:=hy.reg
 simp only [Arena.Pt.owe_eq,rexpect]
 rw [reval_sub (G:=g) (HDist.measure (HDist.unif S)) (((hx.shift ht).sup hy).tr55 d) (hy.tr55 d)]
 rw [←rexpect, ←rexpect]
 exact AlmostEq.sub (((hx.shift ht).sup hy).tr d) (hy.tr d)
theorem d₁ (d:(Arr S I)):
  (palEq z ((X d).d₁ (Y d)) (rexpect (HDist.unif S)
   (fun i=>(X (iconst S (d i))).d₁ (Y (iconst S (d i)))))):=by
 have lx:=hx.reg;have ly:=hy.reg
 simp only [Arena.Pt.d₁,rexpect]
 have l {X Y:Arr S I→V.Pt} (h:Packed z b X) (k:Packed z b Y):
   Legal (fun i=>(X (iconst S (d i))).owe (Y (iconst S (d i))) 0):=
  legal_fun fun J _ a=>(((Arena.Pt.legal_owe.map (legal_auto V J)).app
   ((h.row55 d).map a)).app ((k.row55 d).map a)).app (legal_auto (0:g.R) J)
 rw [reval_add (G:=g) (HDist.measure (HDist.unif S)) (l hx hy) (l hy hx), ←rexpect, ←rexpect]
 have m:Grow z 0 1:=Grow.zero _
 exact AlmostEq.add (hx.owe hy m d) (hy.owe hx m d)
theorem d_sq (d:(Arr S I)):
  (palEq z ((X d).d (Y d)^2) (rexpect (HDist.unif S)
   (fun i=>(X (iconst S (d i))).d (Y (iconst S (d i)))^2))):=by
 have lx:=hx.reg;have ly:=hy.reg
 let μ:=HDist.measure (HDist.unif S)
 have dd (p q:V.Pt):p.d q^2=2*(p.norm^2+q.norm^2)-(p+q).norm^2:=by
  let j:=p.joint q
  apply j.stat_eq (j.stat_d j.rep_X j.rep_Y) (j.stat_sub
   (j.stat_mul 2 (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y)))
   (j.stat_norm (j.rep_add j.rep_X j.rep_Y)))
  exact j.of_all fun x y=>by ring
 simp only [dd,rexpect]
 have h:Legal (fun i=>(X (iconst S (d i))).norm^2+(Y (iconst S (d i))).norm^2):=
  legal_fun fun J _ a=>(Scale.legal_add.map ((hx.norm55 d).map a)).app ((hy.norm55 d).map a)
 have w:Legal (fun i=>2*((X (iconst S (d i))).norm^2+(Y (iconst S (d i))).norm^2)):=
  legal_fun fun J _ a=>(Scale.legal_mul.map (legal_auto (2:g.R) J)).app (h.map a)
 rw [reval_sub (G:=g) μ w ((hx.add hy).norm55 d),reval_mul (G:=g) μ 2 h,
  reval_add (G:=g) μ (hx.norm55 d) (hy.norm55 d)]
 unfold μ
 rw [←rexpect, ←rexpect, ←rexpect]
 have c:Grow z 2 1:=by simpa only [one_add_one_eq_two] using (Grow.add (g:=z) (Grow.refl 1) (Grow.refl 1))
 exact AlmostEq.sub (AlmostEq.mul_left (AlmostEq.add (hx.norm_sq d) (hy.norm_sq d)) c)
  ((hx.add hy).norm_sq d)
theorem tail_sq {t:g.R} (ht:(Grow z t 1)) (d:(Arr S I)):
  (palEq z ((X d).tail (Y d) t^2) (rexpect (HDist.unif S)
   (fun i=>(X (iconst S (d i))).tail (Y (iconst S (d i))) t^2))):=
 ((hx.shift ht).sup hy).d_sq hy d
end Packed
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → palEq
noncomputable section
open NSA Growth
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.View g} {X:C.Obj}
variable {z:g.R} {S:Obj.{0}} [HIdx S]
set_option synthInstance.maxSize 2048 in
def Parcel (z:g.R) (b:Board S V.carrier) (p:V.Pt) (f:S→V.Pt):Prop:=
 ∃P:((Arr S S))→V.Pt,Packed z b P∧p=P (iid S)∧f= fun i=>P (iconst S i)
set_option synthInstance.maxSize 2048 in
def Route (b:Board S X) (u:X.Aut) (s:S→X.Aut):Prop:=
 ∃R:((Arr S S))→X.Aut,Legal R∧
  (∀ ⦃d e P⦄,zHt P=0→Fits P d e→
   SemiconjBy (b.seat P) (R d).hom (R e).hom)∧
  u=R (iid S)∧s= fun i=>R (iconst S i)
namespace Route
omit [HIdx S]
variable {b:Board S X} {u v:X.Aut} {s t:S→X.Aut}
set_option synthInstance.maxSize 2048 in
lemma inv (h:Route b u s):Route b u⁻¹ (fun i=>(s i)⁻¹):=by
 obtain ⟨R,l,h,rfl,rfl⟩:=h
 exact ⟨fun d=>(R d)⁻¹,legal_fun fun J _ a=>(HX.Obj.Iso.legal_inv.map (legal_auto X J)).app (l.map a),
  fun _ _ _ a b=>Board.semi_hom_inv (h a b),rfl,rfl⟩
lemma mul (h:Route b u s) (k:Route b v t):
  Route b (u*v) (fun i=>s i*t i):=by
 obtain ⟨R,l,h,rfl,rfl⟩:=h
 obtain ⟨P,m,k,rfl,rfl⟩:=k
 exact ⟨fun d=>R d*P d,legal_fun fun J _ a=>
  ((HX.Obj.Iso.legal_mul.map (legal_auto X J)).app (l.map a)).app (m.map a),
  fun _ _ _ a b=>(h a b).mul_right (k a b),rfl,rfl⟩
end Route
variable {b:Board S V.carrier} {p q:V.Pt} {s t:S→V.Pt}
set_option synthInstance.maxSize 2048 in
lemma Wrapped.parcel (h:Wrapped z b p):Parcel z b p (fun _=>p):=
 ⟨_,h.repeat,rfl,rfl⟩
namespace Parcel
variable (h:Parcel z b p s)
include h
lemma reg:Legal s:=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 exact legal_fun fun J _ a=>r.reg.map ((Packed.const55 S S).map a)
lemma act {u} {v} (k:Route b u v):
  Parcel z b (V.act u p) (fun i=>V.act (v i) (s i)):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,l,k,rfl,rfl⟩:=k
 exact ⟨_,r.act l k,rfl,rfl⟩
lemma add (k:Parcel z b q t):
  Parcel z b (p+q) (fun i=>s i+t i):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 exact ⟨_,r.add m,rfl,rfl⟩
lemma sup (k:Parcel z b q t):
  Parcel z b (p⊔q) (fun i=>s i⊔t i):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 exact ⟨_,r.sup m,rfl,rfl⟩
lemma inf (k:Parcel z b q t):
  Parcel z b (p⊓q) (fun i=>s i⊓t i):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 exact ⟨_,r.inf m,rfl,rfl⟩
variable [Nonempty S] [Testable S]
lemma tr:
  (palEq z p.tr (rexpect (HDist.unif S) (fun i=>(s i).tr))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 simpa only [iid_apply] using r.tr (iid S)
lemma norm_sq:
  (palEq z (p.norm^2) (rexpect (HDist.unif S) (fun i=>(s i).norm^2))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 simpa only [iid_apply] using r.norm_sq (iid S)
lemma owe (k:Parcel z b q t) {a:g.R} (ha:(Grow z a 1)):
  (palEq z (p.owe q a) (rexpect (HDist.unif S) (fun i=>(s i).owe (t i) a))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 simpa only [iid_apply] using r.owe m ha (iid S)
set_option synthInstance.maxSize 2048 in
lemma tail_sq (k:Parcel z b q t) {a:g.R} (ha:(Grow z a 1)):
  (palEq z (p.tail q a^2) (rexpect (HDist.unif S) (fun i=>(s i).tail (t i) a^2))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 simpa only [iid_apply] using r.tail_sq m ha (iid S)
lemma d₁ (k:Parcel z b q t):
  (palEq z (p.d₁ q) (rexpect (HDist.unif S) (fun i=>(s i).d₁ (t i)))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 simpa only [iid_apply] using r.d₁ m (iid S)
lemma d_sq (k:Parcel z b q t):
  (palEq z (p.d q^2) (rexpect (HDist.unif S) (fun i=>(s i).d (t i)^2))):=by
 obtain ⟨R,r,rfl,rfl⟩:=h
 obtain ⟨M,m,rfl,rfl⟩:=k
 simpa only [iid_apply] using r.d_sq m (iid S)
end Parcel
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open NSA Growth NSA.Pin35
variable {S A I B:Obj.{0}}
def lap (p:HP S A) (k:(Arr S I)) (d:(Arr A A)):(Arr S I):=
 by
 refine (im (ad (ad (ad (ad (ad (ad start S) I) k) A) p) d) _).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,k⟩,A⟩,p⟩,d⟩
 exact fun s=>k (p.put s (d (p.get s)))
def atPort (p:HP S A) (k:(Arr S I)) (i:A):(Arr S I):=
 lap p k (iconst A i)
lemma lap_apply (p:HP S A) (k:(Arr S I)) (d:(Arr A A)) (s:S):
  lap p k d s=k (hpPut p s (d (p s))):=by
 refine (ask (ad (ad (ad (ad (ad (ad (ad start S) I) k) A) p) d) s) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,k⟩,A⟩,p⟩,d⟩,s⟩
 rfl
lemma atPort_apply (p:HP S A) (k:(Arr S I)) (i:A) (s:S):
  atPort p k i s=k (hpPut p s i):=by
 rw [atPort,lap_apply,iconst_apply]
lemma atPort_put (p:HP S A) (f:(Arr A I)) (i:A):
  atPort p (icomp f (hpGet p)) i= iconst S (f i):=by
 apply arr_ext
 intro s
 rw [atPort_apply,icomp_apply,iconst_apply]
 congr 1
 refine (ask (ad (ad (ad (ad (ad start S) A) p) i) s) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,i⟩,s⟩
 exact p.get_put s i
lemma lap_iid (p:HP S A) (k:(Arr S I)):
  lap p k (iid A)=k:=by
 apply arr_ext
 intro s
 rw [lap_apply,iid_apply]
 congr 1
 refine (ask (ad (ad (ad (ad start S) A) p) s) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,A⟩,p⟩,s⟩
 exact p.put_get s
lemma hpFree.atPort {p:HP S A} {k:(Arr S I)}
  (h:hpFree p k) (i:A):atPort p k i=k:=by
 apply arr_ext
 intro s
 rw [atPort_apply]
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad (ad start S) I) k) A) p) i) s) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,k⟩,A⟩,p⟩,i⟩,s⟩ h
 exact h s i
lemma Fits.lap {d e:(Arr A A)} {P:zMat A} (h:Fits P d e)
  (p:HP S A) (k:(Arr S I)):
  Fits (hpInf p P) (lap p k d) (lap p k e):=by
 intro i j hp
 rw [lap_apply,lap_apply]
 have w:P (p i) (p j)≠0∧(∀a,hpPut p j a=hpPut p i a):=by
  revert hp
  refine (ask (ad (ad (ad (ad (ad (ad start S) A) p) P) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,P⟩,i⟩,j⟩ hp
  change p.infM P i j≠0 at hp
  unfold Port.infM at hp
  have hf:=p.fiber_of_vary_ne _ hp
  rw [p.vary_of_fiber _ hf] at hp
  exact ⟨hp,fun a=>(hf.put a).symm⟩
 rw [h _ _ w.1,w.2]
lemma hpFree.lap {x:HP S B} {k:(Arr S I)} (hk:hpFree x k)
  {p:HP S A} (h:hpOrth x p) (d:(Arr A A)):
  hpFree x (lap p k d):=by
 revert hk h
 refine (ask (ad (ad (ad (ad (ad (ad (ad (ad start S) I) k) A) p) d) B) x) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,k⟩,A⟩,p⟩,d⟩,B⟩,x⟩ hk h
 change x.Free k at hk
 change x.Orth p at h
 change x.Free (fun s=>k (p.put s (d (p.get s))))
 intro s a
 dsimp only
 rw [h.free,h.put,hk]
variable {k:(Arr S (fixed ℤ))}
lemma LoadsRaw.lap (h:LoadsRaw k) (p:HP S A) (d:(Arr A A)):
 LoadsRaw (lap p k d):=by intro s;rw [lap_apply];exact h _
variable {m:(fixed ℕ)} {x:HP S (HFin m)}
lemma Ready.lap (h:Ready x k) {p:HP S A} (g:hpOrth x p) (d:(Arr A A)):
   Ready x (lap p k d):=
 ⟨h.vol,by intro s;rw [lap_apply];exact h.loads _,h.free.lap g d⟩
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {b:Board S X}
lemma route_of_fits (k:(Arr S I)) (F:((Arr S I))→X.Aut) (lf:Legal F)
   (hf:∀ (d e:(Arr S S)) P,zHt P=0→
    Fits P (icomp k d) (icomp k e)→
    SemiconjBy (b.seat P) (F (icomp k d)).hom (F (icomp k e)).hom):
   Route b (F k) (fun i=>F (iconst S (k i))):=by
 refine ⟨fun d=>F (icomp k d),legal_fun fun J _ a=>
   lf.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ J) a)),
   fun d e P hp h=>hf d e P hp (h.map k), ?_, ?_⟩
 · exact congrArg F (arr_ext fun s=>by rw [icomp_apply,iid_apply])
 · exact funext fun i=>congrArg F (arr_ext fun s=>by rw [icomp_apply,iconst_apply,iconst_apply])
lemma route_at (p:HP S A) (k:(Arr S I)) (F:((Arr S I))→X.Aut) (lf:Legal F)
   (hf:∀ d e P,zHt P=0→
    Fits (hpInf p P) (lap p k d) (lap p k e)→
    SemiconjBy (b.seat (hpInf p P)) (F (lap p k d)).hom (F (lap p k e)).hom):
   Route (b.focus p) (F k) (fun i=>F (atPort p k i)):=
 ⟨fun d=>F (lap p k d),legal_fun fun J _ a=>
   lf.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ J) a)),
   fun d e P hp h=>hf d e P hp (h.lap p k),by simp only [lap_iid],rfl⟩
namespace Board.Tuned
variable [HIdx S] {a:Dial S X} (h:b.Tuned a)
include h
lemma route (hk:LoadsRaw k):Route b (a k) (fun i=>a (iconst S (k i))):=by
 refine route_of_fits k a a.fire_legal ?_
 have l (d:(Arr S S)):LoadsRaw (icomp k d):=by
  intro s;rw [icomp_apply];exact hk _
 exact fun d e _ hp=>h.fits (LoadsMat.of_limited (by rw [hp];exact Grow.zero _)) (l d) (l e)
variable [HIdx A]
lemma route_port (hk:LoadsRaw k) (p:HP S A):
  Route (b.focus p) (a k) (fun i=>a (atPort p k i)):=
 route_at p k a a.fire_legal fun d e _ hp=>
  h.fits (LoadsMat.inf p (LoadsMat.of_limited (by rw [hp];exact Grow.zero _))) (hk.lap p d) (hk.lap p e)
variable {p:HP S A}
lemma route_move (hk:Ready x k) (g:hpOrth x p):
  Route (b.focus p) (b.move a x k) (fun i=>b.move a x (atPort p k i)):=
 route_at p k _ (legal_fun fun J _ e=>
  ((((((Board.legal_move.map (legal_auto X J)).app (legal_auto S J)).app
  (legal_auto m J)).app (legal_auto b J)).app (legal_auto a J)).app (legal_auto x J)).app e) fun d e _ hp=>
  h.fits_move (hk.lap g d) (hk.lap g e) g (LoadsMat.of_limited (by rw [hp];exact Grow.zero _))
lemma route_glide {w:(Arr S (fixed ℝ))} (hk:Ready x (tickMany w)) (g:hpOrth x p):
  Route (b.focus p) (b.glide a x w) (fun i=>b.glide a x (atPort p w i)):=by
 have e (i:A):tickMany (atPort p w i)=atPort p (tickMany w) i:=by
  apply arr_ext
  intro s
  rw [tickMany_apply,atPort_apply,atPort_apply,tickMany_apply]
 simp only [glide,e]
 exact h.route_move hk g
end Board.Tuned
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S A:NSA.Obj.{0}} [HIdx S]
namespace Parcel
variable [Nonempty S] [Testable S] {W:C.View g} {z:g.R} {b:Board S W.carrier}
variable {p q:W.Pt} {s t:S→W.Pt}
set_option maxHeartbeats 1000000 in
lemma gap_cut (h:Parcel z b p s) (k:Parcel z b q t) {a:g.R} (ha:Grow (z) (a) (1)):
  aeq55 (z) (p.gap q a) (rexpect (HDist.unif S) (fun i=>(s i).gap (t i) a)):=by
 unfold Pt.gap Pt.oweCut
 have ls:Legal s:=h.reg;have lt:Legal t:=k.reg
 have a1 (s t:S→W.Pt) (ls:Legal s) (lt:Legal t) (c:g.R):
    Legal (fun i=>(s i).owe (t i) c):=
  legal_fun fun J _ x=>(((Pt.legal_owe.map (legal_auto W J)).app
    (ls.map x)).app (lt.map x)).app (legal_auto c J)
 have a2 (s t:S→W.Pt) (ls:Legal s) (lt:Legal t):
    Legal (fun i=>(s i).owe (t i) 0-(s i).owe (t i) (-max a 0)):=
  legal_fun fun J _ x=>(Scale.legal_sub.map ((a1 s t ls lt 0).map x)).app
    ((a1 s t ls lt (-max a 0)).map x)
 let μ:=HDist.measure (HDist.unif S)
 rw [rexpect,reval_add (G:=g) μ (a2 s t ls lt) (a2 t s lt ls),
  reval_sub (G:=g) μ (a1 s t ls lt 0) (a1 s t ls lt (-max a 0)),
  reval_sub (G:=g) μ (a1 t s lt ls 0) (a1 t s lt ls (-max a 0))]
 have an:Grow z (-max a 0) 1:=by
  apply Grow.trans (Grow.of_abs_le (abs_neg _).le)
  rcases max_choice a 0 with e|e
  · rwa [e]
  · rw [e];exact Grow.zero _
 have az:Grow z 0 1:=Grow.zero _
 exact AlmostEq.add (AlmostEq.sub (h.owe k az) (h.owe k an))
  (AlmostEq.sub (k.owe h az) (k.owe h an))
end Parcel
omit [HIdx S] in
lemma tiny_expect [Testable S] {z:g.R} {f:S→ g.R} (P:HDist S) (l:Legal f)
  (h: ∀i,mch55 (z) (f i) (1)):
  mch55 (z) (rexpect P f) (1):=by
 intro k
 let a:= |rexpect P f| /2
 have m:Grow z 1 a:=by
  apply Grow.trans k
  have b:Grow z (a+a) a:=Grow.add (Grow.refl _) (Grow.refl _)
  refine Grow.trans (Grow.of_abs_le ?_) b
  rw [show a+a=|rexpect P f| from add_halves _,abs_abs]
 have t (i:S):|f i| ≤a:=by
  have q:=Much.abs_lt (Much.trans_grow (h i) m)
  rw [abs_of_nonneg (show 0≤a from div_nonneg (abs_nonneg _) (by norm_num))] at q
  exact q.le
 have c (x:g.R):Legal (fun _:S=>x):=legal_fun fun J _ _=>legal_auto x J
 have u:rexpect P f≤a:=by
  rw [←rexpect_const P a]
  exact reval_mono (G:=g) (HDist.measure P) l (c a) fun i=>(abs_le.mp (t i)).2
 have d: -a≤rexpect P f:=by
  rw [←rexpect_const P (-a)]
  exact reval_mono (G:=g) (HDist.measure P) (c (-a)) l fun i=>(abs_le.mp (t i)).1
 have v:=abs_le.mpr ⟨d,u⟩
 have w:rexpect P f=0:=abs_eq_zero.mp (by unfold a at v;linarith only [v,abs_nonneg (rexpect P f)])
 rw [w] at k
 obtain ⟨n,hk⟩:=k
 simp at hk
 exact (not_le.mpr zero_lt_one) hk
variable {z w:G.R} {b:Board S V} {X Y Z:V.Flag}
def Fog (z:G.R) (X Y:V.Flag):=
 mch55 (z) (X.unitPt.gap Y.unitPt 1) (1)
lemma Mist.fog (h:Mist z X Y):Fog z X Y:=by
 unfold Fog
 apply Grow.trans_much _ h
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Pt.gap_nonneg ..)]
 exact ((X.unitPt.gap_le_d₁ Y.unitPt 1).trans (X.nd₁_le_nd Y)).trans (le_abs_self _)
namespace Fog
lemma refl (X:V.Flag):Fog z X X:=(Mist.refl _).fog
lemma symm (h:Fog z X Y):Fog z Y X:=by unfold Fog;rw [Pt.gap_comm];exact h
lemma trans (h:Fog z X Y) (k:Fog z Y Z):Fog z X Z:=by
 unfold Fog at*
 apply Grow.trans_much _ (Much.add h k)
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Pt.gap_nonneg ..)]
 exact (X.unitPt.gap_triangle Y.unitPt Z.unitPt 1).trans (le_abs_self _)
instance:Trans (Fog z) (Fog z) (Fog z (V:=V)):=⟨trans⟩
lemma smul (a:V.Aut) (h:Fog z X Y):Fog z (a•X) (a•Y):=by
 unfold Fog;rw [unit_smul,unit_smul]
 unfold Pt.gap Pt.oweCut
 simp only [(V.unitView.act a).owe]
 exact h
lemma mono (h:Fog z X Y) (k:Grow (z) (w) (1)):Fog w X Y:=fun e=>h (Grow.change e k)
end Fog
def Ramp (b:Board S V) (X:V.Flag) (u:S→V.Flag):=
 Parcel (G.res (Q 1000000)) b X.unitPt (fun i=>(u i).unitPt)
lemma Linen.ramp (h:Linen b X):Ramp b X (fun _=>X):=
 h.wrapped.parcel
lemma Linen.ramp_port [Nonempty S] [HIdx A] (h:Linen b X) (p:HP S A):
  Ramp (b.focus p) X (fun _=>X):=
 (h.wrapped.focus p).parcel
namespace Ramp
variable {u v:S→V.Flag} (h:Ramp b X u)
include h
lemma parcel:Parcel (G.res (Q 1000000)) b X.unitPt (fun i=>(u i).unitPt):=h
lemma smul {a f} (r:Route b a f):Ramp b (a•X) (fun i=>f i•u i):=by
 simp only [Ramp,unit_smul]
 exact h.parcel.act r
lemma reg:Legal (fun i=>(u i).unitPt):=h.parcel.reg
variable [Nonempty S] [Testable S] (k:Ramp b Y v)
include k
lemma mist (hz:Grow ((G.res (Q 1000000))) (z) (1)) (p: ∀i,Mist z (u i) (v i)):
  Mist z X Y:=by
 have t:=tiny_expect (z:=z) (HDist.unif S) (f:=fun i=>(u i).unitPt.d (v i).unitPt^2)
 have lu:=h.reg;have lv:=k.reg
 have l:Legal (fun i=>(u i).unitPt.d (v i).unitPt^2):=
  legal_fun fun J _ a=>(Scale.legal_pow _).map (((Pt.legal_d.map (legal_auto V.unitView J)).app
   (lu.map a)).app (lv.map a))
 have c:=t l fun i=>by
  rw [sq]
  exact Much.mul_bounded (p i) (Much.grow (p i))
 have d:=h.parcel.d_sq k.parcel
 have e:=Much.add (show mch55 z _ 1
  from fun w=>d (Grow.change w hz)) c
 rw [sub_add_cancel] at e
 intro w
 apply e
 simpa only [one_pow] using Grow.pow w 2
lemma fog (hz:Grow ((G.res (Q 1000000))) (z) (1)) (p: ∀i,Fog z (u i) (v i)):
  Fog z X Y:=by
 have t:=tiny_expect (z:=z) (HDist.unif S) (f:=fun i=>(u i).unitPt.gap (v i).unitPt 1)
 have lu:=h.reg;have lv:=k.reg
 have l:Legal (fun i=>(u i).unitPt.gap (v i).unitPt 1):=
  legal_fun fun J _ a=>(((Pt.legal_gap.map (legal_auto V.unitView J)).app
   (lu.map a)).app (lv.map a)).app (legal_auto (1:G.R) J)
 have c:=t l p
 have d:=h.parcel.gap_cut k.parcel (a:=1) (Grow.refl _)
 have e:=Much.add (show mch55 z _ 1
  from fun w=>d (Grow.change w hz)) c
 rw [sub_add_cancel] at e
 exact e
end Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open NSA Growth ScaleSeq
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {S:Obj.{0}} {m:(fixed ℕ)}
open NSA.Pin35
private lemma vol_limit (hm:Vol m):(m:fixed ℝ)≤Q 1000000001:=by
 have a:Grow (Q 1000000000) (m:fixed ℝ) 1:=
  (Grow.change hm (Grow.base_of_le ((abs_of_pos (Q_pos _)).le.trans
   ((Q_strictMono.monotone (by decide:25000000≤1000000000)).trans (le_abs_self _))))).trans
    (K36.same (Q 1000000000))
 exact (K36.cap a (Q_gap (by decide)) (Q_pos _)).le
lemma Vol.log_small (hm:Vol m):
  mch55 (2) (hlog (hcard (HFin m))) (Q 0):=by
 rw [hcard_hFin]
 have he:=vol_limit hm
 have e:|hlog m| ≤ |hlog (Q 1000000001)| :=by
  generalize Q 1000000001=a at he ⊢
  revert he
  refine (ask (ad (ad start m) a) _).use ?_
  rintro ⟨⟨_,m⟩,a⟩ he
  change |Real.log (m:ℝ)| ≤ |Real.log (a:ℝ)|
  change (m:ℝ)≤(a:ℝ) at he
  cases m with
  | zero=>simpa only [Nat.cast_zero,Real.log_zero,abs_zero] using abs_nonneg (Real.log (a:ℝ))
  | succ n=>
   rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n:(1:ℝ)≤(n.succ:ℝ)))]
   exact (Real.log_le_log (by positivity) he).trans (le_abs_self _)
 intro k
 apply (logQ_large 1000000001).2.2
 exact (Grow.weaken k).trans ((Grow.of_abs_le e).trans (K36.same _))
lemma Vol.test (h:Vol m):Testable (HFin m):=by
 rw [testable_iff_card,hcard_hFin]
 apply Grow.base_of_le
 have u:=Much.abs_lt (Grow.trans_much (K36.same _) (Q_below 1000000001))
 rw [abs_of_nonneg (trop_hnatCast _)]
 exact (vol_limit h).trans ((le_abs_self _).trans u.le)
def hpPass (x:HP S (HFin m)) (d:(fixed ℕ)):zMat S:=
 by
  refine (im (ad (ad (ad (ad start S) m) x) d) _).pick ?_
  rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,d⟩
  exact x.infM (passM m d)
lemma hpPass_eq (x:HP S (HFin m)) (d:(fixed ℕ)):
  hpPass x d=hpInf x (zPas m*zMask (toggle (lastRows m d))):=by
 refine (ask (ad (ad (ad (ad start S) m) x) d) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,d⟩
 change Port.infM x (passM m d)=Port.infM x (pasM m*Matrix.diagonal (fun i=>if !(decide (m-d≤ i.val)) then (1:ℤ) else 0))
 simp [passM,Nat.lt_sub_iff_add_lt]
lemma LoadsMat.mask [HIdx S] (c:Swatch S):LoadsMat (zMask c):=
 .of_limited (by rw [zHt_mask];exact Grow.zero _)
lemma Vol.pas (hm:Vol m):LoadsMat (zPas m):=by
 have h:zHt (zPas m)≤3*m:=by
  refine (ask (ad start m) _).use ?_
  rintro ⟨_,m⟩
  exact zHeight_pasM m
 exact Grow.trans (K36.rise (zHt_nonneg _) h) (by
  rw [show (3:fixed ℝ)=1+1+1 by norm_num,add_mul,add_mul,one_mul]
  exact Grow.add (Grow.add hm hm) hm)
lemma Vol.diff (hm:Vol m):LoadsMat (zDiff m):=by
 have h:zHt (zDiff m)≤2*m:=by
  refine (ask (ad start m) _).use ?_
  rintro ⟨_,m⟩
  exact zHeight_diffM m
 exact Grow.trans (K36.rise (zHt_nonneg _) h) (by rw [two_mul];exact Grow.add hm hm)
lemma Vol.pass [HFinite S] (hm:Vol m) (x:HP S (HFin m)) (d:(fixed ℕ)):
  LoadsMat (hpPass x d):=
 hpPass_eq x d ▸ (hm.pas.mul (.mask _)).inf x
lemma Dust.cancel {f g p q:X.End} (hp:Dust (p*q) 1) (h:Dust (f*p) (g*p)):
  Dust f g:=
 have k:=h.mul_right q
 have k':Dust (f*1) (g*1):=
  (hp.symm.mul_left f).trans
   ((by simpa only [mul_assoc] using k:Dust (f*(p*q)) (g*(p*q))).trans (hp.mul_left g))
 by simpa using k'
lemma Board.Fueled.dust_pass [HIdx S] {b:Board S X} (hb:b.Fueled)
  (hG:G.Mod (Q 1000000))
  (x:HP S (HFin m)) (hm:Vol m)
  (d:(fixed ℕ)) (hd:mch55 (Q 1000000) ((d:(fixed ℝ))) (m))
  {f g:X.End} (h:f*b.seat (hpPass x d)= g*b.seat (hpPass x d)):
  Dust f g:=by
 have hdm:d< m:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  simpa only [abs_of_nonneg (trop_hnatCast d),abs_of_nonneg (trop_hnatCast m)] using Much.abs_lt hd
 have hp:0< m:=lt_of_le_of_lt (by
  refine (ask (ad start d) _).use ?_
  rintro ⟨_,d⟩
  exact Nat.zero_le _) hdm
 have:Nonempty (HFin m):=by
  revert hp
  refine (ask (ad start m) _).use ?_
  rintro ⟨_,m⟩ hp
  exact ⟨⟨0,hp⟩⟩
 have:=hm.test
 let b' :=b.focus x
 have hb':b'.Covers LoadsMat:=(hb.focus x).toCovers
 let c:=lastRows m d
 have hm0:Dust (b'.mask c) 0:=by
  have l:G.Mod (Q 0):=Grow.change (Grow.base_of_le
    ((abs_of_pos (Q_pos _)).le.trans
     ((Q_strictMono.monotone (by decide:0≤1000000)).trans (le_abs_self _)))) hG
  have z:=hb'.rank_mask (Grow.trans (Grow.weaken (Much.grow hm.log_small)) l) c
  apply Dust.of_small hG z
  unfold c
  rw [density_lastRows hdm.le]
  intro k
  have a:=Grow.mul k (Grow.refl (m:fixed ℝ))
  rw [one_mul,div_mul_cancel₀ _ (Much.nonzero hd)] at a
  exact hd a
 have hm1:Dust (b'.mask (toggle c)) 1:=by
  simpa only [hb'.mask_add_toggle,zero_add] using
    (hm0.add (Dust.refl (b'.mask (toggle c)))).symm
 refine Dust.cancel (q:=b'.seat (zDiff m)) ?_ (Dust.of_eq h)
 rw [hpPass_eq]
 have rw1:zPas m*zDiff m=1:=by
  refine (ask (ad start m) _).use ?_
  rintro ⟨_,m⟩
  exact pasM_mul_diffM m
 change Dust (b'.seat (zPas m*zMask (toggle c))*_) 1
 rw [hb'.mul hm.pas (.mask _)]
 refine ((hm1.mul_left _).mul_right _).trans ?_
 rw [mul_one, ←hb'.mul hm.pas hm.diff,rw1,hb'.one]
 exact Dust.refl _
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX.Obj.Iso
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
def Draft (p u v:X.Aut):Prop:=
 Dust (p*u).hom (v*p).hom
lemma Draft.comm {p u:X.Aut} (h:Commute p u):Draft p u u:=
 Dust.of_eq (congrArg _ h)
lemma Draft.mul {p u u' v v':X.Aut} (h:Draft p u u') (k:Draft p v v'):
  Draft p (u*v) (u'*v'):=
 Dust.chain (a:=p.hom) h k
variable {S:Obj.{0}} [HIdx S] {m:(fixed ℕ)}
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S A:NSA.Obj.{0}} [HIdx S]
open HX.Obj.Iso
variable {m n:(fixed ℕ)}
open NSA.Pin35
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
private lemma slide2 {p:HP S (HFin n)} {x:HP S (HFin m)}
  (h:hpOrth p x) (hm:m≤n) (t r:(fixed ℤ)):
  (hpShift p (iconst S t)*hpShift x (-(r•hpNode p)))*hpPass p m=
  (hpShift x (-(r•(hpNode p+iconst S t)))*hpShift p (iconst S t))*hpPass p m:=by
 let u:Arr S (fixed ℤ):=by
  refine (im (ad (ad (ad (ad start S) n) p) r) _).pick ?_
  rintro ⟨⟨⟨⟨_,S⟩,n⟩,p⟩,r⟩
  exact fun i=> -(r•(p.get i:ℤ))
 let v:Arr S (fixed ℤ):=by
  refine (im (ad (ad (ad (ad (ad start S) n) p) t) r) _).pick ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,p⟩,t⟩,r⟩
  exact fun i=> -(r•((p.get i:ℤ)+t))
 have eu:-(r•hpNode p)=u:=by
  apply arr_ext
  intro i
  rw [Arr.neg_apply,grid_smul]
  unfold u
  refine (ask (ad (ad (ad (ad (ad start S) n) p) r) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,p⟩,r⟩,i⟩
  rfl
 have ev:-(r•(hpNode p+iconst S t))=v:=by
  apply arr_ext
  intro i
  rw [Arr.neg_apply,grid_smul,Arr.add_apply,iconst_apply]
  unfold v
  refine (ask (ad (ad (ad (ad (ad (ad start S) n) p) t) r) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,n⟩,p⟩,t⟩,r⟩,i⟩
  rfl
 rw [eu,ev]
 unfold u v
 revert h hm
 refine (ask (ad (ad (ad (ad (ad (ad (ad (ad (ad start S)
  (idxFin (I:=S))) (idxDec (I:=S))) n) m) p) x) t) r) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,fiS⟩,deS⟩,n⟩,m⟩,p⟩,x⟩,t⟩,r⟩ h hm
 letI:=fiS
 letI:=deS
 apply h.interpolate_int (fun z=>shiftM m (-(r•z))) m hm _ t
 apply IsMahler.mono _ (Nat.le_succ m)
 simpa only [smul_eq_mul,neg_mul,add_zero] using (isMahler_shiftM m).affine (-r) 0
namespace Board
variable {b:Board S V} {d:Dial S V}
variable {x:HP S (HFin m)} {p:HP S (HFin n)} {t:(fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma Tuned.draft_wheel_slide (hd:b.Tuned d) (hG:G.Mod (Q 1000000))
  (hx:hpOrth p x) (hn:Vol n) (hmE:mch55 (Q 1000000) ((m:(fixed ℝ))) (n))
  (ht:Grow (pasFuel) ((t:(fixed ℝ))) (Igneous.shearBase))
  (r:(fixed ℤ)) (hr:Grow (pasFuel) ((r:(fixed ℝ))) (1)):
  Draft (b.shift p (iconst S t))
   (b.wheel d x (r•hpNode p))
   (b.wheel d x (r•(hpNode p+iconst S t))):=by
 have hmV:Vol m:=Grow.trans (Grow.of_abs_le (Much.abs_lt hmE).le) hn
 have ht':LoadsRaw (iconst S t):= .const ht
 have hc:=hd.shift_fire_raw (x:=p) hn ht' (.const ..)
  (hmV.node x).driven (hx.node.smul drive)
 refine ((Draft.comm hc.inv_right).mul ?_).mul (Draft.comm hc)
 have hmEE:m≤n:=by
  have hn0:0≤(n:fixed ℝ):=by
   refine (ask (ad start n) _).use ?_
   rintro ⟨_,n⟩
   exact Nat.cast_nonneg _
  apply (hnatCast_le (α:=ℝ)).mp
  exact (le_abs_self _).trans ((Much.abs_lt hmE).le.trans_eq (abs_of_nonneg hn0))
 apply hd.toFueled.dust_pass hG p hn m hmE
 have hz:=(hn.node p).raw
 have hi:=(hz.smul hr).neg
 have hj:=((hz.add ht').smul hr).neg
 have Ni:=hmV.shift x hi
 have Nj:=hmV.shift x hj
 have T:=hn.shift p ht'
 rw [hom_mul,hom_mul,
   hd.toFueled.shift_seat_of_free hn ht' (.const ..),
   hd.toFueled.shift_seat_of_free hmV hi ((hx.symm.node.smul r).neg),
   hd.toFueled.shift_seat_of_free hmV hj (((hx.symm.node.add (.const ..)).smul r).neg),
   ←hd.mul T Ni, ←hd.mul Nj T,
   ←hd.mul (T.mul Ni) (hn.pass p m),
   ←hd.mul (Nj.mul T) (hn.pass p m),
   slide2 hx hmEE]
end Board
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX.Obj.Iso
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {S:Obj.{0}} [HIdx S] {m:(fixed ℕ)}
namespace Board
variable {b:Board S X} {d:Dial S X}
variable {x:HP S (HFin m)} {p:HP S (HFin volExtra)} {t:(fixed ℤ)}
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma Tuned.draft_wheel_mul (hd:b.Tuned d) (hG:G.Mod (Q 1000000))
  (hx:hpOrth p x) (hm:m≤volLong)
  (ht:Grow (pasFuel) ((t:(fixed ℝ))) (Igneous.shearBase))
  (r:(fixed ℤ)) (hr:Grow (pasFuel) ((r:(fixed ℝ))) (1)):
  Draft (b.shift p (iconst S t))
   (b.wheel d x (r•hpNode p))
   (b.wheel d x (r•(hpNode p+iconst S t))):=by
 have hm':(m:(fixed ℝ))≤volLong:=(hnatCast_le (α:=ℝ)).mpr hm
 have hmE:mch55 (Q 1000000) ((m:(fixed ℝ))) (volExtra):=by
  refine Grow.trans_much (K36.rise (trop_hnatCast _) hm') ?_
  rw [volLong_real,volExtra_real]
  exact K36.smaller (Q_pos 1000000000) (Q_pos _) (Q_gap (by decide:1000000<10000000)) 20
 exact hd.draft_wheel_slide hG hx vol_volExtra hmE ht r hr
lemma Tuned.draft_wheel (hd:b.Tuned d) (hG:G.Mod (Q 1000000))
  (hx:hpOrth p x) (hm:m≤volLong)
  (ht:Grow (pasFuel) ((t:(fixed ℝ))) (Igneous.shearBase)):
  Draft (b.shift p (iconst S t))
   (b.wheel d x (hpNode p))
   (b.wheel d x (hpNode p+iconst S t)):=by
 simpa only [one_smul] using hd.draft_wheel_mul hG hx hm ht 1 (by rw [hintCast_one];exact Grow.refl _)
end Board
end
end
section
noncomputable section
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S A:NSA.Obj.{0}} [HIdx S]
open HX.Obj.Iso
variable {m n:(fixed ℕ)}
open NSA.Pin35
namespace Board
variable {b:Board S V} {d:Dial S V}
variable {x:HP S (HFin m)} {p:HP S (HFin n)} {t:(fixed ℤ)}
namespace Tuned
variable [Nonempty S] {Y:V.Flag} {z:G.R}
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
theorem align
  (hd:b.Tuned d) (hy:Linen b Y)
  (hz:Grow (G.res (Q 1000000)) (z) (1))
  (hx:hpOrth x p) (hn:Vol n)
  (hm:mch55 (Q 1000000) ((m:(fixed ℝ))) (n))
  (still:∀ i:(fixed ℤ),0≤ i→i<n→
   Fog z (b.move d x (iconst S i)•Y) Y)
  (ht:Grow (pasFuel) ((t:(fixed ℝ))) (Igneous.pencilWidth)):
  Fog z (b.move d x (iconst S t)•Y) (b.move d p (iconst S t)•Y):=by
 let k:=iconst S t
 let i:=hpNode p
 let f:=d (drive•i)
 let R:=b.wheel d x
 let E:=b.shift p (-k)
 have:=hp_nonempty p
 have vm:Vol m:=Grow.trans (Grow.of_abs_le (Much.abs_lt hm).le) hn
 have hi:Ready x i:=⟨vm,hn.node p,hx.node⟩
 have hk:Ready x k:= .const vm _ ht
 have hk':Ready p k:= .const hn _ ht
 have hmoves:Fog z (b.move d x i•Y) Y:=by
  have:=hn.test
  have r:=hy.ramp_port p
  apply (r.smul (hd.route_move hi hx)).fog r hz
  intro j
  have a:atPort p i j= iconst S (hval j:(fixed ℤ)):=by
   unfold i
   apply arr_ext
   intro s
   rw [atPort_apply,iconst_apply]
   refine (ask (ad (ad (ad (ad (ad start S) n) p) j) s) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,p⟩,j⟩,s⟩
   simp
  rw [a]
  have bound:0≤(hval j:fixed ℤ)∧(hval j:fixed ℤ)<n:=by
   refine (ask (ad (ad start n) j) _).use ?_
   rintro ⟨⟨_,n⟩,j⟩
   exact ⟨Int.natCast_nonneg _,by exact_mod_cast j.isLt⟩
  exact still _ bound.1 bound.2
 have hc {j} (hj:Ready x j):Commute (R j) f:=
  hd.wheel_fire hd.self hj hi.loads.driven (hi.free.smul _)
 have feed:Fog z (f•Y) (R (-i)•Y):=by
  rw [move_eq, ←(hc hi).eq] at hmoves
  change Fog z _ (b.wheel d x (-i)•Y)
  rw [hy.fueled.wheel_neg d hi]
  simpa only [←mul_smul,inv_mul_cancel_left] using hmoves.smul (R i)⁻¹
 have slide:Draft E (R (-i)) (R (k+ -i)):=by
  have hg:G.Mod (Q 1000000):=Scale.Mod.mono (G:=QS 1000000) (QS_cmp _).2 hy.le
  have e:iconst S (-t)= -k:=by
   apply arr_ext
   intro s
   rw [Arr.neg_apply,iconst_apply]
   unfold k
   rw [iconst_apply]
  have u:LoadsRaw (iconst S (-t)):=e.symm ▸ (LoadsOn.neg (LoadsOn.raw (LoadsOn.const ht:Loads k)))
  have w:=u (Classical.choice (inferInstance:Nonempty S))
  rw [iconst_apply] at w
  have h:=hd.draft_wheel_slide hg hx.symm hn hm (t:=-t) w (-1) (by
   rw [hintCast_neg,hintCast_one]
   exact Grow.of_abs_le (abs_neg _).le)
  rw [e,neg_one_smul,neg_one_smul,
   neg_add_rev,neg_neg] at h
  exact h
 have park:Fog z (E•Y) Y:=
  ((hy.shift hn hk'.neg.loads.raw hk'.neg.free).mono hz).fog
 have h:=((dust_mist hy.toLoft slide).mono hz).fog
 rw [mul_smul,mul_smul] at h
 replace h:=((feed.smul E).trans h).trans (park.smul (R (k+ -i)))
 rw [show R (k+ -i)=R k*R (-i) from hy.fueled.wheel_add d hk hi.neg,mul_smul] at h
 replace h:=h.trans (feed.symm.smul (R k))
 rw [←mul_smul,←mul_smul,(hc hk).eq] at h
 replace h:=h.symm.smul f⁻¹
 rw [←mul_smul,←mul_smul,inv_mul_cancel_left,←mul_assoc] at h
 rw [move_eq,move_eq,mul_smul,mul_smul]
 exact h.smul _
end Board.Tuned
variable {x:HP S (HFin m)} {p:HP S A} {k:(Arr A (fixed ℤ))}
omit [HIdx S] in
set_option synthInstance.maxSize 2048 in
lemma Ready.get (hm:Vol m) (hx:hpOrth x p) (hk:Loads k):
   Ready x (icomp k (hpGet p)):=
 ⟨hm,by intro s;rw [icomp_apply];exact hk _,hx.get.map k⟩
set_option synthInstance.maxSize 2048 in
lemma Board.Tuned.route_move_get [HIdx A] {b:Board S V} {d:Dial S V}
  (hd:b.Tuned d) (hm:Vol m) (hx:hpOrth x p) (hk:Loads k):
  Route (b.focus p) (b.move d x (icomp k (hpGet p)))
   (fun i=>b.move d x (iconst S (k i))):=by
 simpa only [atPort_put] using hd.route_move (.get hm hx hk) hx
end
end
end OAI.NumberTheory.RankCircuits.Pas
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.RankCircuits
theorem Glaze.swap_finset {I:Type*} (s t:Finset I) (h:s.card= t.card):
   ∃σ:Equiv.Perm I,∀i,σ i∈ t↔i∈ s:=by
 let e:s≃ t:=Fintype.equivOfCardEq (by simpa using h)
 obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val∘e)
   Subtype.val_injective (Subtype.val_injective.comp e.injective)
 refine ⟨σ,fun i=>⟨fun hi=> ?_,fun hi=> ?_⟩⟩
 · obtain ⟨j,hj⟩:=e.surjective ⟨_,hi⟩
   have:σ j= σ i:=(hσ j).trans (congrArg Subtype.val hj)
   rw [←σ.injective this];exact j.2
 · have hj:σ i=e ⟨i,hi⟩:=hσ ⟨i,hi⟩
   rw [hj];exact (e _).2
namespace Glaze
namespace Film
variable {I:Type}
def mask (s:Finset I):Matrix I I ℝ:=
 Matrix.diagonal (fun i=>if i∈ s then 1 else 0)
def spin (σ:Equiv.Perm I):Matrix I I ℝ:=
 Matrix.of fun i j=>if σ i=j then 1 else 0
variable [Fintype I]
lemma mask_guard (s:Finset I):Guard 0 (mask s):=
 Guard.diagonal _ le_rfl (by intro;split<;> simp)
lemma spin_guard (σ:Equiv.Perm I):Guard 0 (spin σ):=by
 apply Guard.iff.mpr
 intro i
 rw [Finset.sum_eq_single (σ i)]
 · simp [spin,weight]
 · intro j _ h;simp [spin,h.symm]
 · simp
lemma read (s:Finset I) (M:Matrix I I ℝ) (i j):(mask s*M) i j= if i∈ s then M i j else 0:=by
 by_cases h:i∈ s<;> simp [mask,Matrix.diagonal_mul,h]
lemma move (σ:Equiv.Perm I) (M:Matrix I I ℝ) (i j):(spin σ*M) i j=M (σ i) j:=by
 simp [spin,Matrix.mul_apply]
lemma exchange (s t:Finset I) (h:s.card= t.card):
  ∃F G:Matrix I I ℝ,Guard 0 F∧Guard 0 G∧mask s= F*(mask t*G):=by
 obtain ⟨σ,g⟩:=Glaze.swap_finset s t h
 refine ⟨_,_,spin_guard σ,spin_guard σ.symm,?_⟩
 apply Matrix.ext;intro i j
 rw [move,read]
 simp only [g]
 simp [mask,Matrix.diagonal_apply,spin]
 split_ifs<;>rfl
end Film
end Glaze
namespace Square.Params
open NSA HFinset Glaze
variable (z:Params)
open NSA.ShelfModel NSA.Lift Filter
def shutter (s:HFinset z.coords):z.realGrid:=
 Prog.read ((ρ:((_:PUnit.{1})×(Type 0)))×Finset ρ.2)
  (fun η=>Matrix η.1.2 η.1.2 ℝ) (fun η=>Glaze.Film.mask η.2)
  (push _ _ (HFinset z.coords) (push _ _ (fixed (Type 0)) empty z.coords) s) z.realGrid (by
   obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
   obtain ⟨r,S,a⟩:=(rep_hFinset h).exists_rep s
   exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (h.reidx r)) a) (rep_gridAt (h.reidx r)))
private theorem sh26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {s:HFinset z.coords} {S:∀ i,Finset (D i)} (a:Rep j s S):
  Rep j (z.shutter s) (fun i=>Film.mask (S i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a)
private theorem sc26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {M:z.realGrid} {A:∀ i,Matrix (D i) (D i) ℝ} (a:Rep j M A):
  Tr j (z.Scoped 0 M) (fun i=>Guard 0 (A i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) (rep_std j (0:ℝ))) a)
private theorem se26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {M:z.realGrid} {A:∀ i,Matrix (D i) (D i) ℝ} (a:Rep j M A)
  {x y:z.coords} {X Y:∀ i,D i} (b:Rep j x X) (c:Rep j y Y):
  Rep j (M x y) (fun i=>A i (X i) (Y i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b) c)
private theorem sm26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  (ff:∀ i,Finite (D i)) {M N:z.realGrid} {A B:∀ i,Matrix (D i) (D i) ℝ}
  (a:Rep j M A) (b:Rep j N B):
  Rep j (M*N) (fun i=>letI:=ff i;letI:=Fintype.ofFinite (D i);A i*B i):=
 rep_read _ _ _ _ _ _ _ (models_assumeProof
  ((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 ℝ)))×(Matrix ρ.1.2 ρ.1.2 ℝ))
  (fun ρ=>Finite ρ.1.1.2) (IsHFinite z.coords) _ (inferInstance:HFinite z.coords).out _ ff (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b))
private theorem sa26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {M N:z.realGrid} {A B:∀ i,Matrix (D i) (D i) ℝ} (a:Rep j M A) (b:Rep j N B):
  Rep j (M+N) (fun i=>A i+B i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b)
private theorem sz26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D):
  Rep j (0:z.realGrid) (fun i=>(0:Matrix (D i) (D i) ℝ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private theorem so26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D):
  Rep j (1:z.realGrid) (fun i=>(1:Matrix (D i) (D i) ℝ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private theorem sd26 {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {s t:HFinset z.coords} {S T:∀ i,Finset (D i)} (a:Rep j s S) (b:Rep j t T):
  Tr j (Separate s t) (fun i=>Disjoint (S i) (T i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b)
lemma coords_nonempty:Nonempty z.coords:=by
 obtain ⟨j,K,h⟩:=exists_rep_hy z.k
 have e:Nonempty z.k.arch:=(tr_nonempty _ _ (NF.rep_arch h)).mpr
  (Eventually.of_forall fun i=>by infer_instance)
 exact ⟨ipair (Classical.choice (inferInstance:Nonempty z.L)) (Classical.choice e)⟩
theorem shutter_scoped (s):z.Scoped 0 (z.shutter s):=by
 obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,S,a⟩:=(rep_hFinset h).exists_rep s
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite (h.reidx r)).mp (inferInstance:HFinite z.coords).out)
 have l:=(h.reidx r).reidx v
 apply (sc26 z l (sh26 z l (a.reidx v))).mpr
 refine Eventually.of_forall fun i=> ?_
 letI:=ff i
 letI:=Fintype.ofFinite (D (r (v i)))
 exact Glaze.Film.mask_guard (S (v i))
theorem shutter_fix (s) (M:z.realGrid) (h: ∀i j,i∉ s→M i j=0):
   z.shutter s*M=M:=by
 obtain ⟨j,D,u⟩:=exists_rep_hy z.coords
 obtain ⟨r,S,a⟩:=(rep_hFinset u).exists_rep s
 obtain ⟨q,A,b⟩:=(rep_gridAt (α:=ℝ) (u.reidx r)).exists_rep M
 have e:=(u.reidx r).reidx q
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite e).mp (inferInstance:HFinite z.coords).out)
 have l:=e.reidx v
 have m:=(a.reidx q).reidx v
 have n:=b.reidx v
 refine ((sm26 z l ff (sh26 z l m) n).eq_iff n).mpr ?_
 have zt:Tr v.stage (∀i j,i∉ s→M i j=0) (fun k=> ∀i j,i∉ S (q (v k))→A (v k) i j=0):=by
   refine tr_all _ _ _ _ l fun x w X hx=>tr_all _ _ _ _ (l.reidx w) fun y t Y hy=> ?_
   have g:=(l.reidx w).reidx t
   exact tr_arrow _ _ _ _ (tr_not _ _ (rep_mem g ((m.reidx w).reidx t) (hx.reidx t)))
    ((se26 z g ((n.reidx w).reidx t) (hx.reidx t) hy).eq_iff (rep_std t.stage (0:ℝ)))
 filter_upwards [zt.mp h] with k hk
 letI:=ff k
 letI:=Fintype.ofFinite (D (r (q (v k))))
 apply Matrix.ext;intro i j
 rw [Film.read];split
 · rfl
 · exact (hk i j ‹_›).symm
theorem shutter_univ:z.shutter (univ _)=1:=by
 obtain ⟨j,D,u⟩:=exists_rep_hy z.coords
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite u).mp (inferInstance:HFinite z.coords).out)
 have l:=u.reidx v
 refine ((sh26 z l (rep_allS l (inferInstance:HFinite z.coords).out ff)).eq_iff (so26 z l)).mpr ?_
 refine Eventually.of_forall fun k=> ?_
 letI:=ff k
 letI:=Fintype.ofFinite (D (v k))
 apply Matrix.ext;intro i j
 simp [Film.mask,Matrix.diagonal_apply,Matrix.one_apply]
theorem shutter_idem (s):z.shutter s*z.shutter s=z.shutter s:=by
 obtain ⟨j,D,u⟩:=exists_rep_hy z.coords
 obtain ⟨r,S,a⟩:=(rep_hFinset u).exists_rep s
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite (u.reidx r)).mp (inferInstance:HFinite z.coords).out)
 have l:=(u.reidx r).reidx v
 have m:=sh26 z l (a.reidx v)
 refine ((sm26 z l ff m m).eq_iff m).mpr ?_
 refine Eventually.of_forall fun k=> ?_
 letI:=ff k
 letI:=Fintype.ofFinite (D (r (v k)))
 apply Matrix.ext;intro i j
 rw [Film.read];split
 · rfl
 · simp [Film.mask,Matrix.diagonal_apply,‹¬i∈ S (v k)›]
theorem shutter_disjoint (s t) (h:Separate s t):
   z.shutter s*z.shutter t=0∧z.shutter (s∪t)=z.shutter s+z.shutter t:=by
 obtain ⟨j,D,u⟩:=exists_rep_hy z.coords
 obtain ⟨r,S,a⟩:=(rep_hFinset u).exists_rep s
 obtain ⟨q,T,b⟩:=(rep_hFinset (u.reidx r)).exists_rep t
 have e:=(u.reidx r).reidx q
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite e).mp (inferInstance:HFinite z.coords).out)
 have l:=e.reidx v
 have m:=(a.reidx q).reidx v
 have n:=b.reidx v
 have hd:=(sd26 z l m n).mp h
 have x:=sh26 z l m
 have y:=sh26 z l n
 constructor
 · refine ((sm26 z l ff x y).eq_iff (sz26 z l)).mpr ?_
   filter_upwards [hd] with k hk
   letI:=ff k
   letI:=Fintype.ofFinite (D (r (q (v k))))
   apply Matrix.ext;intro i j
   rw [Film.read];split
   · simp [Film.mask,Matrix.diagonal_apply,Finset.disjoint_left.mp hk ‹i∈ S (q (v k))›]
   · rfl
 · refine ((sh26 z l (rep_binary (fun _ a b=>a∪b) l m n)).eq_iff (sa26 z l x y)).mpr ?_
   filter_upwards [hd] with k hk
   apply Matrix.ext;intro i j
   by_cases f:i∈ S (q (v k))
   · simp [Film.mask,Matrix.diagonal_apply,f,Finset.disjoint_left.mp hk f]
   · simp [Film.mask,Matrix.diagonal_apply,f]
theorem shutter_exchange (s t:HFinset z.coords) (h:card s=card t):
  ∃F G,z.Scoped 0 F∧z.Scoped 0 G∧z.shutter s= F*(z.shutter t*G):=by
 obtain ⟨j,D,u⟩:=exists_rep_hy z.coords
 obtain ⟨r,S,a⟩:=(rep_hFinset u).exists_rep s
 obtain ⟨q,T,b⟩:=(rep_hFinset (u.reidx r)).exists_rep t
 have e:=(u.reidx r).reidx q
 obtain ⟨v,_,ff⟩:=reindex_of_eventually ((rep_finite e).mp (inferInstance:HFinite z.coords).out)
 have l:=e.reidx v
 have m:=(a.reidx q).reidx v
 have n:=b.reidx v
 obtain ⟨w,_,hw⟩:=reindex_of_eventually (((rep_card l m).eq_iff (rep_card l n)).mp h)
 have g:=l.reidx w
 let E:=fun k=>D (r (q (v (w k))))
 have ft:∀ k,Finite (E k):=fun k=>ff (w k)
 letI ft':∀ k,Fintype (E k):=fun k=> @Fintype.ofFinite (E k) (ft k)
 have ex (k):∃ F G:Matrix (E k) (E k) ℝ,Guard 0 F∧Guard 0 G∧
   Film.mask (S (q (v (w k))))= F*(Film.mask (T (v (w k)))*G):=
  Glaze.Film.exchange _ _ (hw k)
 choose A B ha hb he using ex
 obtain ⟨F,p⟩:=(rep_gridAt (α:=ℝ) g).exists_represented A
 obtain ⟨G,o⟩:=(rep_gridAt (α:=ℝ) g).exists_represented B
 refine ⟨F,G,(sc26 z g p).mpr (Eventually.of_forall ha),(sc26 z g o).mpr (Eventually.of_forall hb),?_⟩
 exact ((sh26 z g (m.reidx w)).eq_iff
  (sm26 z g ft p (sm26 z g ft (sh26 z g (n.reidx w)) o))).mpr (Eventually.of_forall he)
end Square.Params
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
structure Input where
 ready:Oracle.Ready
 f:Hy Frame
 G:Scale
 A:(fixed ℝ)
 age:1≤A∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 A ((Lift.map (fun w0=>(↑(Inv.Scale.J (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) f)))
 width:Oracle.width≤(Lift.map (fun w0=>(↑(Inv.Scale.M (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) f)
 L_mod:(OAI.NumberTheory.RankCircuits.Growth.Grow G.v ((Lift.map (fun w0=>Inv.Scale.L (Inv.Palette.s (FQ.Frame.toPalette w0))) f)) 1)
 g_large:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v 1 ((Lift.map (fun w0=>(↑(Inv.Scale.G (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) f)))
 marks_light:G.Light (I:=(Prog.readType (Σ _:Unit,Frame) (fun ρ=>Frame.Label ρ.2) (Prog.push Unit (fun _=>Frame) (fixed Frame) Prog.empty f)))
  (Prog.read (Σ _:Unit,Frame) (fun ρ=>Finset (Frame.Label ρ.2))
   (fun ρ=>Frame.labels ρ.2) (Prog.push Unit (fun _=>Frame) (fixed Frame) Prog.empty f) (HFinset (Prog.readType (Σ _:Unit,Frame) (fun ρ=>Frame.Label ρ.2) (Prog.push Unit (fun _=>Frame) (fixed Frame) Prog.empty f))) (by
    obtain ⟨j,a,h⟩:=exists_rep_hy f
    have e:=models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty f
     (fun _=>()) a (models_empty (j:=j)) h
    exact Prog.fits _ _ _ _ _ _ e
     (rep_hFinset (rep_readType _ (fun ρ=>Frame.Label ρ.2) _ _ e))))
 places_test:Testable (Prog.readType (Σ _:Unit,Frame) (fun ρ=>Gems.Clock.V (Inv.Palette.K (FQ.Frame.toPalette ρ.2))) (Prog.push Unit (fun ρ=>FQ.Frame) (fixed Frame) Prog.empty f))
namespace Input
variable (z:Input)
set_option synthInstance.maxSize 2048 in
def g:Hy Grid:=(Lift.map (fun f=>f.g) z.f)
set_option synthInstance.maxSize 2048 in
def loc:NSA.Obj.{0}:=(Prog.readType (Σ _:Unit,Frame) (fun ρ=>Gems.Clock.V (Inv.Palette.K (FQ.Frame.toPalette ρ.2))) (Prog.push Unit (fun ρ=>FQ.Frame) (fixed Frame) Prog.empty z.2))
set_option synthInstance.maxSize 2048 in
def P:NSA.Obj.{0}:=(Prog.readType (Σ _:Unit,Frame) (fun ρ=>FQ.Frame.Label ρ.2) (Prog.push Unit (fun ρ=>FQ.Frame) (fixed Frame) Prog.empty z.2))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
def marks:HFinset z.P:=
 (Prog.read (Σ _:Unit,Frame) (fun ρ=>Finset (Frame.Label ρ.2))
  (fun ρ=>Frame.labels ρ.2) (Prog.push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f) (HFinset (Prog.readType (Σ _:Unit,Frame) (fun ρ=>Frame.Label ρ.2) (Prog.push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f))) (by
   obtain ⟨j,a,h⟩:=exists_rep_hy z.f
   have e:=models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f
    (fun _=>()) a (models_empty (j:=j)) h
   exact Prog.fits _ _ _ _ _ _ e
    (rep_hFinset (rep_readType _ (fun ρ=>Frame.Label ρ.2) _ _ e))))
set_option synthInstance.maxSize 2048 in
def Ω:NSA.Obj.{0}:=(Prog.readType (Σ _:Unit,Frame) (fun ρ=>Inv.Roll.Ω (Inv.Palette.roll (FQ.Frame.toPalette ρ.2))) (Prog.push Unit (fun ρ=>FQ.Frame) (fixed Frame) Prog.empty z.2))
set_option synthInstance.maxSize 2048 in
def J:(fixed ℝ):=(Lift.map (fun w0=>(↑(Inv.Scale.J (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) z.2)
set_option synthInstance.maxSize 2048 in
def l:(fixed ℝ):=(Lift.map (fun w0=>(↑(Inv.Scale.l (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) z.2)
set_option synthInstance.maxSize 2048 in
def Gbig:(fixed ℝ):=(Lift.map (fun w0=>(↑(Inv.Scale.G (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) z.2)
set_option synthInstance.maxSize 2048 in
def M:(fixed ℝ):=(Lift.map (fun w0=>(↑(Inv.Scale.M (Inv.Palette.s (FQ.Frame.toPalette w0))):ℝ)) z.2)
set_option synthInstance.maxSize 2048 in
def B:(fixed ℝ):=(Lift.map (fun w0=>Inv.Scale.B (Inv.Palette.s (FQ.Frame.toPalette w0))) z.2)
set_option synthInstance.maxSize 2048 in
def L:(fixed ℝ):=(Lift.map (fun w0=>Inv.Scale.L (Inv.Palette.s (FQ.Frame.toPalette w0))) z.2)
set_option synthInstance.maxSize 2048 in
def D:(fixed ℝ):=(Lift.map (fun w0=>FQ.Frame.depth w0) z.2)
set_option synthInstance.maxSize 2048 in
def d:(fixed ℝ):=(Lift.map (fun w0=>Inv.Scale.disc (Inv.Palette.s (FQ.Frame.toPalette w0))) z.2)
set_option synthInstance.maxSize 2048 in
instance:Testable z.loc:=z.places_test
set_option synthInstance.maxSize 2048 in
instance:z.G.Light z.marks:=z.marks_light
set_option synthInstance.maxSize 2048 in
theorem age_size:1≤z.A∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 z.A z.J):=z.age
theorem j_size:
  ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 z.J))∧0≤z.J∧z.J≤z.l∧z.l≤z.L∧z.G.Mod z.L:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 have r:=Lift.rep_map (fun t:Frame=>(t.s.J:ℝ)) h
 have u:=Lift.rep_map (fun t:Frame=>(t.s.l:ℝ)) h
 have a:Grow 2 1 z.A:=
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   (by rw [abs_one];exact z.age.1.trans (le_abs_self _))
 refine ⟨OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much a z.age_size.2,
  (ple (pz j) r).mpr (Filter.Eventually.of_forall fun i=>Nat.cast_nonneg _),
  (ple r u).mpr (Filter.Eventually.of_forall fun i=>Nat.cast_le.mpr (f i).s.J_le),
  (ple u (Lift.rep_map (fun t:Frame=>t.s.L) h)).mpr ?_,z.L_mod⟩
 apply Filter.Eventually.of_forall
 intro i
 apply le_trans _ (f i).s.l_le
 rw [←Nat.cast_pow]
 exact Nat.cast_le.mpr (Nat.le_self_pow (by decide) _)
theorem g_size:
  0≤z.Gbig∧((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much z.G.v 1 z.Gbig))∧z.Gbig≤z.M:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 have r:=Lift.rep_map (fun t:Frame=>(t.s.G:ℝ)) h
 refine ⟨(ple (pz j) r).mpr (Filter.Eventually.of_forall fun i=>Nat.cast_nonneg _),
  z.g_large,(ple r (Lift.rep_map (fun t:Frame=>(t.s.M:ℝ)) h)).mpr ?_⟩
 apply Filter.Eventually.of_forall
 intro i
 apply le_trans _ (f i).s.G_le
 rw [←Nat.cast_pow]
 exact Nat.cast_le.mpr (Nat.le_self_pow (by decide) _)
theorem d_size:
  1≤z.B∧0≤z.D∧z.D≤z.B∧z.B≤z.l:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 have b:=Lift.rep_map (fun t:Frame=>t.s.B) h
 have d:=Lift.rep_map Frame.depth h
 have l:=Lift.rep_map (fun t:Frame=>(t.s.l:ℝ)) h
 exact ⟨(ple (po j) b).mpr (Filter.Eventually.of_forall fun i=>(f i).s.B_ge),
  (ple (pz j) d).mpr (Filter.Eventually.of_forall fun i=>(f i).depth_nn),
  (ple d b).mpr (Filter.Eventually.of_forall fun i=>(f i).depth_le),
  (ple b l).mpr (Filter.Eventually.of_forall fun i=>(f i).s.B_le)⟩
set_option synthInstance.maxSize 2048 in
theorem d_eq:z.d=z.l⁻¹:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 exact ((Lift.rep_map (fun t:Frame=>t.s.disc) h).eq_iff
  (pii (Lift.rep_map (fun t:Frame=>(t.s.l:ℝ)) h))).mpr
   (Filter.Eventually.of_forall fun _=>rfl)
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
variable (z:Input)
set_option synthInstance.maxSize 2048 in
def shapes:NSA.Obj.{1}:=(Prog.readType _ (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2))
set_option synthInstance.maxSize 2048 in
def vol (a:z.shapes):(fixed ℝ):=(Prog.read _ (fun q=>ℝ) (fun q=>Shape.vol q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a) (fixed ℝ) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a _ (zt (zv b)) (fun c _ d=>zb (zf (zp (zv (zi b c)) d) (zs ℝ)))))))
set_option synthInstance.maxSize 2048 in
def Active (a:z.shapes):Prop:=z.G.Mod (z.vol a)
abbrev Reg:={a:z.shapes // z.Active a}
def Map (a b:z.Reg):NSA.Obj.{0}:=
 (Prog.readType _ (fun q=>Shape.Hom q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1))
def sz (a:z.Reg):=z.vol a
open ShelfModel Filter
private theorem sh51 {j:Stage} {f:Sample→Frame} (h:Rep j z.f f):
 Rep j z.shapes (fun i=>Shape (gridAt (f i))):=zt (zv h)
private theorem vo51 {j:Stage} {f:Sample→Frame} (h:Rep j z.f f)
 {a:z.shapes} {A:∀ i,Shape (gridAt (f i))} (v:Rep j a A):
 Rep j (z.vol a) (fun i=>(A i).vol):=zr (zp (zv h) v)
theorem sz_mod (a:z.Reg):0≤z.sz a∧z.G.Mod (z.sz a):=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 obtain ⟨r,A,e⟩:=(z.sh51 h).exists_rep a.val
 exact ⟨(ple (pz _) (z.vo51 (zi h r) e)).mpr
  (Eventually.of_forall fun i=>Shape.vol_nonneg (A i)),a.property⟩
section
variable (a b:z.Reg)
set_option synthInstance.maxSize 2048 in
instance:Zero (z.Map a b):=⟨(Prog.read _ (fun q=>Shape.Hom q.1.2 q.2) (fun q=>0) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) (Input.Map z a b) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a.1 _ (zt (zv c)) (fun d _ e=>zd b.1 _ (zt (zv (zi c d))) (fun i _ j=>zb (zf (zp (zp (zv (zi (zi c d) i)) (zi e i)) j) (zt (zp (zp (zv (zi (zi c d) i)) (zi e i)) j)))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Add (z.Map a b):=⟨fun x y=>(Prog.read _ (fun q=>Shape.Hom q.1.1.1.2 q.1.1.2) (fun q=>q.1.2+q.2) (zu (fun q=>Shape.Hom q.1.1.2 q.1.2) (zu (fun q=>Shape.Hom q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) x) y) (Input.Map z a b) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a.1 _ (zt (zv c)) (fun d _ e=>zd b.1 _ (zt (zv (zi c d))) (fun i _ j=>zd x _ (zt (zp (zp (zv (zi (zi c d) i)) (zi e i)) j)) (fun k _ l=>zd y _ (zt (zp (zp (zv (zi (zi (zi c d) i) k)) (zi (zi e i) k)) (zi j k))) (fun m _ n=>zb (zf (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) i) k) m)) (zi (zi (zi e i) k) m)) (zi (zi j k) m)) (zi l m)) n) (zt (zp (zp (zv (zi (zi (zi (zi c d) i) k) m)) (zi (zi (zi e i) k) m)) (zi (zi j k) m))))))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Neg (z.Map a b):=⟨fun x=>(Prog.read _ (fun q=>Shape.Hom q.1.1.2 q.1.2) (fun q=> -q.2) (zu (fun q=>Shape.Hom q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) x) (Input.Map z a b) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a.1 _ (zt (zv c)) (fun d _ e=>zd b.1 _ (zt (zv (zi c d))) (fun i _ j=>zd x _ (zt (zp (zp (zv (zi (zi c d) i)) (zi e i)) j)) (fun k _ l=>zb (zf (zp (zp (zp (zv (zi (zi (zi c d) i) k)) (zi (zi e i) k)) (zi j k)) l) (zt (zp (zp (zv (zi (zi (zi c d) i) k)) (zi (zi e i) k)) (zi j k)))))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Sub (z.Map a b):=⟨fun x y=>(Prog.read _ (fun q=>Shape.Hom q.1.1.1.2 q.1.1.2) (fun q=>q.1.2-q.2) (zu (fun q=>Shape.Hom q.1.1.2 q.1.2) (zu (fun q=>Shape.Hom q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) x) y) (Input.Map z a b) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a.1 _ (zt (zv c)) (fun d _ e=>zd b.1 _ (zt (zv (zi c d))) (fun i _ j=>zd x _ (zt (zp (zp (zv (zi (zi c d) i)) (zi e i)) j)) (fun k _ l=>zd y _ (zt (zp (zp (zv (zi (zi (zi c d) i) k)) (zi (zi e i) k)) (zi j k))) (fun m _ n=>zb (zf (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) i) k) m)) (zi (zi (zi e i) k) m)) (zi (zi j k) m)) (zi l m)) n) (zt (zp (zp (zv (zi (zi (zi (zi c d) i) k) m)) (zi (zi (zi e i) k) m)) (zi (zi j k) m))))))))))))⟩
set_option maxHeartbeats 1500000 in
private theorem ar51 (x y t:z.Map a b):
 x-y=x+ -y∧0+x=x∧x+0=x∧x+y+t=x+(y+t)∧x+y=y+x∧ -x+x=0:=by
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 obtain ⟨r,A,u⟩:=(z.sh51 h).exists_rep a.1
 obtain ⟨s,B,v⟩:=(z.sh51 (zi h r)).exists_rep b.1
 have E:Prog.Models s.stage
   (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1)
   (fun i=>⟨⟨⟨(),f (r (s i))⟩,A (s i)⟩,B i⟩):=zp (zp (zv (zi (zi h r) s)) (zi u s)) v
 have m:Rep s.stage (z.Map a b) (fun i=>Shape.Hom (A (s i)) (B i)):=zt E
 obtain ⟨c,X,hx⟩:=m.exists_rep x
 obtain ⟨d,Y,hy⟩:=(zi m c).exists_rep y
 obtain ⟨e,T,ht⟩:=(zi (zi m c) d).exists_rep t
 have p:=((E.reidx c).reidx d).reidx e
 let H:=fun i=>Shape.Hom (A (s (c (d (e i))))) (B (c (d (e i))))
 have o:Rep e.stage (0:z.Map a b) (fun i=>(0:H i)):=zr p
 have plus {x y:z.Map a b} {X Y:∀ i,H i} (hx:Rep e.stage x X) (hy:Rep e.stage y Y):
   Rep e.stage (x+y) (fun i=>X i+Y i):=zr (zp (zp p hx) hy)
 have u:=zi (zi hx d) e
 have v:=zi hy e
 have n:Rep e.stage (-x) (fun i=> -X (d (e i))):=zr (zp p u)
 have l:Rep e.stage (-y) (fun i=> -Y (e i)):=zr (zp p v)
 have sub:Rep e.stage (x-y) (fun i=>X (d (e i))-Y (e i)):=zr (zp (zp p u) v)
 exact ⟨(sub.eq_iff (plus u l)).mpr (Eventually.of_forall fun i=>sub_eq_add_neg _ _),
  ((plus o u).eq_iff u).mpr (Eventually.of_forall fun i=>zero_add _),
  ((plus u o).eq_iff u).mpr (Eventually.of_forall fun i=>add_zero _),
  ((plus (plus u v) ht).eq_iff (plus u (plus v ht))).mpr (Eventually.of_forall fun i=>add_assoc _ _ _),
  ((plus u v).eq_iff (plus v u)).mpr (Eventually.of_forall fun i=>add_comm _ _),
  ((plus n u).eq_iff o).mpr (Eventually.of_forall fun i=>neg_add_cancel _)⟩
instance:AddCommGroup (z.Map a b):={
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 sub_eq_add_neg:=fun x y=>(z.ar51 a b x y y).1
 zero_add:=fun x=>(z.ar51 a b x x x).2.1
,add_zero:=fun x=>(z.ar51 a b x x x).2.2.1
,add_assoc:=fun x y t=>(z.ar51 a b x y t).2.2.2.1
,add_comm:=fun x y=>(z.ar51 a b x y y).2.2.2.2.1
 neg_add_cancel:=fun x=>(z.ar51 a b x x x).2.2.2.2.2 }
end
def empty:z.Reg:=by
 let t:z.shapes:=(Prog.read _ (fun q=>Shape (gridAt q.2)) (fun q=>Shape.empty (gridAt q.2)) (zu (fun q=>Frame) ze z.2) (Input.shapes z) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zb (zf (zv b) (zt (zv b)))))))
 refine ⟨t,?_⟩
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 have r:Rep j t (fun i=>Shape.empty (gridAt (f i))):=zr (zv h)
 unfold Active
 rw [((z.vo51 h r).eq_iff (pz j)).mpr (Eventually.of_forall fun i=>Shape.vol_empty)]
 exact z.G.mod_zero
set_option synthInstance.maxSize 2048 in
def pairShape (a b:z.shapes):z.shapes:=(Prog.read _ (fun q=>Shape (gridAt q.1.1.2)) (fun q=>Shape.prod q.1.2 q.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a) b) (Input.shapes z) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a _ (zt (zv c)) (fun d _ e=>zd b _ (zt (zv (zi c d))) (fun i _ j=>zb (zf (zp (zp (zv (zi (zi c d) i)) (zi e i)) j) (zt (zv (zi (zi c d) i))))))))))
def pair (a b:z.Reg):z.Reg:=by
 refine ⟨z.pairShape a.val b.val,?_⟩
 obtain ⟨j,f,h⟩:=exists_rep_hy z.f
 obtain ⟨r,A,u⟩:=(z.sh51 h).exists_rep a.1
 obtain ⟨s,B,v⟩:=(z.sh51 (zi h r)).exists_rep b.1
 have g:=zi (zi h r) s
 have p:Rep s.stage (z.pairShape a.1 b.1) (fun i=>(A (s i)).prod (B i)):=zr (zp (zp (zv g) (zi u s)) v)
 unfold Active
 rw [((z.vo51 g p).eq_iff (pa (z.vo51 g (zi u s)) (z.vo51 g v))).mpr
  (Eventually.of_forall fun i=>Shape.vol_prod _ _)]
 exact Scale.Mod.add a.property b.property
open Classical in
def focus (a:z.shapes):z.Reg:=
 if h:z.Active a then ⟨a,h⟩ else z.empty
theorem focus_base {a} (h:z.Active a):(z.focus a).val=a:=by simp [focus,h]
variable {I:NSA.Obj.{0}}
def pi₀ (w:(Arr I z.shapes)):z.shapes:=by
 classical
 exact (Prog.read _ (fun q=>Shape (gridAt q.1.1.2)) (fun q=>if _:Finite q.1.2 then Shape.pi q.2 else Shape.empty (gridAt q.1.1.2)) (zu (fun q=>q.2→Shape (gridAt q.1.2)) (zu (fun q=>Type) (zu (fun q=>Frame) ze z.2) I) w) (Input.shapes z) (zc (fun _=>zx I _ (zs Type) (fun _ b=>zx z.2 _ (zs Frame) (fun _ c=>zd w _ (zt (zp (zv b) (zt (zv c)))) (fun d _ e=>zb (zf (zp (zp (zv (zi c d)) (zi b d)) e) (zt (zv (zi c d))))))))))
open Transfer.Prog HMeasure
theorem legal_map:Legal z.Map:=by
 apply legal_fun
 intro p a ha
 apply plot_fun
 intro q r b hb
 unfold Map
 apply plot_readType
 apply plot_push
 · apply plot_push
   · exact legal_all _ _
   · exact ha.reindex r
 · exact hb
theorem legal_vol:Legal z.vol:=by
 apply legal_fun
 intro p a ha
 unfold vol
 apply plot_read
 apply plot_push
 · exact legal_all _ _
 · exact ha
theorem legal_sz:Legal z.sz:=by
 apply legal_fun
 intro p a ha
 exact z.legal_vol.map (show Plot fun i=>(a i).val from ha)
def skeleton (w:I→z.Reg):(Arr I z.shapes):=
 opack fun i=>(w i).val
@[simp] theorem skeleton_apply [Testable I] (w:I→z.Reg) (hw:Legal w) (i):
 z.skeleton w i=(w i).val:=opack_apply (by
  apply legal_fun
  intro p x hx
  exact hw.map hx) _
set_option maxHeartbeats 1500000 in
theorem pi_active [sm:z.G.Small I] (w:(Arr I z.shapes))
   (h: ∀i,z.Active (w i)):z.Active (z.pi₀ w):=by
 classical
 have fin:=sm.finite
 have l:=Scale.sum_approx (G:=z.G) (g:=fun i=>z.vol (w i))
  (f:=fun i=>z.G.res (z.vol (w i)))
  (legal_fun fun _ _ h=>z.legal_vol.map ((legal_ieval_const w).map h))
  (fun i=>Scale.res_approx (h i))
 have e:hsum (fun i=>z.vol (w i))=z.vol (z.pi₀ w):=by
  obtain ⟨j,f,X,hf,hi⟩:=pair_rep_hy z.f I
  obtain ⟨r,W,hw⟩:=(rep_arr hi (z.sh51 hf)).exists_rep w
  obtain ⟨s,_,k⟩:=reindex_of_eventually ((rep_finite (zi hi r)).mp fin.out)
  have v:=zi (zi hi r) s
  have g:=zi (zi hf r) s
  have a:=zi hw s
  have b:=rep_heval v (rep_count v (HFinset.rep_allS v fin.out k))
   (fun i=>z.vol (w i)) (fun i x=>(W (s i) x).vol)
   (fun _ t _ h=>z.vo51 (zi g t) (rep_ieval (zi v t) (z.sh51 (zi g t)) (zi a t) h))
  have u:Rep s.stage (z.pi₀ w) (fun i=>if _:Finite (X (r (s i))) then
    Shape.pi (W (s i)) else Shape.empty (gridAt (f (r (s i))))):=zr (zp (zp (zv g) v) a)
  apply (b.eq_iff (z.vo51 g u)).mpr
  apply Eventually.of_forall
  intro i
  letI:=k i
  letI:=Fintype.ofFinite (X (r (s i)))
  simp only [FMeasure.eval_count,dif_pos (k i),Shape.vol_pi,finsum_eq_sum_of_fintype]
 unfold Active
 rw [←e]
 have t:=Scale.Mod.add (Scale.Tiny.mod (G:=z.G) l)
  (Scale.R.mod (Scale.sum fun i=>z.G.res (z.vol (w i))))
 rwa [sub_add_cancel] at t
def many (w:I→z.Reg):z.Reg:=
 z.focus (z.pi₀ (z.skeleton w))
theorem many_base [z.G.Small I] (w:I→z.Reg) (hw:Legal w:=by solve_by_elim [legal_auto]):
  (z.many w).val=z.pi₀ (z.skeleton w):=by
 apply z.focus_base (z.pi_active _ fun i=> ?_)
 have:=Scale.Small.testable z.G I
 rw [skeleton_apply _ _ hw]
 exact (w i).property
theorem legal_many:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @many z I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R r a _
 apply plot_fun
 intro P s w hw
 let I:=fun i:P=>X (r (s i))
 have l:Plot I:=(h.reindex r).reindex s
 letI m:∀ i,z.G.Small (I i):=fun i=>a (s i)
 letI:∀ i,Testable (I i):=fun i=>Scale.Small.testable z.G (I i)
 change Plot fun i=>(z.many (w i)).val
 rw [funext fun i=>z.many_base _ (hw.legal i)]
 have v:Plot (fun i=>z.skeleton (w i)):=plot_opack l (legal_auto z.shapes P)
  (plot_fun fun _ t _ h=>(hw.reindex t).app h)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) l) v)
theorem legal_pair:Legal z.pair:=
 by
  apply legal_fun
  intro Q a ha
  apply plot_fun
  intro P r b hb
  change Plot fun i=>z.pairShape (a (r i)).val (b i).val
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
theorem legal_add:
  Legal (fun a b (f g:z.Map a b)=>f+g):=
 legal_fun fun _ a ha=>plot_fun fun _ r b hb=>plot_fun fun _ s _ hx=>plot_fun fun P t _ hy=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r (s (t i)))).val from (((ha.reindex r).reindex s).reindex t))) (show Plot fun i:P=>(b (s (t i))).val from ((hb.reindex s).reindex t))) (hx.reindex t)) hy)
theorem legal_zero:
  Legal (fun a b=>(0:z.Map a b)):=
 legal_fun fun _ a ha=>plot_fun fun P r b hb=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
theorem legal_sub:
  Legal (fun a b (f g:z.Map a b)=>f-g):=
 legal_fun fun _ a ha=>plot_fun fun _ r b hb=>plot_fun fun _ s _ hx=>plot_fun fun P t _ hy=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r (s (t i)))).val from (((ha.reindex r).reindex s).reindex t))) (show Plot fun i:P=>(b (s (t i))).val from ((hb.reindex s).reindex t))) (hx.reindex t)) hy)
theorem legal_neg:
  Legal (fun a b (f:z.Map a b)=> -f):=
 legal_fun fun _ a ha=>plot_fun fun _ r b hb=>plot_fun fun P s _ hx=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r (s i))).val from ((ha.reindex r).reindex s))) (show Plot fun i:P=>(b (s i)).val from (hb.reindex s))) hx)
set_option synthInstance.maxSize 2048 in
def reg (w:(Arr I z.shapes)) (h: ∀i,z.Active (w i)) (i:I):
 z.Reg:=⟨w i,h i⟩
theorem unpack [Testable I] {w:I→z.Reg} (hw:Legal w):
   ∃W h,w=z.reg W h:=by
 refine ⟨z.skeleton w,fun i=> ?_,?_⟩
 · rw [skeleton_apply _ _ hw];exact (w i).property
 · exact funext fun i=>Subtype.ext (z.skeleton_apply _ hw i).symm
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable (R W:Type) [Finite R] [Finite W]
def Problem.repeatOn (A:Problem ι):Problem ι where
 X:=R×W×A.X
 Y:=R×A.Y
 Z:=R×W×A.Z
 sx x:=A.sx x.2.2
 sy y:=A.sy y.2
 sz z:=A.sz z.2.2
 edge x y z:=x.1=z.1∧y.1=z.1∧x.2.1=z.2.1∧A.edge x.2.2 y.2 z.2.2
lemma Problem.Range.repeatOn {a b:ℝ} (h:A.Range a b):
  (A.repeatOn R W).Range a b:=
 fun _ _ _ he=>h _ _ _ he.2.2.2
def Grouping.repeatOn (G:Grouping A):Grouping (A.repeatOn R W) where
 X:=R×W×G.X
 Y:=R×G.Y
 Z:=R×W×G.Z
 gx x:=(x.1,x.2.1,G.gx x.2.2)
 gy y:=(y.1,G.gy y.2)
 gz z:=(z.1,z.2.1,G.gz z.2.2)
 E x y z:=x.1=z.1∧y.1=z.1∧x.2.1=z.2.1∧G.E x.2.2 y.2 z.2.2
lemma Grouping.Valid.repeatOn {G:Grouping A} (h:G.Valid):
  (G.repeatOn R W).Valid:=
 fun _ _ _=>and_congr_right' (and_congr_right' (and_congr_right' (h _ _ _)))
lemma finsum_copied {X Y:Type} [Finite X] [Finite Y] (f:Y→ℝ):
  (∑ᶠ p:X×Y,f p.2)=Nat.card X* ∑ᶠ y,f y:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Nat.card_eq_fintype_card]
namespace Hop
theorem Activates.repeatOn {M claim:ℝ} (count:Nat.card W≤M)
   (h:Activates A M claim):
   Activates (A.repeatOn R W) 1 (Nat.card R*Nat.card W*claim):=by
 obtain ⟨C,g,h⟩:=h
 let D:Cert (A.repeatOn R W):=
   { q:=C.q,δ:=C.δ,I:=R×W×C.I
     x:=fun i=>(i.1,i.2.1,C.x i.2.2)
     y:=fun i=>(i.1,C.y i.2.2)
     z:=fun i=>(i.1,i.2.1,C.z i.2.2)
     K:=fun i=>C.K i.2.2 }
 refine ⟨D,⟨g.δ_pos,g.δ_le,g.q_le,g.range.repeatOn R W,
   fun _=>⟨rfl,rfl,rfl,g.match_edge _⟩,?_,fun _=>g.subset _,fun _=>g.mix _,?_⟩,?_⟩
 · rintro i j y ⟨e,f,e',m⟩
   obtain ⟨r,t⟩:=g.diagonal _ _ _ m
   exact ⟨Prod.ext e (Prod.ext e' r),Prod.ext (e.trans f.symm) t⟩
 · intro y
   let e:W×{i // C.y i=y.2}≃{i // D.y i=y}:={
     toFun w:=⟨(y.1,w.1,w.2.1),Prod.ext rfl w.2.2⟩
     invFun i:=(i.1.2.1,⟨i.1.2.2,congrArg Prod.snd i.2⟩)
     left_inv _:=rfl
     right_inv i:=Subtype.ext (Prod.ext (congrArg (Prod.fst (β:=A.Y)) i.2.symm) rfl)
   }
   erw [one_mul, ←finsum_comp_equiv e,
     finsum_copied (X:=W) (fun i:{i // C.y i=y.2}=>(C.K i.1).mass)]
   exact (mul_le_mul_of_nonneg_right count
     (finsum_nonneg (fun _=>MeasureTheory.measureReal_nonneg))).trans (g.load _)
 · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
   dsimp [Cert.claim,D]
   rw [finsum_copied (fun i:W×C.I=>(C.K i.2).mass),
     finsum_copied (fun i=>(C.K i).mass)]
   exact le_of_eq (by ring)
end Hop
namespace ACT
variable {G:Grouping A} {s:Spec ι} {M:ℝ}
def Block.repeatOn (B:Block G) (a:R):Block (G.repeatOn R W) where
 I:=B.I
 R:=B.R
 J:=W×B.J
 x i j:=(a,j.1,B.x i j.2)
 y r i:=(a,B.y r i)
 z r j:=(a,j.1,B.z r j.2)
 C j:=B.C j.2
 t:=B.t
 D:=B.D
 w:=B.w
 Rx:=B.Rx
 Ry:=B.Ry
 χ:=B.χ
 fx i j:=B.fx i j.2
 fy:=B.fy
 fz r j:=B.fz r j.2
lemma Block.Valid.repeatOn {B:Block G} (count:Nat.card W≤M)
   (g:B.Valid s M) (a:R):
   (B.repeatOn R W a).Valid s 1:=by
 refine ⟨fun _ _ _=>⟨rfl,rfl,rfl,g.match_edge ..⟩,g.t_pos,g.t_le,g.w_pos,
   fun _=>g.C_none _,g.D_none,g.w_none,g.Rx_pos,g.Ry_pos,fun _=>g.radius_x _,
   g.radius_y,g.χ_y,g.vert_y,?_,?_,?_,?_,?_,
   fun _ _=>g.fx_cont ..,g.fy_cont,fun _ _=>g.fz_cont ..,
   fun i r j=>g.score_eq i r j.2⟩
 · intro i j p hp
   obtain ⟨x,e,h⟩:=g.cover_x i j.2 p hp
   exact ⟨(a,j.1,x),Prod.ext rfl (Prod.ext rfl e),h⟩
 · intro r i p hp
   obtain ⟨y,e,h⟩:=g.cover_y r i p hp
   exact ⟨(a,y),Prod.ext rfl e,h⟩
 · intro r j p hp
   obtain ⟨z,e,h⟩:=g.cover_z r j.2 p hp
   exact ⟨(a,j.1,z),Prod.ext rfl (Prod.ext rfl e),h⟩
 · dsimp [Block.repeatOn]
   rw [Nat.card_prod,Nat.cast_mul,mul_comm (Nat.card W:ℝ),mul_one,←mul_assoc]
   exact (mul_le_mul_of_nonneg_left count (by positivity)).trans g.cols
 · exact fun ⟨j⟩=>g.rows ⟨j.2⟩
lemma Block.claim_repeatOn (B:Block G) (a:R):
  (B.repeatOn R W a).claim=Nat.card W*B.claim:=by
 simp [claim,repeatOn,Nat.card_prod]
 ring
theorem Activates.repeatOn {claim:ℝ} (count:Nat.card W≤M)
   (h:Activates A M claim):
   Activates (A.repeatOn R W) 1 (Nat.card R*Nat.card W*claim):=by
 obtain ⟨C,g,h⟩:=h
 let D:Cert (A.repeatOn R W):=
   { G:=C.G.repeatOn R W
     s:=C.s,Key:=R×C.Key
     B:=fun k=>(C.B k.2).repeatOn R W k.1 }
 refine ⟨D,⟨g.range.repeatOn R W,g.spec,g.grouping.repeatOn R W,
   fun k=>(g.block _).repeatOn R W count k.1,?_,?_⟩,?_⟩
 · intro a b c i j r i' r' j' he
   exact g.chi a.2 b.2 c.2 i j.2 r i' r' j'.2 he.2.2.2
 · intro a b c i j r i' r' j' he p hp q hq hsum hle
   obtain ⟨ha,hb,hi,hr,hj⟩:=g.select a.2 b.2 c.2 i j.2 r i' r' j'.2
     he.2.2.2 p hp q hq hsum hle
   have:a=c:=Prod.ext he.1 ha
   subst a
   exact ⟨rfl,Prod.ext he.2.1 hb,hi,hr,
     heq_of_eq (Prod.ext he.2.2.1 (eq_of_heq hj))⟩
 · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
   dsimp [Cert.claim,D]
   simp_rw [Block.claim_repeatOn]
   rw [←mul_finsum,finsum_copied (fun k=>(C.B k).claim)]
   exact le_of_eq (by ring)
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square HX
open Igneous Igneous.Freeze
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
set_option synthInstance.maxSize 2048 in
def Across (f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)) (a:X.Aut) (b:Y.Aut):Prop:=
 f.comp a.hom=b.hom.comp f
namespace Across
variable {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {a a' :X.Aut} {b b' :Y.Aut}
set_option synthInstance.maxSize 2048 in
lemma eq (h:Across f a b):f.comp a.hom=b.hom.comp f:=h
set_option synthInstance.maxSize 2048 in
lemma apply (h:Across f a b) {s} (x:X.El s):f (a x)=b (f x):=by
 rw [←Hom.comp_apply,h.eq,Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
lemma of_apply (h: ∀x:X.El ⊤,f (a x)=b (f x)):Across f a b:=by
 unfold Across;apply Hom.ext;intro x
 rw [Hom.comp_apply,Hom.comp_apply];exact h x
set_option synthInstance.maxSize 2048 in
lemma one (f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):Across f 1 1:=of_apply (by simp)
set_option synthInstance.maxSize 2048 in
lemma mul (h:Across f a b) (h' :Across f a' b'):Across f (a*a') (b*b'):=
 of_apply (by intro;rw [Obj.Iso.mul_apply,h.apply,h'.apply,Obj.Iso.mul_apply])
set_option synthInstance.maxSize 2048 in
lemma inv (h:Across f a b):Across f a⁻¹ b⁻¹:=
 of_apply (by intro x;simpa using congrArg (fun y=>b⁻¹ y) (h.apply (a⁻¹ x)).symm)
end Across
end
namespace Deck.Link
variable {z:Archive} {p:HPrime} {X Y:z.main.H.Obj}
variable {K:Deck z p X} {L:Deck z p Y} {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)}
variable (T:Torch z)
set_option synthInstance.maxSize 2048 in
lemma seat (h:K.Link L f) (P):
  f.comp (K.helm.seat P)=(L.helm.seat P).comp f:=
 h (z.hitch_ok p P)
set_option synthInstance.maxSize 2048 in
lemma across (h:K.Link L f) (A):Across f (K.unit A) (L.unit A):=by
 by_cases ha:z.main.UnitLocal A
 · exact h.unit ha
 · rw [Deck.unit,Deck.unit,dite_eq_right ha,dite_eq_right ha]
   exact .one _
set_option synthInstance.maxSize 2048 in
lemma wind (h:K.Link L f) (u):Across f (K.wind T u) (L.wind T u):=h.across _
set_option synthInstance.maxSize 2048 in
lemma gun (h:K.Link L f) (k):Across f (K.gun T k) (L.gun T k):=h.wind T _
set_option synthInstance.maxSize 2048 in
lemma mast (h:K.Link L f) (k):Across f (K.mast T k) (L.mast T k):=h.wind T _
set_option synthInstance.maxSize 2048 in
lemma yaw (h:K.Link L f) (k):Across f (K.yaw T k) (L.yaw T k):=h.wind T _
variable {m:(fixed ℕ)} (x:HP z.Spect (HFin m))
set_option synthInstance.maxSize 2048 in
lemma shift (h:K.Link L f) (k):Across f (K.helm.shift x k) (L.helm.shift x k):=
 h.across _
set_option synthInstance.maxSize 2048 in
lemma roll (h:K.Link L f) (k):Across f (K.roll T x k) (L.roll T x k):=
 (h.gun T _).mul (((h.gun T _).inv.mul (h.shift x _)).mul (h.gun T _))
set_option synthInstance.maxSize 2048 in
lemma swing (h:K.Link L f) (w):Across f (K.swing T x w) (L.swing T x w):=
 h.roll T x _
end Deck.Link
set_option synthInstance.maxSize 2048 in
structure CabinLink (z:Archive) {s t:Slot} (f:(OAI.NumberTheory.RankCircuits.HX.Hom (z.main.X s) (z.main.X t))):Prop where
 src:z.main.Live s
 dst:z.main.Live t
 br {A}:z.main.CheapB A→
  f.comp (z.main.br s A)=(z.main.br t A).comp f
set_option synthInstance.maxSize 2048 in
lemma link_res (z:Archive) {s t} (hs:z.main.Live s) (ht:t≤ s):
   CabinLink z (z.main.res s t):=
 ⟨hs,hs.mono ht,z.main.res_br hs ht⟩
set_option synthInstance.maxSize 2048 in
lemma link_rad (z:Archive) {s} (hs:z.main.Live s) (a):
   CabinLink z (z.main.rad s a):=
 ⟨hs,hs,fun h=>z.main.rad_br hs h a⟩
namespace CabinLink
variable {z:Archive} {s t:Slot} {f:(OAI.NumberTheory.RankCircuits.HX.Hom (z.main.X s) (z.main.X t))}
variable (h:CabinLink z f)
include h
set_option synthInstance.maxSize 2048 in
lemma seat {P} (hp:LoadsMat P):
  f.comp ((z.helm s).seat P)=((z.helm t).seat P).comp f:=
 h.br ((z.main.cheapB_vert _).mpr
  (z.hawser.cheap (Hawser.fits_of_loads (VF.N36.mq (by decide:25000000≤200000000)) (Grow.refl _) hp)))
set_option synthInstance.maxSize 2048 in
lemma pilot (A):Across f (z.main.pilot s A) (z.main.pilot t A):=by
 by_cases ha:z.main.ReadyPilot A
 · unfold Across
   rw [z.main.pilot_hom h.src ha,z.main.pilot_hom h.dst ha]
   exact h.br ha.cheap
 · rw [Station.pilot,Station.pilot,dite_eq_right (mt And.right ha),dite_eq_right (mt And.right ha)]
   exact .one _
variable (T:Torch z)
set_option synthInstance.maxSize 2048 in
lemma cold (u):Across f (T.cold s u) (T.cold t u):=h.pilot _
set_option synthInstance.maxSize 2048 in
lemma gun (k):Across f (T.gun s k) (T.gun t k):=h.cold T _
set_option synthInstance.maxSize 2048 in
lemma mast (k):Across f (T.mast s k) (T.mast t k):=h.cold T _
set_option synthInstance.maxSize 2048 in
lemma yaw (k):Across f (T.yaw s k) (T.yaw t k):=h.cold T _
variable {m:(fixed ℕ)} (x:HP z.Spect (HFin m))
set_option synthInstance.maxSize 2048 in
lemma shift (k):Across f ((z.helm s).shift x k) ((z.helm t).shift x k):=h.pilot _
set_option synthInstance.maxSize 2048 in
lemma roll (k):Across f (T.roll s x k) (T.roll t x k):=
 (h.gun T _).mul (((h.gun T _).inv.mul (h.shift x _)).mul (h.gun T _))
set_option synthInstance.maxSize 2048 in
lemma swing (w):Across f (T.swing s x w) (T.swing t x w):=
 h.roll T x _
end CabinLink
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
namespace Clock
def drop:ℕ→Clock→Clock
 | 0=>id
 | n+1=>fun s=>drop n s.rest
def graft:ℕ→Clock→Clock→Clock
 | 0=>fun _ t=>t
 | n+1=>fun s t=>cons s.now (graft n s.rest t)
def Short {A:Type*} (n:ℕ) (f:Clock→A):Prop:=
 ∀s t,(∀i,i<n→s i= t i)→f s= f t
variable (n:ℕ) (s t:Clock)
lemma drop_apply (i):drop n s i= s (i+n):=by
 induction n generalizing s with
 | zero=>rfl
 | succ n ih=>exact ih s.rest
@[simp] lemma drop_add:drop n (s+t)=drop n s+drop n t:=by ext;simp [drop_apply]
@[simp] lemma drop_sub:drop n (s-t)=drop n s-drop n t:=by ext;simp [drop_apply]
@[simp] lemma drop_smul (r:ℝ):drop n (r•s)=r•drop n s:=by ext;simp [drop_apply]
lemma drop_nonneg {s} (h:0≤ s):0≤drop n s:=by simpa [Pi.le_def,drop_apply] using (show ∀i,_ from fun i=>h (i+n))
@[simp] lemma drop_graft:drop n (graft n s t)= t:=by
 induction n generalizing s with
 | zero=>rfl
 | succ n ih=>exact ih s.rest
lemma graft_lt {i} (h:i<n):graft n s t i= s i:=by
 induction n generalizing s i with
 | zero=>omega
 | succ n ih=>
  cases i with
  | zero=>rfl
  | succ i=>exact ih s.rest (Nat.lt_of_succ_lt_succ h)
lemma graft_nonneg {s t} (hs:0≤ s) (ht:0≤ t):0≤ graft n s t:=by
 induction n generalizing s with
 | zero=>exact ht
 | succ n ih=>
  have h:=(parts_nonneg s).mp hs
  exact (parts_nonneg _).mpr ⟨h.1,ih h.2⟩
variable {n} {A:Type*} {f:Clock→A}
lemma Short.graft_eq (h:Short n f):f (graft n s t)= f s:=
 h _ _ fun _ l=>graft_lt n s t l
lemma Short.light (h:Short n f):Light f:=by
 induction n generalizing f with
 | zero=>
  have e:f= fun _=>f 0:=funext fun _=>h _ _ (fun i l=>by omega)
  rw [e]
  exact .const _
 | succ n ih=>
  refine .step fun t=>ih fun s u a=>h _ _ ?_
  rintro (_|i) l
  · rfl
  · exact a _ (Nat.lt_of_succ_lt_succ l)
lemma Light.drop (h:Light f) (n):Light (fun s=>f (Clock.drop n s)):=by
 induction n with
 | zero=>exact h
 | succ n ih=>exact ih.tail
lemma horizon_graft (n) {p:Clock→Prop}:
  (∀ᶠ s in horizon,p s)↔ ∀ᶠ s in horizon, ∀ᶠ t in horizon,p (graft n s t):=by
 induction n generalizing p with
 | zero=>simp [graft]
 | succ n ih=>
  rw [horizon_cons,horizon_cons (p:=fun s=> ∀ᶠ t in _,p (graft (n+1) s t))]
  exact eventually_congr (.of_forall fun _=>ih)
lemma tendsto_graft [TopologicalSpace A] {g:Clock→A} {a:A}
  (h: ∀ᶠ s in horizon,Tendsto (fun t=>f (graft n s t)) horizon (𝓝 (g s)))
  (ha:Tendsto g horizon (𝓝 a)):
  Tendsto f horizon (𝓝 a):=by
 apply tendsto_nhds.mpr
 intro U hou m
 exact (horizon_graft n).mpr ((h.and (ha.eventually (hou.mem_nhds m))).mono fun _ k=>
  k.1.eventually (hou.mem_nhds k.2))
end Clock
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory.RankCircuits.EC
lemma World.pool_exists_between (w:World) {a b:ℝ} (ha:0<a) (h:a<b):
  ∃z,a<w.v z∧w.v z<b:=
 World.exists_between w ha h
end OAI.NumberTheory.RankCircuits.EC
end
