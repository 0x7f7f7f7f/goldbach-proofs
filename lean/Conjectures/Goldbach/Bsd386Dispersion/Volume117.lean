import Conjectures.Goldbach.Bsd386Dispersion.Volume116
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
open MeasureTheory MeasureTheory Displacement
variable {F:Level} {p q:Profile}
lemma potential_nonneg (hp:0≤p) (w:Place F) (x:F.Time):
  0≤potential F w p x:=by
 exact mul_nonneg x.R_pos.le (integral_nonneg fun _ => hp _)
lemma seamContact_nonneg (hp:0≤p) (hq:0≤q) (w:Place F):
  0 ≤ seamContact F w p q := by
 exact mul_nonneg (F.mass_pos w).le (integral_nonneg fun _ => mul_nonneg (hp _) (potential_nonneg hq w _))
namespace Profile.Phase
variable (hp:p.Phase F) (hq:q.Phase F) (hd : ∀ᵐ x,p x*q x=0)
include hp hq hd
lemma off_diagonal:
  Integrable (kernel F p q) (volume.prod (gammaTotal F)) ∧
  p.contact q = ∫ z,kernel F p q z ∂volume.prod (gammaTotal F):=by
 exact Displacement.off_diagonal hp hq hd
lemma integrable_kernel (w:Place F):
  Integrable (kernel F p q) (volume.prod (gamma F w)):=
 integrable_prod_gamma (hp.off_diagonal hq hd).1 w
lemma seamContact_eq (w:Place F):
  seamContact F w p q =
   F.mass w * ∫ z,kernel F p q z ∂volume.prod (gamma F w):=
 (integral_kernel_gamma w (hp.integrable_kernel hq hd w)).symm
lemma integrable_potential (w:Place F):
  Integrable fun x ↦ p.down F x*potential F w q x:=by
 exact integrable_potential_gamma w (hp.integrable_kernel hq hd w)
lemma seamContact_comm (w:Place F):seamContact F w p q=seamContact F w q p:=by
 exact Displacement.seamContact_comm w hp.nonneg hq.nonneg
  (hp.integrable_kernel hq hd w) (hq.integrable_kernel hp (by simpa only [mul_comm] using hd) w)
lemma hasSum_seamContact:HasSum (fun w => seamContact F w p q) (p.contact q):=by
 rw [(hp.off_diagonal hq hd).2]
 exact Displacement.hasSum_seamContact (hp.off_diagonal hq hd).1
lemma contact_nonneg:0≤p.contact q:=by
 rw [(hp.off_diagonal hq hd).2]
 exact integral_nonneg (kernel_nonneg hp.nonneg hq.nonneg)
variable {s:Set F.Time} {C:ℝ}
end Profile.Phase
namespace Profile.Phase
variable {P Q:Profile} (hp:p.Phase F) (hq:q.Phase F)
 (hP:P.Phase F) (hQ:Q.Phase F) (hd : ∀ᵐ x,P x*Q x=0)
include hp hq hd
open Filter Topology
include hP hQ
variable {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {ps qs:ι → Profile}
  (hd' : ∀ᵐ x,p x*q x=0)
  (hps : ∀ᶠ i in l,(ps i).Phase F ∧ ∀ᵐ x,ps i x≤P x)
  (hqs : ∀ᶠ i in l,(qs i).Phase F ∧ ∀ᵐ x,qs i x≤Q x)
  (tp : ∀ᵐ x,Tendsto (fun i => ps i x) l (𝓝 (p x)))
  (tq : ∀ᵐ x,Tendsto (fun i => qs i x) l (𝓝 (q x)))
include hd' hps hqs tp tq
end Profile.Phase
end CurveBSD.BSD.P2
end
noncomputable section
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Rx
open MeasureTheory MeasureTheory Filter
variable {F:Level} {P Q R S:Rx}
def seamTerm (P Q:Rx) (w:Place F) (x:F.Time):=
 ∫ y,P.seam.down F x*Q.seam.down F (x*y) ∂gamma F w
def pinTerm (P Q:Rx) (w:Place F) (x:F.Time):=
 P.seam.down F x*Q.x.down F (x.g•w)
def integrand (P Q:Rx) (w:Place F) (x:F.Time):=
 x.R*(P.seamTerm Q w x+P.pinTerm Q w x+Q.pinTerm P w x)
def localContact (P Q:Rx) (w:Place F):=
 F.mass w * ∫ x,P.integrand Q w x
private lemma cofinite_pin (Q:Rx):
  ∀ᶠ w in cofinite, ∀ g:F.G,Q.x.down F (g•w)=0:=by
 have h : ∀ᶠ w in cofinite,Q.x.down F w=0:=
  eventually_cofinite.mpr (Q.x.finite_support_down F)
 exact eventually_all.mpr fun g =>
  (MulAction.toPerm g).injective.tendsto_cofinite.eventually h
private lemma integrable_pin (P Q:Rx) (w:Place F):
  Integrable (fun x:F.Time => x.R*P.pinTerm Q w x):=by
 let f (g:F.G):=Q.x.down F (g•w)
 obtain ⟨r,hr⟩:=(Set.finite_range f).isBounded.exists_norm_le
 simp only [pinTerm, ← mul_assoc]
 apply (P.seam.integrable_R_down F).mul_bdd (c:=r)
  ((continuous_of_discreteTopology (f:=f)).comp TimeType.continuous_g).aestronglyMeasurable
 exact .of_forall fun x => hr _ (Set.mem_range_self x.g)
private lemma pinSum (hQ:Q.Reg F) (g:F.G):
  ∑ᶠ w,F.mass w*Q.x.down F (g•w)=Q.x.width:=by
 have h:=hQ.level.x.width_pin
 rw [hQ.pin.pin_eq] at h
 rw [h]
 conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm g)]
 apply finsum_congr; intro; simp [Level.mass_smul,mul_comm]
private lemma hasSum_pin (hP:P.Reg F) (hQ:Q.Reg F):
  HasSum (fun w => F.mass w * ∫ x:F.Time,x.R*P.pinTerm Q w x)
   (P.seam.nu*Q.x.width):=by
 let t:=(eventually_cofinite.mp (cofinite_pin (F:=F) Q)).toFinset
 have ht (w) (hw:w∉t) (g:F.G):Q.x.down F (g•w)=0:=by
  simp only [t,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hw
  exact hw g
 convert hasSum_sum_of_ne_finset_zero (s:=t) (L := .unconditional _) (fun w hw => ?_)
 · rw [hP.reg.atLevel.nu_eq, ← integral_mul_const]
   simp only [← integral_const_mul]
   rw [← integral_finsetSum _ (fun w _ => (integrable_pin P Q w).const_mul _)]
   apply integral_congr_ae (.of_forall fun x => ?_)
   rw [← pinSum hQ x.g,finsum_eq_sum_of_support_subset (s:=t),Finset.mul_sum]
   · unfold pinTerm; apply Finset.sum_congr rfl; intros; ring
   · intro w hw; by_contra hn; exact hw (by simp [ht w hn])
 · simp [pinTerm,ht w hw]
private lemma integrand_eq (P Q:Rx) (w:Place F):
  P.integrand Q w=fun x =>
   P.seam.down F x*potential F w Q.seam x
    + x.R*P.pinTerm Q w x+x.R*Q.pinTerm P w x:=by
 funext; unfold integrand seamTerm potential; rw [integral_const_mul]; ring
lemma apart_smaller (hp:0≤P) (hq:0≤Q) (hr:P≤R) (hs:Q≤S) (d:R⊓S=0):
  P⊓Q=0:=
 le_antisymm ((inf_le_inf hr hs).trans_eq d) (le_inf hp hq)
lemma apart_seam (d:P⊓Q=0) (x:TimeAxis):P.seam x=0∨Q.seam x=0:=by
 have h:=congrArg (fun R => R.seam x) d
 simp only [seam_inf,Profile.inf_apply,seam_zero,Profile.zero_apply] at h
 rcases min_choice (P.seam x) (Q.seam x) with e|e
 · exact .inl (e.symm.trans h)
 · exact .inr (e.symm.trans h)
lemma ae_seam (d:P⊓Q=0) : ∀ᵐ x,P.seam x*Q.seam x=0:=
 .of_forall fun x => mul_eq_zero.mpr (apart_seam d x)
section
variable (hp:P.Reg F) (hq:Q.Reg F) (hd:P⊓Q=0)
include hp hq hd
lemma integrable_inner (w:Place F) (x:F.Time):
  Integrable (fun y => P.seam.down F x*Q.seam.down F (x*y)) (gamma F w):=by
 by_cases h:P.seam.down F x=0
 · simp [h]
 apply Integrable.const_mul
 let f:=fun y => Q.seam.down F (x*y)
 have hc:HasCompactSupport f:=
  (hq.reg.compact.hasCompactSupport_down F).comp_homeomorph (.mulLeft x)
 have hs:1∉tsupport f:=by
  rw [notMem_tsupport_iff_eventuallyEq]
  have hp':LowerSemicontinuous (fun y => P.seam.down F (x*y)):=
   (hp.reg.lsc.down F).comp (continuous_const.mul continuous_id')
  have hx:0<P.seam.down F (x*1):=by
   rw [mul_one]; exact lt_of_le_of_ne' (hp.reg.nonneg _) h
  filter_upwards [hp' 1 _ hx] with y hy
  exact (apart_seam hd (F.liftTime (x*y))).resolve_left hy.ne'
 obtain ⟨C,hC⟩:=Q.seam.bounded
 have hm:Measurable f:=by unfold f; exact (Q.seam.measurable_down F).comp (show Measurable (fun y:F.Time => x*y) by fun_prop)
 apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
 exact IntegrableOn.of_bound (gamma_lt_top F w hc hs) hm.aestronglyMeasurable C
  (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
lemma integrable_integrand (w:Place F):Integrable (P.integrand Q w):=by
 rw [integrand_eq]
 exact ((hp.reg.phase.integrable_potential hq.reg.phase (ae_seam hd) w).add
  (integrable_pin ..)).add (integrable_pin ..)
lemma localContact_split (w:Place F):
  P.localContact Q w=seamContact F w P.seam Q.seam
   + F.mass w*(∫ x:F.Time,x.R*P.pinTerm Q w x)
   + F.mass w*(∫ x:F.Time,x.R*Q.pinTerm P w x):=by
 have h:=hp.reg.phase.integrable_potential hq.reg.phase (ae_seam hd) w
 have h':=h.add (integrable_pin P Q w)
 simp only [Pi.add_def] at h'
 rw [localContact,integrand_eq,integral_add h' (integrable_pin Q P w),
   integral_add h (integrable_pin P Q w),mul_add,mul_add]
 rfl
lemma localContact_comm (w:Place F):P.localContact Q w=Q.localContact P w:=by
 rw [localContact_split hp hq hd,localContact_split hq hp ((inf_comm Q P).trans hd),
   hp.reg.phase.seamContact_comm hq.reg.phase (ae_seam hd),add_right_comm]
lemma hasSum_localContact:HasSum (P.localContact Q:Place F → ℝ) (P.contact Q):=by
 have e:P.seam.contact Q.seam+P.seam.nu*Q.x.width+Q.seam.nu*P.x.width =
   P.contact Q:=by
  simp only [Profile.contact,contact,mu,nu,hp.y,hq.y,Pole.width_zero]
  ring
 rw [← e]
 exact (((hp.reg.phase.hasSum_seamContact hq.reg.phase (ae_seam hd)).add
  (hasSum_pin hp hq)).add (hasSum_pin hq hp)).congr_fun (localContact_split hp hq hd)
end
lemma localContact_add_left (hp:P.Reg F) (hq:Q.Reg F) (hr:R.Reg F)
  (hd:(P+Q)⊓R=0) (w:Place F):
  (P+Q).localContact R w=P.localContact R w+Q.localContact R w:=by
 have dp:=apart_smaller hp.nonneg hr.nonneg (le_add_of_nonneg_right hq.nonneg) le_rfl hd
 have dq:=apart_smaller hq.nonneg hr.nonneg (le_add_of_nonneg_left hp.nonneg) le_rfl hd
 have e:(P+Q).integrand R w=fun x => P.integrand R w x+Q.integrand R w x:=by
  simp only [integrand_eq,pinTerm,seam_add,Profile.down_add,x_add,Pole.down_add]
  funext; ring
 rw [localContact,e,integral_add (integrable_integrand hp hr dp w)
  (integrable_integrand hq hr dq w),mul_add]
 rfl
lemma localContact_seam (p q:Profile) (w:Place F):
  (ofSeam p).localContact (ofSeam q) w=seamContact F w p q:=by
 simp [localContact,integrand_eq,pinTerm,seamContact]
lemma localContact_pin (P:Rx) (V:Pole) (w:Place F):
  P.localContact (ofX V) w =
   F.mass w * ∫ x:F.Time,x.R*(P.seam.down F x*V.down F (x.g•w)):=by
 simp [localContact,integrand,seamTerm,pinTerm]
lemma zero_localContact (P:Rx) (w:Place F):localContact 0 P w=0:=by
 simp [localContact,integrand,seamTerm,pinTerm]
end Rx
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith}
structure Pitched (T:Tape A) (p:Profile):Prop extends T.AffineSlot p p.energy
lemma pitched_compact [Shifts A] [H.Good A] (T:Tape A) [T.Good] {p:Profile}
  (hp:0≤p) (hc:p.Compact) (hb:p.BV):T.Pitched p where
 nonneg:=hp
 rational _:=T.rational_kernel hp hc hb
 affine:=T.cutDeg_kernel hp hc hb
namespace Rhythm
variable (R:Rhythm A) (w:ℝ) (D:Beat)
abbrev J:A.C:=(R.koszul w D).homology
def project:R.V w D ⟶ R.J w D:=(R.koszul w D).homologyπ
lemma unit_project:R.unit w D ≫ R.project w D=0:=
 (R.koszul w D).toCycles_comp_homologyπ
lemma unit_project_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  R.unit w D ≫ R.project w D ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply unit_project <;> assumption
lemma jShortExact:
  (ShortComplex.mk _ _ (R.unit_project w D)).ShortExact where
 exact:=ShortComplex.exact_of_g_is_cokernel _ (R.koszul w D).homologyIsCokernel
 epi_g:=inferInstanceAs (Epi (R.koszul w D).homologyπ)
instance:Epi (R.project w D):=(R.jShortExact w D).epi_g
end Rhythm
namespace Pitched
variable {T:Tape A} [T.Base] {p:Profile} (h:T.Pitched p)
  {w:ℝ} (D:Beat)
include h in
omit [T.Base] in
lemma mu_nonneg:0≤p.mu:=Profile.mu_nonneg h.nonneg
lemma deg_obj (hw:p.mu<w):
  deg (h.rhythm.obj w)=(w-p.mu)*p.nu+p.energy:=
 (deg_face _).trans (h.affine hw)
lemma mass_V (hw:p.mu≤w):P2.H.mass (h.rhythm.V w D)=p.mu:=by
 have hu:=hw.trans (D.le w)
 rw [h.rhythm.mass_V D (h.mu_nonneg.trans hw),h.mass hu,h.mass (hu.trans (D.le _))]
 ring
lemma deg_V (hw:p.mu≤w) (hu:p.mu<w+D.a):
  deg (h.rhythm.V w D)=(w-p.mu)*p.nu+p.energy:=by
 rw [h.rhythm.deg_V D (h.mu_nonneg.trans hw),h.deg_obj hu,
  h.deg_obj (hu.trans_le (D.le _))]
 ring
lemma isIso_unit (hw:p.mu<w):IsIso (h.rhythm.unit w D):=by
 apply isIso_of_mono_of_deg_le
 · rw [h.mass_V D hw.le,h.mass hw.le]
 · rw [h.deg_obj hw,h.deg_V D hw.le (hw.trans_le (D.le _))]
variable (E:Beat)
def comparison [Shifts A] [H.Good A] {T:Tape A} [T.Good] (h:T.Pitched p)
  (w:ℝ):h.rhythm.obj w ⟶ T.slot w p:=T.toSlot w p
end Pitched
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
namespace Tape
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good]
  {X:A.C} [Neutral X] {s:Cut X} {F:Level}
variable {q:Profile} {w v l:ℝ}
private def forecast (T:Tape A) (w:ℝ) (q:Profile) (s:Cut X):ℝ:=
 cutDeg (T.kernel w q)*(P2.H.mass X-size s)+q.nu*cutDeg s
private lemma cost_wall (T:Tape A) [T.Good] (X:A.C) [Neutral X] (h:Safe F w q):
  cutDeg (T.wall w q X)=cutDeg (T.kernel w q)*P2.H.mass X:=by
 rw [wall,cylL,(T.rational_safe h).cutDeg_tensor_top X,deg_eq_zero]; ring
private lemma degreeExcess_zero_left (T:Tape A) [T.Good] (h:Safe F w q) (s:Cut X):
  T.degreeExcess w 0 q s=cutDeg (T.sweep w q s)-T.forecast w q s:=by
 rw [degreeExcess,induced_zero,T.cost_wall X h,
  kernel_zero,cutDeg_top,deg_eq_zero,Profile.nu_zero,forecast]
 ring
private lemma Core.sweep_upper (hs:T.Core F s) (rs:Rational s)
  (h:Safe F w q) (r:Rational (T.sweep w q s)):
  cutDeg (T.sweep w q s)≤T.forecast w q s:=by
 rw [← sub_nonpos, ← T.degreeExcess_zero_left h]
 exact hs.degreeExcess_nonpos rs h.inc (by rwa [induced_zero])
omit [Shifts A] [H.Good A] in
private lemma account {W U V:A.C} {a b:W ⟶ U} {c d:U ⟶ V}
  (pb:IsPullback a b c d) [Mono d] [Mono c] (rank:P2.H.mass U=P2.H.mass V)
  (L:Subobject W) (M:Subobject U) (N:Subobject V)
  (ha:M.pull a=L) (hb:M.pull b=L)
  (hc:N.pull c=M) (hd:N.pull d=M)
  (h:subdeg L+subdeg N≤2*subdeg M):
  subdeg L+subdeg N=2*subdeg M∧M.push c⊔M.push d=N:=by
 have:Mono a:=pb.mono_fst_of_mono inferInstance
 have e:=subdeg_exchange c M (M.push d)
 have mapA:L.push a≤M:=
  Subobject.push_le_iff_le_pull.mpr ha.ge
 rw [← Subobject.push_pull_of_isPullback pb.flip,hb,
  inf_eq_right.mpr mapA,subdeg_push_mono,subdeg_push_mono] at e
 have incl:M.push c⊔M.push d≤N:=
  sup_le (Subobject.push_le_iff_le_pull.mpr hc.ge) (Subobject.push_le_iff_le_pull.mpr hd.ge)
 have:IsIso (A.η.map c):=isIso_of_mono_of_len_le _ rank.ge
 have gen:liftCut (M.push c⊔M.push d)=liftCut N:=by
  refine (liftCut_mono incl).antisymm ?_
  rw [liftCut_sup, ← hc,liftCut_push,liftCut_pull,pushCut_pullCut_of_epi]
  exact le_sup_left
 have gap:=subdeg_le incl gen
 exact ⟨by linarith only [h,gap,e],eq_of_subdeg_le incl gen (by linarith only [e,h])⟩
section
variable (P:T.Pitched q)
private def ledge (w:ℝ) (s:Cut X):Cut (P.rhythm.obj w ⊗ X):=
 pushCut (P.π w ▷ X) (T.sweep w q s)
omit [H.Good A] [Neutral X] in
private lemma bottom (w:ℝ):
  pullCut (P.π w ▷ X) ⊥=T.wall w q X:=by
 rw [← bot_tensorCut _ (⊤:Cut X),pullCut_whiskerRight]
 have e:pullCut (P.π w) ⊥=T.kernel w q:=by
  change pullCut (sat (T.kernel w q)).proj ⊥=_
  rw [pullCut_proj_bot,(P.rational w).liftCut_sat]
 rw [e]; rfl
omit [H.Good A] [Neutral X] in
private lemma ledge_spec (w:ℝ) (s:Cut X):
  pullCut (P.π w ▷ X) (ledge P w s)=T.sweep w q s:=by
 rw [ledge,pullCut_pushCut,bottom P,sup_eq_right.mpr (T.wall_le_sweep ..)]
private lemma ledge_rad (hs:T.Core F s) (rs:Rational s) (h:Safe F w q)
  (l:w≤v) (rv:Rational (T.sweep v q s)) (r:Nat.Primes):
  (sat (ledge P v s)).pull (P.rhythm.radix r w v ▷ X)=sat (ledge P w s):=by
 have rl:Rational (ledge P v s):=rv.push _
 rw [← rl.sat_pull]
 congr 1
 apply pullCut_injective (P.π w ▷ X)
 rw [ledge_spec P, ← pullCut_comp, ← comp_whiskerRight,P.faceπ_radix r l,
  comp_whiskerRight,pullCut_comp,ledge_spec P]
 exact hs.pull_sweep rs h (Pole.radix_drop r l)
private lemma charge (h:Safe F w q) (rw':Rational (T.sweep w q s)):
  subdeg (sat (ledge P w s)) =
   cutDeg (T.sweep w q s)-T.forecast w q s +
    (((w-q.mu)*q.nu+q.energy)*size s+q.nu*cutDeg s):=by
 have rl:Rational (ledge P w s):=rw'.push _
 have one:=rl.cutDeg_pull_epi (P.π w ▷ X)
 have two:=(rational_bot _).cutDeg_pull_epi (P.π w ▷ X)
 rw [ledge_spec P] at one
 rw [bottom P,cutDeg_bot,T.cost_wall X h] at two
 rw [subdeg_sat,forecast, ← P.affine h.lt]
 linarith only [one,two]
end
private lemma descend (hs:T.Core F s) (rs:Rational s) (h:Safe F w q)
  (D:Beat)
  (high : ∀ v,w+D.a≤v → Rational (T.sweep v q s) ∧
   cutDeg (T.sweep v q s)=T.forecast v q s):
  Rational (T.sweep w q s)∧cutDeg (T.sweep w q s)=T.forecast w q s:=by
 have P:=pitched_compact T h.reg.nonneg h.reg.compact h.reg.bv
 have:=P.isIso_unit D h.lt
 let R:=P.rhythm
 have pb:IsPullback (R.radix D.r w (w+D.a)) (R.radix D.t w (w+D.a))
   (R.radix D.t _ (w+D.a+D.a)) (R.radix D.r _ _):=by
  apply (R.isPullback w D).of_iso (asIso (P.rhythm.unit w D)).symm
   (Iso.refl _) (Iso.refl _) (Iso.refl _) <;> simp
  · exact R.unit_fst w D
  · exact R.unit_snd w D
 have hu:=h.mono (D.le w)
 have hv:=hu.mono (D.le _)
 obtain ⟨ru,du⟩:=high _ le_rfl
 obtain ⟨rv,dv⟩:=high _ (D.le _)
 have r:Rational (T.sweep w q s):=
  hs.pull_sweep rs h (Pole.radix_drop D.r (D.le w)) ▸ ru.pull _
 have pb':=pb.map (tensorRight X)
 change IsPullback (R.radix D.r w (w+D.a) ▷ X) (R.radix D.t w (w+D.a) ▷ X)
  (R.radix D.t _ (w+D.a+D.a) ▷ X) (R.radix D.r _ _ ▷ X) at pb'
 have:=R.mono_radix D.r (D.le (w+D.a))
 have:=R.mono_radix D.t (D.le (w+D.a))
 have rank:P2.H.mass (P.rhythm.obj (w+D.a) ⊗ X)=P2.H.mass (P.rhythm.obj (w+D.a+D.a) ⊗ X):=by
  rw [mass_tensor,mass_tensor,P.mass hu.lt.le,P.mass hv.lt.le]
 have k:=account pb' rank (sat (ledge P w s)) (sat (ledge P (w+D.a) s))
  (sat (ledge P (w+D.a+D.a) s)) (ledge_rad P hs rs h (D.le _) ru D.r)
  (ledge_rad P hs rs h (D.le _) ru D.t) (ledge_rad P hs rs hu (D.le _) rv D.t)
  (ledge_rad P hs rs hu (D.le _) rv D.r)
 rw [charge P h r,charge P hu ru,charge P hv rv,du,dv] at k
 have e:=(k (by linarith only [hs.sweep_upper rs h r])).1
 exact ⟨r,by linarith only [e]⟩
private lemma of_slopes (hs:T.Core F s) (rs:Rational s)
  (slopes:SlopesGE (sat s:A.C) l) (h:Safe F w q):
  Rational (T.sweep w q s)∧cutDeg (T.sweep w q s)=T.forecast w q s:=by
 obtain ⟨u,hu⟩:=exists_gt (max 0 (q.mu-w-l))
 rw [max_lt_iff] at hu
 let D:Beat:=⟨⟨2,Nat.prime_two⟩,⟨3,Nat.prime_three⟩,fun h => (by decide:(2:ℕ)≠3) (congrArg Subtype.val h),u,hu.1.le⟩
 apply descend hs rs h D
 intro v hv
 have k:=h.mono ((D.le w).trans hv)
 change w+u≤v at hv
 rw [slopesGE_iff_ae] at slopes
 obtain ⟨r,e,-⟩:=hs.wideStart rs k.inc
  (slopes.mono fun _ hx => by linarith only [hv,hu.2,hx])
 rw [induced_zero] at r
 rw [T.degreeExcess_zero_left k,sub_eq_zero] at e
 exact ⟨r,e⟩
private lemma sweep_cost (hs:T.Core F s) (rs:Rational s) (h:Safe F w q):
  Rational (T.sweep w q s)∧cutDeg (T.sweep w q s)=T.forecast w q s:=by
 let u:=betweenGE ⊥ s
 have k:=hasRational_bot s
 have cw (t):Wins ⊥ s (-t) (u t):=k.winsGE t
 have best (t) {x} (r : Rational x) (l : x ≤ s) : cutChi x (-t) ≤ cutChi (u t) (-t) := by
  rw [(cw t).value]; exact r.le_Hcut l _
 have cu (t):T.Core F (u t):=hs.betweenGE t
 have lin (t):SlopesGE (sat (u t):A.C) t:=by
  rw [SlopesGE,H1,sub_eq_zero,(cw t).rational.H0_sat,chi,(cw t).rational.mass_sat]
  exact le_antisymm (Hcut_le fun x r l => best t r (l.trans (cw t).upper))
   ((cw t).rational.le_Hcut le_rfl _)
 have ts:Tendsto (fun t => size (u t)) atBot (𝓝 (size s)):=
  (continuous_size.tendsto _).comp (k.tendsto_atBot rs cw)
 have tu:Tendsto (fun t => T.sweep w q (u t)) atBot (𝓝 (T.sweep w q s)):=by
  rw [tendsto_iff_dist_tendsto_zero]
  convert (tendsto_const_nhds (x:=size s) |>.sub ts).const_mul q.mu using 1
  · ext t
    rw [dist_comm,dist_eq_size_sub ((cu t).sweep_mono hs (cw t).upper w q),
     hs.size_sweep rs h,(cu t).size_sweep (cw t).rational h]
    ring
  · simp
 suffices a:Rational (T.sweep w q s)∧T.forecast w q s≤cutDeg (T.sweep w q s) from
  ⟨a.1,(hs.sweep_upper rs h a.1).antisymm a.2⟩
 refine le_cutDeg_of_tendsto tu (((ts.const_sub _).const_mul _).add_const _) ?_
 filter_upwards [eventually_le_atBot 0] with t ht
 obtain ⟨r,d⟩:=of_slopes (cu t) (cw t).rational (lin t) h
 rw [d]
 refine ⟨r,add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Profile.nu_nonneg h.reg.nonneg))⟩
 have a:=best t rs le_rfl
 unfold cutChi at a
 linarith only [a,mul_le_mul_of_nonneg_left (size_mono (cw t).upper) (neg_nonneg.mpr ht)]
variable {p:Profile}
private lemma rat_induced (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  Rational (T.induced w p q s):=
 (sweep_cost hs rs g.hi).1.inf (T.rational_wall g.lo X)
private lemma degreeExcess_eq (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  T.degreeExcess w p q s=0:=by
 apply le_antisymm (hs.degreeExcess_nonpos rs g (rat_induced hs rs g))
 have k:=T.degreeExcess_le g.lo.inc g (rat_induced hs rs g.hi.inc)
 rwa [T.degreeExcess_zero_left g.hi,(sweep_cost hs rs g.hi).2,
  T.degreeExcess_zero_left g.lo,(sweep_cost hs rs g.lo).2,
  sub_self,sub_self,zero_add] at k
private lemma induced_cost (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  cutDeg (T.induced w p q s)=cutDeg (T.wall w q X) +
   (cutDeg (T.kernel w p)-cutDeg (T.kernel w q))*size s +
    (q.nu-p.nu)*cutDeg s:=by
 have k:=degreeExcess_eq hs rs g
 unfold degreeExcess at k
 linarith only [k]
lemma inducedOK_impl (hs:T.Core F s) (rs:Rational s)
  (hp:p.Regular F) (hq:q.Regular F) (pq:p≤q) (hw:q.mu<w):
  T.InducedOK F w p q s:=by
 have g:Inc F w p q:=⟨hp,⟨hq,hw⟩,pq⟩
 have ri:=rat_induced hs rs g
 refine {
  lo:=T.wall_le_induced g _
  hi:=inf_le_right
  sections:=inf_le_inf (T.Γ_le_sweep ..) le_rfl
  rational:=ri
  rank:=hs.size_induced rs g
  degree:=induced_cost hs rs g
  pull_radix:=fun r _ h => hs.pull_induced rs g (Pole.radix_drop r h)
  join := ?_ }
 intro r hr pr rq
 have b:Inc F w r q:=⟨hr,g.hi,rq⟩
 have a:Inc F w p r:=⟨hp,b.lo,pr⟩
 refine T.sat_induced_join a b ri ?_
 rw [degreeExcess_eq hs rs g,degreeExcess_eq hs rs a,
  degreeExcess_eq hs rs b,add_zero]
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable {p q:Profile} {w:ℝ} {s:Cut X} {T:Tape A}
variable (T) in
lemma pull_wall_coeff (w q) (f:X ⟶ Y):
  pullCut (T.obj w ◁ f) (T.wall w q Y)=T.shield w q (pullCut f ⊥):=by
 rw [wall,cylL, ← id_tensorHom,pullCut_tensor,pullCut_tensor_bot,
  pullCut_id,bot_tensorCut,bot_sup_eq,pullCut_id,pullCut_top,sup_comm]
 rfl
variable [Shifts A] [H.Good A] [T.Good] [Neutral X] [Neutral Y]
private lemma induced_bot (X:A.C) [Neutral X] (g:Inc F w p q):
  T.induced w p q (⊥:Cut X)=T.wall w q X:=by
 symm
 refine eq_of_le_of_size_eq (T.wall_le_induced g _) ?_
 rw [(T.core_bot _).size_induced (rational_bot X) g,size_bot,mul_zero,add_zero]
lemma Core.induced_kernel (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q)
  (f:X ⟶ Y):
  T.induced w p q s⊓pullCut (_ ◁ f) (T.wall w q Y) =
   T.induced w p q (s⊓pullCut f ⊥):=by
 have c:=(clear_bot _).pull f
 have h:=hs.inf (T.core_clear F c)
 symm
 apply eq_of_le_of_size_le
 · refine le_inf (inf_le_inf (h.sweep_mono hs inf_le_left w q) le_rfl) ?_
   rw [← induced_bot Y g]
   exact h.maps_induced (T.core_bot F) f inf_le_right w p q
 · rw [T.pull_wall_coeff]
   have z:=hs.induced_trace g c _ (T.kernel_antitone w g.reg.nonneg g.le) le_rfl
   have l:T.induced w p q s≤(BSD.P2.H.tensorCut (T.kernel w p) ⊤):=inf_le_right
   rw [← T.shield_clip (T.kernel_antitone w g.reg.nonneg g.le),
    ← inf_assoc,inf_eq_left.mpr (inf_le_of_left_le l),
    T.size_kernel_safe g.lo,T.size_kernel_safe g.hi,
    show (w-p.mu)-(w-q.mu)=q.mu-p.mu by ring] at z
   rw [h.size_induced (rs.inf c.rational) g]
   exact z
lemma Core.induced_image (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q)
  (f:X ⟶ Y):
  pushCut (_ ◁ f) (T.induced w p q s)⊔T.wall w q Y =
   T.induced w p q (pushCut f s):=by
 have t:=hs.push f
 have c:=(clear_bot _).pull f
 have h:=hs.inf (T.core_clear F c)
 refine eq_of_le_of_size_eq (sup_le (pushCut_le_iff.mpr
  (hs.maps_induced t f (pushCut_le_iff.mp le_rfl) w p q)) (T.wall_le_induced g _)) ?_
 have e:=size_cut_exchange (_ ◁ f) (T.induced w p q s) (T.wall w q Y)
 rw [hs.induced_kernel rs g f,h.size_induced (rs.inf c.rational) g,hs.size_induced rs g] at e
 rw [t.size_induced (rs.push _) g,size_pushCut]
 linarith only [e]
lemma Core.induced_inter (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q)
  (f:X ⟶ Y) (inj:s⊓pullCut f ⊥=⊥):
  T.induced w p q s⊓pullCut (_ ◁ f) (T.wall w q Y)=T.wall w q X:=by
 rw [hs.induced_kernel rs g f,inj,induced_bot X g]
namespace Shuttle
variable (P:T.Shuttle F X)
lemma over_wall (h:Safe F w p):
  T.Γ w P.s⊓pullCut (_ ◁ P.f) (T.wall w p X) =
   T.Γ w P.s⊓T.wall w p P.N:=by
 refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf le_rfl (T.maps_wall ..))
 rw [← P.core.induced_inter P.rat h.inc P.f P.inj,induced_zero]
 exact inf_le_inf (T.Γ_le_sweep ..) le_rfl
lemma size_prior (h:Safe F w p):
  size (P.strand w⊓T.wall w p X)=H0 (P.web:A.C) (w-p.mu):=by
 have e:=size_cut_exchange (_ ◁ P.f) (T.Γ w P.s) (T.wall w p X)
 rw [← strand,slotMod,P.size_strand,P.over_wall h,
  show size (T.Γ w P.s⊓T.wall w p P.N)=_ from P.core.size_Γ_inf_kernel w h.reg.basic,
  P.core.size_Γ, ← P.rat.H0_sat, ← P.rat.H0_sat,
  H0_iso P.iso_web.choose,H0_iso P.iso_web.choose] at e
 linarith only [e]
end Shuttle
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
namespace Tape
variable [Shifts A] [H.Good A]
lemma Core.inducedOK {T:Tape A} [T.Good] {F:Level} {X:A.C} [Neutral X]
  {s:Cut X} (hs:T.Core F s) (rs:Rational s)
  {p q:Profile} {w:ℝ}
  (hp:p.Regular F) (hq:q.Regular F) (pq:p≤q) (hw:q.mu<w):
  T.InducedOK F w p q s:=by
 exact inducedOK_impl hs rs hp hq pq hw
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable {p q:Profile}
private lemma apart_BX7b4e8412a12b (p0:0≤p) (q0:0≤q) (hp:p.Compact) (hq:q.Compact):
  ∃ y,(q⊔p.right y).mu=q.mu+p.mu:=by
 obtain ⟨M,hM⟩:=hp
 obtain ⟨N,hN⟩:=hq
 let y:TimeAxis:=⟨M+N+1,1⟩
 refine ⟨y, ?_⟩
 have e:q⊔p.right y=q+p.right y:=by
  apply Profile.ext; intro z
  change q z⊔p (z*y⁻¹)=q z+p (z*y⁻¹)
  by_cases h:q z=0
  · rw [h,zero_add]; exact sup_eq_right.mpr (p0 _)
  have:p (z*y⁻¹)=0:=by
   by_contra k
   have:=(abs_le.mp (hM _ k)).1
   change -M≤z.t + -(M+N+1) at this
   linarith only [this,(abs_le.mp (hN z h)).2]
  rw [this,add_zero]; exact sup_eq_left.mpr (q0 _)
 rw [e,Profile.mu_add,Profile.mu_right]
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] {a:ℝ} {W:Cut (T.obj a ⊗ X)}
lemma pull_eval_bot (h:T.Echo p) (a) (X:A.C):
  pullCut (T.eval a p ▷ X) ⊥=cylL (T.kernel a p) X:=by
 simpa [h.pull_eval_bot,cylL] using pullCut_whiskerRight (T.eval a p) ⊥ X
lemma pull_eval_cyl (h:T.Echo p) (a) (B:Cut X):
  pullCut (T.eval a p ▷ X) (cylR _ B)=cylL (T.kernel a p) X⊔cylR _ B:=by
 simpa [pull_eval_bot h,cylR] using pullCut_tensor (T.eval a p) (𝟙 X) ⊤ B
variable [Neutral X]
private lemma tiers (c:Clear W) (p0:0≤p) (hp:p.Compact) (n:ℕ):
  ∃ q:Profile,0≤q∧q.Compact∧q.mu=n*p.mu ∧
   dirDist W (cylL (T.kernel a q) X)≤n*dirDist W (cylL (T.kernel a p) X):=by
 induction n with
 | zero =>
   exact ⟨0,le_rfl, .zero,by simp,by simp [cylL]⟩
 | succ n ih =>
   obtain ⟨q,q0,hq,em,k⟩:=ih
   obtain ⟨y,e⟩:=apart_BX7b4e8412a12b p0 q0 hp hq
   refine ⟨q⊔p.right y,q0.trans le_sup_left,hq.sup (hp.right _),
    by rw [e,em,Nat.cast_succ,add_mul,one_mul], ?_⟩
   obtain ⟨G,hG⟩:=p.level
   rw [T.kernel_sup _ q0 ((p.right_nonneg y).mpr p0),cylL,inf_tensorCut,dirDist_inf,
    Nat.cast_succ,add_mul,one_mul]
   refine add_le_add k ((dirDist_mono inf_le_left le_rfl).trans_eq ?_)
   exact (T.orbit_clear G c).dirDist ((T.orbit_kernel a p0 hG).cylL X) y
lemma audience (c:Clear W) (h:T.Echo p) (hp:p.Compact) (hm:0<p.mu):
  size W ≤ ⌈a/p.mu⌉₊ * size (pushCut (T.eval a p ▷ X) W):=by
 obtain ⟨q,q0,_,e,k⟩:=tiers c h.nonneg hp ⌈a/p.mu⌉₊
 have le:a≤q.mu:=e.symm ▸ (div_le_iff₀ hm).mp (Nat.le_ceil _)
 rw [(T.kernel_eq_bot_iff _ q0).mpr le,cylL,bot_tensorCut,dirDist_bot] at k
 rw [← dirDist_bot (pushCut ..),dirDist_pushCut,pull_eval_bot h]
 exact k
lemma Concert.audience (J:Concert F) (c:Clear W) (ha:0≤a) {r:ℝ}
  (h : ∀ ε>0, ∀ᶠ n in atTop,
   size (pushCut (T.eval a (J.beat n) ▷ X) W)≤(r+ε)*J.m n):
  size W≤a*r:=by
 suffices g : ∀ ε>0,size W≤a*(r+ε) by
  have t:Tendsto (fun ε:ℝ => a*(r+ε)) (𝓝[>] 0) (𝓝 (a*r)):=by
   simpa using (((tendsto_const_nhds (x:=r)).add
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
     (show Tendsto id (𝓝 0) (𝓝 0) from tendsto_id))).const_mul a)
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono g)
 intro ε hε
 have t:=((J.tendsto.const_add a).mul_const (r+ε))
 rw [add_zero] at t
 refine ge_of_tendsto t ?_
 filter_upwards [h ε hε] with n hn
 refine (Tape.audience c (J.echo T n) (J.regular n).compact (J.pos n)).trans ?_
 have g:=Nat.ceil_lt_add_one (div_nonneg ha (J.pos n).le)
 refine (mul_le_mul g.le hn (size_nonneg _) (Nat.cast_nonneg _ |>.trans g.le)).trans_eq ?_
 field_simp [(J.pos n).ne']
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
open MeasureTheory in
private lemma abs_call (X:A.C) [Bundle X] (hx:P2.H.mass X=1) (a c:ℝ):
  |H0 X a-(c+a)⁺| ≤ deviation X c:=by
 have e:(c+a)⁺ = ∫ _:ℝ,(c+a)⁺ ∂sigma X:=by
  rw [integral_const,sigma_univ,hx,one_smul]
 rw [deviation_eq_integral,H0_eq_integral,e,
  ← integral_sub (integrable_sigma_call ..) (integrable_const _)]
 refine (abs_integral_le_integral_abs).trans (integral_mono
  ((integrable_sigma_call ..).sub (integrable_const _)).abs (integrable_sigma_abs X c) ?_)
 intro x
 change |max (x+a) 0-max (c+a) 0| ≤ _
 grind
variable [Shifts A]
private lemma unit (T:Tape A) [T.Good]:P2.H.mass (T.obj 1)=1:=by simp [T.mass_obj]
variable {T:Tape A} [T.Good]
private lemma sharp {I:Subobject (T.obj 1)} {d:Depth A} {e:ℝ}
  (h:DNear I (d.down _) e) (a:ℝ):
  |H0 (I:A.C) a-(a-d.cost)⁺| ≤ 2*e:=by
 have m:P2.H.mass (I:A.C)=1:=by
  rw [← size_liftCut,h.lift,Depth.liftCut_down,size_cut_top,unit]
 rw [sub_eq_neg_add a]
 refine (abs_call _ m ..).trans ?_
 have hp:=(dgap_le h.fwd.lift).H0_le d.cost
 rw [Depth.H0_down,sub_self,H0_neutral (T.obj 1),max_self,zero_mul,zero_add] at hp
 have z:=subdeg_sub I (d.down _)
 rw [d.subdeg_down,deg_eq_zero,unit] at z
 rw [deviation,neg_neg,H1,chi,m]
 unfold subdeg at z
 linarith only [z,hp,h.fwd.le,h.bwd.le]
variable [H.Good A]
private lemma link [Neutral X] {P Q:T.Shuttle F X} (h:P.Link Q) (w:ℝ):
  P.strand w≤Q.strand w:=by
 obtain ⟨f,e,h⟩:=h
 rw [Shuttle.strand,Shuttle.strand, ← e,whiskerLeft_comp,pushCut_comp]
 refine pushCut_mono _ (pushCut_le_iff.mpr ?_)
 rw [← Q.core.Γ_pull]
 exact P.core.Γ_mono (Q.core.pull f) h w
private lemma close_pair {P Q:T.Shuttle F (T.obj 1)} {d:Depth A} {e f:ℝ}
  (h:DNear P.web (d.down _) e) (j:DNear Q.web (d.down _) f) (w:ℝ):
  dist (P.strand w) (Q.strand w)≤6*(e+f):=by
 let R:=P.meet Q
 have u:=h.inf j
 rw [inf_idem, ← Shuttle.web_meet] at u
 have l:R.strand w≤P.strand w⊓Q.strand w:=
  le_inf (link (P.links Q).1 w) (link (P.links Q).2 w)
 have sz:=size_mono l
 rw [R.size_strand] at sz
 rw [dist_eq_dirDist_add,dirDist,dirDist,P.size_strand,Q.size_strand]
 change DNear R.web _ _ at u
 rw [inf_comm (Q.strand w)]
 linarith only [sz,abs_le.mp (sharp h w),abs_le.mp (sharp j w),abs_le.mp (sharp u w)]
structure Anchored (F:Level) (d:Depth A) {w:ℝ} (l:Cut (T.obj w ⊗ T.obj 1)):Prop where
 clear:Clear l
 rank {p:Profile} (h:Safe F w p):
  size (l⊓T.wall w p (T.obj 1))=(w-p.mu-d.cost)⁺
 probe (P:T.Shuttle F (T.obj 1)) {e:ℝ} (h:DNear P.web (d.down _) e):
  dist l (P.strand w)≤6*e
variable (T) [T.Detection]
lemma exists_pair (v:Place F) {s e:ℝ} (hs:0<s) (he:0<e):
  ∃ P:T.Shuttle F (T.obj 1),DNear P.web ((A.shiftAt F v s).down _) e:=by
 obtain ⟨P,_,h⟩:=T.amphitheater v hs {1} he
 exact ⟨P,by simpa only [Shuttle.thread_one,wind_one] using h 1 (by simp)⟩
lemma exists_anchor (v:Place F) {s:ℝ} (hs:0<s) (w:ℝ):
  ∃ l:Cut (T.obj w ⊗ T.obj 1),Anchored F (A.shiftAt F v s) l:=by
 let e (n:ℕ):=(1/2:ℝ)^n
 have t:Tendsto e atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 choose P h using fun n => T.exists_pair v hs (by unfold e; positivity:0<e n)
 have c:CauchySeq (fun n => (P n).strand w):=by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => close_pair (h _) (h _) w) ?_
  rw [← prod_atTop_atTop_eq]
  simpa using ((t.comp tendsto_fst).add (t.comp tendsto_snd)).const_mul 6
 obtain ⟨l,k⟩:=cauchySeq_tendsto_of_complete c
 refine ⟨l,clear_of_tendsto k (Eventually.of_forall fun _ => Shuttle.clear_strand ..),
  ?_, ?_⟩
 · intro p hp
   refine tendsto_nhds_unique (continuous_size.continuousAt.tendsto.comp
    (k.inf_nhds tendsto_const_nhds)) ?_
   rw [tendsto_iff_dist_tendsto_zero]
   have t':=t.const_mul 2
   rw [mul_zero] at t'
   refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t'
   rw [Function.comp_apply,Real.dist_eq,(P n).size_prior hp]
   exact sharp (h n) _
 · intro Q e' h'
   have t':=(t.add_const e').const_mul 6
   rw [zero_add] at t'
   exact le_of_tendsto_of_tendsto' (k.dist tendsto_const_nhds) t'
    (fun n => close_pair (h n) h' _)
end BSD.P2.Tape
end CurveBSD
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open MeasureTheory MeasureTheory Filter Topology Set Function Displacement
open scoped Pointwise
variable {F:Level} {p q:Profile} {x:F.Time} {ρ:Measure F.Time}
structure Center (q:Profile) (x:F.Time):Prop where
 reg:q.Regular F
 quiet:q.down F =ᶠ[𝓝 x] 0
 cont : ∀ᵐ y ∂(gammaTotal F),ContinuousAt (q.down F) (x*y)
lemma Test.center (t:Test F):Center t.p (1:F.Time):=
 ⟨t.reg,t.quiet,.of_forall fun _ => t.cont.continuousAt⟩
lemma sep_case (hd:p⊓q=0) (z):
  p z=0∨q z=0:=by
 have m:min (p z) (q z)=0:=congrArg (fun t:Profile => t z) hd
 exact (min_choice _ _).imp (fun h => h.symm.trans m) (fun h => h.symm.trans m)
lemma sep_ae (hd:p⊓q=0) : ∀ᵐ z,p z*q z=0:=
 .of_forall fun z => mul_eq_zero.mpr (sep_case hd z)
lemma ae_center (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0):
  ∀ᵐ x,0<p.down F x → Center q x:=by
 filter_upwards [Measure.ae_ae_of_ae_prod
  ((quasiMeasurePreserving_mul_right_prod (μ:=gammaTotal F)).ae
   (hq.bv.ae_continuousAt_down F))] with x hx hp'
 refine ⟨hq, ?_,hx⟩
 have s:LowerSemicontinuous (p.down F):=hp.lsc.lsc.comp F.continuous_liftTime
 filter_upwards [s x 0 hp'] with y hy
 exact (sep_case hd _).resolve_left hy.ne'
lemma Center.sep (h:Center q x):
  ∀ᶠ d in 𝓝[>] 0, ∀ p,Thin p x d → p⊓q=0:=by
 filter_upwards [tube_le_nhds h.quiet] with d hd p th
 refine le_antisymm (fun z => ?_) (le_inf th.cap.reg.nonneg h.reg.nonneg)
 rw [Profile.inf_apply,Profile.zero_apply,
  ← th.cap.reg.atLevel.down_resTime, ← h.reg.atLevel.down_resTime]
 by_cases hz:p.down F (F.resTime z)=0
 · exact (min_le_left ..).trans hz.le
 exact (min_le_right ..).trans (hd (th.region hz)).le
lemma Test.sep (t:Test F) : ∀ᶠ d in 𝓝[>] 0,pip F d⊓t.p=0:=by
 filter_upwards [t.center.sep,eventually_pos] with d hd pos
 exact hd _ (pip_thin pos)
lemma view_nonneg (hq:q.Regular F) (x:F.Time):0≤view q x:=
 fun _ => mul_nonneg (hq.nonneg _) x.R_pos.le
lemma view_meas (q:Profile) (x:F.Time):Measurable (view q x):=
 ((q.measurable_down F).comp (by fun_prop:Measurable (x * ·))).mul_const _
lemma Center.control (h:Center q x):
  ∃ J:Set F.Time,Good J ∧ ∃ b:ℝ, ∀ᶠ z in 𝓝 x,
   support (view q z)⊆J ∧ ∀ y,view q z y≤b:=by
 have c:=h.reg.compact.hasCompactSupport_down F
 obtain ⟨K,cp,int,sub⟩:=exists_compact_subset c.isClosed.isOpen_compl
  (notMem_tsupport_iff_eventuallyEq.mpr h.quiet)
 have g:Good (K⁻¹*tsupport (q.down F)):=
  ⟨cp.inv.mul c,fun w => (one_mem_inv_mul_iff.mp w)
   (disjoint_left.mpr fun _ hx hy => sub hy hx)⟩
 obtain ⟨r,hr⟩:=cp.bddAbove_image TimeType.continuous_R.continuousOn
 obtain ⟨b,hb⟩:=q.bounded
 refine ⟨_,g,b*r,?_⟩
 filter_upwards [mem_interior_iff_mem_nhds.mp int] with z hz
 refine ⟨fun y hy => ⟨z⁻¹,inv_mem_inv.mpr hz,z*y,subset_closure
  (left_ne_zero_of_mul hy),inv_mul_cancel_left ..⟩,
  fun _ => mul_le_mul ((le_abs_self _).trans (hb _)) (hr ⟨_,hz,rfl⟩)
   z.R_pos.le ((abs_nonneg _).trans (hb 1))⟩
lemma Center.high (h:Center q x):High (view q x):=by
 obtain ⟨J,g,b,w⟩:=h.control
 refine ⟨view_nonneg h.reg x,view_meas q x,g.tsupp w.self_of_nhds.1,
  ⟨_,w.self_of_nhds.2⟩,?_⟩
 filter_upwards [h.cont] with y c
 have s:ContinuousAt (fun z => q.down F (x*z)) y:=
  c.comp (continuousAt_const.mul continuousAt_id)
 exact (s.mul continuousAt_const).upperSemicontinuousAt
def pred (ρ:Measure F.Time) (q:Profile) (x:F.Time):=
 ∫ y,view q x y ∂ρ
lemma pred_nn (hq:q.Regular F) (x:F.Time):0≤pred ρ q x:=
 integral_nonneg (view_nonneg hq x)
lemma Center.pred_cont (h:Center q x) (le:ρ≤gammaTotal F):
  ContinuousAt (pred ρ q) x:=by
 obtain ⟨J,g,b,w⟩:=h.control
 have i:=((integrable_indicator_iff g.meas).mpr (integrableOn_const
  (C:=b) g.finite)).mono_measure le
 refine continuousAt_of_dominated
  (.of_forall fun z => (view_meas q z).aestronglyMeasurable) ?_ i ?_
 · filter_upwards [w] with z hz
   refine .of_forall fun y => ?_
   rw [Real.norm_of_nonneg (show 0≤_ from view_nonneg h.reg z y)]
   by_cases m:y∈J
   · rw [indicator_of_mem m]; exact hz.2 y
   · rw [indicator_of_notMem m]
     exact le_of_eq (not_not.mp fun ne => m (hz.1 ne))
 · filter_upwards [h.cont.filter_mono (ae_mono le)] with y c
   have s:ContinuousAt (fun z => q.down F (z*y)) x:=
    ContinuousAt.comp (f:=fun z => z*y) c (continuousAt_id.mul continuousAt_const)
   exact s.mul TimeType.continuous_R.continuousAt
def bill (ρ:Measure F.Time) (p q:Profile):=
 ∫ x,p.down F x*pred ρ q x
lemma slot_kernel (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0)
  (le:ρ≤gammaTotal F):
  Integrable (kernel F p q) (volume.prod ρ):=by
 have:=Measure.sigmaFinite_of_le _ le
 exact (hp.phase.off_diagonal hq.phase (sep_ae hd)).1.mono_measure
  (Measure.prod_mono le_rfl le)
lemma slot_integral (ρ:Measure F.Time) (p q:Profile):
  (fun x => p.down F x*pred ρ q x) =
   (fun x => ∫ y,kernel F p q (x,y) ∂ρ):=by
 ext
 rw [pred, ← integral_const_mul]
 congr 1
 ext
 simp only [view,kernel]
 ring
lemma pred_slot (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0)
  (le:ρ≤gammaTotal F):Integrable (fun x => p.down F x*pred ρ q x):=by
 have:=Measure.sigmaFinite_of_le _ le
 rw [slot_integral]
 exact (slot_kernel hp hq hd le).integral_prod_left
lemma bill_slot (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0)
  (le:ρ≤gammaTotal F):bill ρ p q = ∫ z,kernel F p q z ∂volume.prod ρ:=by
 have:=Measure.sigmaFinite_of_le _ le
 rw [bill,slot_integral,integral_prod _ (slot_kernel hp hq hd le)]
lemma bill_total (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0):
  bill (gammaTotal F) p q=p.contact q:=
 (bill_slot hp hq hd le_rfl).trans
  (hp.phase.off_diagonal hq.phase (sep_ae hd)).2.symm
lemma Center.price (h:Center q x) (le:ρ≤gammaTotal F) {ε:ℝ} (he:0<ε):
  ∀ᶠ d in 𝓝[>] 0, ∀ p,Thin p x d →
   |bill ρ p q-p.mu*pred ρ q x| ≤ p.mu*ε:=by
 have near:{y | |pred ρ q y-pred ρ q x| ≤ ε}∈𝓝 x:=
  (h.pred_cont le) (Metric.closedBall_mem_nhds _ he)
 filter_upwards [tube_le_nhds near,h.sep] with d low sep p th
 rw [bill,th.cap.reg.atLevel.mu_eq, ← integral_mul_const, ← integral_mul_const,
  ← integral_sub (pred_slot th.cap.reg h.reg (sep p th) le)
   ((p.integrable_down F).mul_const _), ← Real.norm_eq_abs]
 apply norm_integral_le_of_norm_le ((p.integrable_down F).mul_const _)
 refine .of_forall fun z => ?_
 rw [Real.norm_eq_abs, ← mul_sub,abs_mul,abs_of_nonneg (th.cap.down_nn z)]
 by_cases n:p.down F z=0
 · simp [n]
 exact mul_le_mul_of_nonneg_left (low (th.region n)) (th.cap.down_nn z)
lemma Center.price_total (h:Center q x) {ε:ℝ} (he:0<ε):
  ∀ᶠ d in 𝓝[>] 0, ∀ p,Thin p x d →
   |p.contact q-p.mu*pred (gammaTotal F) q x| ≤ p.mu*ε:=by
 filter_upwards [h.sep,h.price le_rfl he] with d hd hp p th
 rw [← bill_total th.cap.reg h.reg (hd p th)]
 exact hp p th
lemma Test.lim_price (t:Test F) (le:ρ≤gammaTotal F):
  Tendsto (fun d => bill ρ (pip F d) t.p/(pip F d).mu)
   (𝓝[>] 0) (𝓝 (∫ y,t.f y ∂ρ)):=by
 refine Metric.tendsto_nhds.mpr fun ε he => ?_
 filter_upwards [eventually_pos,t.center.price le (half_pos he)] with d hd h
 specialize h _ (pip_thin hd)
 rw [pred,view_one] at h
 apply lt_of_le_of_lt _ (half_lt_self he)
 rw [Real.dist_eq,div_sub' (pip_pos hd).ne',abs_div,abs_of_pos (pip_pos hd),
  div_le_iff₀' (pip_pos hd)]
 exact h
lemma Test.price (t:Test F):
  Tendsto (fun d => (pip F d).contact t.p/(pip F d).mu)
   (𝓝[>] 0) (𝓝 (∫ y,t.f y ∂(gammaTotal F))):=by
 refine (t.lim_price le_rfl).congr' ?_
 filter_upwards [eventually_pos,t.sep] with d hd sep
 rw [bill_total (pip_cap hd).reg t.reg sep]
open scoped ENNReal
def reverse (ρ:Measure F.Time):=
 (ρ.withDensity (fun x => ENNReal.ofReal x⁻¹.R)).map (·⁻¹)
lemma reverse_integral (ρ:Measure F.Time) {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  ∫⁻ x,f x ∂reverse ρ = ∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂ρ:=by
 rw [reverse,lintegral_map hf measurable_inv]
 exact lintegral_withDensity_eq_lintegral_mul _ (TimeType.measurable_R.comp measurable_inv).ennreal_ofReal (hf.comp measurable_inv)
lemma reverse_le (h:ρ≤gammaTotal F):reverse ρ≤gammaTotal F:=by
 apply Measure.le_iff.mpr
 intro s hs
 let f:F.Time → ℝ≥0∞ := s.indicator fun _ => 1
 have hf:Measurable f:=measurable_const.indicator hs
 suffices ∫⁻ x,f x ∂reverse ρ ≤ ∫⁻ x,f x ∂(gammaTotal F) by
  simpa [f,lintegral_indicator hs]
 rw [reverse_integral _ hf]
 refine (lintegral_mono' h le_rfl).trans_eq ?_
 rw [lintegral_gammaTotal,lintegral_gammaTotal]
 simp only [lintegral_gamma_inv F _ hf]
private lemma bill_wave (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0)
  (le:ρ≤gammaTotal F):
  ENNReal.ofReal (bill ρ p q) = ∫⁻ y,ENNReal.ofReal (wave F p q y) ∂ρ:=by
 have:=Measure.sigmaFinite_of_le _ le
 have i:=slot_kernel hp hq hd le
 rw [bill_slot hp hq hd le,integral_prod_symm _ i,
  ofReal_integral_eq_lintegral_ofReal i.integral_prod_right
   (.of_forall fun _ => integral_nonneg (fun _ => kernel_nonneg hp.nonneg hq.nonneg _))]
 rfl
lemma bill_nn (hp:p.Regular F) (hq:q.Regular F):0≤bill ρ p q:=
 integral_nonneg (fun _ => mul_nonneg (hp.nonneg _) (pred_nn hq _))
lemma bill_reverse (hp:p.Regular F) (hq:q.Regular F) (hd:p⊓q=0)
  (le:ρ≤gammaTotal F):
  bill (reverse ρ) p q=bill ρ q p:=by
 rw [← ENNReal.ofReal_eq_ofReal_iff (bill_nn hp hq) (bill_nn hq hp),
  bill_wave hp hq hd (reverse_le le),bill_wave hq hp (by rwa [inf_comm]) le,
  reverse_integral _ Off.measurable_wave.ennreal_ofReal]
 exact lintegral_congr fun x => by
  rw [← ENNReal.ofReal_mul x⁻¹.R_pos.le,Off.wave_inv,TimeType.inv_R,
   inv_mul_cancel_left₀ x.R_pos.ne']
lemma lim_integral {f:F.Time → ℝ} (h:High f) {t:ℕ → Test F}
  (lim:Tendsto (fun n => (t n).cls) atTop (𝓝 h.cls))
  (le:ρ≤gammaTotal F):
  Tendsto (fun n => ∫ y,(t n).f y ∂ρ) atTop (𝓝 (∫ y,f y ∂ρ)):=by
 rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
 refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
 rw [dist_eq_norm, ← integral_sub' ((t n).high.integrable.mono_measure le)
  (h.integrable.mono_measure le),Test.cls,High.cls,High.cls,distL]
 refine (norm_integral_le_integral_norm _).trans ?_
 simp only [Real.norm_eq_abs,Pi.sub_apply]
 exact integral_mono_measure le (.of_forall fun _ => abs_nonneg _)
  ((t n).high.integrable.sub h.integrable).abs
lemma ext_bill {σ:Measure F.Time} (h:ρ≤gammaTotal F) (k:σ≤gammaTotal F)
  (eq : ∀ p q,Profile.Regular F p → Profile.Regular F q → p⊓q=0 →
   bill ρ p q=bill σ p q):
  ρ=σ:=by
 have test (t:Test F):(∫ y,t.f y ∂ρ) = ∫ y,t.f y ∂σ:=by
  refine tendsto_nhds_unique ((t.lim_price h).congr' ?_) (t.lim_price k)
  filter_upwards [eventually_pos,t.sep] with d hd sep
  rw [eq _ _ (pip_cap hd).reg t.reg sep]
 have both {f:F.Time → ℝ} (g:High f):(∫ y,f y ∂ρ) = ∫ y,f y ∂σ:=by
  obtain ⟨t,_,lim⟩:=g.approx
  exact tendsto_nhds_unique ((lim_integral g lim h).congr fun n => test _) (lim_integral g lim k)
 have:=Measure.sigmaFinite_of_le _ h
 have:=Measure.sigmaFinite_of_le _ k
 ext s hs
 rw [← measure_sdiff_null (Measure.absolutelyContinuous_of_le h (gammaTotal_one F)),
  ← measure_sdiff_null (Measure.absolutelyContinuous_of_le k (gammaTotal_one F))]
 have m:=hs.diff (measurableSet_singleton 1)
 rw [m.measure_eq_iSup_isCompact ρ,m.measure_eq_iSup_isCompact σ]
 refine iSup_congr fun J => iSup_congr fun sub => iSup_congr fun cp => ?_
 have good:Good J:=⟨cp,fun j => (sub j).2 rfl⟩
 have fin:=lt_top_iff_ne_top.mpr good.finite
 rw [← ENNReal.toReal_eq_toReal_iff' ((h J).trans_lt fin).ne ((k J).trans_lt fin).ne]
 simpa [integral_indicator good.meas,Measure.real] using both (good.high zero_le_one)
lemma inversion (le:ρ≤gammaTotal F)
  (sym : ∀ p q,Profile.Regular F p → Profile.Regular F q → p⊓q=0 →
   bill ρ p q=bill ρ q p):
  reverse ρ=ρ:=
 ext_bill (reverse_le le) le fun p q hp hq hd =>
  (bill_reverse hp hq hd le).trans (sym p q hp hq hd).symm
end Wild
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Topology Row
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [Places F] {v:FPlace F}
instance:Nonempty Tick:=⟨⟨⟨0,1,1⟩,1⟩⟩
def east:Axis:=⟨EuclideanSpace.basisFun (Fin 4) ℝ 0,by simp⟩
def north:Axis:=⟨EuclideanSpace.basisFun (Fin 4) ℝ 1,by simp⟩
@[simp] lemma east_north:inner ℝ (east:Base) (north:Base)=0:=by
 dsimp only [east,north]; rw [OrthonormalBasis.inner_eq_ite]; simp
@[simp] lemma north_east:inner ℝ (north:Base) (east:Base)=0:=by
 rw [real_inner_comm,east_north]
def coeff (v:FPlace F):𝓞 F →+* CPlus v.p:=
 (CPlus.embed v).comp (algebraMap _ _)
lemma norm_coeff (v:FPlace F) (r:𝓞 F) : ‖coeff v r‖ ≤ 1:=by
 change ‖CPlus.embed v ↑r‖ ≤ 1
 rw [CPlus.norm_embed]
 exact (v.norm_le_one_iff _).mpr (v.toPrime.valuation_le_one r)
def Draw.tf (i:Draw v):BSD.Flat.TF Point (CPlus v.p):=
 (supply F).loc v i.t i.ω
lemma Site.U_top (σ:Scale) (z:Site v):
  Tendsto (fun i:Draw v => U σ i.toShot) z.u atTop:=
 (tickAt_U σ z.n).comp z.tick
lemma Site.temp (z:Site v):Tendsto (fun i:Draw v => (i.t:ℝ)) z.u atTop:=
 uTemp_real.comp ((tickAt_t _).comp z.tick)
def Site.siteMap (σ:Scale) (z:Site v):
  SiteMap Tick (𝓞 F) (Draw v) (CPlus v.p) where
 u:=z.u
 e:=east
 L i:=U σ i.toShot
 t i:=i.t
 p:=Draw.tf
 L_pos i:=U_pos ..
 t_pos i:=by positivity
 scale:=(z.U_top σ).atTop_mul_atTop₀ z.temp
 realizes i:=(supply F).loc_realizes v i.t i.ω
 large i:=(supply F).loc_large v i.t i.ω
 temp i:=(supply F).loc_temp v i.t i.ω
 invariant i:=(supply F).loc_invariant v i.t i.ω
 norm_surj h:=CPlus.exists_norm_eq _ h
 σ:=Draw.toTick
 ϕ:=coeff v
 integral:=norm_coeff v
def Slow (A:Shape Tick):Prop:=
 ∀ b:Shot,Tendsto (fun t:Temp => Real.log (A.card ⟨b,t⟩)/t) uTemp (𝓝 0)
open CategoryTheory MonoidalCategory H2
variable {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} {X Y:m.rig (𝓞 F)}
abbrev Site.atlas (σ:Scale) (z:Site v) (m:Menu Tick):=
 (z.siteMap σ).stage m
abbrev Trail (σ:Scale) (s:Finset (FPlace F)) (X:m.rig (𝓞 F)):=
 ∀ v:s, ∀ z:Site v.val,ℝ → (z.atlas σ m).geo.pt X
namespace Trail
def tensor (x:Trail σ s X) (y:Trail σ s Y):Trail σ s (X ⊗ Y):=
 fun v z t => (BSD.H2.Device.ten _ (x v z t) (y v z t))
def sym (x:Trail σ s X) (e:X ≅ Y):Trail σ s Y:=
 fun v z t => (BSD.H2.Device.act _ e (x v z t))
def dil (x:Trail σ s X) (c:ℝ):Trail σ s X:=
 fun v z t => x v z (c*t)
def basis (σ:Scale) (s:Finset (FPlace F)) (X:m.rig (𝓞 F)) {A}
  (e:Coords X.shape A (𝓞 F)) (f:Score A):Trail σ s X:=
 fun _ z t => (z.atlas σ m).basis X e (t•f)
def Agree (x y:Trail σ s X):Prop:=
 ∀ᶠ n in σ.f, ∀ v r, ∀ t≥(0:ℝ),x v ⟨n,r⟩ t=y v ⟨n,r⟩ t
end Trail
def Tester (x:Trail σ s X):Prop:=
 ∃ A, ∃ (e:Coords X.shape A (𝓞 F)) (f:Score A),e.Small∧x.Agree (.basis σ s X e f)
def fee {Z:Type*} [MetricSpace Z] [Zero Z] (a:ℝ → Z) (b:Z):ℝ:=
 limUnder atTop fun t => (dist (a t) 0^2-dist (a t) b^2)/(2*t)
def Follows (x y:Trail σ s X) (p:ℝ):Prop:=
 ∀ c>(0:ℝ), ∀ ε>(0:ℝ), ∀ᶠ n in σ.f, ∀ v r,
  ∑ w:s,wf w.val*sampleMean w.val (fun r' =>
   fee (x w ⟨n,r'⟩) (y w ⟨n,r'⟩ 1)) ≤
  p+ε+(∑ w∈s,wf w)/c*fee (x v ⟨n,r⟩) (y v ⟨n,r⟩ c)
def Trail.Straight (x:Trail σ s X):Prop:=
 ∀ᶠ n in σ.f, ∃ b:ℝ, ∀ v r,
  x v ⟨n,r⟩ 0=0 ∧
  CAT.Ray (x v ⟨n,r⟩) (dist (x v ⟨n,r⟩ 1) 0) ∧
  vol (x v ⟨n,r⟩ 1)=b
abbrev Wagon (s:Finset (FPlace F)) (A:Shape Tick):=
 ℝ → ∀ v:s,Scroll A (CPlus v.val.p)
def RealizesAt (σ:Scale) (X:m.rig (𝓞 F)) (z:Site v)
  (b:Scroll X.shape (CPlus v.p)) (x:(z.atlas σ m).geo.pt X) (d c:ℝ):Prop:=
 let a:=z.siteMap σ
 let y:a.RowType X:=fun i => b i.toTick
 ∃ g:a.RowType X,a.Pair y g∧(z.atlas σ m).eval X g=x ∧
  a.quote y (.origin _) d≤c ∧
  a.quote (.origin _) g d≤c
structure Fit (x:Trail σ s X) (b:Wagon s X.shape):Prop where
 straight:x.Straight
 represents : ∀ d>(0:ℝ), ∃ C:ℝ, ∀ᶠ n in σ.f, ∀ (v:s) r, ∀ t>(0:ℝ),
  let z:Site v.val:=⟨n,r⟩
  RealizesAt (m:=m) (v:=v.val) σ X z (b t v) (x v z t) (t*d) (t*C)
section
variable {x x' x'':Trail σ s X}
lemma Trail.Agree.symm (h:x.Agree x'):x'.Agree x:=by
 filter_upwards [h] with n hn v r t ht using (hn v r t ht).symm
lemma Tester.tensor {y:Trail σ s Y} (h:Tester x) (k:Tester y):
  Tester (x.tensor y):=by
 obtain ⟨_,d,f,a,h⟩:=h
 obtain ⟨_,e,g,b,k⟩:=k
 refine ⟨_,d.kron e,f.kron g,a.kron b, ?_⟩
 filter_upwards [h,k] with n hn kn v r t ht
 rw [Trail.tensor,hn v r t ht,kn v r t ht]
 unfold Trail.basis
 rw [← Score.kron_smul]
 exact (Stage.basis_kron ..).symm
lemma Tester.sym (h:Tester x) (e:X ≅ Y):
  Tester (x.sym e):=by
 obtain ⟨_,d,f,a,h⟩:=h
 refine ⟨_,(Coords.iso e).mul d,f, .mul (.iso e) a, ?_⟩
 filter_upwards [h] with n hn v r t ht
 rw [Trail.sym,hn v r t ht]
 exact (Stage.basis_act ..).symm
lemma Tester.blk {Z} {y:Trail σ s Y} (h:Tester x) (k:Tester y) (p:SumFrame X Y Z):
  Tester (fun v z t => (BSD.H2.Raw.blk _ p (x v z t) (y v z t)):Trail σ s Z):=by
 obtain ⟨_,d,f,a,h⟩:=h
 obtain ⟨_,e,g,b,k⟩:=k
 refine ⟨_,(Coords.frame p).mul (d.bidi e),f.concat g, .mul (.frame p) (a.bidi b), ?_⟩
 filter_upwards [h,k] with n hn kn v r t ht
 rw [hn v r t ht,kn v r t ht]
 unfold Trail.basis
 rw [← Score.concat_smul]
 exact (Stage.basis_blk ..).symm
lemma Tester.dil (h:Tester x) {c:ℝ} (hc:0≤c):Tester (x.dil c):=by
 obtain ⟨_,d,f,a,h⟩:=h
 refine ⟨_,d,c•f,a, ?_⟩
 filter_upwards [h] with n hn v r t ht
 rw [Trail.dil,hn v r _ (mul_nonneg hc ht),Trail.basis,Trail.basis,smul_smul,mul_comm t]
lemma Tester.zero:
  Tester (fun _ _ _ => 0:Trail σ s X):=by
 refine ⟨_,.refl _ _,0,.refl,Eventually.of_forall fun _ _ _ _ _ => ?_⟩
 simp [Trail.basis]
lemma Tester.shift (h:Tester x) (c:ℝ):
  Tester (fun v z t => H2.shift (t*c) (x v z t):Trail σ s X):=by
 obtain ⟨_,d,f,a,h⟩:=h
 refine ⟨_,d,f + .const _ c,a, ?_⟩
 filter_upwards [h] with n hn v r t ht
 rw [hn v r t ht,Trail.basis,Trail.basis,smul_add, ← Stage.basis_shift]
 rfl
end
end CurveBSD.BSD.H.Approx
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Topology Row H2
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory
variable {F:Type} [Field F] [NumberField F] [Places F] {v:FPlace F}
 {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} {X Y:m.rig (𝓞 F)}
 {x x':Trail σ s X} {y:Trail σ s Y}
lemma vol_ray {Z:Type*} [Lattice Z] [Shifted Z] [MetricSpace Z]
  [Loose Z] [Zero Z] [Based Z] [CAT.CAT0 Z] {p:ℝ → Z} {a:ℝ}
  (h:CAT.Ray p a) (e:p 0=0) {t:ℝ} (ht:0≤t):
  vol (p t)=t*vol (p 1):=by
 have f {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
   vol (p r)=r/s*vol (p s):=by
  have l:=CAT.in_div hr hs
  rw [(h.radial_div hr hs).eq_mix l,vol_mix l,e,vol_zero,mul_zero,zero_add]
 rcases le_total t 1 with l|l
 · rw [f ht l,div_one]
 · rw [f zero_le_one l]
   have:0<t:=by linarith
   field_simp
namespace Trail.Straight
lemma congr (h:x.Straight) (e:x.Agree x'):x'.Straight:=by
 filter_upwards [h,e] with n h e
 obtain ⟨b,h⟩:=h
 refine ⟨b,fun v r => ?_⟩
 obtain ⟨o,k,w⟩:=h v r
 specialize e v r
 rw [← e 1 zero_le_one, ← e 0 le_rfl]
 refine ⟨o,fun p q hp hq => ?_,w⟩
 rw [← e p hp, ← e q hq,k hp hq]
lemma tensor (h:x.Straight) (k:y.Straight):(x.tensor y).Straight:=by
 unfold Trail.tensor
 filter_upwards [h,k] with n h k
 obtain ⟨b,h⟩:=h
 obtain ⟨d,k⟩:=k
 refine ⟨b+d,fun v r => ?_⟩
 obtain ⟨o,h,w⟩:=h v r
 obtain ⟨o',k,w'⟩:=k v r
 refine ⟨by rw [o,o',Raw.ten_zero_zero],fun p q hp hq => ?_,by rw [Raw.vol_ten,w,w']⟩
 apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
 dsimp only
 rw [Stage.dist_ten_sq,mul_pow,sq_abs,
  ← Raw.ten_zero_zero _ X Y,Stage.dist_ten_sq,
  vol_zero,vol_zero,
  vol_ray h o hp,vol_ray h o hq,vol_ray k o' hp,vol_ray k o' hq,
  h hp hq,k hp hq,mul_pow,mul_pow,sq_abs]
 ring
lemma dil (h:x.Straight) {c:ℝ} (hc:0≤c):(x.dil c).Straight:=by
 unfold Trail.dil
 filter_upwards [h] with n h
 obtain ⟨b,h⟩:=h
 refine ⟨c*b,fun v r => ?_⟩
 obtain ⟨o,h,w⟩:=h v r
 rw [mul_one,mul_zero]
 refine ⟨o,fun p q hp hq => ?_,by rw [vol_ray h o hc,w]⟩
 dsimp only
 have e:=h.dist_zero hc
 rw [o,dist_comm] at e
 rw [h (mul_nonneg hc hp) (mul_nonneg hc hq),e, ← mul_sub,abs_mul,abs_of_nonneg hc]
 ring
lemma basis {A} (e:Coords X.shape A (𝓞 F)) (f:Score A):
  (Trail.basis σ s X e f).Straight:=by
 unfold Trail.basis
 refine Eventually.of_forall fun n =>
  ⟨limUnder (tickAt n) (fun i => (∑ b,f i b)/A.card i),fun v r => ?_⟩
 let z:Site v.val:=⟨n,r⟩
 dsimp only
 rw [one_smul,zero_smul]
 refine ⟨Stage.basis_zero .., fun p q _ _ => Stage.dist_basis_smul .., Eq.symm ?_⟩
 have eu:Ultrafilter.map Draw.toTick z.u=tickAt n:=Ultrafilter.eq_of_le z.tick
 apply Tendsto.limUnder_eq
 rw [← eu,Ultrafilter.coe_map,tendsto_map'_iff]
 exact Stage.vol_basis (z.atlas σ m) X e f
end Trail.Straight
variable {b:Wagon s X.shape} {c:Wagon s Y.shape}
def Wagon.tensor {A B} (b:Wagon s A) (c:Wagon s B):Wagon s (A*B):=
 fun t v => (b t v).tensor (c t v)
def Wagon.dil {A} (b:Wagon s A) (c:ℝ):Wagon s A:=
 fun t v => b (c*t) v
def Wagon.act {A B} (b:Wagon s A) (e:Mat B A (𝓞 F)):Wagon s B:=
 fun t v => (b t v).act (Mat.map (coeff v.val) e)
def Wagon.chart (σ:Scale) (s:Finset (FPlace F)) {A B}
  (e:Coords A B (𝓞 F)) (f:Score B):Wagon s A:=
 fun t v i => Factor.of (.leg 0 (fun d => U σ i.toShot*(t*f i d)))
  (Mat.map (coeff v.val) e.mat i)
variable {z:Site v}
abbrev Site.left (z:Site v) (σ:Scale) (X:m.rig (𝓞 F))
  (b:Scroll X.shape (CPlus v.p)):(z.siteMap σ).RowType X:=
 fun i => b i.toTick
lemma Site.chart (z:Site v) {s:Finset (FPlace F)} (h:v∈s) (t:ℝ)
  {A} (e:Coords X.shape A (𝓞 F)) (f:Score A):
  z.left σ X (Wagon.chart σ s e f t ⟨v,h⟩) =
   (z.siteMap σ).table e (t•f):=rfl
lemma Site.moment (z:Site v) {y x x':(z.siteMap σ).RowType X}
  (h:(z.siteMap σ).Pair y x) (h':(z.siteMap σ).Aligned x') {d:ℝ} (hd:0<d):
  ∃ p:ℝ,(z.siteMap σ).quote y x' d=p ∧
   Moment ((z.atlas σ m).eval X x) ((z.atlas σ m).eval X x') d p:=
 let A:=z.atlas σ m
 ⟨_,(A.coe_quote X h h' hd).symm,A.integrable_exp X h h' hd,(A.exp_quote X h h' hd).symm⟩
namespace RealizesAt
variable {u:Scroll X.shape (CPlus v.p)} {w:(z.atlas σ m).geo.pt X} {d r:ℝ}
lemma moments (h:RealizesAt σ X z u w d r) (hd:0<d):
  (∃ p,Moment w 0 d p∧p≤r) ∧ ∃ p,Moment 0 w d p∧p≤r:=by
 obtain ⟨x,h,rfl,h1,h2⟩:=h
 have o:=(z.atlas σ m).pair_origin X
 obtain ⟨p,e,mp⟩:=z.moment h o.aligned hd
 obtain ⟨q,k,mq⟩:=z.moment o h.aligned hd
 rw [Stage.eval_origin] at mp mq
 exact ⟨⟨p,mp,EReal.coe_le_coe_iff.mp (le_trans e.symm.le h1)⟩,
  ⟨q,mq,EReal.coe_le_coe_iff.mp (le_trans k.symm.le h2)⟩⟩
private lemma of_pair (hd:0<d) {x:(z.siteMap σ).RowType X}
  (h:(z.siteMap σ).Pair (z.left σ X u) x) (e:(z.atlas σ m).eval X x=w)
  (light : ∀ p q,Moment w 0 d p → Moment 0 w d q → p≤r∧q≤r):
  RealizesAt σ X z u w d r:=by
 have o:=(z.atlas σ m).pair_origin X
 obtain ⟨p,j,mp⟩:=z.moment h o.aligned hd
 obtain ⟨q,k,mq⟩:=z.moment o h.aligned hd
 rw [Stage.eval_origin,e] at mp mq
 have l:=light p q mp mq
 exact ⟨x,h,e,j.le.trans (EReal.coe_le_coe_iff.mpr l.1),k.le.trans (EReal.coe_le_coe_iff.mpr l.2)⟩
end RealizesAt
open MeasureTheory in
private lemma Moment.upper {Z:Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]
  (mass1:mass Z=1) {u w:Z} {d p r:ℝ}
  (h : Moment u w d p) (hd : 0 < d) (le : w ≤ shift r u) : p ≤ r := by
 have l:=integral_mono_ae h.integrable (integrable_const (Real.exp (r/d))) <|
  (disp_ae_upper le).mono fun _ e => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right e hd.le)
 rwa [h.integral,integral_const,disp_real_univ,mass1,one_smul,Real.exp_le_exp,
  div_le_div_iff_of_pos_right hd] at l
namespace Fit
lemma congr (h:Fit x b) (e:x.Agree x'):Fit x' b:=by
 refine ⟨h.straight.congr e,fun d hd => ?_⟩
 obtain ⟨C,g⟩:=h.represents d hd
 refine ⟨C, ?_⟩
 filter_upwards [e,g] with n e g v r t ht
 dsimp only
 rw [← e v r t ht.le]
 exact g v r t ht
lemma dil (h:Fit x b) {c:ℝ} (hc:0<c):
  Fit (x.dil c) (b.dil c):=by
 refine ⟨h.straight.dil hc.le,fun d hd => ?_⟩
 obtain ⟨C,g⟩:=h.represents (d/c) (by positivity)
 refine ⟨c*C, ?_⟩
 filter_upwards [g] with n g v r t ht
 have i:=g v r (c*t) (by positivity)
 rw [show c*t*(d/c)=t*d by field_simp,mul_comm c t,mul_assoc t] at i
 unfold Wagon.dil Trail.dil
 rw [mul_comm c t]
 exact i
lemma basis {A} (e:Coords X.shape A (𝓞 F)) (f:Score A):
  Fit (.basis σ s X e f) (.chart σ s e.dual (-f)):=by
 refine ⟨Trail.Straight.basis .., fun d hd => ?_⟩
 obtain ⟨B,l⟩:=f.bound
 refine ⟨B,Eventually.of_forall fun n v r t ht => ?_⟩
 let z:Site v.val:=⟨n,r⟩
 let R:=z.atlas σ m
 refine RealizesAt.of_pair (x:=(z.siteMap σ).table e (t•f)) (by positivity) ?_ rfl ?_
 · rw [Site.chart,smul_neg]
   exact R.pair_table ..
 · intro p q h k
   obtain ⟨a,b⟩:=R.bound_basis X e (t•f) (c:=t*B) (fun i d => by
    rw [Score.smul_apply,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (l ..) ht.le)
   refine ⟨h.upper (R.geo.mass_eq _) (by positivity) ?_,
    k.upper (R.geo.mass_eq _) (by positivity) b⟩
   simpa using! monotone_shift (t*B) a
end Fit
section Tensor
variable {I K:Type} [NormedField K] {A B:Shape I}
lemma record_xy {D L R:Type} (p:Point) (f:D → L) (g:D → R):
  (Factor.record p (fun i => (f i,g i)):Factor Point K D) =
   Factor.record p f*Factor.record p g:=by
 let a:Factor Point K D:=Factor.record p (fun i => (f i,g i))
 let b:Factor Point K D:=Factor.record p f
 let c:Factor Point K D:=Factor.record p g
 have af:a*b=a:=Factor.Holds.mul_record fun _ _ e =>
  congrArg Prod.fst (Factor.holds_record (K:=K) p (fun i => (f i,g i)) e)
 have ag:a*c=a:=Factor.Holds.mul_record fun _ _ e =>
  congrArg Prod.snd (Factor.holds_record (K:=K) p (fun i => (f i,g i)) e)
 calc
  a=b*c*a:=by rw [mul_comm _ a, ← mul_assoc,af,ag]
  _=b*c:=Factor.Holds.mul_record fun _ _ e => Prod.ext
   ((Factor.holds_record (K:=K) p f).mul c e)
   ((Factor.holds_record (K:=K) p g).dvd (dvd_mul_left _ b) e)
lemma tensor_origin:
  (Scroll.origin A:Scroll A K).tensor (.origin B) = .origin (A*B):=by
 funext i; exact (record_xy 0 Prod.fst Prod.snd).symm
lemma quote_tensor (S:Setup I K) (ha : ∀ i,0<A.card i) (hb : ∀ i,0<B.card i)
  {u v:Scroll A K} {u' v':Scroll B K} {d p q:ℝ}
  (h:S.quote u v d=p) (k:S.quote u' v' d=q):
  S.quote (u.tensor u') (v.tensor v') d=((p+q:ℝ):EReal):=by
 refine tendsto_nhds_unique (S.tendsto_quote ..) ?_
 have i:=S.tendsto_quote u v d
 have j:=S.tendsto_quote u' v' d
 rw [h] at i
 rw [k] at j
 have t:Tendsto (fun r => S.bill u v d r+S.bill u' v' d r)
   S.u (𝓝 ((p+q:ℝ):EReal)):=by
  rw [EReal.coe_add]
  exact (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp (i.prodMk_nhds j)
 refine t.congr fun i => ?_
 have e:S.test (u.tensor u') (v.tensor v') d i =
   Factor.pull Prod.fst (S.test u v d i)*Factor.pull Prod.snd (S.test u' v' d i):=by
  simp only [Setup.test,Scroll.tensor_apply,map_mul,Factor.pull_map]
  exact mul_mul_mul_comm ..
 unfold Setup.bill
 rw [e,Factor.price_prod,EReal.add_div_of_nonneg_right (by exact_mod_cast (S.L_pos i).le),
  Shape.card_mul,Nat.cast_mul,Real.log_mul
   (by exact_mod_cast (ha i).ne') (by exact_mod_cast (hb i).ne'),
  mul_add,EReal.coe_add,EReal.add_sub_add_comm (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])]
end Tensor
lemma RealizesAt.tensor {u:Scroll X.shape (CPlus v.p)} {w:Scroll Y.shape (CPlus v.p)}
  {a:(z.atlas σ m).geo.pt X} {b:(z.atlas σ m).geo.pt Y} {d p q:ℝ} (hd:0<d)
  (h:RealizesAt σ X z u a d p) (k:RealizesAt σ Y z w b d q):
  RealizesAt σ (X ⊗ Y) z (u.tensor w) ((BSD.H2.Device.ten _ a b)) d (p+q):=by
 obtain ⟨u',hu,rfl,i,j⟩:=h
 obtain ⟨w',hw,rfl,i',j'⟩:=k
 let R:=z.atlas σ m
 refine ⟨_,R.pair_tensor X Y hu hw,R.eval_tensor X Y hu.aligned hw.aligned, ?_, ?_⟩
 · obtain ⟨r,e,_⟩:=z.moment hu (R.pair_origin X).aligned hd
   obtain ⟨s,f,_⟩:=z.moment hw (R.pair_origin Y).aligned hd
   rw [e] at i; rw [f] at i'
   have l:=quote_tensor _ (by exact fun _ => Reg.pos X _) (by exact fun _ => Reg.pos Y _) e f
   rw [tensor_origin,EReal.coe_add] at l
   rw [EReal.coe_add]
   exact l.le.trans (add_le_add i i')
 · obtain ⟨r,e,_⟩:=z.moment (R.pair_origin X) hu.aligned hd
   obtain ⟨s,f,_⟩:=z.moment (R.pair_origin Y) hw.aligned hd
   rw [e] at j; rw [f] at j'
   have l:=quote_tensor _ (by exact fun _ => Reg.pos X _) (by exact fun _ => Reg.pos Y _) e f
   rw [tensor_origin,EReal.coe_add] at l
   rw [EReal.coe_add]
   exact l.le.trans (add_le_add j j')
lemma Fit.tensor (h:Fit x b) (k:Fit y c):Fit (x.tensor y) (b.tensor c):=by
 refine ⟨h.straight.tensor k.straight,fun d hd => ?_⟩
 obtain ⟨A,l⟩:=h.represents d hd
 obtain ⟨B,r⟩:=k.represents d hd
 refine ⟨A+B, ?_⟩
 filter_upwards [l,r] with n l r v s t ht
 rw [mul_add]
 exact (l v s t ht).tensor (by positivity) (r v s t ht)
open MeasureTheory
section Crop
variable {Z:Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]
lemma Moment.area {u w:Z} {p:ℝ} (h:Moment u w 1 p):
  area w u≤2*Real.exp p:=by
 obtain ⟨i,j⟩:=h
 simp only [div_one] at i j
 rw [← disp_sq_pos, ← j, ← integral_const_mul]
 apply integral_mono (sq_pos_aux u w).1 (i.const_mul _)
 intro t
 change t⁺ ^ 2≤_
 rcases le_total 0 t with l|l
 · rw [posPart_of_nonneg l]
   have:=Real.pow_div_factorial_le_exp _ l 2
   norm_num [Nat.factorial] at this
   linarith
 · simp [posPart_of_nonpos l,(Real.exp_pos _).le]
lemma Moment.crop [Tight Z] {u w:Z} {p q C:ℝ} (h:Moment u w 1 p)
  (k:Moment w u 1 q) (l:p≤C) (l':q≤C) (r:ℝ):
  dist (crop w r u) u≤2*Real.sqrt (2*Real.exp (C-r)):=by
 rw [two_mul,H2.crop]
 refine (dist_triangle _ (u⊓shift r w) u).trans ?_
 refine add_le_add ((dist_inf_right_le ..).trans ?_) ?_
 · rw [dist_comm,Real.le_sqrt dist_nonneg (by positivity), ← (near u _).area_sup]
   apply (h.shift_right (-r)).area.trans
   gcongr
   linarith
 · rw [dist_comm,Real.le_sqrt dist_nonneg (by positivity), ← (near u _).area_inf]
   apply (k.shift_left r).area.trans
   gcongr
end Crop
lemma Fit.bounded (h:Fit x b):
  ∃ C:ℝ, ∀ᶠ n in σ.f, ∀ v r,dist (x v ⟨n,r⟩ 1) 0≤C:=by
 obtain ⟨C,g⟩:=h.represents _ one_pos
 refine ⟨2*Real.sqrt (2*Real.exp C), ?_⟩
 filter_upwards [g] with n g v r
 specialize g v r _ one_pos
 rw [one_mul,one_mul] at g
 obtain ⟨⟨_,p,l⟩,_,q,l'⟩:=g.moments one_pos
 rw [dist_comm]
 simpa [crop] using p.crop q l l' 0
lemma Fit.tight (h:Fit x b) {t:ℝ} (ht:0≤t) {ε:ℝ} (he:0<ε):
  ∃ C:ℝ,0≤C ∧ ∀ᶠ n in σ.f, ∀ v r,
   dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t)≤ε:=by
 rcases ht.eq_or_lt with ht|ht
 · refine ⟨0,le_rfl, ?_⟩
   filter_upwards [h.straight] with n g v r
   obtain ⟨_,g⟩:=g
   rw [← ht,(g v r).1,crop_self _ le_rfl,dist_self]
   exact he.le
 obtain ⟨C,g⟩:=h.represents t⁻¹ (by positivity)
 have l:=Real.tendsto_exp_atBot.comp
  (show Tendsto (fun r => t*C-r) atTop atBot from tendsto_atBot.2 <| fun r =>
   (eventually_ge_atTop (t*C-r)).mono fun _ => sub_le_comm.mp)
 have k:=(l.const_mul 2).sqrt.const_mul 2
 rw [mul_zero,Real.sqrt_zero,mul_zero] at k
 obtain ⟨R,hR,l⟩:=((eventually_ge_atTop 0).and (k.eventually (ge_mem_nhds he))).exists
 refine ⟨R,hR,?_⟩
 filter_upwards [g] with n g v r
 specialize g v r t ht
 rw [mul_inv_cancel₀ ht.ne'] at g
 obtain ⟨⟨_,p,j⟩,_,q,j'⟩:=g.moments one_pos
 exact (p.crop q j j' R).trans l
end CurveBSD.BSD.H.Approx
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Topology Row H2
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory
variable {F:Type} [Field F] [NumberField F] [Places F] {v:FPlace F}
 {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} {X Y:m.rig (𝓞 F)}
 {x x':Trail σ s X} {y:Trail σ s Y}
def total (s:Finset (FPlace F)) := ∑ v∈s,wf v
lemma total_pos (h:s.Nonempty):0<total s:=
 Finset.sum_pos (fun v _ => wf_pos v) h
lemma total_eq:total s = ∑ v:s,wf v.val:=(Finset.sum_attach ..).symm
structure Reading (s:Finset (FPlace F)) where
 val : ∀ v:s,Draw v.val → ℝ
 dom : ∀ v,Dom (val v)
namespace Reading
variable (x:Reading s)
def expected (b:Shot) (v:s) (c : ∀ t,Mean (Coin v.val t)):=
 limUnder uTemp (fun t => c t (fun ω => x.val v ⟨⟨b,t⟩,ω⟩))
def full (b:Shot) (v:s):=
 x.expected b v ((supply F).mean v.val)
def site (v:s) (z:Site v.val):=limUnder z.u (x.val v)
def mean (v:s) (n:ℕ):=sampleMean v.val (fun r => x.site v ⟨n,r⟩)
def Compare (y:Reading s) (b:Shot) (p:ℝ):Prop:=
 ∀ v:s, ∀ r:Reweight v.val,
  total s*x.expected b v r.mean≤(∑ w:s,wf w.val*y.full b w)+p
lemma expected_limit (b:Shot) (v:s) (c : ∀ t,Mean (Coin v.val t)):
  Tendsto (fun t => c t (fun ω => x.val v ⟨⟨b,t⟩,ω⟩)) uTemp (𝓝 (x.expected b v c)):=
 converges_dom uTemp ⟨_,fun t => (c t).abs_le_of (fun _ => (x.dom v).choose_spec _)⟩
lemma site_limit (v:s) (z:Site v.val):Tendsto (x.val v) z.u (𝓝 (x.site v z)):=
 converges_dom _ (x.dom v)
lemma mean_limit (v:s) (n:ℕ):
  Tendsto (fun d:Draft => x.full (d.shoot n) v) uDraft (𝓝 (x.mean v n)):=
 sampleMean_eq n (x.dom v)
private lemma pick_limit (v:s) (z:Site v.val):
  Tendsto (fun d => limUnder (z.sample d).u (x.val v∘Toss.draw (d.shoot z.n)))
   uDraft (𝓝 (x.site v z)):=by
 rw [tendsto_order]
 have h:=tendsto_order.mp (x.site_limit v z)
 have l (d):=converges_dom (z.sample d).u ((x.dom v).comp (Toss.draw (d.shoot z.n)))
 constructor
 · intro a ha
   obtain ⟨b,i,j⟩:=exists_between ha
   filter_upwards [Site.eventually.mp (h.1 _ j)] with d hd
   exact i.trans_le (ge_of_tendsto (l d) (hd.mono fun _ h => h.le))
 · intro a ha
   obtain ⟨b,i,j⟩:=exists_between ha
   filter_upwards [Site.eventually.mp (h.2 _ i)] with d hd
   exact lt_of_le_of_lt (le_of_tendsto (l d) (hd.mono fun _ h => h.le)) j
lemma draft_shot {P:Shot → Prop}:
  (∀ᶠ b in (shot σ).toFilter,P b) ↔ ∀ᶠ n in σ.f, ∀ᶠ d in uDraft.toFilter,P (d.shoot n):=Iff.rfl
lemma lift (y:Reading s) {p:ℝ} (h : ∀ᶠ b in (shot σ).toFilter,x.Compare y b p):
  ∀ᶠ n in σ.f, ∀ v r,
   total s*x.site v ⟨n,r⟩≤(∑ w:s,wf w.val*y.mean w n)+p:=by
 rw [draft_shot] at h
 filter_upwards [h] with n h v r
 refine le_of_tendsto_of_tendsto ((x.pick_limit v ⟨n,r⟩).const_mul _)
  ((tendsto_finsetSum _ fun w _ => (y.mean_limit w n).const_mul (wf w.val)).add_const p) ?_
 have t:=total_pos (s:=s) ⟨_,v.property⟩
 filter_upwards [h] with d h
 rw [← le_div_iff₀' t]
 apply Pick.bound _ ((x.dom v).comp _)
 exact fun r => (le_div_iff₀' t).mpr (h v r)
end Reading
structure Target (X:m.rig (𝓞 F)) where
 col:Shape Tick
 e:Coords X.shape col (𝓞 F)
 f:Score col
 cheap:e.Small
 B:ℝ
 nonneg:0≤B
 bound : ∀ i a, |f i a| ≤ B
namespace Target
variable (T:Target X)
def trail (σ:Scale) (s:Finset (FPlace F)):Trail σ s X:=
 .basis σ s X T.e T.f
lemma straight (σ:Scale) (s:Finset (FPlace F)):(T.trail σ s).Straight:=
 Trail.Straight.basis ..
lemma bounded (v:s) (z:Site v.val) {c:ℝ} (hc:0≤c):
  shift (-(c*T.B)) 0≤T.trail σ s v z c ∧
   T.trail σ s v z c ≤ shift (c*T.B) 0 := by
 refine Stage.bound_basis _ X T.e _ ?_
 intro i a
 rw [Score.smul_apply,abs_mul,abs_of_nonneg hc]
 exact mul_le_mul_of_nonneg_left (T.bound ..) hc
@[simp] lemma zero (v:s) (z:Site v.val):T.trail σ s v z 0=0:=by
 simp [trail,Trail.basis]
def experiment (σ:Scale) (b:Wagon s X.shape)
  (d u t:ℝ) (v:s) (i:Tick):Factor Point (CPlus v.val.p) (X.shape i):=
 Factor.map (Space.map (· + (-(U σ i.toShot*d)•(east:Base)))) (b u v i) *
  Wagon.chart σ s T.e T.f t v i
def spread (σ:Scale) (b:Wagon s X.shape)
  (d u t:ℝ) (v:s) (i:Draw v.val):ℝ:=
 (T.experiment σ b d u t v i.toTick).cost i.tf -
  (T.experiment σ b d u 0 v i.toTick).cost i.tf
def read (σ:Scale) (b:Wagon s X.shape) (j u t:ℝ):Reading s where
 val v i:=j*min T.B (max (-T.B)
  (T.spread σ b (u*j) u t v i/U σ i.toShot/t))
 dom v:=by
  refine ⟨|j| * T.B,fun i => ?_⟩
  rw [abs_mul]; gcongr
  exact abs_le.mpr ⟨le_min (neg_le_self T.nonneg) (le_max_left ..),min_le_left ..⟩
private lemma trial (b:Wagon s X.shape) (u t:ℝ) (v:s) (z:Site v.val)
  {x:(z.siteMap σ).RowType X}
  (pair:(z.siteMap σ).Pair (z.left σ X (b u v)) x) {d:ℝ} (hd:0<d):
  ∃ p,Moment ((z.atlas σ m).eval X x) (T.trail σ s v z t) d p ∧
   Tendsto (fun i:Draw v.val =>
    (T.experiment σ b d u t v i.toTick).cost i.tf/U σ i.toShot -
     d*Real.log (X.shape.card i.toTick)) z.u (𝓝 p):=by
 have align:=(z.atlas σ m).aligned_table X T.e (t•T.f)
 obtain ⟨p,j,k⟩:=z.moment pair align hd
 exact ⟨p,k,(Setup.quote_eq_coe_iff _ _ |>.mp j).2⟩
private lemma law (b:Wagon s X.shape) (v:s) (z:Site v.val) {u j t:ℝ}
  (ht:0<t) (hd:0<u*j)
  {x:(z.siteMap σ).RowType X}
  (pair:(z.siteMap σ).Pair (z.left σ X (b u v)) x):
  ∃ p q,
   Moment ((z.atlas σ m).eval X x) (T.trail σ s v z t) (u*j) p ∧
   Moment ((z.atlas σ m).eval X x) 0 (u*j) q ∧
   t*(T.read σ b j u t).site v z=j*(p-q):=by
 obtain ⟨p,mp,h⟩:=T.trial b u t v z pair hd
 obtain ⟨q,mq,k⟩:=T.trial b u 0 v z pair hd
 rw [T.zero] at mq
 obtain ⟨lo,hi⟩:=T.bounded (σ:=σ) v z ht.le
 have i : -T.B≤(p-q)/t:=(le_div_iff₀ ht).mpr <| by
  linarith only [Moment.mono hd (mq.shift_right _) mp lo]
 have a:(p-q)/t≤T.B:=(div_le_iff₀ ht).mpr <| by
  linarith only [Moment.mono hd mp (mq.shift_right _) hi]
 have l:Tendsto (fun w => T.spread σ b (u*j) u t v w/U σ w.toShot/t)
   z.u (𝓝 ((p-q)/t)):=by
  refine ((h.sub k).div_const t).congr fun w => ?_
  rw [sub_sub_sub_cancel_right,spread,sub_div (Factor.cost ..) _ (U ..)]
 have g:=((tendsto_const_nhds (x:=T.B)).min
  ((tendsto_const_nhds (x:=-T.B)).max l)).const_mul j
 rw [max_eq_right i,min_eq_right a] at g
 have e:=tendsto_nhds_unique ((T.read σ b j u t).site_limit v z) g
 exact ⟨p,q,mp,mq,by rw [e]; field_simp⟩
end Target
private lemma proxy {Z:Type*} [MetricSpace Z] [CAT.CAT0 Z] [CompleteSpace Z] [Zero Z]
  {u:ℝ → Z} {a:ℝ} (h:CAT.Ray u a) (e:u 0=0)
  (v:Z) {t:ℝ} (ht:0<t):
  |(dist (u t) v^2-dist (u t) 0^2)/(2*t)+fee u v| ≤ dist v 0^2/(2*t):=by
 have val (r:ℝ) (hr:0<r):
   h.dir.q 0 v r=(dist (u r) v^2-dist (u r) 0^2)/(2*r):=by
  rw [CAT.Direction.q, ← e,h.dir_flow hr.le,dist_comm v,
   h.dir_speed,dist_comm (u r) (u 0),h.dist_zero hr.le,mul_pow]
 have eq:fee u v = - h.dir.bus 0 v:=by
  refine Tendsto.limUnder_eq ((h.dir.q_lim 0 v).neg.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [val _ hr]; ring
 rw [eq, ← val _ ht, ← sub_eq_add_neg,abs_of_nonneg (sub_nonneg.mpr (h.dir.bus_le_q 0 v ht))]
 linarith only [h.dir.q_le 0 v ht]
open MeasureTheory in
private lemma dist_bound {Z:Type*} [Lattice Z] [Shifted Z] [MetricSpace Z]
  [Loose Z] [Tight Z] (mass1:mass Z=1) {w v:Z} {B:ℝ}
  (lo : shift (-B) v ≤ w) (hi : w ≤ shift B v) : dist w v ^ 2 ≤ B^2 := by
 rw [dist_comm, ← (near v w).disp_sq]
 have:=disp_prob mass1 v w
 apply le_trans _ (Eq.trans (integral_const (μ:=disp v w) (B^2)) (by simp)).le
 refine integral_mono_ae (disp_integrable_sq ..) (integrable_const _) ?_
 filter_upwards [disp_ae_lower lo,disp_ae_upper hi] with r l h
 nlinarith
variable {b:Wagon s X.shape}
lemma Target.approx (T:Target X) (h:Fit x b) {u:ℝ → ℝ}
  (hu:Tendsto u atTop atTop) {t ε:ℝ} (ht:0<t) (he:0<ε):
  ∀ᶠ j in atTop, ∀ᶠ n in σ.f, ∀ v r,
   let z:=Site.mk n r
   |(T.read σ b j (u j) t).site v z -
    (j+vol (x v z 1))*vol (T.trail σ s v z 1) +
    fee (x v z) (T.trail σ s v z t)/t| ≤ ε:=by
 obtain ⟨C,g⟩:=h.represents 1 one_pos
 let B:=t*T.B
 let A:=4*B*(8*Real.exp (2*C))
 let D:=8*B^2*(1+8*Real.exp (2*C))
 have err:Tendsto (fun j => A/j+D/u j+2*B^2/u j+B^2/(2*u j))
   atTop (𝓝 0):=by
  simpa only [add_zero] using!
   ((((tendsto_const_nhds (x:=A)).div_atTop tendsto_id).add
    ((tendsto_const_nhds (x:=D)).div_atTop hu)).add
    ((tendsto_const_nhds (x:=2*B^2)).div_atTop hu) |>.add
    ((tendsto_const_nhds (x:=B^2)).div_atTop
     (hu.const_mul_atTop (by norm_num:(0:ℝ)<2))))
 filter_upwards [eventually_ge_atTop 2,hu.eventually (eventually_gt_atTop 0),
  (hu.atTop_mul_atTop₀ tendsto_id).eventually (eventually_ge_atTop (2*B)),
  err.eventually (ge_mem_nhds (mul_pos ht he))] with j hj up big small
 filter_upwards [h.straight,g,T.straight σ s] with n a g a' v r
 let z:=Site.mk (v:=v.val) n r
 specialize g v r (u j) up
 rw [mul_one] at g
 obtain ⟨⟨_,mp,hp⟩,_,mq,hq⟩:=g.moments up
 obtain ⟨_,pair,e,_⟩:=g
 obtain ⟨p,q,ip,iq,val⟩:=T.law b v z ht (mul_pos up (show 0<j by linarith)) pair
 rw [e] at ip iq
 obtain ⟨o,k,_⟩:=a.choose_spec v r
 obtain ⟨o',k',_⟩:=a'.choose_spec v r
 obtain ⟨lo,hi⟩:=T.bounded (σ:=σ) v z ht.le
 have mass1:=(z.atlas σ m).geo.mass_eq X
 have est:=Moment.estimate mass1 hj up ip iq mp mq hp hq
  (by rw [vol_zero,sub_zero]; exact vol_ray k o up.le)
  (mul_nonneg ht.le T.nonneg) big lo hi
 rw [← val,vol_zero,sub_zero,vol_ray k' o' ht.le] at est
 have endgame:=(proxy k o (T.trail σ s v z t) up).trans
  (div_le_div_of_nonneg_right (dist_bound mass1 lo hi) (by positivity))
 dsimp only
 apply le_of_mul_le_mul_left _ ht
 apply le_trans _ (((abs_add_le ..).trans (add_le_add est endgame)).trans small)
 conv_lhs => lhs; rw [← abs_of_pos ht]
 rw [← abs_mul,mul_add,mul_div_cancel₀ _ ht.ne',mul_sub,
  ← add_assoc,sub_add_cancel,mul_left_comm t (_+_)]
def horizon (j:ℝ):=j^3
def tiny (j:ℝ):=j⁻¹^2/2
lemma horizon_pos {j:ℝ} (h:0<j):0<horizon j:=pow_pos h _
lemma tiny_pos {j:ℝ} (h:0<j):0<tiny j:=by unfold tiny; positivity
lemma long_top {c:ℝ} (hc:0<c):
  Tendsto (fun j => c*horizon j) atTop atTop:=
 (tendsto_pow_atTop (by decide:3≠0)).const_mul_atTop hc
lemma short_top:Tendsto (fun j => tiny j*horizon j) atTop atTop:=by
 refine (tendsto_id.atTop_div_const (by norm_num:(0:ℝ)<2)).congr' ?_
 filter_upwards [eventually_gt_atTop 0] with j hj
 dsimp [tiny,horizon]; field_simp
def Transfer (σ:Scale) (X:m.rig (𝓞 F)) (b:Wagon s X.shape) (p:ℝ):Prop:=
 ∀ T:Target X, ∀ c>0, ∀ ε>0,
  ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
   (T.read σ b j (c*horizon j) c).Compare
    (T.read σ b j (tiny j*horizon j) 1) k (p+ε)
lemma Fit.follows (h:Fit x b) {p:ℝ} (test:Tester x')
  (trans:s.Nonempty → Transfer σ X b p):
  Follows x x' p:=by
 intro c hc ε he
 by_cases ne:s.Nonempty
 swap
 · exact Eventually.of_forall fun _ v => (ne ⟨_,v.property⟩).elim
 obtain ⟨A,e,f,cheap,agree⟩:=test
 obtain ⟨B,l⟩:=f.bound
 let T:Target X:=⟨A,e,f,cheap,max B 0,le_max_right ..,
  fun i a => (l ..).trans (le_max_left ..)⟩
 change x'.Agree (T.trail σ s) at agree
 have w:=total_pos ne
 let δ:=ε/3/total s
 have pd:0<δ:=by dsimp [δ]; positivity
 obtain ⟨j,press,long,short⟩:=((trans ne T c hc (ε/3) (by positivity)).and
  ((T.approx h (long_top hc) hc pd).and (T.approx h short_top one_pos pd))).exists
 filter_upwards [Reading.lift _ _ press,long,short,h.straight,
  T.straight σ s,agree] with n press long short a a' agree v r
 obtain ⟨u,a⟩:=a
 obtain ⟨u',a'⟩:=a'
 let L:=T.read σ b j (c*horizon j) c
 let S:=T.read σ b j (tiny j*horizon j) 1
 let D:=(j+u)*u'
 let G t (v:s) r:=fee (x v ⟨n,r⟩) (x' v ⟨n,r⟩ t)
 let z:Site v.val:=⟨n,r⟩
 have xl : -δ≤L.site v z-D+G c v r/c:=by
  specialize long v r
  dsimp only at long
  rw [(a v r).2.2,(a' v r).2.2, ← agree v r _ hc.le] at long
  exact (abs_le.mp long).1
 have ys (w:s):S.mean w n-D+sampleMean w.val (G 1 w)≤δ:=by
  rw [Reading.mean, ← (sampleMean w.val).const D, ← map_sub, ← map_add]
  refine le_trans (le_abs_self _) (Mean.abs_le_of _ fun r => ?_)
  specialize short w r
  dsimp only at short
  rw [(a w r).2.2,(a' w r).2.2,div_one, ← agree w r _ zero_le_one] at short
  exact short
 have sum:=Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
  mul_le_mul_of_nonneg_left (ys w) (wf_pos w.val).le
 simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  ← Finset.sum_mul, ← total_eq] at sum
 have val:total s*δ=ε/3:=mul_div_cancel₀ _ w.ne'
 rw [val] at sum
 specialize press v r
 change total s*L.site v z≤(∑ w:s,wf w.val*S.mean w n)+_ at press
 change (∑ w:s,wf w.val*sampleMean w.val (G 1 w)) ≤
  p+ε+(total s)/c*G c v r
 linarith only [sum,press,val,mul_le_mul_of_nonneg_left xl w.le,
  div_mul_eq_mul_div (total s) c (G c v r),mul_div_assoc (total s) (G c v r) c]
end CurveBSD.BSD.H.Approx
end
section
open Filter
namespace CurveBSD.BSD.H
open Approx Filter Filter
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {s:Finset (FPlace F)} {Λ:Type}
namespace Table
variable (M:Table F Λ)
def run (s:Finset (FPlace F)) (d:ℝ≥0) (m:ℝ):World s Λ:=
 fun v i =>
  Factor.mapCoeff (CPlus.embed v.val)
   ((M.data i.2).atTest M.side id 0 d (fun j => m*(M.data i.2).m j))
def boundedBy (B:ℝ) := ∀ t j, |(M.data t).m j| ≤ B
def config:Config F Λ:={(⟨_,id,.tab M⟩,⟨0,1⟩)}
lemma paid:M.config.Fixed M.charge:=Config.Fixed.table ..
lemma test (s:Finset (FPlace F)) (d:ℝ≥0):
  World.test s M.config d=M.run s d d:=by
 funext v i
 have z:Space.dilate d (0:Point)=0:=by
  change Space.dilate d (Space.ofBase _ 0)=_
  rw [Space.dilate_ofBase,smul_zero]
  rfl
 simp only [World.test,config,Config.play,Config.dilate,Multiset.map_singleton,
  Config.reel_apply,Config.loc,Config.factor_singleton,Obs.dilate,Pose.dilate,z,mul_one]
 rfl
variable [Finite Λ] {B:ℝ}
lemma run_bound (hb:M.boundedBy B) (v:s) (d:ℝ≥0) (m:ℝ) (i:DeskIx)
  (ω:Coin v.val i.2) (C:Factor Point (CPlus v.val.p) Λ):
  let f:=(supply F).loc v.val i.2 ω
  let p:=(C*Factor.record 0 id).price f
  let q:=(C*M.run s d m v i).price f
  p + ↑(-(|m| * B))≤q∧q≤p + ↑(|m| * B):=by
 have k (j) : |m*(M.data i.2).m j| ≤ |m| * B:=by
  rw [abs_mul]; gcongr; exact hb ..
 exact (M.data i.2).price_atTest (Reader.loc _ _ _) M.pos C id 0 d
  (fun j => (abs_le.mp (k j)).1) (fun j => (abs_le.mp (k j)).2)
lemma stable (hb:M.boundedBy B) (d:ℝ≥0) (m:ℝ):(M.run s d m).Stable:=by
 intro u hu C g
 exact (g.transfer tendsto_const_nhds tendsto_const_nhds
  (.of_forall fun i ω => M.run_bound hb ⟨_,hu⟩ d m i ω (C i))).1
lemma net_anti [Nonempty Λ] (hb:M.boundedBy B) {L:World s Λ} (hl:L.Stable)
  (m:ℝ) (u:Submean F) (hu:u.place∈s):
  Antitone (fun d => L.net (M.run s d m) u hu):=by
 intro d d' h
 apply sub_le_sub_right
 have g (d):=(hl u hu).cross (M.stable hb d m u hu)
 refine (g d').mono (g d) (.of_forall fun i ω => ?_)
 exact (M.data i.2).price_atTest_anti (Reader.loc _ _ _) M.pos _ _ _ _ h
lemma exchange [Nonempty Λ] (hb:M.boundedBy B) {L S:World s Λ} {p:ℝ}
  {a:Base} {c d:ℝ≥0} (h:World.Cert a c L S p)
  (hc:0<(c:ℝ)) (hd:d≤1)
  (u:Submean F) (hu:u.place∈s):
  total s*(L.net (M.run s c c) u hu/c) ≤
   (∑ v:s,wf v.val*S.net (M.run s d 1) (.full v.val) v.property)+(p+M.charge):=by
 have g (d):(World.test s M.config d).Stable:=by rw [test]; exact M.stable hb _ _
 have e:=h.exchange hc M.paid (g _) (g _) u hu
 rw [test,test,NNReal.coe_one] at e
 rw [total_eq]
 exact e.trans (add_le_add (Finset.sum_le_sum fun v _ =>
  mul_le_mul_of_nonneg_left (M.net_anti hb h.short _ _ _ hd) (wf_pos v.val).le) le_rfl)
end Table
namespace Approx
open Row
open BSD.P2.Count (Scale)
open scoped NumberField
namespace Target
variable [Finite Λ] {m:Menu Tick} {X:m.rig (𝓞 F)}
def Plays (T:Target X) (σ:Scale) (k:Shot) (b:Wagon s X.shape)
  (j:ℝ) (M:Table F Λ) (d:ℝ≥0) (L:World s Λ):Prop:=
 let r:=(d:ℝ)*horizon j
 ∀ (v:s) (i:DeskIx) (ω:Coin v.val i.2), ∃ p:ℝ, ∀ t:ℝ,
  let f:=(supply F).loc v.val i.2 ω
  (T.experiment σ b (r*j) r t v ⟨k,i.2⟩).price f =
   (L v i*M.run s d t v i).price f+p
namespace Plays
variable {T:Target X} {σ:Scale} {k:Shot} {b:Wagon s X.shape}
 {j:ℝ} {M:Table F Λ} {d:ℝ≥0} {L:World s Λ}
private lemma at_sample (h:T.Plays σ k b j M d L)
  (hb:M.boundedBy (U σ k*T.B))
  (v:s) (i:DeskIx) (ω:Coin v.val i.2) {t:ℝ} (ht:0<t):
  let f:=(supply F).loc v.val i.2 ω
  let P:=L v i*Factor.record 0 id
  let Q t:=L v i*M.run s d t v i
  P.Bdd f →
   (T.read σ b j (d*horizon j) t).val v ⟨⟨k,i.2⟩,ω⟩ =
    (j/U σ k/t)*((Q t).cost f-P.cost f):=by
 intro f P Q fin
 obtain ⟨p,h⟩:=h v i ω
 let r:=d*horizon j
 let z (w):=(Q w).cost f-P.cost f
 have g (w:ℝ) : |z w| ≤ |w| * (U σ k*T.B) ∧
   (T.experiment σ b (r*j) r w v ⟨k,i.2⟩).cost f=(Q w).cost f+p:=by
  have bounds:=M.run_bound hb v d w i ω (L v i)
  have both:=fin.transfer bounds.1 bounds.2
  refine ⟨abs_le.mpr both.2,Factor.cost_of_eq ?_⟩
  exact (h w).trans ((congrArg (· + (p:EReal)) both.1.price_eq).trans (EReal.coe_add _ _).symm)
 let draw:Draw v.val:=⟨⟨k,i.2⟩,ω⟩
 have zero:(Q 0).cost f=P.cost f:=sub_eq_zero.mp (by simpa using (g 0).1:z 0=0)
 have spread:T.spread σ b (r*j) r t v draw=z t:=by
  refine (congrArg₂ (· - ·) (g t).2 (g 0).2).trans ?_
  rw [zero,add_sub_add_right_eq_sub]
 have B : |z t/U σ k/t| ≤ T.B:=by
  rw [abs_div,abs_div,abs_of_pos (U_pos ..),div_le_iff₀ (abs_pos.mpr ht.ne'),
   div_le_iff₀ (U_pos ..)]
  exact (g t).1.trans_eq (by ring)
 change j*min T.B (max (-T.B) (T.spread σ b (r*j) r t v draw/U σ k/t))=_*z t
 rw [spread,max_eq_right (abs_le.mp B).1,min_eq_right (abs_le.mp B).2]
 ring
lemma expected [Nonempty Λ] (h:T.Plays σ k b j M d L)
  (hb:M.boundedBy (U σ k*T.B)) (hl:L.Stable)
  {t:ℝ} (ht:0<t) (u:Submean F) (hu:u.place∈s):
  (T.read σ b j (d*horizon j) t).expected k ⟨_,hu⟩ u.mean =
   (j/U σ k/t)*L.net (M.run s d t) u hu:=by
 let R:=T.read σ b j (d*horizon j) t
 let v:s:=⟨_,hu⟩
 have proj:Tendsto Prod.snd u.lens.ul uTemp:=uZoom.tendsto_prodU _
 have a:=(hl u hu).wire
 have e:=(hl u hu).cross (M.stable hb d t u hu)
 refine tendsto_nhds_unique ((R.expected_limit k v u.mean).comp proj)
  (((e.limit.sub a.limit).const_mul (j/U σ k/t)).congr' ?_)
 filter_upwards [a.bdd] with i hi
 rw [Lens.avg,Lens.avg,Ensemble.avg,Ensemble.avg, ← map_sub, ← smul_eq_mul, ← map_smul]
 exact congrArg (u.mean i.2) (funext fun ω => (h.at_sample hb v i ω ht (hi ω)).symm)
end Plays
lemma compare [Nonempty Λ] (T:Target X) {σ:Scale} {k:Shot} {b:Wagon s X.shape}
  {j:ℝ} (hj:0<j) {c d:ℝ≥0} (hc:0<(c:ℝ)) (hd:d≤1)
  {L S:World s Λ} {p:ℝ} {a:Base} (cert:World.Cert a c L S p)
  {M:Table F Λ} (hb:M.boundedBy (U σ k*T.B))
  (l:T.Plays σ k b j M c L) (r:T.Plays σ k b j M d S)
  {q:ℝ} (bound:j/U σ k*(p+M.charge)≤q):
  (T.read σ b j (c*horizon j) c).Compare (T.read σ b j (d*horizon j) 1) k q:=by
 intro v w
 have g:(T.read σ b j (c*horizon j) c).expected k v w.mean =
   j/U σ k/c*L.net _ w.sub v.property:=
  l.expected hb cert.long hc w.sub v.property
 have h (v:s):(T.read σ b j (d*horizon j) 1).full k v =
   j/U σ k/1*S.net _ (.full v.val) v.property:=
  r.expected hb cert.short one_pos (.full v.val) v.property
 have est:=mul_le_mul_of_nonneg_left (M.exchange hb cert hc hd w.sub v.property)
  (div_nonneg hj.le (U_pos σ k).le)
 rw [mul_add] at est
 rw [g,div_mul_eq_mul_div,mul_div_assoc,mul_left_comm (total s)]
 simp_rw [h,div_one,mul_left_comm (wf _) (j/_), ← Finset.mul_sum]
 exact est.trans (add_le_add le_rfl bound)
end Target
end Approx
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
namespace Factor
variable {P K Λ R Λ' R' C C' I:Type} [Field K]
 [Fintype Λ] [Fintype R] [Fintype Λ'] [Fintype R']
def hook (X:Factor P K Λ) (a:P) (f:C → ℝ) (g:R → Λ → C → K):Factor P K R:=
 push Prod.fst (pull Prod.snd X*of (.leg a f) (fun p => g p.1 p.2))
lemma hook_of (L:Layout P I) (x:Λ → I → K) (a:P) (f:C → ℝ)
  (g:R → Λ → C → K):
  hook (of L x) a f g =
   of (L.prod (.leg a f)) (fun r p => ∑ i,x i p.1*g r i p.2):=by
 classical
 rw [hook,pull_of,of_mul,push_of]
 refine of_congr rfl fun r p => ?_
 rw [Fintype.sum_prod_type,Finset.sum_comm]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Finset.sum_eq_single r] <;> simp_all
lemma price_hook (p:Flat.TF P K) (X:Factor P K Λ) (a:P) (f:C → ℝ)
  (g:R → Λ → C → K) (L:Layout P I) (m:R → I → K):
  (hook X a f g*of L m).price p =
   (X*of ((Layout.leg a f).prod L)
    (fun i z => ∑ r,m r z.2*g r i z.1)).price p:=by
 classical
 rw [hook, ← push_mul,price_push,mul_assoc,mul_comm (pull _ X),
  ← price_push p Prod.snd,push_mul,mul_comm _ X,pull_of,of_mul,push_of]
 refine congrArg (fun H => (X*H).price p) (of_congr rfl fun i z => ?_)
 rw [Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun r _ => ?_
 rw [Finset.sum_eq_single i] <;> simp_all [mul_comm]
lemma act_hook (X:Factor P K Λ) (a:P) (f:C → ℝ) (g:R → Λ → C → K)
  (m:Matrix R' R K):
  matmul m (hook X a f g)=hook X a f (fun r i c => ∑ j,m r j*g j i c):=by
 cases X using Factor.induction
 rw [hook_of,matmul_of,hook_of]
 refine of_congr rfl fun r z => ?_
 simp only [Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
lemma pair_hook (X:Factor P K Λ) (Y:Factor P K Λ') (a:P)
  (f:C → ℝ) (g:R → Λ → C → K) (f':C' → ℝ) (g':R' → Λ' → C' → K):
  pull Prod.fst (hook X a f g)*pull Prod.snd (hook Y a f' g') =
   hook (pull Prod.fst X*pull Prod.snd Y) a (fun c:C×C' => f c.1+f' c.2)
    (fun r i c => g r.1 i.1 c.1*g' r.2 i.2 c.2):=by
 cases X using Factor.induction; cases Y using Factor.induction
 simp only [hook_of,pull_of,of_mul]
 apply of_equiv (Equiv.prodProdProdComm ..)
 · intro p i j
   simp; tauto
 · intro i; exact add_add_add_comm ..
 · intro r i
   rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
   exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma hook_one [Unique Λ] (a:P) (f:C → ℝ) (g:R → Λ → C → K):
  hook 1 a f g=of (.leg a f) (fun r => g r default):=by
 rw [one_def,hook_of]
 exact of_equiv (Equiv.punitProd _) (by simp) (by simp) (by simp)
lemma hook_wire [DecidableEq Λ] [Unique C] (X:Factor P K Λ) (a:P) (e:R → Λ):
  hook X a (fun _:C => 0) (fun r i _ => if i=e r then 1 else 0) =
   pull e X:=by
 cases X using Factor.induction
 rw [hook_of,pull_of]
 exact of_equiv (Equiv.prodUnique ..) (by simp; intros; exact Subsingleton.elim ..) (by simp) (by simp)
end Factor
open Approx Row
open scoped NumberField NNReal
namespace CapBlock
variable {F:Type} [Field F] [NumberField F] [Places F]
 {u j:ℝ} {Λ Λ':Type} [Fintype Λ] [Fintype Λ'] {R R':Shape Temp}
variable (G:CapBlock F u j Λ R)
 (H:CapBlock F u j Λ' R')
 (v:FPlace F) (a:Base) (d:ℝ≥0) (t:Temp)
 (X:Factor Point (CPlus v.p) Λ)
def wrap:Factor Point (CPlus v.p) (R t):=
 Factor.hook X (Base.place ((d:ℝ)•a))
  (fun c => (d:ℝ)*(u*j^3*G.p t c))
  (fun r i c => coeff v (G.g t r (i,c)))
lemma wrap_pair (Y:Factor Point (CPlus v.p) Λ'):
  (G.tensor H).wrap v a d t (Factor.pull Prod.fst X*Factor.pull Prod.snd Y) =
   Factor.pull Prod.fst (G.wrap v a d t X)*Factor.pull Prod.snd (H.wrap v a d t Y):=by
 rw [wrap,wrap,wrap,Factor.pair_hook]
 congr 1
 · funext c; simp [tensor,mul_add]
 · funext r i c
   erw [G.tensor_g H,map_mul]
lemma wrap_one [Unique Λ]:
  G.wrap v a d t 1 =
   Factor.of (.leg (Base.place ((d:ℝ)•a)) (fun c => (d:ℝ)*(u*j^3*G.p t c)))
    (fun r c => coeff v (G.g t r (default,c))):=
 Factor.hook_one ..
lemma wrap_wire (e:Reindex (Shape.const Λ) R):
  (wire F u j e).wrap v a d t X=Factor.pull (e t).symm X:=by
 classical
 rw [wrap,← Factor.hook_wire (C:=Unit) X (Base.place ((d:ℝ)•a))]
 congr 1
 · funext; change (d:ℝ)*(_*0)=0; rw [mul_zero,mul_zero]
 · funext r i c
   simp only [wire,cheap]
   rw [Reindex.mat_apply]
   change (coeff v) (if e t i=r then 1 else 0)=_
   simp [← Equiv.eq_symm_apply,apply_ite (coeff v)]
lemma wrap_post (f:Mat R' R (𝓞 F)) (hs hb):
  (G.post f hs hb).wrap v a d t X =
   Factor.matmul (Mat.map (coeff v) f t) (G.wrap v a d t X):=by
 rw [wrap,wrap,Factor.act_hook]
 congr 1
 funext r i c
 simp [post,Matrix.mul_apply]
lemma price_wrap (tf:Flat.TF Point (CPlus v.p))
  (f:Mat R' R (𝓞 F)) (hs hb) (m : ∀ t,R' t → ℝ):
  let D:=(G.post f hs hb).device m t
  ∃ p:ℝ, ∀ w:ℝ,
   let score:R' t → ℝ:=fun r => w*m t r
   (G.wrap v a d t X *
    Factor.of (.leg 0 score) (fun r i => coeff v (f t i r))).price tf =
   (X*Factor.mapCoeff (CPlus.embed v)
    (D.atTest a id 0 d score)).price tf+p:=by
 intro D
 refine ⟨d*D.base a,fun w => ?_⟩
 intro score
 rw [wrap,Factor.price_hook]
 erw [Table.Device.atTest,map_mul,Factor.mapCoeff_of,
  Factor.mapCoeff_cash, ← mul_assoc X,Factor.price_mul_cash]
 have e:Pose.atBase ⟨0,d⟩ a=Base.place ((d:ℝ)•a):=by
  change Base.place (0+(d:ℝ)•a)=_
  rw [zero_add]
 rw [e,add_assoc, ← EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]
 refine congrArg (fun H => (X*H).price tf) (Factor.of_congr rfl fun i z => ?_)
 change _=coeff v (((BSD.H.Row.Mat.mm f G.g)) t z.2 (i,z.1))
 simp [Matrix.mul_apply]
end CapBlock
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Row MeasureTheory
open BSD.P2.Count (Scale)
open scoped NumberField NNReal Packet
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {σ:Scale} {s:Finset (FPlace F)}
 {R R':Shape Tick} {Λ:Type} [Fintype Λ]
variable {k:Shot} {j:ℝ} {Q:Packet.Frame}
def short (j:ℝ):ℝ≥0:=⟨tiny j,by unfold tiny; positivity⟩
lemma short_small (hj:1≤j):short j≤1:=by
 change tiny j≤(1:ℝ)
 have:0≤j:=by linarith
 unfold tiny
 nlinarith only [inv_nonneg.mpr this,inv_le_one_of_one_le₀ hj]
def side (σ:Scale) (k:Shot) (j:ℝ) (Q:Packet.Frame):Base:=
 (-(U σ k*j^4))•Q east
abbrev row (k:Shot) (R:Shape Tick):=R.pull (Tick.mk k)
def place (Q:Packet.Frame) (a:Base) (d:ℝ≥0):Point → Point:=
 Space.map (fun x => Q x+(d:ℝ)•a)
@[simp] lemma place_origin (Q:Packet.Frame) (a:Base) (d:ℝ≥0):
  place Q a d 0=Base.place ((d:ℝ)•a):=by
 change Base.place (Q 0+_)=_
 rw [map_zero,zero_add]
def Emits (σ:Scale) (k:Shot) (j:ℝ) (Q:Packet.Frame) (d:ℝ≥0)
  (b:Wagon s R)
  (G:CapBlock F (U σ k) j Λ (row k R)) (L:World s Λ):Prop:=
 ∀ (v:s) (i:DeskIx), ∃ p,
  Factor.map (place Q (side σ k j Q) d) (b (d*horizon j) v ⟨k,i.2⟩) =
   G.wrap v.val (side σ k j Q) d i.2 (L v i)*Factor.cash p
def Ticket (σ:Scale) (k:Shot) (j:ℝ) (Q:Packet.Frame) (c:ℝ≥0)
  (b:Wagon s R) (p:ℝ):Prop:=
 ∃ (Λ:Type) (_:Fintype Λ) (_:Nonempty Λ)
  (G:CapBlock F (U σ k) j Λ (row k R)) (L S:World s Λ) (z:ℝ),
  z+G.z≤p ∧
  Emits σ k j Q c b G L∧Emits σ k j Q (short j) b G S ∧
  World.Cert (side σ k j Q) c L S z
def Pass (σ:Scale) (b:Wagon s R) (p:ℝ):Prop:=
 ∀ ξ>(0:ℝ), ∀ c:ℝ≥0,0<(c:ℝ) → ∀ ε>(0:ℝ),
 ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
  ∃ f,Integrable f Packet.haar ∧
   j/U σ k*(∫ Q,f Q ∂Packet.haar)≤ξ*p+ε ∧
   ∀ Q,Ticket σ k j Q c (b.dil ξ) (f Q)
lemma norm_side (σ:Scale) (k:Shot) (j:ℝ) (Q:Packet.Frame):
  ‖side σ k j Q‖ = U σ k*j^4:=by
 have u:=U_pos σ k
 rw [side,norm_smul,Q.norm_map,east.property,mul_one,norm_neg,
  Real.norm_of_nonneg (by positivity)]
variable {d c:ℝ≥0} {b:Wagon s R} {b':Wagon s R'} {p p':ℝ}
lemma Emits.pair {Λ':Type} [Fintype Λ']
  {G:CapBlock F (U σ k) j Λ (row k R)} {L:World s Λ}
  {H:CapBlock F (U σ k) j Λ' (row k R')} {L':World s Λ'}
  (h:Emits σ k j Q d b G L) (g:Emits σ k j Q d b' H L'):
  Emits σ k j Q d (b.tensor b') (G.tensor H) (L.pair L'):=by
 intro v i
 obtain ⟨p,h⟩:=h v i
 obtain ⟨q,g⟩:=g v i
 refine ⟨p+q,?_⟩
 rw [Wagon.tensor,Scroll.tensor_apply,map_mul]
 erw [← Factor.pull_map, ← Factor.pull_map,h,g]
 erw [map_mul,map_mul,Factor.pull_cash,Factor.pull_cash,mul_mul_mul_comm,
  Factor.cash_add]
 congr 1
 exact (G.wrap_pair H _ _ _ _ (L v i) (L' v i)).symm
lemma Ticket.pair (h:Ticket σ k j Q c b p) (h':Ticket σ k j Q c b' p'):
  Ticket σ k j Q c (b.tensor b') (p+p'):=by
 obtain ⟨_,_,_,G,_,_,z,r,l,k,g⟩:=h
 obtain ⟨_,_,_,H,_,_,z',r',l',k',g'⟩:=h'
 refine ⟨_,_,inferInstance,G.tensor H,_,_,z+z',?_,l.pair l',k.pair k',g.pair g'⟩
 exact (add_add_add_comm z z' G.z H.z).trans_le (add_le_add r r')
omit [NumberField F] [Places F] in
lemma post_split (k:Shot) (f:Coords R' R (𝓞 F)):
  (f.mat.pull (Tick.mk k)).Retracts:=
 ⟨_,(f.pull _).inv_mat⟩
lemma post_bound (k:Shot) {f:Coords R' R (𝓞 F)} (cheap:f.Small):
  ∃ K, ∀ t i (v:IPlace F),
   ∑ l,v.abs (f.mat.pull (Tick.mk k) t i l)≤K:=by
 obtain ⟨K,h⟩:=cheap.mat.tr.bound
 refine ⟨K,fun t i v => ?_⟩
 exact h (fun r => v.abs r) (by simp) (by simp) (by simp)
  (fun x y => by simpa using v.abs.add_le (x:F) (y:F)) _ _
def post (G:CapBlock F (U σ k) j Λ (row k R)) {f:Coords R' R (𝓞 F)} (cheap:f.Small):
  CapBlock F (U σ k) j Λ (row k R'):=
 G.post _ (post_split k f) (post_bound k cheap)
lemma Emits.post {G:CapBlock F (U σ k) j Λ (row k R)} {L:World s Λ}
  (h:Emits σ k j Q d b G L) {f:Coords R' R (𝓞 F)} (cheap:f.Small):
  Emits σ k j Q d (b.act f.mat) (Approx.post G cheap) L:=by
 intro v i
 obtain ⟨p,h⟩:=h v i
 refine ⟨p,?_⟩
 rw [Wagon.act,Scroll.act_apply,Factor.map_matmul,h,Factor.matmul_mul_cash,
  Approx.post,CapBlock.wrap_post]; rfl
lemma Ticket.post (h:Ticket σ k j Q c b p)
  {f:Coords R' R (𝓞 F)} (cheap:f.Small):
  Ticket σ k j Q c (b.act f.mat) p:=by
 obtain ⟨_,_,_,G,L,S,z,r,l,k,g⟩:=h
 exact ⟨_,_, ‹_›,Approx.post G cheap,L,S,z,r,l.post cheap,k.post cheap,g⟩
variable {m:Menu Tick} {X:m.rig (𝓞 F)}
private lemma rotate (Q:Packet.Frame) (T:Target X) (k:Shot) (b:Wagon s X.shape)
  (d:ℝ≥0) (j w:ℝ) (v:s) (t:Temp) (ω:Coin v.val t):
  let f:=(supply F).loc v.val t ω
  let r:=(d:ℝ)*horizon j
  (T.experiment σ b (r*j) r w v ⟨k,t⟩).price f =
   (Factor.map (place Q (side σ k j Q) d) (b r v ⟨k,t⟩) *
    Wagon.chart σ s T.e T.f w v ⟨k,t⟩).price f:=by
 intro f r
 rw [← Factor.price_invariant ((supply F).loc_invariant v.val t ω Q Q.isometry)]
 rw [Target.experiment,map_mul,Factor.map_map]
 have zero:Space.map Q 0=(0:Point):=by
  change Base.place (Q 0)=_
  rw [map_zero]; rfl
 have p:(fun x => Space.map Q
   (Space.map (· + (-(U σ k*(r*j))•(east:Base))) x)) =
   place Q (side σ k j Q) d:=by
  have a : -(U σ k*(r*j))=d*(-(U σ k*j^4)):=by dsimp [r,horizon]; ring
  funext x; refine Space.ext ?_ (PiLp.ext fun i => ?_)
  all_goals simp [place,side,a,mul_smul]
 rw [p,Wagon.chart]
 erw [Factor.map_of,Layout.map_leg,zero]
private lemma tested [Nonempty Λ] (Q:Packet.Frame) (T:Target X)
  (hj:0<j) (slow:Slow X.shape)
  (G:CapBlock F (U σ k) j Λ (row k X.shape)):
  ∃ M:Table F Λ,M.boundedBy (U σ k*T.B) ∧
   M.charge=G.z+(2*(U σ k*T.B))/j^2 ∧
   ∀ (d:ℝ≥0) (b:Wagon s X.shape) (L:World s Λ),
    Emits σ k j Q d b G L → T.Plays σ k b j M d L:=by
 let score (t:Temp) (r:row k T.col t):=U σ k*T.f ⟨k,t⟩ r
 have u:=U_pos σ k
 have bd (t r) : |score t r| ≤ U σ k*T.B:=by
  dsimp [score]
  rw [abs_mul,abs_of_pos u]
  exact mul_le_mul_of_nonneg_left (T.bound ..) u.le
 have diff (t r r'):score t r-score t r'≤2*(U σ k*T.B):=by
  rw [two_mul,sub_eq_add_neg]; exact add_le_add (le_of_abs_le (bd ..)) (le_trans (neg_le_abs _) (bd ..))
 have sm:Slow T.col:=fun i => by simp_rw [← T.e.card]; exact slow i
 let e:=T.e.dual.symm
 have cheap:e.Small:=T.cheap.dual.symm
 let M:=(post G cheap).table score u hj (norm_side _ _ _ Q) (sm k)
  ⟨_,Eventually.of_forall bd⟩ (Eventually.of_forall diff)
 refine ⟨M,bd,rfl, ?_⟩
 intro d b L h v i ω
 obtain ⟨p,h⟩:=h v i
 obtain ⟨q,g⟩:=G.price_wrap v.val (side σ k j Q) d i.2 (L v i)
  ((supply F).loc v.val i.2 ω) _ (post_split k e) (post_bound k cheap) score
 refine ⟨q+p,fun w => ?_⟩
 dsimp only
 rw [rotate Q,h,mul_right_comm,Factor.price_mul_cash,EReal.coe_add, ← add_assoc]
 apply congrArg (· + (p:EReal))
 rw [Wagon.chart]
 have sc:(fun r => U σ k*(w*T.f ⟨k,i.2⟩ r))=fun r => w*score i.2 r:=
  funext fun _ => mul_left_comm ..
 rw [sc]
 exact g w
lemma Ticket.compare (T:Target X)
  (hj:1≤j) (hc:0<(c:ℝ)) (slow:Slow X.shape)
  {b:Wagon s X.shape} (h:Ticket σ k j Q c b p) {z:ℝ}
  (estimate:j/U σ k*p+2*T.B/j≤z):
  (T.read σ b j (c*horizon j) c).Compare
   (T.read σ b j (tiny j*horizon j) 1) k z:=by
 have j0:0<j:=by linarith
 obtain ⟨_,_,_,G,_,_,w,r,l,k,g⟩:=h
 obtain ⟨M,hb,e,f⟩:=tested (s:=s) Q T j0 slow G
 exact T.compare j0 hc (short_small hj) g hb (f _ _ _ l) (f _ _ _ k) (by
  rw [e, ← add_assoc,mul_add]
  have u:=U_pos σ ‹Shot›
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left r (by positivity)) ?_) estimate
  apply le_of_eq
  field_simp)
namespace Pass
lemma post (h:Pass σ b p) {f:Coords R' R (𝓞 F)} (cheap:f.Small):
  Pass σ (b.act f.mat) p:=by
 intro ξ hξ c hc ε he
 filter_upwards [h ξ hξ c hc ε he] with j g
 filter_upwards [g] with k g
 obtain ⟨f,i,e,t⟩:=g; exact ⟨f,i,e,fun Q => (t Q).post cheap⟩
lemma pair (h:Pass σ b p) (h':Pass σ b' p'):
  Pass σ (b.tensor b') (p+p'):=by
 intro ξ hξ c hc ε he
 filter_upwards [h ξ hξ c hc (ε/2) (by positivity),
  h' ξ hξ c hc (ε/2) (by positivity)] with j g g'
 filter_upwards [g,g'] with k g g'
 obtain ⟨f,i,e,t⟩:=g
 obtain ⟨f',i',e',t'⟩:=g'
 refine ⟨fun Q => f Q+f' Q,i.add i',?_,fun Q => (t Q).pair (t' Q)⟩
 rw [integral_add i i']
 linarith only [e,e']
lemma dil (h:Pass σ b p) {x:ℝ} (hx:0<x):Pass σ (b.dil x) (x*p):=by
 intro ξ hξ c hc ε he
 rw [show (b.dil x).dil ξ=b.dil (x*ξ) from funext (fun r =>
  congrArg b (mul_assoc x ξ r).symm), ← mul_assoc ξ x,mul_comm ξ x]
 exact h _ (mul_pos hx hξ) c hc ε he
lemma transfer {b:Wagon s X.shape} (h:Pass σ b p)
  (slow:Slow X.shape):Transfer σ X b p:=by
 intro T c hc ε he
 let d:ℝ≥0:=⟨c,hc.le⟩
 have ev:=h 1 one_pos d hc (ε/3) (by positivity)
 rw [show b.dil 1=b by funext; simp [Wagon.dil],one_mul] at ev
 have lim:Tendsto (fun j => 2*T.B/j) atTop (nhds 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 filter_upwards [ev,eventually_ge_atTop 1,
  lim.eventually (ge_mem_nhds (by positivity:0<ε/3))] with j g hj small
 filter_upwards [g] with k g
 obtain ⟨f,i,e,t⟩:=g
 have pick : ∃ Q,j/U σ k*f Q≤p+2*(ε/3):=by
  by_contra! bad
  have est:=integral_mono (integrable_const _) (i.const_mul (j/U σ k)) (fun Q => (bad Q).le)
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at est
  linarith only [e,he,est]
 obtain ⟨Q,g⟩:=pick
 exact (t Q).compare (c:=d) T hj hc slow (by linarith only [small,g])
end Pass
end CurveBSD.BSD.H.Approx
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Row MeasureTheory
open BSD.P2.Count (Scale)
open scoped NumberField NNReal Packet
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {σ:Scale} {s:Finset (FPlace F)}
 {R R':Shape Tick} {Λ:Type} [Fintype Λ]
variable {k:Shot} {j:ℝ} {Q:Packet.Frame}
variable {c:ℝ≥0} {p q:ℝ}
def EmitsTape (σ:Scale) (j:ℝ) (Q:Packet.Frame) (d:ℝ≥0)
  (e : ∀ t,row k R t ≃ Λ) (b:Wagon s R) (L:World s Λ):Prop:=
 ∀ (v:s) (i:DeskIx), ∃ p,
  Factor.map (place Q (side σ k j Q) d) (b (d*horizon j) v ⟨k,i.2⟩) =
   Factor.pull (e i.2) (L v i)*Factor.cash p
lemma EmitsTape.emits {e : ∀ t,row k R t ≃ Λ}
  {b:Wagon s R} {L:World s Λ}
  (h:EmitsTape σ j Q c e b L):
  Emits σ k j Q c b (.wire F _ _ (fun t => (e t).symm)) L:=by
 intro v i
 erw [CapBlock.wrap_wire]
 exact h v i
lemma Ticket.tape [Nonempty Λ] (e : ∀ t,row k R t ≃ Λ)
  {b:Wagon s R} {L S:World s Λ}
  (h:World.Cert (side σ k j Q) c L S p)
  (l:EmitsTape σ j Q c e b L)
  (r:EmitsTape σ j Q (short j) e b S):
  Ticket σ k j Q c b p:=
 ⟨_,_,inferInstance,_,_,_,p,(add_zero p).le,l.emits,r.emits,h⟩
lemma Ticket.matrix (σ:Scale) (s:Finset (FPlace F))
  {e:Coords R R' (𝓞 F)} {f:Score R'} {ξ:ℝ}
  (ne : ∀ i,Nonempty (R' i))
  (gauge:GCap (U σ k) j (e.mat.pull (Tick.mk k)).blank
   (fun t i => ξ*f ⟨k,t⟩ i) p):
  Ticket σ k j Q c ((Wagon.chart σ s e f).dil ξ) p:=by
 let : ∀ t,Nonempty (row k R' t):=fun _ => ne _
 let G:=CapBlock.blank (post_split k e) gauge
 suffices h : ∀ d,Emits σ k j Q d ((Wagon.chart σ s e f).dil ξ) G 1 from
  ⟨_,_,inferInstance,G,1,1,0,(zero_add p).le,h _,h _,(World.Link.unit ..).cert⟩
 intro d v i
 refine ⟨0, ?_⟩
 rw [Factor.cash_zero,mul_one,Wagon.dil,Wagon.chart]
 erw [Factor.map_of,Layout.map_leg,place_origin]
 change _=G.wrap _ _ _ _ 1
 erw [CapBlock.wrap_one]
 refine Factor.of_congr (congrArg (Layout.leg _) (funext fun c => ?_)) (fun _ _ => rfl)
 dsimp [horizon,G,CapBlock.blank]
 ring
lemma Pass.of_constant (σ:Scale) (b:Wagon s R) (p:ℝ)
  (h : ∀ ξ>(0:ℝ), ∀ c:ℝ≥0,0<(c:ℝ) → ∀ ε>(0:ℝ),
   ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
    ∃ q,j/U σ k*q≤ξ*p+ε ∧ ∀ Q,Ticket σ k j Q c (b.dil ξ) q):
  Pass σ b p:=by
 intro ξ hξ c hc ε he
 filter_upwards [h ξ hξ c hc ε he] with j h
 filter_upwards [h] with k h
 obtain ⟨q,r,h⟩:=h
 exact ⟨_,integrable_const q,by simpa,h⟩
lemma Pass.cheap (σ:Scale) (s:Finset (FPlace F)) (e:Coords R R' (𝓞 F))
  (f:Score R') (ne : ∀ i,Nonempty (R' i)) (cheap:e.Small):
  Pass σ (.chart σ s e f) 0:=by
 refine .of_constant _ _ _ fun ξ _ c _ ε he => .of_forall fun j => .of_forall fun k =>
  ⟨0,by simpa using he.le,fun Q => .matrix σ s ne (GCap.cheap _ _ _ ?_)⟩
 obtain ⟨K,h⟩:=post_bound k cheap
 refine ⟨K,fun t i r v => (h t i v).trans' ?_⟩
 exact Finset.single_le_sum (fun l _ => v.abs.nonneg (e.mat.pull (Tick.mk k) t i l)) (Finset.mem_univ r.2)
lemma Pass.four (σ:Scale) (s:Finset (FPlace F)) {D B:Shape Tick}
  (e:Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
  {b:ℝ} (hb:0≤b) (ne : ∀ i,Nonempty ((D+(B+D)) i))
  (dim : ∀ i,B.card i=2*D.card i)
  (lead : ∀ᶠ i in (tick σ).toFilter,
   ∃ a,Four.Lead (i.t*U σ i.toShot*b) (e.dual.mat i) a):
  Pass σ (.chart σ s e.dual (-((Score.const D 1).concat 0))) (b/4):=by
 apply Pass.of_constant
 intro ξ hx c _ ε he
 have h:ξ*b/4<ξ*(b/4)+ε:=by linarith
 filter_upwards [eventually_gt_atTop 0,
  Four.eventually_gCap F hx.le hb h] with j hj g
 change ∀ᶠ k in (shot σ).toFilter, ∀ᶠ t:Temp in uTemp.toFilter,
  ∃ a,Four.Lead (t*U σ k*b) (e.dual.mat ⟨k,t⟩) a at lead
 filter_upwards [lead] with k lead
 specialize g _ (U_pos σ k) (row k D) (row k B)
  (e.dual.mat.pull (Tick.mk k)) (fun t => dim _) lead
 refine ⟨U σ k/j*(ξ*(b/4)+ε), ?_,fun Q => .matrix σ s ne ?_⟩
 swap
 · convert! g using 1
   funext t i; cases i
   · change ξ * -1 = -ξ; ring
   · change ξ * -0=0; ring
 · apply le_of_eq
   have:=U_pos σ k
   field_simp
lemma chart_mul_dual (σ:Scale) (s:Finset (FPlace F)) {D:Shape Tick}
  (d:Coords R R' (𝓞 F)) (e:Coords R' D (𝓞 F)) (f:Score D):
  Wagon.chart σ s (d.mul e).dual f =
   (Wagon.chart σ s e.dual f).act d.dual.mat:=by
 funext t v i
 rw [Wagon.act,Scroll.act_apply,Wagon.chart,Wagon.chart]
 erw [Factor.matmul_of,
  Coords.mat_dual,Coords.mat_dual,Coords.mat_dual,Coords.inv_mul,
  Mat.tr_mm,Mat.map_mm]
 rfl
open CategoryTheory MonoidalCategory H2
variable {m:Menu Tick} {X Y:m.rig (𝓞 F)}
 {x x':Trail σ s X} {y:Trail σ s Y}
def Families (x:Trail σ s X) (p:ℝ):Prop:=
 ∃ b,Fit x b∧Pass σ b p
namespace Families
lemma congr (h:Families x p) (e:x.Agree x'):Families x' p:=by
 obtain ⟨_,h,k⟩:=h; exact ⟨_,h.congr e,k⟩
lemma tensor (h:Families x p) (k:Families y q):
  Families (x.tensor y) (p+q):=by
 obtain ⟨_,h,i⟩:=h; obtain ⟨_,k,j⟩:=k
 exact ⟨_,h.tensor k,i.pair j⟩
lemma dil (h:Families x p) {c:ℝ} (hc:0<c):Families (x.dil c) (c*p):=by
 obtain ⟨_,h,k⟩:=h; exact ⟨_,h.dil hc,k.dil hc⟩
omit [Places F] in
private lemma ne (e:Coords X.shape R (𝓞 F)) (i:Tick):Nonempty (R i):=by
 have h:=Reg.pos X i
 rw [e.card] at h
 exact Fintype.card_pos_iff.mp h
lemma tester (h:Tester x):Families x 0:=by
 obtain ⟨R,e,f,h,g⟩:=h
 exact ⟨_,(Fit.basis e f).congr g.symm,Pass.cheap _ _ _ _ (ne e) h.dual⟩
lemma straight (h:Families x p):x.Straight:=by
 obtain ⟨_,h,_⟩:=h; exact h.straight
lemma bounded (h:Families x p):
  ∃ C:ℝ, ∀ᶠ n in σ.f, ∀ v r,dist (x v ⟨n,r⟩ 1) 0≤C:=by
 obtain ⟨_,h,_⟩:=h; exact h.bounded
lemma tight (h:Families x p) {t:ℝ} (ht:0≤t) {ε:ℝ} (he:0<ε):
  ∃ C:ℝ,0≤C ∧ ∀ᶠ n in σ.f, ∀ v r,
   dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t)≤ε:=by
 obtain ⟨_,h,_⟩:=h; exact h.tight ht he
lemma follows (h:Families x p) (small:Slow X.shape) (k:Tester x'):
  Follows x x' p:=by
 obtain ⟨_,h,i⟩:=h
 exact h.follows k fun _ => i.transfer small
lemma four (σ:Scale) (s:Finset (FPlace F)) (X:m.rig (𝓞 F)) {D B:Shape Tick}
  (d:Coords X.shape (D+(B+D)) (𝓞 F))
  (e:Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
  {b:ℝ} (hb:0≤b)
  (hd:d.Small)
  (dim : ∀ i,B.card i=2*D.card i)
  (lead : ∀ᶠ i in (tick σ).toFilter,
   ∃ a,Four.Lead (i.t*U σ i.toShot*b) (e.dual.mat i) a):
  Families (.basis σ s X (d.mul e) ((Score.const D 1).concat 0)) (b/4):=by
 refine ⟨_,Fit.basis _ _, ?_⟩
 rw [chart_mul_dual]
 exact (Pass.four σ s e hb (ne d) dim lead).post hd.dual
end Families
end CurveBSD.BSD.H.Approx
end
section
open Filter
namespace CurveBSD.BSD.H.Approx
namespace Anchor
open Filter Filter Reel
variable {I K Λ:Type} [NormedField K]
def sail (a b:Base) (d:ℝ):Reel I K Λ:=
 record (fun _ => (d•a).place) id*record (fun _ => (d•b).place) id
def fee (Λ:Type) (a b:Base):ℝ:=
 ((dist a b+dist a 0+dist b 0)/2)*Real.log (Nat.card Λ)
private lemma prod_record [DecidableEq Point] (x:Point) (s:Finset Point):
  ∏ z∈insert x s,(Factor.record z id:Factor Point K Λ) =
   Factor.record x id * ∏ z∈s,Factor.record z id:=by
 by_cases h:x∈s
 · rw [Finset.insert_eq_of_mem h,mul_comm]
   exact ((Factor.holds_record ..).dvd (Finset.dvd_prod_of_mem (fun z => Factor.record z id) h)).mul_record.symm
 · rw [Finset.prod_insert h]
private lemma width [DecidableEq Point] (p:Flat.TF Point K) {t} (hp:LocalTF t p)
  {d:ℝ} (hd:0≤d) (a b:Base):
  p.width {(d•a).place,(d•b).place,0}*Real.log (Nat.card Λ)=d*fee Λ a b:=by
 classical
 have iso:Isometry Base.place:=Space.isometry_ofBase
 have z:(d•(0:Base)).place=0:=by rw [smul_zero]; rfl
 rw [← z, ← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert,
  p.width_image_eq hp.realizes hp.large iso,gwidth_three,fee,
  dist_smul₀,dist_smul₀,dist_smul₀,Real.norm_of_nonneg hd]
 ring
variable [Finite Λ]
lemma pin [Nonempty Λ] (l:Lens I K) (a b) {d:ℝ} (hd:0≤d):
  l.pin (sail a b d:Reel I K Λ)=d*fee Λ a b:=by
 classical
 refine (Lens.good_of_eq tendsto_const_nhds (Lens.each_of (.of_forall fun i p hp => ?_))).2
 rw [← width p hp hd, ← Factor.price_diag _ _ (by simp),prod_record,
  prod_record,Finset.prod_singleton, ← mul_assoc]
 rfl
private lemma cap (C:Factor Point K Λ) (p:Flat.TF Point K) {t} (hp:LocalTF t p)
  (a b:Base) {d:ℝ} (hd:0≤d):
  (C*(Factor.record (d•a).place id*Factor.record (d•b).place id)).price p ≤
   (C*Factor.record 0 id).price p+(↑(d*fee Λ a b):EReal):=by
 classical
 apply (Factor.le_price_record p _ 0 id).trans
 rw [mul_right_comm]
 have h:=Factor.price_copy hp.large (A:=C*Factor.record 0 id) (f:=id)
  {0} {(d•a).place,(d•b).place} (by simp) (by
   intro x hx
   simp only [Finset.mem_singleton] at hx
   subst x
   exact (Factor.holds_record ..).dvd (dvd_mul_left _ _))
 rw [prod_record,Finset.prod_singleton,Finset.insert_union,
  Finset.singleton_union,Set.range_id,Nat.card_congr (Equiv.Set.univ Λ)] at h
 rw [← width p hp hd]
 simpa using h
lemma stable (l:Lens I K) (a b d):l.Stable (sail a b d:Reel I K Λ):=by
 intro C h
 rw [sail, ← mul_assoc]
 exact ((l.stable_record _ h).record ((l.toZoom.holds_record ..).mul_left C)
  (.of_forall fun _ => le_rfl)).good
omit [Finite Λ] in
private lemma blend (l:Lens I K) (a b:Base) {r x y z:ℝ}
  (hr:r∈Set.Icc (0:ℝ) 1) (h:z=(1-r)*x+r*y):
  l.Interp r (sail a b x:Reel I K Λ) (sail a b y) (sail a b z):=by
 have s (v:Base):Step r (x•v).place (y•v).place (z•v).place:=
  (Step.affine hr (by rw [h,add_smul,mul_smul,mul_smul])).isometry Space.isometry_ofBase
 exact (Zoom.Interp.record (.of_forall fun _ => s a) id).mul
  (Zoom.Interp.record (.of_forall fun _ => s b) id)
private lemma upper (l:Lens I K) (a b:Base) {C:Reel I K Λ}
  (h:l.Good (C*record 0 id)) {d:ℝ} (hd:0≤d):
  l.press (C*sail a b d)≤l.press (C*record 0 id)+d*fee Λ a b:=by
 let g:I → ℝ:=fun _ => d*fee Λ a b
 have r:=h.cash (f:=g) tendsto_const_nhds
 rw [← r.eq,Lens.inc,add_sub_cancel]
 refine (stable l a b d h).mono r.good (Lens.each_of (.of_forall fun i p hp => ?_))
 rw [Pi.mul_apply _ (cash g),cash_apply,Factor.price_mul_cash]
 exact cap (C i) p hp a b hd
lemma shorter (l:Lens I K) (a b:Base) {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):
  l.Depth (sail a b 1:Reel I K Λ) (sail a b x) (x*fee Λ a b-fee Λ a b):=by
 intro C h
 have g (z):=stable l a b z h
 refine ⟨g 1,g x,?_⟩
 let P t:=l.press (C*sail a b t)
 let A:=l.press (C*record 0 id)-P x+x*fee Λ a b
 change P 1+_≤P x
 rw [← add_zero (P x)]
 apply ge_of_tendsto (tendsto_const_nhds.add
  ((tendsto_const_nhds (x:=A)).div_atTop tendsto_id))
 filter_upwards [eventually_ge_atTop 1] with y hy
 let z:=x+(1-x)*y
 have yp:0<y:=by linarith
 have z0:=add_nonneg hx.1 (mul_nonneg (sub_nonneg.mpr hx.2) yp.le)
 have hr:y⁻¹∈Set.Icc (0:ℝ) 1:=⟨by positivity,inv_le_one_of_one_le₀ hy⟩
 have e:1=(1-y⁻¹)*x+y⁻¹*z:=by dsimp [z]; field_simp; ring
 have step:P 1≤(1-y⁻¹)*P x+y⁻¹*(l.press (C*record 0 id)+z*fee Λ a b):=
  (Lens.press_interp hr ((Zoom.Interp.refl ..).mul (blend l a b hr e))
   (g x) (g z) (g 1)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (upper l a b h z0) hr.1))
 refine (add_le_add step le_rfl).trans_eq ?_
 dsimp [A,z]
 field_simp; ring
end Anchor
open Filter Filter Row
open BSD.P2.Count (Scale)
open scoped NumberField NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
 {s:Finset (FPlace F)} {Λ:Type}
namespace Anchor
def world (s:Finset (FPlace F)) (a b:Base) (d:ℝ≥0):World s Λ:=
 fun _ => sail a b d
lemma cert [Finite Λ] [Nonempty Λ] (a b:Base) (c:ℝ≥0) {d:ℝ≥0} (hd:d≤1):
  World.Cert a c (world s a b c:World s Λ) (world s a b d) 0:=by
 apply World.Link.cert
 have paid:Config.Fixed ({Obs.record b.place id}:Config F Λ) 0 := .record ..
 refine ⟨.full paid,fee Λ a b,fee Λ a b,by simp,fun u hu => ?_⟩
 rw [Mid.run_full,Mid.run_full,Config.play_record,Config.play_record,Mid.base_full,
  world,world,pin _ _ _ c.coe_nonneg,pin _ _ _ d.coe_nonneg,zero_add,sub_self,sub_zero]
 exact ⟨(stable _ a b _).refl,shorter _ _ _ ⟨d.coe_nonneg,hd⟩⟩
end Anchor
variable {m:Menu Tick} {σ:Scale}
 {X:m.rig (𝓞 F)} {x:Trail σ s X}
lemma Families.anchor {b:Wagon s X.shape} (fit:Fit x b)
  (size : ∀ a t t',X.shape.card ⟨a,t⟩=X.shape.card ⟨a,t'⟩)
  (tape : ∀ r>(0:ℝ), ∀ v (i:Tick), ∃ c,b r v i =
   Factor.record 0 id *
    Factor.record (Base.place ((σ.k i.n*r)•(north:Base))) id *
    Factor.cash c):
  Families x 0:=by
 classical
 refine ⟨b,fit,Pass.of_constant σ b 0 fun ξ hx c hc ε he => ?_⟩
 filter_upwards [eventually_ge_atTop 1] with j hj
 refine .of_forall fun k => ⟨0,by simpa using he.le,fun Q => ?_⟩
 obtain ⟨Idx,⟨inst⟩,hne,⟨e⟩⟩ : ∃ J:Type,Nonempty (Fintype J)∧Nonempty J∧Nonempty (∀ t:Temp,row k X.shape t ≃ J):=by
  refine ⟨X.shape (Tick.mk k 1),⟨X.shape.finite _⟩,?_,⟨fun t => ?_⟩⟩
  · exact (@Fintype.card_pos_iff _ (X.shape.finite (Tick.mk k 1))).mp (X.pos _)
  · exact @Fintype.equivOfCardEq _ _ (X.shape.finite (Tick.mk k t)) (X.shape.finite (Tick.mk k 1)) (size k t 1)
 let a:=side σ k j Q
 let z:=(σ.k k.n*(ξ*horizon j))•Q north+a
 have jp:0<j:=by linarith
 suffices g : ∀ d:ℝ≥0,0<(d:ℝ) →
   EmitsTape σ j Q d e (b.dil ξ) (Anchor.world s a z d) from
  .tape e (Anchor.cert a z c (short_small hj)) (g c hc) (g (short j) (tiny_pos jp))
 intro d hd v i
 let r:=ξ*((d:ℝ)*horizon j)
 obtain ⟨p,h⟩:=tape r (mul_pos hx (mul_pos hd (horizon_pos jp))) v ⟨k,i.2⟩
 have l:place Q a d (Base.place ((σ.k k.n*r)•(north:Base))) =
   Base.place ((d:ℝ)•z):=by
  change Base.place (Q _+_)=_
  dsimp [z]
  rw [map_smul,smul_add,smul_smul]
  dsimp [r]; ring_nf
 have recEq (p:Point):
   Factor.pull (e i.2) (Factor.record p id:Factor Point (CPlus v.val.p) Idx) =
    Factor.record p id:=by
  rw [Factor.pull_record]
  exact Factor.record_congr _ fun _ _ => (e i.2).injective.eq_iff
 refine ⟨p,?_⟩
 rw [Wagon.dil,h,map_mul,map_mul,Factor.map_cash,Factor.map_record,Factor.map_record,
  place_origin,l,Anchor.world,Anchor.sail,Pi.mul_apply,Reel.record_apply,Reel.record_apply,
  map_mul,recEq,recEq]
end CurveBSD.BSD.H.Approx
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Topology Row
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [Places F] {v:FPlace F}
open CategoryTheory MonoidalCategory H2
variable {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} {X Y:m.rig (𝓞 F)}
noncomputable def Gen (x:Trail σ s X) (p:ℝ):Prop:=by
 exact Families x p
namespace Gen
variable {x x':Trail σ s X} {y:Trail σ s Y} {p q:ℝ}
lemma congr (h:Gen x p) (e:x.Agree x'):Gen x' p:=by
 exact Families.congr h e
lemma tensor (h:Gen x p) (k:Gen y q):Gen (x.tensor y) (p+q):=by
 exact Families.tensor h k
lemma dil (h:Gen x p) {c:ℝ} (hc:0<c):Gen (x.dil c) (c*p):=by
 exact Families.dil h hc
lemma tester (h:Tester x):Gen x 0:=by
 exact Families.tester h
lemma straight (h:Gen x p):x.Straight:=by
 exact Families.straight h
lemma bounded (h:Gen x p):
  ∃ C:ℝ, ∀ᶠ n in σ.f, ∀ v r,dist (x v ⟨n,r⟩ 1) 0≤C:=by
 exact Families.bounded h
lemma tight (h:Gen x p) {t:ℝ} (ht:0≤t) {ε:ℝ} (he:0<ε):
  ∃ C:ℝ,0≤C ∧ ∀ᶠ n in σ.f, ∀ v r,
   dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t)≤ε:=by
 exact Families.tight h ht he
lemma follows (h:Gen x p) (small:Slow X.shape) (k:Tester x'):
  Follows x x' p:=by
 exact Families.follows h small k
lemma four (σ:Scale) (s:Finset (FPlace F)) (X:m.rig (𝓞 F)) {D B:Shape Tick}
  (d:Coords X.shape (D+(B+D)) (𝓞 F))
  (e:Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
  {b:ℝ} (hb:0≤b)
  (hd:d.Small)
  (dim : ∀ i,B.card i=2*D.card i)
  (lead : ∀ᶠ i in (tick σ).toFilter,
   ∃ a,Four.Lead (i.t*U σ i.toShot*b) (e.dual.mat i) a):
  Gen (.basis σ s X (d.mul e) ((Score.const D 1).concat 0)) (b/4):=by
 exact Families.four σ s X d e hb hd dim lead
lemma anchor {b:Wagon s X.shape} (fit:Fit x b)
  (size : ∀ a t t',X.shape.card ⟨a,t⟩=X.shape.card ⟨a,t'⟩)
  (tape : ∀ r>(0:ℝ), ∀ v (i:Tick), ∃ c,b r v i =
   Factor.record 0 id *
    Factor.record (Base.place ((σ.k i.n*r)•(north:Base))) id *
    Factor.cash c):
  Gen x 0:=by
 exact Families.anchor fit size tape
end Gen
end CurveBSD.BSD.H.Approx
end
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Approx
open Row
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} {X:m.rig (𝓞 F)}
lemma gen_families (x:Trail σ s X) (p:ℝ):Gen x p=Families x p:=by
 rfl
end CurveBSD.BSD.H.Approx
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Set Filter Filter Topology Approx
variable {ι κ K D E:Type} [NormedField K]
def region (u:ℝ):Set Point:=
 {x | x∈range Base.place∧dist x 0≤u}
lemma region_mono:Monotone region:=
 fun _ _ le _ h => ⟨h.1,h.2.trans le⟩
def On (x:Reel ι K D) (u:ℝ):Prop:=
 ∀ i,(x i).On (region u)
def Close (x:Reel ι K D):Prop:=
 ∃ u:ℝ,On x u
variable {x y:Reel ι K D} {u:ℝ}
lemma On.mono (h:On x u) {v} (le:u≤v):On x v:=
 fun _ => (h _).mono (region_mono le)
lemma On.pull (h:On x u) (f:E → D):On (Reel.pull f x) u:=
 fun _ => (h _).pull _
lemma On.mul (h:On x u) (g:On y u):On (x*y) u:=
 fun _ => (h _).mul (g _)
lemma On.prod {s:Finset κ} {x:κ → Reel ι K D}
  (h : ∀ k∈s,On (x k) u):On (∏ k∈s,x k) u:=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.prod_empty]; exact fun _ => Factor.on_one
 | insert a s ha ih =>
   rw [Finset.prod_insert ha]
   rw [Finset.forall_mem_insert] at h
   exact h.1.mul (ih h.2)
lemma Close.pull (h:Close x) (f:E → D):Close (Reel.pull f x):=
 h.imp fun _ a => a.pull f
lemma Close.mul (h:Close x) (g:Close y):Close (x*y):=by
 obtain ⟨u,h⟩:=h
 obtain ⟨v,g⟩:=g
 exact ⟨max u v,(h.mono (le_max_left ..)).mul (g.mono (le_max_right ..))⟩
lemma Close.cash (c):Close (Reel.cash c:Reel ι K D):=
 ⟨0,fun _ => Factor.on_cash _⟩
lemma Close.one:Close (1:Reel ι K D):=
 ⟨0,fun _ => Factor.on_one⟩
lemma Close.record (b:Base) (s:D → E):
  Close (Reel.record (fun _ => b.place) s:Reel ι K D):=
 ⟨dist b.place 0,fun _ => Factor.on_record (show b.place∈region _ from ⟨⟨_,rfl⟩,le_rfl⟩) _⟩
lemma Close.record_zero (s:D → E):
  Close (Reel.record 0 s:Reel ι K D):=Close.record 0 s
lemma Close.prod {s:Finset κ} {x:κ → Reel ι K D}
  (h : ∀ k∈s,Close (x k)):Close (∏ k∈s,x k):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.prod_empty]; exact one
 | insert a s ha ih =>
   rw [Finset.prod_insert ha]
   rw [Finset.forall_mem_insert] at h
   exact h.1.mul (ih h.2)
def Price [Finite D] (x:Reel Temp K D) (c:ℝ):Prop:=
 ∀ ⦃ι⦄ (l:Lens ι K),
  l.Good (Reel.reindex l.t x)∧l.press (Reel.reindex l.t x)=c
namespace Price
variable [Finite D] [Finite E] {x:Reel Temp K D} {c:ℝ}
lemma relabel (h:Price x c) (e:E ≃ D):
  Price (Reel.pull e x) c:=by
 intro _ l
 simpa using h l
lemma shift (h:Price x c) (d:Temp → Base):
  Price (Reel.shift d x) c:=by
 intro _ l
 simpa using h l
lemma cash (h:Price x c) (d:ℝ):
  Price (x*Reel.cash (fun _ => d)) (c+d):=by
 intro _ l
 rw [map_mul,Reel.reindex_cash]
 have t:=(h l).1.cash (tendsto_const_nhds (x:=d))
 exact ⟨t.good,by rw [← (h l).2,add_comm]; exact sub_eq_iff_eq_add.mp t.eq⟩
lemma prod (h:Price x c) {y:Reel Temp K E} {d}
  (g:Price y d):
  Price (Reel.pull Prod.fst x*Reel.pull Prod.snd y) (c+d):=by
 intro _ l
 simpa [(h l).2,(g l).2] using (h l).1.prod (g l).1
lemma pi [Fintype ι] {x:ι → Reel Temp K D} {c:ι → ℝ}
  (h : ∀ i,Price (x i) (c i)):
  Price (∏ i,Reel.pull (fun f:ι → D => f i) (x i)) (∑ i,c i):=by
 intro _ l
 simpa [fun i => (h i l).2] using Lens.good_pi _ fun i => (h i l).1
end Price
lemma record_mul (p:Point) (f:D → ι) (g:D → κ):
  (Factor.record p f:Factor _ K _)*Factor.record p g =
   Factor.record p (fun a => (f a,g a)):=by
 let x:Factor Point K D:=Factor.record p f
 let y:Factor Point K D:=Factor.record p g
 let z:Factor Point K D:=Factor.record p (fun a => (f a,g a))
 change x*y=z
 have hxy:x*y*z=x*y:=
  Factor.Holds.mul_record fun _ _ b => Prod.ext
   ((Factor.holds_record p f).mul y b)
   ((Factor.holds_record p g).dvd (dvd_mul_left y x) b)
 have hx:z*x=z:=
  Factor.Holds.mul_record fun _ _ b => congrArg Prod.fst (Factor.holds_record _ _ b)
 have hy:z*y=z:=
  Factor.Holds.mul_record fun _ _ b => congrArg Prod.snd (Factor.holds_record _ _ b)
 rw [← hxy,mul_comm, ← mul_assoc,hx,hy]
lemma record_pi [Fintype ι] (p:Point):
  (∏ i,Factor.record p (fun f:ι → D => f i)) =
   (Factor.record p id:Factor _ K _):=by
 let z:Factor Point K (ι → D):=Factor.record p id
 let x (i:ι):=Factor.record (K:=K) p (fun f:ι → D => f i)
 have h:(∏ i,x i)*z = ∏ i,x i:=
  Factor.Holds.mul_record fun _ _ b => funext fun i =>
   (Factor.holds_record p (fun f:ι → D => f i)).dvd
    (Finset.dvd_prod_of_mem x (Finset.mem_univ i)) b
 have hx (i):z*x i=z:=
  Factor.Holds.mul_record fun _ _ b => congrFun (Factor.holds_record p id b) i
 have hs (s:Finset ι):z * ∏ i∈s,x i=z:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rwa [Finset.prod_insert hi, ← mul_assoc,hx]
 exact h.symm.trans ((mul_comm ..).trans (hs _))
structure Loop (K D:Type) [NormedField K] where
 reel (R:ℕ+):Reel Temp K D
 close (R):Close (reel R)
 holds (R t):(reel R t).Holds 0 id
lemma Loop.ext {K D:Type} [NormedField K] {a₁ a₂:Loop K D}
  (h1:a₁.reel=a₂.reel):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Loop.mk.injEq]
 exact h1
namespace Loop
instance:Zero (Loop K D):=
 ⟨⟨fun _ => Reel.record 0 id,fun _ => .record_zero _,fun _ _ => Factor.holds_record ..⟩⟩
@[simp] lemma reel_zero (R):(0:Loop K D).reel R=Reel.record 0 id:=rfl
def pull (x:Loop K D) (e:E ≃ D):Loop K E where
 reel R:=Reel.pull e (x.reel R)
 close R:=(x.close R).pull _
 holds R t:=fun _ _ b => e.injective ((x.holds R t).pull e b)
@[simp] lemma reel_pull (x:Loop K D) (e:E ≃ D) (R):
  (x.pull e).reel R=Reel.pull e (x.reel R):=rfl
@[simp] lemma pull_refl (x:Loop K D):x.pull (.refl _)=x:=by
 apply Loop.ext; funext R t; simp
@[simp] lemma pull_pull (x:Loop K D) (e:E ≃ D) (f:ι ≃ E):
  (x.pull e).pull f=x.pull (f.trans e):=by apply Loop.ext; funext R t; simp; rfl
@[simp] lemma zero_pull (e:E ≃ D):(0:Loop K D).pull e=0:=by
 apply Loop.ext; funext R t
 exact Factor.record_congr _ fun _ _ => e.injective.eq_iff
def tensor (x:Loop K D) (y:Loop K E):Loop K (D×E) where
 reel R:=Reel.pull Prod.fst (x.reel R)*Reel.pull Prod.snd (y.reel R)
 close R:=((x.close R).pull _).mul ((y.close R).pull _)
 holds R t:=fun _ _ b => Prod.ext
  (((x.holds R t).pull Prod.fst).mul _ b)
  (((y.holds R t).pull Prod.snd).dvd (dvd_mul_left ..) b)
@[simp] lemma reel_tensor (x:Loop K D) (y:Loop K E) (R):
  (x.tensor y).reel R=Reel.pull Prod.fst (x.reel R)*Reel.pull Prod.snd (y.reel R):=rfl
@[simp] lemma tensor_zero_zero:(0:Loop K D).tensor (0:Loop K E)=0:=by
 apply Loop.ext; funext R t
 simp only [reel_tensor,reel_zero,Reel.pull_record,Pi.mul_apply,Reel.record_apply,id_eq]
 exact record_mul ..
section Pi
variable [Fintype ι]
def rawPi (x:ι → Loop K D):Loop K (ι → D) where
 reel R := ∏ i,Reel.pull (fun f => f i) ((x i).reel R)
 close R := .prod fun i _ => ((x i).close R).pull _
 holds R t:=by
  simp only [Finset.prod_apply,Reel.pull_apply]
  exact fun _ _ b => funext fun i =>
   (((x i).holds R t).pull (fun f:ι → D => f i)).dvd
    (Finset.dvd_prod_of_mem
     (fun j => Factor.pull (fun f:ι → D => f j) ((x j).reel R t))
     (Finset.mem_univ i)) b
noncomputable def piAux (x:ι → Loop K D):{z:Loop K (ι → D) // z=rawPi x}:=
 ⟨_,rfl⟩
def pi (x:ι → Loop K D):=(piAux x).val
@[simp] lemma reel_pi (x:ι → Loop K D) (R):
  (pi x).reel R = ∏ i,Reel.pull (fun f:ι → D => f i) ((x i).reel R):=by
 rw [pi,(piAux x).2]; rfl
@[simp] lemma pi_zero:pi (fun _:ι => (0:Loop K D))=0:=by
 apply Loop.ext; funext R t
 simp [record_pi]
lemma on_reel_pi {x:ι → Loop K D} {u:ℝ} {R}
  (h : ∀ i,On ((x i).reel R) u):On ((pi x).reel R) u:=by
 rw [reel_pi]
 exact On.prod fun i _ => (h i).pull _
end Pi
def meet (x y:Loop K D) (R:ℕ+) (H:ℝ):Reel Temp K D:=
 x.reel R*Reel.shift (fun _ => H•(east:Base)) (y.reel R)
lemma meet_pull (x y:Loop K D) (e:E ≃ D) (R H):
  (x.pull e).meet (y.pull e) R H=Reel.pull e (x.meet y R H):=by
 simp [meet,Reel.pull_shift]
lemma meet_tensor (x y:Loop K D) (x' y':Loop K E) (R H):
  (x.tensor x').meet (y.tensor y') R H =
   Reel.pull Prod.fst (x.meet y R H)*Reel.pull Prod.snd (x'.meet y' R H):=by
 simp only [meet,reel_tensor,map_mul,Reel.pull_shift]
 exact mul_mul_mul_comm ..
lemma meet_pi [Fintype ι] (x y:ι → Loop K D) (R H):
  (pi x).meet (pi y) R H =
   ∏ i,Reel.pull (fun f:ι → D => f i) ((x i).meet (y i) R H):=by
 simp [meet,Reel.pull_shift,Finset.prod_mul_distrib]
variable [Finite D] [Finite E]
def Earn (x y:Loop K D) (b:ℝ):Prop:=
 ∃ e:ℕ+ → ℝ,Tendsto e atTop (𝓝 b) ∧ ∀ R, ∃ f:ℝ → ℝ,
  (∀ H>0,Price (x.meet y R H) (f H)) ∧
  Tendsto (fun H => 4*H*(f H-Real.log (Nat.card D)*H)) atTop (𝓝 (e R))
namespace Earn
variable {x y x' y':Loop K D} {b:ℝ}
lemma of_price (h:Earn x y b)
  (g : ∀ R H,0<H → ∀s,Price (x.meet y R H) s → Price (x'.meet y' R H) s):
  Earn x' y' b:=by
 obtain ⟨e,l,Q⟩:=h
 refine ⟨e,l,fun R => ?_⟩
 obtain ⟨f,p,t⟩:=Q R
 exact ⟨f,fun H h => g _ H h _ (p _ h),t⟩
lemma pull (h:Earn x y b) (e:E ≃ D):Earn (x.pull e) (y.pull e) b:=by
 obtain ⟨c,l,Q⟩:=h
 refine ⟨c,l,fun R => ?_⟩
 obtain ⟨f,p,t⟩:=Q R
 rw [Nat.card_congr e]
 refine ⟨f,fun H h => ?_,t⟩
 rw [meet_pull]
 exact (p _ h).relabel e
lemma tensor [Nonempty D] [Nonempty E] {x' y':Loop K E} {b'}
  (h:Earn x y b) (g:Earn x' y' b'):Earn (x.tensor x') (y.tensor y') (b+b'):=by
 obtain ⟨c,l,Q⟩:=h
 obtain ⟨c',l',Q'⟩:=g
 refine ⟨_,l.add l',fun R => ?_⟩
 obtain ⟨f,p,t⟩:=Q R
 obtain ⟨f',p',t'⟩:=Q' R
 refine ⟨fun H => f H+f' H,fun H h => ?_,?_⟩
 · rw [meet_tensor]
   exact (p _ h).prod (p' _ h)
 · rw [Nat.card_prod,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
   exact (t.add t').congr fun H => by dsimp only; ring
lemma copy (h:Earn x y b) (ι:Type) [Fintype ι]:
  Earn (pi (fun _:ι => x)) (pi (fun _ => y)) (Nat.card ι*b):=by
 obtain ⟨c,l,Q⟩:=h
 refine ⟨_,l.const_mul _,fun R => ?_⟩
 obtain ⟨f,p,t⟩:=Q R
 refine ⟨fun H => Nat.card ι*f H,fun H h => ?_,?_⟩
 · rw [meet_pi]
   simpa [Nat.card_eq_fintype_card] using Price.pi (fun _:ι => p _ h)
 · rw [Nat.card_fun,Nat.cast_pow,Real.log_pow]
   exact (t.const_mul _).congr fun H => by dsimp only; ring
lemma zero [Nonempty D]:Earn (0:Loop K D) 0 0:=by
 refine ⟨_,tendsto_const_nhds,fun R => ⟨fun H => Real.log (Nat.card D)*H, ?_,by simp⟩⟩
 intro H h _ l
 dsimp only
 rw [meet,reel_zero,Reel.shift_record_zero,map_mul,Reel.reindex_record,Reel.reindex_record,
  mul_comm _ H]
 apply Lens.record_pair
 convert tendsto_const_nhds using 1
 ext
 have e:Isometry Base.place:=Space.isometry_ofBase
 change dist (Base.place 0) (Base.place _)=_
 rw [e.dist_eq]
 simp [east.property,norm_smul,abs_of_pos h]
end Earn
structure Act (x:Loop K D):Prop where
 self:Earn x x 0
 left : ∃ b,Earn x 0 b
 right : ∃ b,Earn 0 x b
namespace Act
variable {x:Loop K D} {y:Loop K E}
lemma zero [Nonempty D]:Act (0:Loop K D):=
 ⟨.zero,⟨_,.zero⟩,⟨_,.zero⟩⟩
lemma pull (h:Act x) (e:E ≃ D):Act (x.pull e):=
 ⟨h.self.pull _,h.left.imp fun _ a => by simpa using a.pull e,
  h.right.imp fun _ a => by simpa using a.pull e⟩
lemma tensor [Nonempty D] [Nonempty E] (h:Act x) (g:Act y):Act (x.tensor y) where
 self:=by simpa using h.self.tensor g.self
 left:=by
  obtain ⟨_,a⟩:=h.left
  obtain ⟨_,b⟩:=g.left
  rw [← tensor_zero_zero]
  exact ⟨_,a.tensor b⟩
 right:=by
  obtain ⟨_,a⟩:=h.right
  obtain ⟨_,b⟩:=g.right
  rw [← tensor_zero_zero]
  exact ⟨_,a.tensor b⟩
end Act
end Loop
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter Topology Row Model P2
open BSD.P2.Count (Scale)
open scoped NumberField
structure Ramp (B:FreqBox) where
 ψ:ℝ → ℝ
 continuous:Continuous ψ
 nonneg : ∀ r,0≤ψ r
 le : ∀ r,0≤r → ψ r≤r
 off : ∀ r∉Set.Ioo B.a B.b,ψ r=0
def Sharpens {B:FreqBox} (p:ℕ+ → Ramp B):Prop:=
 ∀ r∈Set.Ioo B.a B.b,Tendsto (fun R => (p R).ψ r) atTop (𝓝 r)
abbrev Rotation:=Base ≃ₗᵢ[ℝ] Base
def turn (Q:Rotation) (e:Axis):Axis:=
 ⟨Q e,(Q.norm_map _).trans e.property⟩
variable {F:Level} {σ:Scale}
def form (D:Model.Shade F) (B:FreqBox) (m:ℕ) (v:FPlace F)
  (e:Axis):BoxShape v.p D.K:=
 { shell:=⟨e,B.a,B.a_pos⟩
   page:=default
   σ:=D.branch v
   m }
def TrailsBand (D:Model.Shade F) {B:FreqBox} (m:ℕ)
  (P:Ramp B) (L:ℝ) (v:FPlace F)
  {M:ℕ} (Y:Reel Temp (CPlus v.p) (Model.Letter D.K M)):Prop:=
 ∀ Q:Rotation,BoxOp (form D B m v (turn Q north)) (readLetter D.K M)
  (Reel.map (fun _ => Space.map Q) Y) 0
  (.branch fun q => L*P.ψ (horizontal (turn Q north) q))
def DeepBox (s:Finset (FPlace F)) (B:FreqBox) (M:Radix σ):Prop:=
 ∀ (v:s) (n:ℕ),v.val.p.val^rounds σ B.h n∣M n
variable {s:Finset (FPlace F)}
def BoxTape (D:Model.Shade F) (c:Count.Coords σ)
  {B:FreqBox} (P:ℕ+ → Ramp B) (M:Radix σ)
  {A:Shape Tick} (y:Wagon s A):Prop:=
 ∀ i:Shot, ∃ e : ∀ t,A ⟨i,t⟩ ≃ (Fin i.N → c i.n → Model.Letter D.K (M i.n)),
  ∀ r>(0:ℝ), ∀ v:s,
   ∃ Y:Reel Temp (CPlus v.val.p) (Model.Letter D.K (M i.n)),
    TrailsBand D (rounds σ B.h i.n) (P i.R) (σ.k i.n*r) v.val Y ∧
    ∀ t, ∃ a,y r v ⟨i,t⟩ =
     (∏ j:Fin i.N, ∏ k:c i.n,Factor.pull (fun x => e t x j k) (Y t)) *
      Factor.cash a
end CurveBSD.BSD.H.Approx
end
end
