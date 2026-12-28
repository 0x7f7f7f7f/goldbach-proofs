import Conjectures.Goldbach.Bsd386Dispersion.Volume102
import Conjectures.Goldbach.Bsd386Dispersion.Volume120
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real MeasureTheory MeasureTheory
open scoped Pointwise
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {F E:Level} {w:ℝ}
section
lemma hue_good:Good (hue F):=⟨dyes_compact .., fun h => h.2 rfl⟩
def fine (v:Place F) (l u:ℝ):=(gamma F v).real (F.line (Set.Icc l u))
def toll (v:Place F) (l u:ℝ):=(gamma F v).real {x | x.t∈Set.Icc l u}
lemma fine_rate (v:Place F):Rate (fine v) (v.localDegree:ℝ)⁻¹ where
 nonneg:=by positivity
 bound τ hτ:=by
  obtain ⟨C,_,h⟩:=gamma_real_rate v hτ
  refine ⟨max C ((gamma F v).real {x|x.t ≤ -τ}),fun l u le lu => ?_,fun l u _ le => ?_⟩
  · rw [← div_eq_inv_mul]
    exact sub_le_iff_le_add'.mp ((abs_le.mp (h l u le lu).2).2.trans (le_max_left ..))
  · exact le_trans (measureReal_mono (fun x hx => le_trans hx.1.2 le)
     (gamma_negative_tail v hτ).ne) (le_max_right ..)
lemma toll_rate (v:Place F):Rate (toll v) 1 where
 nonneg:=zero_le_one
 bound τ hτ:=by
  obtain ⟨C,_,h⟩:=gamma_real_rate v hτ
  refine ⟨max C ((gamma F v).real {x|x.t ≤ -τ}),fun l u le lu => ?_,fun l u _ le => ?_⟩
  · rw [one_mul]
    exact sub_le_iff_le_add'.mp ((abs_le.mp (h l u le lu).1).2.trans (le_max_left ..))
  · exact le_trans (measureReal_mono (fun x hx => le_trans hx.2 le)
     (gamma_negative_tail v hτ).ne) (le_max_right ..)
def pale (le:F≤E):Set E.G:=(Level.restr le).ker
lemma pale_mem (le:F≤E) (g):g∈pale le ↔ Level.restr le g=1:=Iff.rfl
lemma pale_size (le:F≤E):(pale le).ncard*F.degree=E.degree:=by
 have h:=(Level.restr le).ker.card_mul_index
 rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (Level.surjective_restr le)] at h
 rw [← F.card_G, ← E.card_G, ← Nat.card_coe_set_eq]
 rw [Subgroup.card_top] at h; exact h
lemma pale_prod (le:F≤E):(pale le)⁻¹*pale le=pale le:=by
 ext x
 constructor
 · rintro ⟨a,ha,b,hb,rfl⟩
   rw [Set.mem_inv,pale_mem,map_inv,inv_eq_one] at ha
   rw [pale_mem] at hb
   rw [pale_mem,map_mul,ha,hb,one_mul]
 · exact fun h => ⟨1,by simp [pale_mem],x,h,one_mul x⟩
lemma pale_self (F:Level) (g:F.G) (h:g∈pale le_rfl):g=1:=by
 simpa [pale_mem] using h
lemma pale_volume (le:F≤E) (v:Place F) (k:ℝ):
  (k*v.localDegree)*(pale le).ncard/E.degree=k*F.mass v:=by
 have ed:(0:ℝ)<E.degree:=by exact_mod_cast E.degree_pos
 have fd:(0:ℝ)<F.degree:=by exact_mod_cast F.degree_pos
 rw [Level.mass,← mul_div_assoc,div_eq_div_iff ed.ne' fd.ne',
  mul_assoc _ (↑(pale le).ncard:ℝ),←Nat.cast_mul,pale_size]
lemma local_pos (v:Place F):(0:ℝ)<v.localDegree:=by
 have h:=F.mass_pos v
 rw [Level.mass,lt_div_iff₀ (by exact_mod_cast F.degree_pos),zero_mul] at h
 exact h
lemma Rate.pack {ν:ℝ → ℝ → ℝ} {ρ:ℝ}
  (r:Rate ν ρ) (B:Set F.G) (a:ℝ) {b ε} (hb:0<b) (he:0<ε):
  ∃ P:Pack F,P.Harmonic ν ρ B b a ε:=by
 obtain ⟨_,k⟩:=r.exists_pulse B a he {b} (Set.finite_singleton _) ∅ Set.finite_empty
 obtain ⟨P,h,-⟩:=k b rfl hb
 exact ⟨P,h⟩
def Slot.left (s:Slot F):F.Time:=⟨s.X.a,s.X.g⟩
lemma Slot.cap (s:Slot F):Cap F s.p s.h:=⟨s.reg,s.bound⟩
lemma Slot.thin (s:Slot F) {δ:ℝ} (len:s.X.len≤δ) (ht:s.h≤δ):
  Thin s.p s.left δ:=by
 refine ⟨⟨s.reg,fun x => (s.bound x).trans ht⟩,fun x hx => ?_⟩
 obtain ⟨⟨l,u⟩,g⟩:=s.support hx
 refine (tube_iff_mem ..).mpr ⟨?_,g⟩
 change |x.t-s.X.a| ≤ δ
 rw [abs_of_nonneg (sub_nonneg.mpr l)]
 exact (sub_le_sub u le_rfl).trans len
lemma erase_le (P:Pack F) (i j) (h:j≠i):
  (P.slot j).p≤P.erase i:=
 Finset.single_le_sum (fun l _ => (P.slot l).nonneg) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
namespace Pack
variable (P:Pack F) (i:Fin P.n)
def r:ℝ:=(P.slot i).left.R
lemma r_pos:0<P.r i:=(P.slot i).left.R_pos
def tab (x:F.Time):ℝ:=P.r i*P.bill i x
lemma high:High (P.tab i):=by
 have pos:=P.r_pos i
 have usc:UpperSemicontinuous (P.tab i):=by
  intro x a lt
  exact (P.bill_usc i x (a/P.r i) ((lt_div_iff₀' pos).mpr lt)).mono
   (fun _ h => (lt_div_iff₀' pos).mp h)
 refine ⟨fun x => mul_nonneg pos.le (P.bill_nonneg ..),usc.measurable,?_,?_,.of_forall usc⟩
 · have g:Good (P.tracks i):=⟨P.tracks_compact i,P.tracks_avoid i⟩
   apply g.tsupp
   intro x hx
   refine P.bill_support i (fun h => hx ?_)
   rw [tab,h,mul_zero]
 · obtain ⟨b,k⟩:=P.bill_bound i
   exact ⟨_,fun x => mul_le_mul_of_nonneg_left (k x) pos.le⟩
def limit:Ray A:=depth T (P.tab i)
lemma limit_nn:0≤P.limit T i:=depth_nn T (P.high i)
lemma isolate:
  Cover T F (P.slot i).p (P.erase i) (P.limit T i):=by
 let s:=P.slot i
 apply depth_upper T (P.high i) s.cap (P.reg_erase i) s.X.compact
  (fun _ => s.support) (fun _ hx => hx.1.2)
 intro x hx z hz
 obtain ⟨j,hj,zj⟩:=P.support_erase i hz.ne'
 let t:=P.slot j
 have ez:(P.erase i).down F z≤t.h:=by
  have k:=P.p_down zj
  rw [← P.add_erase i,Profile.down_add] at k
  exact ((le_add_of_nonneg_left (s.cap.down_nn z)).trans_eq k).trans (t.bound z)
 have mem:x⁻¹*z∈P.offset i j:=by
  rw [offset,Strip.set_mul,Strip.set_inv]
  exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) zj
 have c:=P.line_le_bill i j (x⁻¹*z)
 rw [line,ite_eq_right (Ne.symm hj),Set.indicator_of_mem mem] at c
 refine le_trans ?_ (mul_le_mul_of_nonneg_left c (P.r_pos i).le)
 change _≤exp s.X.a*((s.h+t.h)*exp s.X.len)
 rw [mul_left_comm, ← exp_add,Strip.len,add_sub_cancel]
 exact mul_le_mul_of_nonneg_right (add_le_add_right ez _) (exp_pos _).le
def Fits (z e:Ray A):=
 ∀ j,P.r j•e≤(P.r j•z-P.limit T j)⁺
end Pack
def Fills (ν:ℝ → ℝ → ℝ) (ρ:ℝ) (B:Set F.G) (b δ:ℝ) (z e:Ray A):=
 ∀ ⦃ε a⦄,ε≤δ → ∀ P:Pack F,P.Harmonic ν ρ B b a ε → P.Fits T z e
variable {T} {C:Casting} {R:Light T C} {z e:Ray A} {f g:Sample → ℝ}
lemma Light.fills {ν:ℝ → ℝ → ℝ} {ρ:ℝ} {B:Set F.G} {b δ:ℝ}
  (sz:R.Shows z f) (se:R.Shows e g)
  (win : ∀ᵐ ω ∂C.P,0<g ω → ∃ c:ℝ,0≤c ∧
   g ω≤f ω-(δ*(C.xi F ω).real (hue F)+(ρ*b+δ)*c) ∧
   ∀ l u,l≤u → 0∉Set.Icc l u →
    (C.xi F ω).real (dyes (B⁻¹*B) l u)≤ν l u*c):
  Fills T ν ρ B b δ z e:=by
 intro ε a le P pack i
 have d:=R.show_depth (P.high i).integrable
 have pos:=(P.r_pos i).le
 apply ((se.smul _).order (((sz.smul _).sub d).positive)).mpr
 filter_upwards [win] with ω gol
 change _≤_⊔(0:ℝ)
 rcases le_or_gt (g ω) 0 with neg|gt
 · exact le_sup_of_le_right (mul_nonpos_of_nonneg_of_nonpos pos neg)
 obtain ⟨c,nn,h,k⟩:=gol gt
 apply le_sup_of_le_left
 have tax:=pack.tax i (C.xi F ω) c (fun _ cp off => (C.xi_finite ω ⟨cp,off⟩).ne) nn k
 unfold Pack.tab
 rw [integral_const_mul, ← mul_sub]
 refine mul_le_mul_of_nonneg_left (h.trans (sub_le_sub le_rfl (tax.trans ?_))) pos
 exact add_le_add (mul_le_mul_of_nonneg_right le measureReal_nonneg)
  (mul_le_mul_of_nonneg_right (add_le_add_right le _) nn)
lemma Light.force (le:F≤E) (v:Place F)
  {S:Set Sample} (me:MeasurableSet S)
  {c:Sample → ℝ} (ic:Integrable c C.P) (nn:0≤c)
  (line : ∀ᵐ ω ∂C.P,ω∈S → C.OnLine F v ω (c ω))
  (sz:R.Shows z f)
  {k:ℝ} (k0:0≤k)
  (block : ∀ b:ℝ,0<b → k*F.mass v<b*(pale le).ncard/E.degree →
   ∀ δ>0, ∀ e,0≤e →
    Fills T (fine v) (v.localDegree:ℝ)⁻¹ (pale le) b δ z e →
    cost e≤0):
  ∀ᵐ ω ∂C.P,ω∈S → f ω≤k*c ω:=by
 let m ω:=(C.xi E ω).real (hue E)
 have im:Integrable m C.P:=(R.show_xi hue_good).integrable
 have room (δ:ℝ) (pos:0<δ) : ∀ᵐ ω ∂C.P,ω∈S →
   f ω≤δ*m ω+(k+δ+δ)*c ω:=by
  let d ω:=δ*m ω+(k+δ+δ)*c ω
  let g:=S.indicator fun ω => (f ω-d ω)⁺
  have ig:Integrable g C.P:=
   (sz.integrable.sub ((im.const_mul δ).add (ic.const_mul _))).pos_part.indicator me
  have se:=R.shows ig
  let e:=R.read (ig.toL1 g)
  have en:0≤e:=se.nn.mpr (.of_forall
   (Set.indicator_nonneg (fun _ _ => posPart_nonneg _)))
  have kill:cost e≤0:=by
   refine block ((k+δ)*v.localDegree) (mul_pos (by linarith) (local_pos v))
    (by rw [pale_volume]; gcongr; exacts [F.mass_pos v,by linarith]) δ pos e en
    (Light.fills sz se ?_)
   filter_upwards [line,R.project le] with ω hl hp gt
   have hs:ω∈S:=by
    by_contra h
    exact gt.ne' (Set.indicator_of_notMem h _)
   refine ⟨c ω,nn _,?_,?_⟩
   · rw [mul_left_comm,inv_mul_cancel₀ (local_pos v).ne',mul_one]
     change g ω≤f ω-d ω
     unfold g at *
     rw [Set.indicator_of_mem hs] at gt ⊢
     exact sup_le le_rfl (by by_contra! h; exact gt.not_ge (sup_le h.le le_rfl))
   · intro l u lu ok
     let I:Strip F:=⟨l,u,1,lu⟩
     rw [pale_prod,show dyes (pale le) l u=Level.restrTime le ⁻¹' I.set from rfl,
      Measure.real,hp _ I.compact.measurableSet (fun h => ok h.1)]
     have sub:I.set⊆{x | x.g=1}:=fun _ h => h.2
     unfold Casting.OnLine at hl
     rw [← Measure.restrict_eq_self _ sub,hl hs,Measure.smul_apply,
      Measure.restrict_eq_self _ sub,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (nn _),mul_comm]
     exact le_rfl
  have z:0=e:=eq_of_cost en (by rw [map_zero]; exact (cost_nonneg en).antisymm kill)
  filter_upwards [se.clean.mp z.symm] with ω hz hs
  have h:(f ω-d ω)⁺ = 0:=(Set.indicator_of_mem hs _).symm.trans hz
  exact sub_nonpos.mp (le_sup_left.trans_eq h)
 obtain ⟨a,ta,ha⟩:=exists_seq_forall_of_frequently eventually_pos.frequently
 have ta:=small.comp ta
 filter_upwards [ae_all_iff.mpr fun n => room (a n) (ha n)] with ω h hs
 simpa using ge_of_tendsto
  ((ta.mul_const (m ω)).add (((ta.const_add k).add ta).mul_const (c ω)))
  (.of_forall fun n => h n hs)
end
section
open Rx
def red (w:ℝ) (e:Ray A) (Q:Rx):Realm (T.obj w):=L T w Q⊔slide e ⊤
omit [H.Good A] [T.Detection] in
lemma red_wt (e:Ray A) (Q:Rx):wt (red T w e Q)=wt (⊤:Realm (T.obj w)):=
 wt_band le_top _
variable {e:Ray A}
lemma red_val {Q:Rx} (hq:Q.Reg F) (hw:Q.mu≤w) (he:0≤e):
  valn (red T w e Q)=valn (⊤:Realm (T.obj w))-Q.mu*cost e:=by
 have h:=(closed_L T w hq).valn_cover le_top he
 have k:=wt_slot T .zero hq (w:=w) (by simpa)
 rw [L_zero,zero_add] at k
 rw [k] at h
 unfold red; linarith
variable {v u:Place F} {B:Set F.G} {ν:ℝ → ℝ → ℝ} {ρ s b δ:ℝ}
lemma pin_mesh (hs : 0 ≤ s) (col : ∀ k ∈ B, k⁻¹ • v = u)
  (he:0≤e) {D:ℝ} (hd:0<D)
  (pos:0<δ) (supply:Fills T ν ρ B b δ (s•coin A F u) ((2*D)•e))
  {g:ℝ} (hg:0<g):
  ∀ᶠ a:ℝ in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ P:Pack F,P.Harmonic ν ρ B b a ε →
   ∀ ⦃d:Profile⦄ ⦃w⦄,d.Regular F → (d+P.p).mu<w →
    (ofSeam d+pin v s).mu≤w →
    P.p.mu*cost e ≤ s*F.mass v*cost e+g ∧
    GLE (red T w e (ofSeam d+pin v s)) (red T w e (ofSeam (d+P.p))) g:=by
 obtain ⟨η,py,cheap⟩:=(eventually_pos.and
  (((small.mul_const (b*B.ncard/F.degree)).div_const D).eventually (ge_mem_nhds
   (show 0*(b*B.ncard/F.degree)/D<g by simpa)))).exists
 filter_upwards [(Real.tendsto_exp_atTop.const_mul_atTop hd).eventually
  (eventually_ge_atTop 1)] with a big
 filter_upwards [small.eventually (ge_mem_nhds pos),access T v hs py]
  with ε tiny leak P pack d w reg wide pin_wide
 let M:=L T w (ofSeam d+pin v s)
 have mb:M≤K T w d:=L_drop T w (.ofSeam reg) (pin_reg v hs)
 let W i:Window (K T w d):=
  ⟨K T w (d+(P.slot i).p),K_drop T reg (P.slot i).reg,closed_K T _ _⟩
 have wi i:=(Profile.mu_mono (add_le_add_right (P.slot_le i) d)).trans_lt wide
 have fits i:Window.Fits W i M e (η*(P.slot i).p.mu/D):=by
  have sq:(d+(P.slot i).p+P.erase i).mu<w:=by rwa [add_assoc,P.add_erase]
  refine ⟨_,P.limit_nn T i,
   ⟨_,fun j ne => K_anti T w (reg.add (P.slot j).reg) (reg.add (P.reg_erase i))
    (add_le_add_right (erase_le P i j ne) d),
    (P.isolate T i).after reg sq⟩,?_⟩
  have wh:=leak _ reg ((P.slot i).thin (pack.len i) (pack.height i)) (wi i)
  have k:(P.slot i).left.g∈B:=pack.color i
  rw [col _ k,mul_smul,mul_comm η,mul_assoc] at wh
  have ri:1≤D*P.r i:=
   big.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pack.after i)) hd.le)
  refine (W i).quantify mb (P.limit_nn T i) he hd ri ?_
   (mul_nonneg py.le (pack.pos i).le) wh
  rw [mul_comm (2*D),mul_smul]
  exact supply tiny P pack i
 have tot : ∑ i,(wt (K T w d)-wt (W i).K)=P.p.mu:=by
  rw [P.mu_p]
  exact Finset.sum_congr rfl fun i _ => wt_drop T reg (P.slot i).reg (wi i).le
 have cod:wt (K T w d)-wt M=s*F.mass v:=
  (wt_slot T (.ofSeam reg) (pin_reg v hs) pin_wide).trans (pin_mu ..)
 have fee:η*P.p.mu/D≤g:=(div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left pack.upper py.le) hd.le).trans cheap
 have key:=press W he mb (closed_L T w ((Reg.ofSeam reg).add (pin_reg v hs))) fits
 rw [tot,cod,← Finset.sum_div,←Finset.mul_sum,←P.mu_p] at key
 refine ⟨key.1.trans (add_le_add_right fee _),?_⟩
 have k:=key.2 _ (K_drop T reg P.reg) (closed_K T _ _)
  (fun i => K_anti T _ (reg.add (P.slot i).reg) (reg.add P.reg)
   (add_le_add_right (P.slot_le i) d))
  (wt_drop T reg P.reg wide.le)
 exact ((k.weaken fee).mono le_rfl (sup_le_sup le_rfl (slide_mono e le_top))).close le_sup_right
variable {T}
lemma Light.pressure {C:Casting} (R:Light T C) (v:Place F)
  (c:Sample → ℝ) (nn:0≤c) (ic:Integrable c C.P)
  (line : ∀ᵐ ω ∂C.P,ω∈C.event F v → C.OnLine F v ω (c ω)):
  ∀ᵐ ω ∂C.P,C.e F v ω≤c ω:=by
 suffices h : ∀ᵐ ω ∂C.P,ω∈C.event F v → C.e F v ω≤1*c ω by
  filter_upwards [h] with ω hw
  rcases le_or_gt (C.e F v ω) 0 with l|l
  · exact l.trans (nn ω)
  · simpa using hw l
 apply Light.force le_rfl v (C.measurable_event F v) ic nn line (R.show_e F v) zero_le_one
 intro b hb lt δ pos e he fills
 by_contra! h
 let B:=pale (F:=F) le_rfl
 let m:=1*F.mass v*cost e
 let n:=b*B.ncard/F.degree
 obtain ⟨g,hg,gap⟩:=exists_between (show 0<n*cost e-m from
  sub_pos.mpr (mul_lt_mul_of_pos_right lt h))
 have col : ∀ k∈B,k⁻¹•v=v:=
  fun k hk => by rw [pale_self F k hk,inv_one,one_smul]
 have f:Fills T (fine v) (v.localDegree:ℝ)⁻¹ B b δ
   ((1:ℝ)•coin A F v) ((2*(1/2:ℝ))•e):=by norm_num; exact fills
 obtain ⟨a,key⟩:=(pin_mesh T zero_le_one col he (by norm_num) pos f hg).exists
 obtain ⟨ε,pe,l,p⟩:=(eventually_pos.and
  ((((small.const_sub n).mul_const (cost e)).eventually
   (lt_mem_nhds (show m+g<(n-0)*cost e by linarith))).and key)).exists
 obtain ⟨P,pack⟩:=(fine_rate v).pack B a hb pe
 obtain ⟨w,wide⟩:=exists_gt (max (0+P.p).mu (ofSeam 0+pin v 1).mu)
 obtain ⟨wx,wy⟩:=max_lt_iff.mp wide
 exact l.not_ge ((mul_le_mul_of_nonneg_right pack.lower h.le).trans
  (p P pack .zero wx wy.le).1)
def palette (v u:Place F):Set F.G:={g | g•u=v}
lemma palette_ncard {g:F.G} (h:g•u=v):(palette v u).ncard=v.localDegree:=by
 let e:{g // g∈palette v u} ≃ MulAction.stabilizer F.G v:={
  toFun x:=⟨x*g⁻¹,by
   rw [MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff.mpr h.symm]; exact x.property⟩
  invFun x:=⟨x*g,by
   change _•u=v
   rw [mul_smul,h]
   exact MulAction.mem_stabilizer_iff.mp x.property⟩
  left_inv x:=Subtype.ext (inv_mul_cancel_right ..)
  right_inv x:=Subtype.ext (mul_inv_cancel_right ..)
 }
 rw [← Nat.card_coe_set_eq,Nat.card_congr e]
 exact (v.card_stabilizer ℚ).trans (v.relDegree_rat)
lemma palette_volume {g:F.G} (h:g•u=v) (b:ℝ):
  b*(palette v u).ncard/F.degree=b*F.mass v:=by
 rw [Level.mass,palette_ncard h,mul_div_assoc]
lemma TrueLight.fills (lit:TrueLight T) (u:Place F) (lt:b<s) (t:ℝ):
  ∃ δ>0,Fills T (toll u) 1 B b δ (s•coin A F u)
   ((2*δ)•(t•coin A F u)):=by
 let m:=(gamma F u).real (hue F)
 obtain ⟨δ,pos,ok⟩:=(eventually_pos.and ((small.mul_const (m+1+2*t)).eventually
  (ge_mem_nhds (show 0*(m+1+2*t)<s-b by linarith)))).exists
 obtain ⟨C,⟨R⟩,lc⟩:=lit
 refine ⟨δ,pos,Light.fills ((R.show_e F u).smul s) (((R.show_e F u).smul t).smul _) ?_⟩
 filter_upwards [Light.one_place lc u] with ω h gt
 have nn:=C.e_nonneg F u ω
 have hw:0<C.e F u ω:=lt_of_le_of_ne nn fun z => by simp [← z] at gt
 have eq (I):(C.xi F ω).real I=(gamma F u).real I*C.e F u ω:=by
  rw [h hw,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
   ENNReal.toReal_ofReal nn,mul_comm]
  rfl
 refine ⟨C.e F u ω,nn,?_,?_⟩
 · rw [eq,←mul_assoc,←mul_assoc,←add_mul,←sub_mul]
   exact mul_le_mul_of_nonneg_right (by unfold m at ok; linarith) nn
 · intro l r _ no
   rw [eq]
   exact mul_le_mul_of_nonneg_right (measureReal_mono (fun x hx => hx.1)
    (gamma_lt_top F u (TimeType.isCompact_preimage_t isCompact_Icc) no).ne) nn
variable (T)
def NearRed (w:ℝ) (e:Ray A) (Q Q':Rx) (g:ℝ):=
 GLE (red T w e Q) (red T w e Q') g∧GLE (red T w e Q') (red T w e Q) g
lemma near_red {Q Q':Rx} (hq:Q.Reg F) (hq':Q'.Reg F)
  (hw:Q.mu≤w) (hw':Q'.mu≤w) (he:0≤e)
  {g:ℝ} (h:GLE (red T w e Q) (red T w e Q') (g/2))
  (cheap:(Q.mu-Q'.mu)*cost e≤g/2):
  NearRed T w e Q Q' g:=by
 refine ⟨h.weaken (by linarith [h.nonneg]),?_,?_⟩
 · rw [sup_comm,h.fin,red_wt,red_wt]
 · have lo:=h.le
   rw [gap,red_val T hq' hw' he] at lo
   rw [gap,sup_comm,red_val T hq hw he]
   linarith
def Replaces (v:Place F) (s:ℝ) (e:Ray A) (p:Profile) (g:ℝ):=
 p.mu ≤ s*F.mass v ∧ ∀ ⦃d : Profile⦄ ⦃w⦄, d.Regular F →
  (ofSeam d+pin v s).mu<w →
  NearRed T w e (ofSeam d+pin v s) (ofSeam (d+p)) g
lemma replaces (lit:TrueLight T) {k:F.G} (h:k•u=v)
  {t g:ℝ} (hs:0<s) (ht:0≤t) (hg:0<g):
  ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᶠ a in atTop, ∀ᶠ ε in 𝓝[>] 0,
   ∀ P:Pack F,P.Harmonic (toll u) 1 (palette v u) (s*r) a ε →
   Replaces T v s (t•coin A F u) P.p g:=by
 let e:=t•coin A F u
 have he:0≤e:=smul_nonneg ht (coin_nonneg ..)
 let m:=s*F.mass v
 let err (x:ℝ):=(m-x)*cost e
 have lim:Tendsto (fun r => err (s*r*F.mass v)) (𝓝[<] 1) (𝓝 0):=by
  rw [show 0=err (s*1*F.mass v) by simp [err,m]]
  exact (show Continuous (fun r => err (s*r*F.mass v)) by unfold err; fun_prop).continuousAt.mono_left
   nhdsWithin_le_nhds
 filter_upwards [eventually_mem_nhdsWithin,lim.eventually (gt_mem_nhds (half_pos hg))] with r lt cheaply
 have lt:s*r<s:=mul_lt_of_lt_one_right hs lt
 obtain ⟨δ,pos,fills⟩:=lit.fills (B:=palette v u) u lt t
 have col : ∀ k∈palette v u,k⁻¹•v=u:=
  fun k (h:k•u=v) => inv_smul_eq_iff.mpr h.symm
 filter_upwards [pin_mesh T hs.le col he pos pos fills (half_pos hg)] with a mesh
 have lim:Tendsto (fun ε => err (s*r*F.mass v-ε)) (𝓝[>] 0) (𝓝 (err (s*r*F.mass v))):=by
  simpa using ((small.const_sub (s*r*F.mass v)).const_sub m).mul_const (cost e)
 filter_upwards [mesh,lim.eventually (ge_mem_nhds cheaply)] with ε key cheap P pack
 have lo:=pack.lower
 have hi:=pack.upper
 rw [palette_volume h] at lo hi
 have le:P.p.mu ≤ s*F.mass v:=
  hi.trans (mul_le_mul_of_nonneg_right lt.le (F.mass_pos v).le)
 refine ⟨le,fun d w reg wide => ?_⟩
 have m₁:(ofSeam d+pin v s).mu=d.mu+s*F.mass v:=by simp [pin_mu]
 have k:(d+P.p).mu<w:=by rw [Profile.mu_add]; linarith
 refine near_red T ((Reg.ofSeam reg).add (pin_reg v hs.le)) (.ofSeam (reg.add P.reg))
  wide.le (by rw [mu_ofSeam]; exact k.le) he (key P pack reg k wide.le).2 ?_
 rw [m₁,mu_ofSeam,Profile.mu_add,add_sub_add_left_eq_sub]
 exact (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl lo) (cost_nonneg he)).trans cheap
end
section
open Rx
structure Pass (s:Slot F) (a b:Profile) (z:Ray A) (m:ℝ) where
 p:Profile
 q:Profile
 hp:p.Regular F
 hq:q.Regular F
 tp:a.TestPair s.p p
 tq:b.TestPair s.p q
 mu:p.mu=m
 low (w:ℝ):K T w q≤K T w p⊔slide (s.left.R•z) ⊤
lemma Slot.pair (s:Slot F) {a p:Profile} {h ε l:ℝ} {Y:Set F.Time}
  (ha:a.Regular F) (high:s.h≤ε) (cap:Cap F p h) (on:On p Y)
  (cost:ε+h≤l)
  (via : ∀ x∈s.X.set, ∀ y∈Y,x.t-y.t≤0∧l≤a.down F (y*x⁻¹)):
  a.TestPair s.p p:=by
 intro x y hx hy
 obtain ⟨le,j⟩:=via (F.resTime x) (s.support' hx.ne') (F.resTime y)
  (on (by rw [cap.reg.atLevel.down_resTime]; exact hy.ne'))
 rw [← map_inv, ←map_mul,ha.atLevel.down_resTime] at j
 refine (add_le_add (ratio x y le (s.h_nonneg.trans high) ((s.bound' x).trans high))
  (mul_le_mul_of_nonneg_left (cap.bound' y) y.R_pos.le)).trans ?_
 rw [←mul_add,exp_zero,mul_one]
 exact mul_le_mul_of_nonneg_left (cost.trans j) y.R_pos.le
variable {a b:Profile} {J:Set F.Time} {d c:ℝ}
def Holds (g:F.G) (J:Set F.Time):Prop:=
 ∀ z∈J,(⟨z.t,g*z.g*g⁻¹⟩:F.Time)∈J
lemma pass (good:Good J) (zero : ∀ x∈J,x.t=0)
  (hb:b.Regular F) (fl:Floor b (tube (2*d) J) (1+2*d))
  (hc:0<c) (cd:c<d) {ε:ℝ} (he:0<ε) (small:ε<(d-c)/4)
  (s:Slot F) (conj:Holds s.X.g J) (len:s.X.len≤ε) (high:s.h≤ε):
  Nonempty (Pass T s (pip F d) b (xi T J) (pip F c).mu):=by
 let t:=(d-c)/2
 have ht:0<t:=half_pos (sub_pos.mpr cd)
 have hd:0<d:=hc.trans cd
 let I:Strip F:=⟨s.X.a+t,s.X.a+t+c,s.X.g,by linarith⟩
 have le:I.a<I.b:=by dsimp [I]; linarith
 let p:=puff I.g I.a I.b c
 have hp:Cap F p c:=puff_cap _ le hc.le
 have on:On p I.set:=puff_on _ le
 obtain ⟨q,hq,sup,f⟩:=plateau (I.compact.mul good.1) he (show 0≤1+c by linarith)
 have dist (x) (hx:x∈s.X.set) (y) (hy:y∈I.set):
   ε<y.t-x.t∧y.t-x.t<d-ε:=by
  have la:s.X.a+t≤y.t:=hy.1.1
  have hi : y.t ≤ s.X.a+t+c := hy.1.2
  have:s.X.b-s.X.a≤ε:=len
  have:t=(d-c)/2:=rfl
  constructor <;> linarith [hx.1.1,hx.1.2]
 refine ⟨⟨p,q,hp.reg,hq.reg,?_,?_,?_,?_⟩⟩
 · refine s.pair (l:=d) (pip_cap hd).reg high hp on (by linarith) ?_
   intro x hx y hy
   obtain ⟨lo,hi⟩:=dist x hx y hy
   refine ⟨by linarith,?_⟩
   rw [pip,puff_down _ hd,ite_eq_left]
   refine ⟨?_,?_⟩
   · change 0<y.t-x.t∧y.t-x.t<d
     constructor <;> linarith
   · change y.g*x.g⁻¹=1
     rw [hy.2,hx.2,show I.g=s.X.g from rfl,mul_inv_cancel]
 · refine s.pair (l:=1+2*d) hb high hq sup (by linarith) ?_
   rintro x hx _ ⟨w,hw,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
   obtain ⟨l,h⟩:=dist x hx y hy
   have mz:z.t=0:=zero z hz
   constructor
   · change x.t-(w.t+(y.t+z.t))≤0
     linarith [hw.1.1]
   apply fl
   refine ⟨⟨w.t+y.t-x.t,1⟩,⟨?_,rfl⟩,_,conj z hz,TimeType.ext ?_ ?_⟩
   · change w.t+y.t-x.t∈Set.Icc (-(2*d)) (2*d)
     constructor <;> linarith [hw.1.1,hw.1.2]
   · change w.t+y.t-x.t+z.t=w.t+(y.t+z.t)+ -x.t
     abel
   · change 1*(s.X.g*z.g*s.X.g⁻¹)=w.g*(y.g*z.g)*x.g⁻¹
     rw [hw.2,hy.2,hx.2,one_mul,one_mul]
 · rw [pip_mu hc,puff_mu _ le]
   dsimp [I]; ring
 · intro w
   have lo:=xi_lower T hp hq.reg I.compact on (r:=s.X.a)
    (fun x hx => (le_add_of_nonneg_right ht.le).trans hx.1.1) f good w
   rwa [add_sub_cancel_right,one_mul] at lo
abbrev origK (w:ℝ) (p:Profile):=T.lat w (ofSeam p)
omit [H.Good A] [T.Detection] in
lemma origK_sat (w:ℝ) (p:Profile):Saturated (origK T w p):=by
 rw [origK,T.lat_ofSeam]
 exact saturated_sat _
def block (w v:ℝ) (p q:Profile):
  Window (⊤:Realm (T.obj w ⊗ T.obj v)) where
 K:=orig ((Subobject.tensor (origK T w p) ⊤)⊔(Subobject.tensor ⊤ (origK T v q)))
 le:=le_top
 cl:=closed_orig ((origK_sat T _ _).sup_tensor (origK_sat T _ _))
lemma origK_dim {p:Profile} (hp:p.Regular F) (wide:p.mu≤w):
  P2.H.mass (T.obj w)-vol (origK T w p)=p.mu:=by
 simpa only [K,L,wt_orig,wt_top] using codim_K T hp wide
lemma block_dim {p q:Profile} {v:ℝ} (hp:p.Regular F) (hq:q.Regular F)
  (hw:p.mu≤w) (hv:q.mu≤v):
  wt (⊤:Realm (T.obj w ⊗ T.obj v))-wt (block T w v p q).K=p.mu*q.mu:=by
 have m:=vol_modular ((Subobject.tensor (origK T w p) ⊤)) ((Subobject.tensor ⊤ (origK T v q)))
 rw [← (origK_sat T _ _).tensor_eq_inf,vol_tensor,vol_tensor,vol_tensor,vol_top,vol_top] at m
 rw [wt_top,mass_tensor,←origK_dim T hp hw,←origK_dim T hq hv,block]
 dsimp only
 rw [wt_orig]
 linarith
variable {m:ℝ} {z e:Ray A}
lemma diagonal_press (ha:a.Regular F) (hb:b.Regular F) (hab:a⊓b=0)
  (he:0≤e) {P:Pack F} (ri : ∀ i,1≤P.r i) (fills:P.Fits T z e)
  (tests : ∀ i,Nonempty (Pass T (P.slot i) a b z m))
  (lt:a.contact b<P.p.mu*m):
  cost e≤0:=by
 let t i:=(tests i).some
 obtain ⟨v,hv⟩:=exists_gt (max (a+b).mu m)
 obtain ⟨v₁,v₂⟩:=max_lt_iff.mp hv
 obtain ⟨w,hw,L,cl,low,pairs⟩:=((eventually_gt_atTop P.p.mu).and
  (T.wild_pressure ha hb hab v₁ (sub_pos.mpr lt))).exists
 let W i:=block T w v (P.slot i).p (t i).p
 have fit i:Window.Fits W i (orig L) e 0:=by
  let s:=P.limit T i
  have cov:=P.isolate T i
  refine ⟨s,P.limit_nn T i,?_,?_⟩
  · refine ⟨orig ((Subobject.tensor (origK T w (P.erase i)) ⊤)),?_,?_⟩
    · intro j hj
      have le:=K_anti T w (P.slot j).reg (P.reg_erase i) (erase_le P i j hj)
      exact orig_mono ((Subobject.tensor_mono (orig_le.mp le) le_rfl).trans le_sup_left)
    have vld:act s.step (orig (⊤:Subobject (T.obj w))) ≤
      orig (origK T w (P.slot i).p⊔origK T w (P.erase i)):=by
     rw [orig_sup]
     exact cov.wide (by rwa [P.add_erase])
    have raised:=append_act_le (T.obj v) vld
    rw [Subobject.tensor_top_top,Subobject.sup_tensor,orig_sup] at raised
    exact raised.trans (sup_le_sup (orig_mono le_sup_left) le_rfl)
  · have leak:orig L≤(W i).band (P.r i•z):=by
     have co:=pairs _ _ _ (P.slot i).reg (t i).hp (t i).hq (t i).tp (t i).tq
     rw [← T.lat_ofSeam, ← T.lat_ofSeam, ← T.lat_ofSeam] at co
     refine (orig_mono co).trans ?_
     rw [orig_sup]
     refine sup_le le_sup_left ?_
     exact (prepend_le_act (T.obj w) (show orig (origK T v (t i).q) ≤
      orig (origK T v (t i).p)⊔act ((P.r i•z).step) ⊤ from
      (t i).low v)).trans (sup_le_sup (orig_mono le_sup_right) le_rfl)
    apply GLE.of_le
    have ro:e≤(P.r i•z-s)⁺ :=
     (le_smul_of_one_le_left he (ri i)).trans (fills i)
    refine (inf_le_inf leak le_rfl).trans ?_
    rw [← Window.band_sup]
    apply Window.mono
    rwa [← le_sub_iff_add_le',sup_sub,sub_self]
 have total:(∑ i,(wt (⊤:Realm (T.obj w ⊗ T.obj v))-wt (W i).K))=P.p.mu*m:=by
  rw [P.mu_p,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [block_dim T (P.slot i).reg (t i).hp
   ((Profile.mu_mono (P.slot_le i)).trans hw.le) (by rw [(t i).mu]; exact v₂.le),(t i).mu]
 have bound:=(press W he le_top (closed_orig cl) fit).1
 rw [total,wt_top,wt_orig,vol,← size_liftCut,Finset.sum_const_zero,add_zero] at bound
 by_contra! h
 exact bound.not_gt (mul_lt_mul_of_pos_right (by linarith) h)
lemma trap (good:Good J) (zero : ∀ x∈J,x.t=0)
  {B:Set F.G} (conj : ∀ g∈B,Holds g J)
  {ν:ℝ → ℝ → ℝ} {ρ k δ:ℝ} (rate:Rate ν ρ) (hk:0<k)
  (low:(gammaTotal F).real J<k*B.ncard/F.degree)
  (he:0≤e) (pos:0<δ)
  (fills:Fills T ν ρ B k δ (xi T J) e):
  cost e≤0:=by
 let limit:=k*B.ncard/F.degree
 obtain ⟨u,ov,lim⟩:=depth_approx T (good.high zero_le_one)
 obtain ⟨n,lt⟩:=((cost.continuous.continuousAt.tendsto.comp lim).eventually
  (gt_mem_nhds (show cost (xi T J)<limit from (cost_xi T good).trans_lt low))).exists
 change cost (depth T (u n).f)<limit at lt
 rw [cost_depth T (u n).high] at lt
 obtain ⟨d,hd,fl,hab,l⟩:=(eventually_pos.and ((over_floor (ov n)).and
  ((u n).sep.and ((u n).price.eventually (gt_mem_nhds lt))))).exists
 let g:=(pip F d).contact (u n).p
 have lt:g<limit*(pip F d).mu:=(div_lt_iff₀ (pip_pos hd)).mp l
 have pick : ∃ c>0,c<d∧g<limit*(pip F c).mu:=by
  let f x:=limit*(x*(x/F.degree))
  have T:Tendsto f (𝓝[<] d) (𝓝 (limit*(pip F d).mu)):=by
   rw [pip_mu hd]
   exact (show Continuous f by unfold f; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
  obtain ⟨c,h,cd,ch⟩:=((show ∀ᶠ x in 𝓝[<] d,x>0 from
   mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hd)).and
   (eventually_mem_nhdsWithin.and (T.eventually (lt_mem_nhds lt)))).exists
  exact ⟨c,h,cd,by rw [pip_mu h]; exact ch⟩
 obtain ⟨c,hc,cd,ch⟩:=pick
 obtain ⟨ε,pe,le,sm,lt⟩:=(eventually_pos.and ((small.eventually (ge_mem_nhds pos)).and
  ((small.eventually (gt_mem_nhds (show 0<(d-c)/4 by linarith))).and
   (((small.const_sub limit).mul_const (pip F c).mu).eventually
    (lt_mem_nhds (show g<_ by simpa using ch)))))).exists
 obtain ⟨P,pack⟩:=rate.pack B 0 hk pe
 exact diagonal_press T (pip_cap hd).reg (u n).reg hab he
  (fun i => one_le_exp_iff.mpr (pack.after i)) (fills le P pack)
  (fun i => pass T good zero (u n).reg fl hc cd pe sm _
   (conj _ (pack.color i)) (pack.len i) (pack.height i))
  (lt.trans_le (mul_le_mul_of_nonneg_right pack.lower (pip_pos hc).le))
lemma trueLight:TrueLight T:=by
 obtain ⟨C,⟨R⟩⟩:=(scores T).construct
 have R:Light T C:=R
 refine ⟨C,⟨R⟩,Casting.Law.literal ⟨R.project,R.support,R.inversion,R.compose,
  fun F v c nn _ => R.pressure v c nn, ?_⟩⟩
 intro F E le v J s w good zero grouped me line
 refine Light.force le w me (C.e_integrable F w) (C.e_nonneg F w)
  line (R.show_xi good) (div_nonneg measureReal_nonneg (F.mass_pos w).le) ?_
 intro b hb lt δ pos e he
 rw [div_mul_cancel₀ _ (F.mass_pos w).ne'] at lt
 exact trap T good zero (fun _ hg => grouped _ hg) (fine_rate w) hb lt he pos
end
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory H
open Filter Topology
universe u
variable {A:Arith.{u}} {X:A.C}
namespace Local
variable {S T U:Subobject X}
structure Incl (v:Shift A) (S T:Subobject X):Prop where
 full:liftCut S≤liftCut T
 zero:v.localGap S T=0
variable {v:Shift A}
lemma Incl.of_le (h:S≤T):Incl v S T:=
 ⟨liftCut_mono h,v.localGap_zero h⟩
lemma Incl.trans (h:Incl v S T) (k:Incl v T U):Incl v S U:=
 ⟨h.full.trans k.full,le_antisymm ((v.localGap_triangle h.full k.full).trans
  (by rw [h.zero,k.zero,zero_add])) (v.localGap_nonneg ..)⟩
lemma Incl.raise (h:Incl v S T):Incl v (S⊔T) T:=
 ⟨by rw [liftCut_sup]; exact sup_le h.full le_rfl,by rw [v.localGap_sup,h.zero]⟩
lemma Incl.lower (h:Incl v S T):Incl v S (S⊓T):=
 ⟨by rw [liftCut_inf]; exact le_inf le_rfl h.full,by rw [v.localGap_inf,h.zero]⟩
lemma Incl.sup (h:Incl v S U) (k:Incl v T U):Incl v (S⊔T) U:=
 (.trans (Incl.of_le (sup_le_sup le_rfl le_sup_left)) (.trans
  (h.trans (Incl.of_le (le_sup_right (a:=T)))).raise k.raise))
lemma Incl.inf (h:Incl v S T) (k:Incl v S U):Incl v S (T⊓U):=
 h.lower.trans (((Incl.of_le inf_le_left).trans k).lower.trans
  (Incl.of_le (inf_le_inf inf_le_right le_rfl)))
structure Pre (v:Shift A) (X:A.C) where
 val:Subobject X
instance:Preorder (Pre v X) where
 le x y:=Incl v x.val y.val
 le_refl _:=Incl.of_le le_rfl
 le_trans _ _ _:=Incl.trans
def Here (v:Shift A) (X:A.C):Type u:=Antisymmetrization (Pre v X) (· ≤ ·)
instance:PartialOrder (Here v X):=inferInstanceAs
 (PartialOrder (Antisymmetrization (Pre v X) (· ≤ ·)))
def loc (v:Shift A) (S:Subobject X):Here v X:=
 toAntisymmetrization _ (⟨S⟩:Pre v X)
lemma loc_le:loc v S≤loc v T ↔ Incl v S T:=Iff.rfl
lemma loc_mono (v:Shift A):Monotone (loc (X:=X) v):=fun _ _ h => Incl.of_le h
lemma exists_loc (x:Here v X) : ∃ S,loc v S=x:=by
 obtain ⟨⟨S⟩,rfl⟩:=Quotient.exists_rep x
 exact ⟨S,rfl⟩
lemma lub (v:Shift A) (S T:Subobject X):
  IsLUB {loc v S,loc v T} (loc v (S⊔T)):=by
 constructor
 · rintro _ (rfl | hx)
   · exact loc_mono _ le_sup_left
   obtain rfl:=Set.mem_singleton_iff.mp hx
   exact loc_mono _ le_sup_right
 intro x h
 obtain ⟨U,rfl⟩:=exists_loc x
 exact Incl.sup (@h (loc v S) (by simp)) (@h (loc v T) (by simp))
lemma glb (v:Shift A) (S T:Subobject X):
  IsGLB {loc v S,loc v T} (loc v (S⊓T)):=by
 constructor
 · rintro _ (rfl | hx)
   · exact loc_mono _ inf_le_left
   obtain rfl:=Set.mem_singleton_iff.mp hx
   exact loc_mono _ inf_le_right
 intro x h
 obtain ⟨U,rfl⟩:=exists_loc x
 exact Incl.inf (@h (loc v S) (by simp)) (@h (loc v T) (by simp))
instance:Lattice (Here v X):=Lattice.ofIsLUBofIsGLB
 (fun x y => loc v ((exists_loc x).choose⊔(exists_loc y).choose))
 (fun x y => loc v ((exists_loc x).choose⊓(exists_loc y).choose))
 (fun x y => by
  simpa only [(exists_loc x).choose_spec,(exists_loc y).choose_spec] using
   lub v (exists_loc x).choose (exists_loc y).choose)
 (fun x y => by
  simpa only [(exists_loc x).choose_spec,(exists_loc y).choose_spec] using
   glb v (exists_loc x).choose (exists_loc y).choose)
lemma loc_sup (v:Shift A) (S T:Subobject X):
  loc v (S⊔T)=loc v S⊔loc v T:=(lub ..).unique isLUB_pair
lemma loc_inf (v:Shift A) (S T:Subobject X):
  loc v (S⊓T)=loc v S⊓loc v T:=(glb ..).unique isGLB_pair
instance:IsModularLattice (Here v X) where
 sup_inf_le_assoc_of_le {x} y {z} h:=by
  rw [← sup_eq_right.mpr h]
  obtain ⟨_,rfl⟩:=exists_loc x
  obtain ⟨_,rfl⟩:=exists_loc y
  obtain ⟨_,rfl⟩:=exists_loc z
  simp only [← loc_inf,← loc_sup]
  rw [sup_inf_assoc_of_le _ le_sup_left]
variable [Bundle X] {x y:Here v X} {s t:ℝ}
lemma localGap_drop (d:Depth A) (S T:Subobject X):
  v.localGap (d.onSub S) (d.onSub T)=v.localGap S T:=by
 unfold Shift.localGap Depth.redGap
 congr 1; ext i
 rw [← Depth.add_onSub,add_comm,Depth.add_onSub, ← Depth.onSub_sup,Depth.dgap_onSub]
 rw [liftCut_sup,Depth.liftCut_onSub]
 exact le_sup_right
lemma Incl.drop (h:Incl v S T) (d:Depth A):Incl v (d.onSub S) (d.onSub T):=
 ⟨by simpa using h.full,by rw [localGap_drop,h.zero]⟩
def fall (s:ℝ) (x:Here v X):=
 loc v ((v s).onSub (exists_loc x).choose)
lemma fall_loc (v:Shift A) (s:ℝ) (S:Subobject X):
  fall s (loc v S)=loc v ((v s).onSub S):=by
 have e:=(exists_loc (loc v S)).choose_spec
 exact le_antisymm ((loc_le.mp e.le).drop _) ((loc_le.mp e.ge).drop _)
lemma fall_mono (s:ℝ):Monotone (fall (v:=v) (X:=X) s):=by
 intro x y
 obtain ⟨_,rfl⟩:=exists_loc x
 obtain ⟨_,rfl⟩:=exists_loc y
 rw [fall_loc,fall_loc]
 exact fun h => (loc_le.mp h).drop _
omit [Bundle X] in
lemma fall_anti (x:Here v X) (le:s≤t):fall t x≤fall s x:=
 loc_mono v (Depth.onSub_anti (v.monotone le) _)
lemma fall_le (s:ℝ) (x:Here v X):fall s x≤x:=by
 obtain ⟨_,rfl⟩:=exists_loc x
 rw [fall_loc]
 exact loc_mono v (Depth.onSub_le ..)
lemma fall_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Here v X) :
  fall (s+t) x=fall s (fall t x):=by
 obtain ⟨_,rfl⟩:=exists_loc x
 rw [fall_loc,fall_loc,fall_loc,v.map_add hs ht,add_comm,Depth.add_onSub]
lemma fall_sup (s:ℝ) (x y:Here v X):fall s (x⊔y)=fall s x⊔fall s y:=by
 obtain ⟨_,rfl⟩:=exists_loc x
 obtain ⟨_,rfl⟩:=exists_loc y
 rw [← loc_sup,fall_loc,fall_loc,fall_loc,Depth.onSub_sup,loc_sup]
lemma fall_inf (s:ℝ) (x y:Here v X):fall s (x⊓y)=fall s x⊓fall s y:=by
 obtain ⟨_,rfl⟩:=exists_loc x
 obtain ⟨_,rfl⟩:=exists_loc y
 rw [← loc_inf,fall_loc,fall_loc,fall_loc,Depth.onSub_inf,loc_inf]
lemma le_of_fall (h : ∀ r>0,fall r x≤y):x≤y:=by
 obtain ⟨S,rfl⟩:=exists_loc x
 obtain ⟨T,rfl⟩:=exists_loc y
 simp only [fall_loc,loc_le] at h
 refine ⟨by simpa using (h 1 one_pos).full,le_antisymm ?_ (v.localGap_nonneg ..)⟩
 have g:Tendsto (fun r:ℝ => P2.H.mass (S:A.C)*(v.weight*r)) (𝓝[>] 0) (𝓝 0):=by
  simpa using (small.const_mul v.weight).const_mul (P2.H.mass (S:A.C))
 refine ge_of_tendsto g ?_
 filter_upwards [eventually_pos] with r hr
 refine le_trans (v.localGap_triangle (by simp) (h r hr).full) ?_
 rw [(h r hr).zero,add_zero, ← v.cost_apply hr.le, ← Depth.dgap_sub_self]
 exact v.localGap_le (by simp)
lemma fall_closed (hs : 0 ≤ s) (h : ∀ t > s, fall t x ≤ y) : fall s x ≤ y :=
 le_of_fall fun r hr => by rw [← fall_add hr.le hs]; exact h _ (by linarith)
lemma paste {a z:Here v X} (b:ℝ → Here v X)
  (start:x≤b 0) (anti:AntitoneOn b (Set.Icc 0 1))
  (f:ℝ → ℝ) (mf:MonotoneOn f (Set.Icc 0 1)) (cf:ContinuousOn f (Set.Icc 0 1))
  (h0:0≤f 0) (left : ∀ t,0≤t → t≤1 → fall (f t) x≤a⊔b t)
  (hs : f 1 ≤ s) (top : b 1 ≤ z)
  (right : ∀ t,0≤t → t≤1 → fall (s-f t) (a⊓b t)≤z):
  fall s x≤z:=by
 have range (t) (ht : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ f t ∧ f t ≤ s :=
  ⟨h0.trans (mf (Set.left_mem_Icc.mpr zero_le_one) ⟨ht,h1⟩ ht),
   (mf ⟨ht,h1⟩ (Set.right_mem_Icc.mpr zero_le_one) h1).trans hs⟩
 refine fall_closed (h0.trans (range 0 le_rfl zero_le_one).2) ?_
 intro u hu
 obtain ⟨d,hd,hc⟩:=Metric.uniformContinuousOn_iff.mp
  (isCompact_Icc.uniformContinuousOn_of_continuous cf) _ (sub_pos.mpr hu)
 apply weave (half_pos hd)
  (fun t => fall (u-f t) a) (fun t => fall (u-f t) (b t))
 · exact (fall_anti x (sub_le_self u h0)).trans ((fall_mono _ start).trans le_sup_right)
 · exact (fall_le ..).trans top
 · intro t ht h1
   obtain ⟨h,k⟩:=range t ht h1
   rw [← fall_sup]
   apply le_trans _ (fall_mono _ (left t ht h1))
   rw [← fall_add (sub_nonneg.mpr (k.trans hu.le)) h,sub_add_cancel]
 · intro r t hr le h1 m
   have hr':=And.intro hr (le.trans h1)
   have ht':=And.intro (hr.trans le) h1
   have k:=sub_le_sub_left (mf hr' ht' le) u
   refine ⟨fall_anti a k,(inf_le_inf le_rfl (sup_le
    (fall_anti _ k) (fall_mono _ (anti hr' ht' le)))).trans ?_⟩
   rw [← fall_inf]
   refine (fall_anti _ ?_).trans (right r hr (le.trans h1))
   have near:=hc t ht' r hr' (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]; linarith)
   rw [Real.dist_eq,abs_lt] at near
   linarith
end Local
namespace Sash
open Local Tape Rx
variable [Shifts A] (T:Tape A) {F:Level} {w:ℝ}
variable {D P Q R:Rx} {v:Place F} {s t r:ℝ}
def Sub (v:Place F) (w:ℝ) (D:Rx):=loc (A.shiftAt F v) (T.lat w D)
def Paid (v:Place F) (w:ℝ) (D P Q:Rx) (s:ℝ):Prop:=
 fall s (Sub T v w D)≤Sub T v w (D+P)⊔Sub T v w (D+Q)
variable {T}
lemma Paid.symm (p:Paid T v w D P Q s):Paid T v w D Q P s:=by
 rwa [Paid,sup_comm]
lemma Paid.more (p:Paid T v w D P Q s) (le:s≤t):Paid T v w D P Q t:=
 (fall_anti _ le).trans p
variable (T) [T.Good]
lemma Paid.zero (v:Place F) (w:ℝ) (D Q:Rx) (s:ℝ):Paid T v w D 0 Q s:=by
 rw [Paid,add_zero]; exact (fall_le ..).trans le_sup_left
lemma Paid.closed (hs : 0 ≤ s) (h : ∀ t > s, Paid T v w D P Q t) :
  Paid T v w D P Q s:=
 fall_closed hs h
def Pays (v:Place F) (P:Rx) (s:ℝ) (Q:Rx) (t:ℝ):Prop:=
 ∀ ⦃a b:ℝ⦄,0≤a → 0≤b → ∀ ⦃w D⦄,
  Square F w D (a•P) (b•Q) → D.x=0 →
  Paid T v w D (a•P) (b•Q) (a*s+b*t)
structure Side (F:Level) (P:Rx) (s:ℝ):Prop where
 reg:P.Reg F
 no:P.x=0
 nn : 0 ≤ s
lemma Side.zero:Side F 0 0:=⟨.zero,rfl,le_rfl⟩
lemma Side.add (h:Side F P s) (k:Side F R r):Side F (P+R) (s+r):=
 ⟨h.reg.add k.reg,by simp [h.no,k.no],add_nonneg h.nn k.nn⟩
lemma Side.sum {ι} {S:Finset ι} {p:ι → Rx} {a:ι → ℝ}
  (h : ∀ i∈S,Side F (p i) (a i)):Side F (∑ i∈S,p i) (∑ i∈S,a i):=by
 classical
 induction S using Finset.induction with
 | empty => simpa using Side.zero
 | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
variable [H.Good A]
lemma sub_anti (hp:P.Reg F) (hq:Q.Reg F) (le:P≤Q):
  Sub T v w Q≤Sub T v w P:=
 loc_mono _ (T.lat_antitone w hp.mixed hq.mixed le)
lemma sub_drop (hp:P.Reg F) (hq:Q.Reg F):
  Sub T v w (P+Q)≤Sub T v w P:=
 sub_anti T hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)
lemma sub_meet (sq:Square F w D P Q):
  Sub T v w (D+P)⊓Sub T v w (D+Q)=Sub T v w (D+P+Q):=by
 rw [Sub,Sub,← loc_inf,sq.meet T]; rfl
variable {T}
section
omit [H.Good A] [T.Good]
lemma Pays.paid (p:Pays T v P s Q t) (sq:Square F w D P Q) (no:D.x=0):
  Paid T v w D P Q (s+t):=by
 simpa using p zero_le_one zero_le_one (w:=w) (by simpa using sq) no
lemma Pays.symm (p:Pays T v P s Q t):Pays T v Q t P s:=by
 intro a b ha hb w D sq no
 rw [add_comm]
 exact (p hb ha sq.symm no).symm
lemma Pays.scale (p:Pays T v P s Q t) {a b:ℝ} (ha:0≤a) (hb:0≤b):
  Pays T v (a•P) (a*s) (b•Q) (b*t):=by
 intro c d hc hd w D
 rw [smul_smul,smul_smul,← mul_assoc,← mul_assoc]
 exact p (mul_nonneg hc ha) (mul_nonneg hd hb) (w:=w) (D:=D)
lemma Pays.second (p:Pays T v P s Q t) (hr:0≤r):
  Pays T v P s (r•Q) (r*t):=by simpa using p.scale zero_le_one hr
end
lemma Side.scale (p:Side F P s) (hr:0≤r):Side F (r•P) (r*s):=
 ⟨p.reg.smul hr,by simp [p.no],mul_nonneg hr p.nn⟩
lemma join (hp:Side F P s) (hr:Side F R r) (hq:Side F Q t)
  (left:Pays T v P s Q t) (right:Pays T v R r Q t)
  (sq:Square F w D (P+R) Q) (no:D.x=0):
  Paid T v w D (P+R) Q (s+r+t):=by
 have h:=sq.first hp.reg hr.reg
 have small (u:ℝ) (hu:0≤u) (h1:u≤1):Square F w D P (u•Q):=
  h.smaller hp.reg (hq.reg.smul hu) le_rfl (by
   simpa using smul_le_smul_of_nonneg_right h1 hq.reg.nonneg)
 refine paste (a:=Sub T v w (D+P)) (fun u => Sub T v w (D+u•Q))
  (by simp) ?_ (fun u => s+u*t)
  (fun _ _ _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_right le hq.nn))
  (by fun_prop) (by simpa using hp.nn)
  (fun u a b => (left.second a).paid (small u a b) no) (by linarith [hr.nn])
  (by simp) ?_
 · intro u a z b le
   exact sub_anti T (sq.prior.add (hq.reg.smul a.1)) (sq.prior.add (hq.reg.smul b.1))
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right le hq.reg.nonneg))
 · intro u a b
   have pos:=sub_nonneg.mpr b
   have reg:=hq.reg.smul a
   have fuse:u•Q+(1-u)•Q=Q:=by rw [← add_smul,add_sub_cancel,one_smul]
   have k:Square F w (D+P) (u•Q+(1-u)•Q) R:=
    fuse.symm ▸ (sq.second hp.reg hr.reg).symm
   have pd:=(right.second pos).paid (k.second reg (hq.reg.smul pos)).symm
    (by simp [no,hp.no,hq.no])
   rw [sub_meet T (small u a b),show s+r+t-(s+u*t)=r+(1-u)*t by ring]
   refine le_trans pd ?_
   rw [add_right_comm _ _ R,add_assoc (D+P) (u•Q),fuse,add_right_comm D P Q, add_assoc D P]

   exact sup_le_sup (sub_drop T (sq.prior.add sq.left) reg) (sub_drop T (sq.prior.add sq.right) hp.reg)
lemma join_pays (hp:Side F P s) (hr:Side F R r) (hq:Side F Q t)
  (left:Pays T v P s Q t) (right:Pays T v R r Q t):
  Pays T v (P+R) (s+r) Q t:=by
 intro a b ha hb w D
 rw [smul_add,mul_add]
 exact join (hp.scale ha) (hr.scale ha) (hq.scale hb) (left.scale ha hb) (right.scale ha hb)
omit [H.Good A] in
lemma pays_zero:Pays T v 0 s Q t:=by
 intro a b ha hb w D sq no
 rw [smul_zero]; exact Paid.zero ..
lemma sum_pays {ι} {S:Finset ι} {p:ι → Rx} {a:ι → ℝ}
  (hp : ∀ i∈S,Side F (p i) (a i)) (hq:Side F Q t)
  (h : ∀ i∈S,Pays T v (p i) (a i) Q t):
  Pays T v (∑ i∈S,p i) (∑ i∈S,a i) Q t:=by
 classical
 induction S using Finset.induction with
 | empty =>
   rw [Finset.sum_empty]
   exact pays_zero
 | insert i S n ih =>
   have hp':=fun j (hj:j∈S) => hp j (by simp [hj])
   simpa [n] using join_pays (hp i (by simp)) (Side.sum hp') hq (h i (by simp))
    (ih hp' fun j hj => h j (by simp [hj]))
lemma grid {ι κ} {S:Finset ι} {Y:Finset κ} {p:ι → Rx} {q:κ → Rx} {a:ι → ℝ} {b:κ → ℝ}
  (hp : ∀ i∈S,Side F (p i) (a i))
  (hq : ∀ j∈Y,Side F (q j) (b j))
  (h : ∀ i∈S, ∀ j∈Y,Pays T v (p i) (a i) (q j) (b j)):
  Pays T v (∑ i∈S,p i) (∑ i∈S,a i) (∑ j∈Y,q j) (∑ j∈Y,b j):=
 sum_pays hp (Side.sum hq) fun i hi =>
  (sum_pays hq (hp i hi) fun j hj => (h i hi j hj).symm).symm
variable [T.Detection]
lemma paid_iff (sq:Square F w D P Q):
  Paid T v w D P Q s ↔
   (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat w D))
    (T.sumKernel w D P Q)=0:=by
 rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le]
 exact ⟨fun h => h.zero,fun h => ⟨by rw [Depth.liftCut_onSub]; exact sq.full T,h⟩⟩
lemma paid_red (sq:Square F w D P Q):
  Paid T v w D P Q s ↔
   (A.shiftAt F v).localGap (T.lat w D) (T.sumKernel w D P Q) =
    (A.shiftAt F v s).redGap (T.lat w D) (T.sumKernel w D P Q):=
 (paid_iff sq).trans (Shift.localGap_annihilated _ (sq.full T) _)
open MeasureTheory MeasureTheory
open scoped Pointwise
def ratio (v:Place F) (I J:Strip F):=
 Real.exp I.b*(gamma F v).real (I.set⁻¹*J.set)
lemma ratio_nn (v:Place F) (I J:Strip F):0≤ratio v I J:=by
 unfold ratio; positivity
variable {I J:Strip F} {p q:Profile} {h k:ℝ} (T)
lemma box_paid (hp:Cap F p h) (hq:Cap F q k) (i:On p I.set) (j:On q J.set)
  (ij:Disjoint I.set J.set) (sq:Square F w D (ofSeam p) (ofSeam q)) (no:D.x=0):
  Paid T v w D (ofSeam p) (ofSeam q) ((h+k)*ratio v I J):=by
 let f:Place F → ℝ:=fun u => (h+k)*ratio u I J
 have fs : ∀ᶠ u in cofinite,f u=0:=by
  filter_upwards [eventually_gamma_eq_zero (I.compact.inv.mul J.compact)] with u hu
  simp [f,ratio,Measure.real,hu]
 let V:=Pole.ofPlaces F (Finsupp.ofSupportFinite f fs)
 have d u:V.down F u=(h+k)*ratio u I J:=Pole.down_ofPlaces ..
 have nn:0≤V:=by
  rintro (x | y)
  · change 0≤V _
    rw [Pole.ofPlaces_inl]
    exact mul_nonneg (add_nonneg hp.nn hq.nn) (ratio_nn ..)
  · exact (Pole.ofPlaces_inr ..).ge
 rw [paid_red sq,← d]
 apply Arith.localGap_eq_of_paid nn (Pole.isPin_ofPlaces _ _) (Pole.atLevel_ofPlaces _ _)
 have e:D=ofSeam D.seam:=by apply Rx.ext <;> simp [no,sq.prior.y]
 rw [sumKernel,e,← ofSeam_add,← ofSeam_add,lat_ofSeam,lat_ofSeam,lat_ofSeam]
 refine tile T (trueLight T) sq.prior.reg hp.reg hq.reg i j hp.bound hq.bound ij nn
  (Pole.isPin_ofPlaces _ _) (Pole.atLevel_ofPlaces _ _)
  (fun u => by rw [d,mul_assoc]; exact le_rfl) ?_
 rw [← mu_ofSeam,ofSeam_add,ofSeam_add,← e]
 exact sq.wide
lemma box_pays (hp:Cap F p h) (hq:Cap F q k) (i:On p I.set) (j:On q J.set)
  (ij : Disjoint I.set J.set) (hs : h * ratio v I J ≤ s) (ht : k * ratio v I J ≤ t) :
  Pays T v (ofSeam p) s (ofSeam q) t:=by
 intro a b ha hb w D
 rw [← ofSeam_smul,← ofSeam_smul]
 intro sq no
 refine (box_paid T (hp.smul ha) (hq.smul hb) (i.smul _) (j.smul _) ij sq no).more ?_
 rw [add_mul,mul_assoc,mul_assoc]
 exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)
end Sash
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open H Rx CategoryTheory CategoryTheory
open Filter
namespace Tape
universe u
variable {A:Arith.{u}}
variable {F:Level} {W:ℝ} {D P Q R S:Rx}
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
namespace Square
lemma placeLen_eq (sq:Square F W D P Q) (v:Place F):
  T.placeLen W D P Q v=P.localContact Q v:=by
 exact Wild.length T v (Wild.trueLight T) sq
lemma placeLen_hasSum (sq:Square F W D P Q):
  HasSum (T.placeLen W D P Q:Place F → ℝ) (P.contact Q):=by
 rw [funext (sq.placeLen_eq T)]
 exact hasSum_localContact sq.left sq.right sq.apart
lemma exhausted (sq:Square F W D P Q):
  HasSum (fun v => (A.shiftAt F v).localGap (T.lat W D) (T.sumKernel W D P Q))
   (dgap (T.lat W D) (T.sumKernel W D P Q)):=by
 rw [sq.total T]
 exact sq.placeLen_hasSum T
end Square
end Tape
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
namespace Sash
open CategoryTheory CategoryTheory H Local Tape Rx
section
variable {M:Type*} [Lattice M] [IsModularLattice M] {a b c:M}
lemma split_join (h:c≤c⊓a⊔c⊓b):(a⊔c)⊓(b⊔c)≤a⊓b⊔c:=by
 have k:b⊔c≤b⊔c⊓a:=
  sup_le le_sup_left (h.trans (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
 rw [sup_comm a c,sup_inf_assoc_of_le _ le_sup_right]
 refine sup_le le_sup_right ((inf_le_inf le_rfl k).trans ?_)
 rw [← inf_sup_assoc_of_le _ inf_le_right]
 exact sup_le_sup le_rfl inf_le_left
end
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {F:Level} {v:Place F} {w s:ℝ} {D P Q R:Rx}
structure Apart (v:Place F) (P Q:Rx):Prop where
 left:P.Reg F
 right:Q.Reg F
 sep:P⊓Q=0
 contact:P.localContact Q v=0
namespace Apart
lemma symm (h:Apart v P Q):Apart v Q P:=
 ⟨h.right,h.left,(inf_comm ..).trans h.sep,
  (localContact_comm h.left h.right h.sep v).symm.trans h.contact⟩
lemma zero (hp:P.Reg F):Apart v 0 P:=
 ⟨.zero,hp,inf_eq_left.mpr hp.nonneg,zero_localContact ..⟩
lemma add (h:Apart v P Q) (k:Apart v R Q):Apart v (P+R) Q:=by
 have sep:=Realm.Flux.apart_add h.sep k.sep
 exact ⟨h.left.add k.left,h.right,sep,by
  rw [localContact_add_left h.left k.left h.right sep,h.contact,k.contact,zero_add]⟩
lemma sum {ι} {S:Finset ι} {p:ι → Rx} (hq:Q.Reg F)
  (h : ∀ i∈S,Apart v (p i) Q):Apart v (∑ i∈S,p i) Q:=by
 classical
 induction S using Finset.induction with
 | empty => simpa using zero hq
 | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma split (h:Apart v P Q) (sq:Square F w D P Q):
  Sub T v w D≤Sub T v w (D+P)⊔Sub T v w (D+Q):=by
 rw [Sub,Sub,Sub,← loc_sup]
 exact loc_le.mpr ⟨sq.full T,(sq.placeLen_eq T v).trans h.contact⟩
lemma paid (h:Apart v P Q) (sq:Square F w D P Q):
  Paid T v w D P Q s:=
 (fall_le ..).trans (h.split T sq)
variable {T}
lemma paste (h:Apart v P R) (sq:Square F w D (P+R) Q)
  (p:Paid T v w D P Q s) (r:Paid T v w D R Q s):
  Paid T v w D (P+R) Q s:=by
 have wr:(D+Q+P+R).mu<w:=by rw [add_assoc,add_right_comm]; exact sq.wide
 have pr:Square F w D P R:=
  ⟨sq.prior,h.left,h.right,h.sep,by rw [add_assoc]; exact sq.wide_left⟩
 rw [Paid,← add_assoc,← sub_meet T pr]
 refine (le_inf p r).trans (split_join ?_)
 rw [sub_meet T (sq.first h.left h.right).symm,
  sub_meet T (sq.smaller h.right sq.right (le_add_of_nonneg_left h.left.nonneg) le_rfl).symm]
 exact h.split T ⟨sq.prior.add sq.right,h.left,h.right,h.sep,wr⟩
lemma prior (hp:Apart v R P) (hq:Apart v R Q) (d:D.Reg F)
  (sq:Square F w (D+R) P Q) (p:Paid T v w D P Q s):
  Paid T v w (D+R) P Q s:=by
 have k:Square F w D (R+P) Q:=
  ⟨d,hp.left.add hp.right,hq.right,Realm.Flux.apart_add hq.sep sq.apart,
   by rw [← add_assoc]; exact sq.wide⟩
 have big:=hp.paste k (hq.paid T (k.first hp.left hp.right)) p
 rw [Paid]
 refine (le_inf (fall_le ..) ((fall_mono _ (sub_drop T d hp.left)).trans big)).trans ?_
 rw [Sub,Sub,Sub,Sub,Sub,← loc_sup,← loc_sup,← loc_inf]
 exact loc_mono _ (k.sum_second T hp.left hp.right).le
end Apart
lemma reg_sum {ι} {S:Finset ι} {p:ι → Rx} (h : ∀ i∈S,(p i).Reg F):
  (∑ i∈S,p i).Reg F:=by
 classical
 induction S using Finset.induction with
 | empty => simpa using Reg.zero
 | insert i S n ih => simpa [n] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
structure Parts (v:Place F) (P:Rx) {ι} (S:Finset ι) (p:ι → Rx):Prop where
 reg : ∀ i∈S,(p i).Reg F
 sum : ∑ i∈S,p i=P
 apart : ∀ i∈S, ∀ j∈S,i≠j → Apart v (p i) (p j)
variable {T}
namespace Parts
variable {ι} {S:Finset ι} {p:ι → Rx}
lemma le (hp:Parts v P S p) {i} (hi:i∈S):p i≤P:=
 hp.sum ▸ Finset.single_le_sum (fun j hj => (hp.reg j hj).nonneg) hi
lemma sq (hp:Parts v P S p) (sq:Square F w D P Q) {i} (hi:i∈S):
  Square F w D (p i) Q:=sq.smaller (hp.reg i hi) sq.right (hp.le hi) le_rfl
lemma paste (hp:Parts v P S p) (sq:Square F w D P Q)
  (paid : ∀ i∈S,Paid T v w D (p i) Q s):
  Paid T v w D P Q s:=by
 classical
 induction S using Finset.induction generalizing P with
 | empty =>
   rw [← hp.sum,Finset.sum_empty]
   exact Paid.zero ..
 | insert i S n ih =>
   have small j (hj:j∈S):j∈insert i S:=by simp [hj]
   have here:i∈insert i S:=by simp
   have a:=(Apart.sum (hp.reg i here) (fun j (hj:j∈S) =>
    hp.apart j (small j hj) i here (fun e => n (e ▸ hj)))).symm
   rw [← hp.sum,Finset.sum_insert n] at sq ⊢
   refine a.paste sq (paid i here) (ih ⟨fun j hj => hp.reg j (small j hj),
    rfl,fun j hj k hk => hp.apart j (small j hj) k (small k hk)⟩
    (sq.smaller a.right sq.right (le_add_of_nonneg_left a.left.nonneg) le_rfl)
    (fun j hj => paid j (small j hj)))
lemma pairs {κ} {Y:Finset κ} {q:κ → Rx}
  (hp:Parts v P S p) (hq:Parts v Q Y q) (sq:Square F w D P Q)
  (paid : ∀ i∈S, ∀ j∈Y,Square F w D (p i) (q j) → Paid T v w D (p i) (q j) s):
  Paid T v w D P Q s:=
 hp.paste sq fun i hi => (hq.paste (hp.sq sq hi).symm fun j hj =>
  (paid i hi j hj (hq.sq (hp.sq sq hi).symm hj).symm).symm).symm
end Parts
open MeasureTheory MeasureTheory Filter Topology
structure Fills (F:Level) (P:Rx) (p:ℕ → Rx):Prop where
 reg : ∀ i,(p i).Reg F
 le : ∀ i,p i≤P
 seam : ∀ᵐ x,Tendsto (fun i => (p i).seam.down F x) atTop (𝓝 (P.seam.down F x))
 pin : ∀ i,(p i).x=P.x
namespace Fills
variable {p q:ℕ → Rx}
lemma sq (hp:Fills F P p) (hq:Fills F Q q) (k:Square F w D P Q) (n):
  Square F w D (p n) (q n):=
 k.smaller (hp.reg n) (hq.reg n) (hp.le n) (hq.le n)
lemma ae_mul {S:F.Time → Prop} (h : ∀ᵐ x,S x) (v:Place F):
  ∀ᵐ x, ∀ᵐ y ∂gamma F v,S (x*y):=by
 obtain ⟨t,ht,mt,ae⟩:=exists_measurable_superset_of_null h
 have out : ∀ᵐ x,x∉t:=by simpa [ae_iff] using ae
 have good : ∀ᵐ x, ∀ᵐ y ∂gamma F v,x*y∉t:=by
  apply (Measure.ae_ae_comm ?_).mpr
  · exact .of_forall fun y => (measurePreserving_mul_right volume y).quasiMeasurePreserving.ae out
  · exact mt.compl.preimage measurable_mul
 exact good.mono fun _ hx => hx.mono fun _ hy => by_contra fun n => hy (ht n)
lemma pinTerm_nonneg (k:Square F w D P Q) (v:Place F) (x):
  0≤P.pinTerm Q v x:=
 mul_nonneg (k.left.reg.nonneg _) (Pole.down_nonneg k.right.x _)
lemma pinTerm_bound (hp:Fills F P p) (hq:Fills F Q q)
  (k:Square F w D P Q) (n) (v:Place F) (x):
  (p n).pinTerm (q n) v x≤P.pinTerm Q v x:=by
 unfold pinTerm
 rw [hq.pin]
 exact mul_le_mul_of_nonneg_right ((hp.le n).1 _) (Pole.down_nonneg k.right.x _)
lemma product_nn (k:Square F w D P Q) (x y):
  0≤P.seam.down F x*Q.seam.down F y:=
 mul_nonneg (k.left.reg.nonneg _) (k.right.reg.nonneg _)
lemma integrand_nn (k:Square F w D P Q) (v:Place F) (x):
  0≤P.integrand Q v x:=
 mul_nonneg x.R_pos.le (add_nonneg (add_nonneg
  (integral_nonneg fun _ => product_nn k _ _) (pinTerm_nonneg k _ _))
  (pinTerm_nonneg k.symm _ _))
lemma length_lim (hp:Fills F P p) (hq:Fills F Q q)
  (k:Square F w D P Q):
  Tendsto (fun n => T.placeLen w D (p n) (q n) v) atTop (𝓝 (T.placeLen w D P Q v)):=by
 simp_rw [fun n => (hp.sq hq k n).placeLen_eq T,k.placeLen_eq T,localContact]
 let ii:=integrable_inner k.left k.right k.apart v
 let iim (n):=integrable_inner (hp.reg n) (hq.reg n) (hp.sq hq k n).apart v
 have le (n) (x y):
   (p n).seam.down F x*(q n).seam.down F y≤P.seam.down F x*Q.seam.down F y:=
  mul_le_mul ((hp.le n).1 _) ((hq.le n).1 _) ((hq.reg n).reg.nonneg _) (k.left.reg.nonneg _)
 refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
  (fun n => (integrable_integrand (hp.reg n) (hq.reg n) (hp.sq hq k n).apart v).1)
  (integrable_integrand k.left k.right k.apart v) ?_ ?_)
 · refine fun n => .of_forall fun x => ?_
   rw [Real.norm_of_nonneg (integrand_nn (hp.sq hq k n) _ _)]
   exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (integral_mono (iim n x) (ii x) (fun y => le ..))
    (hp.pinTerm_bound hq k n ..)) (hq.pinTerm_bound hp k.symm n ..)) x.R_pos.le
 filter_upwards [hp.seam,hq.seam,ae_mul hq.seam v] with x h g e
 simp only [integrand,pinTerm,hp.pin,hq.pin]
 refine Tendsto.const_mul _ ((Tendsto.add ?_ (h.mul_const _)).add (g.mul_const _))
 refine tendsto_integral_of_dominated_convergence _ (fun n => (iim n x).1) (ii x)
  (fun n => .of_forall fun y => ?_) (e.mono fun _ hy => h.mul hy)
 rw [Real.norm_of_nonneg (product_nn (hp.sq hq k n) ..)]
 exact le ..
lemma paid (hp:Fills F P p) (hq:Fills F Q q) (k:Square F w D P Q)
  (h : ∀ᶠ n in atTop,Square F w D (p n) (q n) → Paid T v w D (p n) (q n) s):
  Paid T v w D P Q s:=by
 rw [paid_red k]
 refine le_antisymm (le_of_tendsto (hp.length_lim hq k) (h.mono fun n hn => ?_))
  (Shift.redGap_le_localGap _ (k.full T) _)
 have kn:=hp.sq hq k n
 exact ((paid_red kn).mp (hn kn)).le.trans
  (Depth.redGap_right _ _ (k.sum_anti T kn (hp.le n) (hq.le n)))
end Fills
section
omit [Shifts A] [H.Good A]
variable {B:A.C} {X Y:Subobject B} (u:Shift A)
lemma band (h:Incl u X Y) (t:ℝ):
  X≤Y⊔(u t).down B:=by
 have l:=(u.redGap_le_localGap h.full t).trans_eq h.zero
 exact ((dgap_nonpos_iff (h.full.trans (liftCut_mono le_sup_left))).mp l).trans
  (sup_le_sup le_rfl (Depth.onSub_le_down ..))
lemma of_band (full:liftCut X≤liftCut Y) (yx:Y≤X) (sat:Saturated X)
  (h : ∀ t,0≤t → (u s).onSub X≤Y⊔(u t).down B):
  Incl u ((u s).onSub X) Y:=by
 refine ⟨by simpa,(u.localGap_annihilated full s).mpr (le_antisymm
  (le_of_tendsto (u.tendsto_localGap full) ?_) (u.redGap_le_localGap full s))⟩
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 refine dgap_mono (full.trans (liftCut_mono le_sup_left)) le_rfl (sup_le le_sup_left ?_)
 rw [Depth.onSub_of_saturated (u t) _ sat]
 refine (le_inf (h t ht) (Depth.onSub_le ..)).trans ?_
 rw [sup_inf_assoc_of_le _ yx]
end
open Realm
def cut (T:Tape A) (v:Place F) (w t:ℝ) (D:Rx):=
 T.lat w D⊔(A.shiftAt F v t).down (T.obj w)
omit [H.Good A] [T.Detection] in
lemma red_cut {t:ℝ} (ht:0≤t):
  red T w (t•coin A F v) D=orig (cut T v w t D):=by
 rw [red,L,← orig_top,coin_slide _ ht,Depth.onSub_top,← orig_sup]; rfl
omit [H.Good A] [T.Detection] in
lemma near_cut {t g:ℝ} (ht:0≤t)
  (h:NearRed T w (t•coin A F v) P Q g):
  DNear (cut T v w t P) (cut T v w t Q) g:=by
 rw [NearRed,red_cut ht,red_cut ht,gle_orig,gle_orig] at h
 exact ⟨h.1,h.2⟩
omit [H.Good A] [T.Good] [T.Detection] in
lemma sum_cut (t:ℝ):
  cut T v w t (D+P)⊔cut T v w t (D+Q) =
   T.sumKernel w D P Q⊔(A.shiftAt F v t).down (T.obj w):=by
 rw [cut,cut,sup_sup_sup_comm,sup_idem]; rfl
omit [H.Good A] [T.Detection] in
lemma Paid.cut_pay (h:Paid T v w D P Q s) (t:ℝ):
  (A.shiftAt F v s).onSub (cut T v w t D)≤cut T v w t (D+P)⊔cut T v w t (D+Q):=by
 rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le] at h
 rw [sum_cut,cut,Depth.onSub_sup]
 exact sup_le (band _ h t) ((Depth.onSub_le ..).trans le_sup_right)
lemma paid_of_near (k:Square F w D P Q)
  (approach : ∀ t:ℝ,0≤t → ∀ ε>0, ∃ D' P' Q',
   NearRed T w (t•coin A F v) D D' ε ∧
   NearRed T w (t•coin A F v) (D+P) (D'+P') ε ∧
   NearRed T w (t•coin A F v) (D+Q) (D'+Q') ε ∧
   Paid T v w D' P' Q' s):
  Paid T v w D P Q s:=by
 rw [Paid,Sub,Sub,Sub,fall_loc,← loc_sup,loc_le]
 refine of_band _ (k.full T) (k.sum_le T) (T.saturated_lat w k.prior) fun t ht => ?_
 rw [← sumKernel,← sum_cut]
 refine le_of_gapLE_eps fun ε he => ?_
 obtain ⟨D',P',Q',d,p,q,a⟩:=approach t ht (ε/3) (by positivity)
 have d':=((A.shiftAt F v s).gapLE_onSub_iff.mpr (near_cut ht d).fwd).mono
  (Depth.onSub_mono _ le_sup_left) (a.cut_pay t)
 exact (d'.trans ((near_cut ht p).bwd.sup (near_cut ht q).bwd)).weaken (by linarith)
end Sash
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Filter MeasureTheory Topology Packet P2 Model Row Reel Transfer
open scoped RealInnerProductSpace NumberField NNReal
open BSD.P2.Count (Scale)
variable {F:Level} {σ:Scale} {s:Finset (FPlace F)}
 {t:Tariff} {R:Shape Tick} {y:Wagon s R}
structure Plan (t:Tariff) (σ:Scale) (y:Wagon s R) where
 award:Award t
 D:Shade F
 h:ℝ
 gen:Generators D.K h
 c:Count.Coords σ
 B:FreqBox
 P:ℕ+ → Ramp B
 sharp:Sharpens P
 M:Radix σ
 deep:DeepBox s B M
 tape:BoxTape D c P M y
 ξ:ℝ
 pos:0<ξ
namespace Plan
variable (p:Plan t σ y)
abbrev k (σ:Scale) (i:Shot):ℝ:=σ.k i.n
lemma kpos (σ:Scale) (i:Shot):0<k σ i:=Model.Radix.k_pos ..
def len (j:ℝ):=p.ξ*j^3
def reach (j:ℝ) (i:Shot):=k σ i*p.len j
def span (σ:Scale) (j:ℝ) (i:Shot):=U σ i*j^4
def order (i:Shot):=rounds σ p.B.h i.n
def wall (j:ℝ) (i:Shot):=(1+3*j⁻¹)*p.reach j i/span σ j i
variable {j:ℝ}
abbrev gap (hj:2≤j) (i:Shot) (Q:Frame):Gap F where
 D:=p.D
 e:=Q.turn north
 z:=Q.turn east
 ortho:=(Q.inner_map_map ..).trans north_east
 d:=span σ j i
 d_pos:=mul_pos (U_pos ..) (pow_pos (by linarith) _)
 L:=p.reach j i
 L_pos:=mul_pos (kpos ..) (mul_pos p.pos (pow_pos (by linarith) _))
 ε:=j⁻¹
 ε_pos:=inv_pos.mpr (by linarith)
 ε_le:=by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hj
 B:=p.B
 P:=p.P i.R
 m:=p.order i
 M:=p.M i.n
 Mpos:=p.M.pos _
abbrev Λ (i:Shot):=Letter p.D.K (p.M i.n)
def slots (i:Shot):ℝ:=(i.N:ℝ)*p.c.card i.n
variable (hj:2≤j) (i:Shot)
lemma walls (Q:Frame):
  (p.gap hj i Q).right-(p.gap hj i Q).left=p.wall j i:=by
 simp only [gap,Gap.left,Gap.right,wall]
 ring
lemma space:(p.gap hj i 1).slab.share≤p.wall j i/2:=by
 rw [← p.walls hj i 1]
 let g:=p.gap hj i 1
 exact Sector.share_slab_le g.ortho (g.left_neg.trans g.right_pos).le
lemma share (Q:Frame):(p.gap hj i Q).slab.share=(p.gap hj i 1).slab.share:=
 (Sector.share_slab (p.gap hj i Q).ortho ..).trans (Sector.share_slab (p.gap hj i 1).ortho _ _).symm
lemma images (Q:Frame):
  ∃ e : ∀ t,row i R t ≃ (Fin i.N → p.c i.n → p.Λ i),
   ∀ (d:ℝ≥0),0<(d:ℝ) → ∃ W:World s (p.Λ i),
    (∀ v:s,(p.gap hj i Q).Film v.val d (W v)) ∧
    EmitsTape σ j Q d e (y.dil p.ξ) ((W.reps (p.c i.n)).reps (Fin i.N)):=by
 obtain ⟨e,he⟩:=p.tape i
 refine ⟨e,fun d hd => ?_⟩
 have pos:0<p.ξ*(d*horizon j):=
  mul_pos p.pos (mul_pos hd (pow_pos (by linarith) _))
 choose Y op realize using he _ pos
 let g:=p.gap hj i Q
 let r (v:s):=Reel.shift (fun _ => (d:ℝ)•g.A)
  (Reel.map (fun _ => Space.map Q) (Y v))
 let W:World s (p.Λ i):=fun v => reindex DeskZoom.t (r v)
 refine ⟨W,fun v => ⟨r v, ?_,rfl⟩, ?_⟩
 · let stain:=Stain.branch fun q =>
    k σ i*(p.ξ*(d*horizon j))*(p.P i.R).ψ (horizontal g.e q)
   have f:BoxOp (g.box v.val) g.decode (Reel.map (fun _ => Space.map Q) (Y v)) 0 stain:=
    op v Q
   have eq:stain.shift ((d:ℝ)•g.A)=g.primary d:=by
    apply Stain.ext <;> funext q
    · simp [stain,Gap.primary]
    · simp only [stain,Gap.primary,Gap.J,Stain.shift_j,Stain.branch_j,pitch_smul,
       horizon,g,gap,reach,len]
      ring
   have out:=f.shift ((d:ℝ)•g.A)
   rw [zero_add,eq] at out
   exact out
 · intro v a
   obtain ⟨b,h⟩:=realize v a.2
   refine ⟨b, ?_⟩
   simp only [Wagon.dil,h,map_mul,Factor.map_cash,map_prod,World.reps,reps_def,
    Finset.prod_apply,Reel.pull_apply,Factor.pull_pull,W,reindex_apply,
    DeskZoom.t_eq,r,Reel.shift_apply,Reel.map_apply,Factor.map_map]
   simp only [Factor.pull_map]
   rw [Finset.prod_comm]
   rfl
lemma ticket (Q:Frame) (c:ℝ≥0) (hc:0<(c:ℝ)) (cost:ℝ) (q:Quote)
  (pack:Possible (p.gap hj i Q).basis p.D.τ (p.gap hj i Q).req q)
  (price:(p.gap hj i Q).req.price p.D.deg (2*p.reach j i*World.mass s) q≤cost):
  Ticket σ i j Q c (y.dil p.ξ) (p.slots i*(cost+(p.gap hj i 1).overhead s)):=by
 obtain ⟨e,h⟩:=p.images hj i Q
 obtain ⟨L,f,l⟩:=h c hc
 obtain ⟨S,g,r⟩:=h (short j) (tiny_pos (by linarith))
 have k:=(p.gap hj i Q).cert c q pack
  (fun v => ⟨p.M.pos _,p.deep v _⟩) (L:=L) (S:=S) f g price
 have ov:(p.gap hj i Q).overhead s=(p.gap hj i 1).overhead s:=by
  unfold Gap.overhead
  rw [share]
 classical
 apply Ticket.tape e _ l r
 have rep:=(k.reps (p.c i.n)).reps (Fin i.N)
 rw [Fintype.card_fin,ov,← mul_assoc] at rep
 exact rep
def mark (i:Shot):Stamp:=⟨p.B.asBand,p.order i⟩
def bank (i:Shot):=(p.mark i).mass *
 (Real.log (p.M i.n)+p.order i*t.error p.D p.h p.B)
def extra (j:ℝ) (i:Shot):=
 World.mass s*p.reach j i *
  (2*p.D.deg*Real.log 2+p.order i*j⁻¹*loss (p.P i.R))
lemma mass_nonneg (s:Finset (FPlace F)):0≤World.mass s:=
 Finset.sum_nonneg fun _ _ => (wf_pos _).le
lemma slots_nonneg:0≤p.slots i:=by unfold slots; positivity
lemma bank_nonneg:0≤p.bank i:=by
 have err:0<t.error p.D p.h p.B:=t.error_pos _ p.gen
 apply mul_nonneg (p.mark i).mass_nonneg
 exact add_nonneg (Real.log_nonneg (by exact_mod_cast p.M.pos _)) (by positivity)
include hj in
lemma extra_nonneg:0≤p.extra j i:=by
 have r:0<p.reach j i:=(p.gap hj i 1).L_pos
 have jp:0<j:=by linarith
 have:=loss_nonneg (p.P i.R)
 have l:=Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
 have m:=mass_nonneg s
 unfold extra
 positivity
def Provided (hj:2≤j) (i:Shot):Prop:=
 Funded (p.gap hj i 1).basis p.D.τ (fun Q => (p.gap hj i Q).req)
  (2*p.reach j i*World.mass s) ((p.gap hj i 1).slab.share*p.bank i)
lemma buy (prov:p.Provided hj i) (c:ℝ≥0) (hc:0<(c:ℝ)):
  ∃ f,Integrable f Packet.haar ∧
   (∫ Q,f Q ∂Packet.haar)≤p.slots i*(p.wall j i/2*(p.bank i+p.extra j i)) ∧
   ∀ Q,Ticket σ i j Q c (y.dil p.ξ) (f Q):=by
 obtain ⟨f,int,budget,pack⟩:=prov
 refine ⟨fun Q => p.slots i*(f Q+(p.gap hj i 1).overhead s),
  (int.add (integrable_const _)).const_mul _, ?_, ?_⟩
 · rw [integral_const_mul,integral_add int (integrable_const _),integral_const,
    probReal_univ,one_smul]
   apply mul_le_mul_of_nonneg_left _ (p.slots_nonneg i)
   exact ((add_le_add budget le_rfl).trans_eq
    (mul_add _ _ (p.extra j i)).symm).trans (mul_le_mul_of_nonneg_right (p.space hj i)
     (add_nonneg (p.bank_nonneg i) (p.extra_nonneg hj i)))
 · intro Q
   obtain ⟨q,hq,hp⟩:=pack Q
   exact p.ticket hj i Q c hc _ q hq hp
private lemma band_ratio (B:FreqBox):B.b/B.a≤1.85:=by
 rw [FreqBox.a,FreqBox.b,← Real.exp_sub,neg_sub_neg]
 apply (Real.exp_le_exp.mpr B.len_le).trans
 rw [show (0.54:ℝ)=(3:ℕ)*(0.18:ℝ) by norm_num,Real.exp_nat_mul]
 have h:=Real.exp_bound_div_one_sub_of_interval (x:=0.18) (by norm_num) (by norm_num)
 exact (pow_le_pow_left₀ (Real.exp_pos _).le h 3).trans (by norm_num)
lemma order_ratio:Tendsto (fun i => p.order i/k σ i) (shot σ) (𝓝 p.B.h):=
 (rounds_tendsto σ p.B.pos.le).comp (tendsto_shot_n σ)
lemma log_ratio:Tendsto (fun i:Shot => Real.log (p.M i.n)/k σ i)
  (shot σ) (𝓝 p.M.width):=
 p.M.tendsto.comp (tendsto_shot_n σ)
lemma k_top (σ:Scale):Tendsto (k σ) (shot σ) atTop:=
 σ.k_real.comp (tendsto_shot_n σ)
lemma mass_ratio:Tendsto (fun i => (p.mark i).mass/k σ i) (shot σ) (𝓝 p.B.ν):=by
 rw [p.B.band_ν]
 apply (p.order_ratio.mul_const p.B.asBand.mass).congr
 intro i
 exact div_mul_eq_mul_div _ _ _
lemma order_top:Tendsto (fun i => (p.order i:ℝ)) (shot σ) atTop:=
 (p.order_ratio.pos_mul_atTop p.B.pos (k_top σ)).congr fun _ =>
  div_mul_cancel₀ _ (kpos _ _).ne'
include hj in
lemma wall_limit:Tendsto (p.wall j) (shot σ) (𝓝 0):=by
 intro S hS
 apply eventually_shot.mpr
 refine .of_forall fun n => .of_forall fun R => ?_
 have jp:0<j:=by linarith
 have lim:Tendsto (fun N => p.wall j ⟨n,R,N⟩) uMany (𝓝 0):=
  (tendsto_const_nhds (x:=(1+3*j⁻¹)*(σ.k n*p.len j))).div_atTop
   ((tendsto_U_N σ n R).atTop_mul_const (pow_pos jp 4))
 exact lim hS
lemma provided : ∀ᶠ i in (shot σ).toFilter,p.Provided hj i:=by
 obtain ⟨M,m,lo,hi⟩ : ∃ M:ℝ,1≤M∧p.M.width<M*p.B.h ∧
   2*p.len j*World.mass s<M*p.B.ν:=by
  apply Filter.Eventually.exists (f:=atTop)
  simp_rw [← div_lt_iff₀ p.B.pos,← div_lt_iff₀ p.B.ν_pos]
  exact (eventually_ge_atTop _).and ((eventually_gt_atTop _).and (eventually_gt_atTop _))
 obtain ⟨δ,hδ,K,give⟩:=
  p.award (NumberField.RingOfIntegers.basis p.D.K) p.D.τ p.gen north_east
   (one_lt_div p.B.a_pos |>.mpr p.B.a_lt_b) (band_ratio _) m
 filter_upwards [p.log_ratio.eventually_lt (p.order_ratio.const_mul M) lo,
  (p.mass_ratio.const_mul M).eventually_const_lt hi,
  (p.wall_limit hj).eventually_le_const hδ,p.order_top.eventually (eventually_ge_atTop (K:ℝ))]
  with i log mass wall order
 let g:=p.gap hj i 1
 have cheap:2*p.reach j i*World.mass s≤M*(p.mark i).mass:=by
  rw [← mul_div_assoc,lt_div_iff₀ (kpos _ _)] at mass
  apply le_trans _ mass.le
  unfold reach; apply le_of_eq; ring
 have rp:0<p.reach j i:=g.L_pos
 have paid:=give (p.mark i) (by exact_mod_cast order) rfl _ (p.M.pos i.n)
  (by rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (kpos _ _)] at log; exact log.le)
  _ (mul_nonneg (by positivity) (mass_nonneg s)) cheap _ _ g.left_neg.le g.right_pos.le
  (g.left_neg.trans g.right_pos) ((p.walls hj i 1).trans_le wall)
 rw [show (p.mark i).band.len=p.B.len from p.B.band_len,mul_assoc (Sector.share _)] at paid
 exact paid
lemma norm_bill:
  Tendsto (fun i => p.bank i/k σ i^2) (shot σ)
   (𝓝 (p.B.ν*(p.M.width+p.B.h*t.error p.D p.h p.B))):=by
 apply (p.mass_ratio.mul (p.log_ratio.add
  (p.order_ratio.mul_const (t.error p.D p.h p.B)))).congr
 intro i
 rw [bank]
 ring
lemma norm_extra (j:ℝ):
  Tendsto (fun i => p.extra j i/k σ i^2) (shot σ) (𝓝 0):=by
 have l:Tendsto (fun i:Shot => loss (p.P i.R)) (shot σ) (𝓝 0):=
  (loss_limit p.sharp).comp ((tendsto_shot_R _).mono_right uMany_top)
 have h:=(((k_top σ).const_div_atTop (2*p.D.deg*Real.log 2)).add
  ((p.order_ratio.mul_const (j⁻¹)).mul l)).const_mul (World.mass s*p.len j)
 simp only [mul_zero,add_zero] at h
 apply h.congr
 intro i
 have:=kpos σ i
 unfold extra reach
 field_simp
lemma unit_sq (σ:Scale) (i:Shot):
  (U σ i)^2=k σ i^2*(σ.s i.n*i.N/2):=by
 have h:=σ.s_pos i.n
 rw [U,mul_pow,Real.sq_sqrt (by positivity)]
def total (j:ℝ) (i:Shot):=
 j/U σ i*(p.slots i*(p.wall j i/2*(p.bank i+p.extra j i)))
def price:=t.price p.D p.h p.B p.c.volume p.M.width
include hj in
lemma total_limit:Tendsto (p.total j) (shot σ) (𝓝 ((1+3*j⁻¹)*p.ξ*p.price)):=by
 have vol:Tendsto (fun i => k σ i*p.c.card i.n/σ.s i.n) (shot σ) (𝓝 p.c.volume):=
  p.c.tendsto.comp (tendsto_shot_n _)
 have h:=(vol.mul (p.norm_bill.add (p.norm_extra j))).const_mul ((1+3*j⁻¹)*p.ξ)
 rw [add_zero, ← mul_assoc p.c.volume] at h
 apply h.congr
 intro i
 unfold total slots wall reach span len
 have uk:=U_pos σ i
 have sk:=σ.s_pos i.n
 have kk:=kpos σ i
 have jp:0<j:=by linarith
 field_simp
 rw [unit_sq]
 ring
lemma under (c:ℝ≥0) (hc:0<(c:ℝ)) (ε:ℝ) (he:0<ε):
  ∀ᶠ j in atTop, ∀ᶠ i in (shot σ).toFilter,
   ∃ f,Integrable f Packet.haar ∧
    j/U σ i*(∫ Q,f Q ∂Packet.haar)≤p.ξ*p.price+ε ∧
    ∀ Q,Ticket σ i j Q c (y.dil p.ξ) (f Q):=by
 have h:Tendsto (fun j => (1+3*j⁻¹)*p.ξ*p.price) atTop (𝓝 (p.ξ*p.price)):=by
  simpa using (((tendsto_inv_atTop_zero.const_mul (3:ℝ)).const_add 1).mul_const p.ξ).mul_const p.price
 filter_upwards [eventually_ge_atTop (2:ℝ),
  h.eventually_lt_const (lt_add_of_pos_right _ he)] with j hj lim
 filter_upwards [p.provided hj,(p.total_limit hj).eventually_le_const lim] with i prov cap
 obtain ⟨f,int,hf,out⟩:=p.buy hj i prov c hc
 exact ⟨f,int,(mul_le_mul_of_nonneg_left hf
  (div_nonneg (by linarith) (U_pos _ _).le)).trans cap,out⟩
end Plan
lemma Pass.box (award:Award t)
  {D:Shade F} {h:ℝ} {c:Count.Coords σ} {B:FreqBox} {P:ℕ+ → Ramp B} {M:Radix σ}
  (sharp:Sharpens P) (deep:DeepBox s B M) (tape:BoxTape D c P M y) (gen:Generators D.K h):
  Pass σ y (t.price D h B c.volume M.width):=
 fun ξ pos => Plan.under (σ:=σ) (y:=y)
  ⟨award,D,h,gen,c,B,P,sharp,M,deep,tape,ξ,pos⟩
end CurveBSD.BSD.H.Approx
end
namespace CurveBSD.BSD.H.Approx
open Row Model P2
open BSD.P2.Count (Scale)
open scoped NumberField
def Covers (t:Model.Tariff):Prop:=
 ∀ {F:Level} {m:Menu Tick} {σ:Scale} {s:Finset (FPlace F)} (_:s.Nonempty)
  {X:m.rig (𝓞 F)} {x:Trail σ s X} {y:Wagon s X.shape} (_:Fit x y)
  {D:Model.Shade F} {c:Count.Coords σ} {B:FreqBox} {P:ℕ+ → Ramp B}
  {M:Radix σ}
  (_:Sharpens P) (_:DeepBox s B M) (_:BoxTape D c P M y)
  {H:ℝ} (_:Generators D.K H),
  Gen x (t.price D H B c.volume M.width)
lemma exists_covers : ∃ t,Covers t:=by
  obtain ⟨t,h⟩:=Packet.angular
  refine ⟨t,?_⟩
  intro F m σ s _ X x y fit D c B P M sharp deep tape H gen
  rw [gen_families]
  exact ⟨y,fit,Pass.box h sharp deep tape gen⟩
end CurveBSD.BSD.H.Approx
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology MeasureTheory Model Approx P2.Count
variable {p:Nat.Primes} {D E:Type}
 [AddCommGroup D] [AddCommGroup E]
def first (p:Nat.Primes):Shell p:=⟨north,1,zero_lt_one⟩
abbrev lift (T:Tests p D ℝ):Etch p D:=
 T.reindex (horizontal north)
structure Glaze (T:Tests p D ℝ) (m:ℝ) (X:Reel Temp (CPlus p) D):Prop where
 ribbon:T.Ribbon m
 dim:T.Dim
 nice:(lift T).Nice (first p)
 realizes : ∃ Y,X=Reel.record 0 id*Y*coin (-T.bill/2) ∧
  Detector ((lift T).gaze default (first p)) Y
def Portrays (x:Loop (CPlus p) D) (k:ℝ) (f:Profile p D):Prop:=
 ∃ T:ℕ+ → Tests p D ℝ, ∃ m:ℝ,
  (∀ R,Glaze (T R) m (x.reel R)) ∧
  Tests.Stabilizes atTop T (f.tests k)
namespace Glaze
variable {T U:Tests p D ℝ} {m n:ℝ} {X Y:Reel Temp (CPlus p) D}
lemma mono (h:Glaze T m X) (le:m≤n):Glaze T n X:=
 { h with ribbon:=h.ribbon.mono le }
lemma pull (h:Glaze T m X) (e:E ≃+ D):
  Glaze (T.comp e) m (Reel.pull e X):=by
 refine ⟨h.ribbon.comp _,h.dim.comp _,h.nice.comp e.toAddMonoidHom,?_⟩
 obtain ⟨A,rfl,a⟩:=h.realizes
 refine ⟨_,?_,a.comp e.toAddMonoidHom⟩
 rw [T.bill_comp_of_surj e.surjective,map_mul,map_mul,pull_coin,Reel.pull_record]
 rw [Reel.record_congr _ (fun u v => show id (e u)=id (e v) ↔ id u=id v from e.injective.eq_iff)]
 rfl
lemma prod {U:Tests p E ℝ} {Y:Reel Temp (CPlus p) E}
  (h:Glaze T m X) (k:Glaze U m Y):
  Glaze (T.prod U) m (Reel.pull Prod.fst X*Reel.pull Prod.snd Y):=by
 have e:lift (T.prod U) =
   ((lift T).comp (.fst D E)).concat ((lift U).comp (.snd D E)):=by
  unfold lift Tests.prod Tests.concat Tests.reindex Tests.retune
  congr 1
  funext i; cases i <;> rfl
 refine ⟨h.ribbon.prod k.ribbon,h.dim.prod k.dim,?_,?_⟩
 · rw [e]
   exact (h.nice.comp (.fst D E)).concat (k.nice.comp (.snd D E))
 rw [e]
 obtain ⟨A,rfl,a⟩:=h.realizes
 obtain ⟨B,rfl,b⟩:=k.realizes
 refine ⟨_,?_,(a.comp (.fst D E)).concat (b.comp (.snd D E))⟩
 rw [Tests.bill_prod h.ribbon k.ribbon,neg_add,add_div]
 simp only [map_mul,pull_coin,Reel.pull_record,id_eq]
 rw [coin_pair,mul_mul_mul_comm (Reel.record _ _)]
 rw [show Reel.record 0 Prod.fst*Reel.record 0 Prod.snd =
   (Reel.record 0 id:Reel Temp (CPlus p) (D×E)) from funext fun _ => record_mul ..]
 rfl
variable [Finite D]
lemma price (d:Dies p D) (h:Glaze T m X) (k:Glaze U n Y) (H:ℝ):
  Price (X*Reel.shift (fun _ => H•(east:Base)) Y)
   ((∫ q,(T.crossTests U north east H).weight q ∂(Collar.unit p).shell north)
    - (T.bill+U.bill)/2):=by
 obtain ⟨A,rfl,a⟩:=h.realizes
 obtain ⟨B,rfl,b⟩:=k.realizes
 rw [sub_eq_add_neg,← neg_div,neg_add,add_div]
 apply Price.coin_pair
 intro _ l
 have pr:=a.pair l 0 h.nice b k.nice d (H•(east:Base))
 dsimp only at pr
 rw [Zoom.play_zero,Reel.pull_id,
  show pitch (H•(east:Base))=fun q => H*horizontal east q by ext; simp] at pr
 exact pr
end Glaze
namespace Portrays
variable {x y:Loop (CPlus p) D} {k:ℝ} {f g:Profile p D}
lemma earn [Finite D] (d:Dies p D) (pos:0<k)
  (hx:Portrays x k f) (hy:Portrays y k g):
  x.Earn y (k*f.energy g k):=by
 obtain ⟨T,_,h,a⟩:=hx
 obtain ⟨U,_,l,b⟩:=hy
 refine ⟨_,(Tests.energy_limit d
  (Eventually.of_forall fun R => (h R).ribbon)
  (Eventually.of_forall fun R => (l R).ribbon) a b pos).const_mul _, ?_⟩
 exact fun R => ⟨_,fun H _ => Glaze.price d (h R) (l R) H,
  Tests.expands d (h R).ribbon (l R).ribbon (h R).dim (l R).dim north_east pos⟩
lemma tied [Finite D] (d:Dies p D) (pos:0<k)
  (hx:Portrays x k f) (hy:Portrays y k g)
  (e : ∀ r∈belt p,f.ker k r=g.ker k r):x.Earn y 0:=by
 have s:=earn d pos hx hy
 rwa [Profile.energy,Tests.energy_eq_zero (f.tests k) (g.tests k) e,mul_zero] at s
lemma pull (h:Portrays x k f) (e:E ≃+ D):
  Portrays (x.pull e.toEquiv) k (f.comp e):=by
 obtain ⟨T,_,h,a⟩:=h
 refine ⟨_,_,fun R => (h R).pull e,?_⟩
 filter_upwards [a] with r hr
 filter_upwards [hr] with R hr
 rw [Tests.kernel_comp,hr]
 exact (Profile.ker_comp ..).symm
lemma tensor {z:Loop (CPlus p) E} {g:Profile p E}
  (hx:Portrays x k f) (hz:Portrays z k g):
  Portrays (x.tensor z) k (f.prod g):=by
 obtain ⟨T,m,h,a⟩:=hx
 obtain ⟨U,n,l,b⟩:=hz
 refine ⟨_,max m n,fun R =>
  ((h R).mono (le_max_left ..)).prod ((l R).mono (le_max_right ..)),?_⟩
 filter_upwards [a,b] with r hf hg
 filter_upwards [hf,hg] with R ha hb
 change _=(f.prod g).ker k r
 rw [Tests.prod,Tests.kernel_concat,Tests.kernel_comp,Tests.kernel_comp,ha,hb,
  Profile.prod,Profile.ker_concat,Profile.ker_comp,Profile.ker_comp]
 rfl
lemma pole [Finite D] (d:Dies p D) (hk:0≤k) {t:ℝ} (ht:0≤t):
  Portrays (Loops.pole (k*t)) k (Profile.full p D t):=by
 let b:=k*t
 have hb:0≤b:=mul_nonneg hk ht
 have e:
   lift (Tests.full p D (fun r => b*r))=Tests.full p D (pitch (b•(north:Base))):=by
  rw [Tests.full_of_dies d,Tests.full_of_dies d,
   show pitch (b•(north:Base))=fun q => b*horizontal north q by ext; simp]
  rfl
 refine ⟨fun _ => .full p D (fun r => b*r),b,fun R =>
   ⟨⟨hb,?_,?_⟩,?_,?_,?_⟩,?_⟩
 · intro i; rw [Tests.threshold_full]; fun_prop
 · intro i r _; rw [Tests.threshold_full]
 · intro i r h; rw [Tests.threshold_full]; exact mul_nonpos_of_nonneg_of_nonpos hb h
 · rw [e]; exact .full_pitch _
 · rw [Tests.bill_full d hb (fun _ _ => rfl),e]
   exact ⟨_,rfl,Detector.full d ..⟩
 · filter_upwards [belt_ae p] with r hr
   refine Eventually.of_forall fun _ => ?_
   change _=(Profile.full p D t).ker k r
   rw [Tests.kernel_full d,Profile.ker_full d hr,mul_right_comm k r t]
lemma act [Finite D] (d:Dies p D) (pos:0<k) (h:Portrays x k f):x.Act:=by
 have z:=pole d pos.le (t:=0) le_rfl
 rw [mul_zero,pole_zero] at z
 exact ⟨tied d pos h h (fun _ _ => rfl),⟨_,earn d pos h z⟩,⟨_,earn d pos z h⟩⟩
private lemma bits_sub (p:Nat.Primes) (a b:D →+ E):
  Bits.map p (a-b)=Bits.map p a-Bits.map p b:=by
 unfold Bits.map
 have e:(a-b).toIntLinearMap=a.toIntLinearMap-b.toIntLinearMap:=rfl
 rw [e]
 exact LinearMap.baseChange_sub (A:=Ink p) a.toIntLinearMap b.toIntLinearMap
lemma link [Finite D] [Finite E] {z:Loop (CPlus p) E} {g:Profile p E}
  (d:Dies p D) (e:Dies p E) (pos:0<k)
  (hx:Portrays x k f) (hz:Portrays z k g) (u:D →+ E)
  (h : ∀ r∈belt p,f.ker k r≤(g.ker k r).comap (Bits.map p u)):
  Link x z u:=by
 let s:D×E ≃+ D×E:={
  toEquiv:=peel u
  map_add':=by intros; simp [peel]; abel }
 have a:=tensor hx hz
 apply tied (d.prod e) pos a (a.pull s)
 intro r hr
 let X:=AddMonoidHom.fst D E
 let Y:=AddMonoidHom.snd D E
 have hx:X.comp s=X:=rfl
 have hy:Y.comp s=Y-u.comp X:=by ext v; simp [s,peel,X,Y,sub_eq_add_neg]
 have hy':Bits.map p (Y-u.comp X)=Bits.map p Y-Bits.map p (u.comp X):=
  bits_sub ..
 rw [Profile.ker_comp,Profile.prod,Profile.ker_concat,Profile.ker_comp,Profile.ker_comp]
 ext v
 simp only [Submodule.mem_inf,Submodule.mem_comap]
 rw [← LinearMap.comp_apply (Bits.map p X),← Bits.map_comp,hx,
  ← LinearMap.comp_apply (Bits.map p Y),← Bits.map_comp,hy,hy',Bits.map_comp,
  LinearMap.sub_apply,LinearMap.comp_apply]
 exact and_congr_right fun a => (Submodule.sub_mem_iff_left _ (Submodule.mem_comap.mp (h r hr a))).symm
end Portrays
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology MeasureTheory Model Approx P2.Count
variable {p:Nat.Primes} {D E:Type}
 [AddCommGroup D] [AddCommGroup E]
def Bubbly (T:Tests p D ℝ):Prop:=
 ∀ i,IsProfile (fun q => T.threshold i (horizontal north q))
lemma Bubbly.nice {T:Tests p D ℝ} (h:Bubbly T):
  (lift T).Nice (first p):=by
 constructor
 · exact fun i => (h i).continuous.lowerSemicontinuous.lowerSemicontinuousOn _
 intro i
 obtain ⟨C,b⟩:=(h i).bounded
 exact (integrable_const C).mono' (h i).continuous.aestronglyMeasurable
  (.of_forall fun q => (Real.norm_of_nonneg ((h i).nonneg q)).le.trans (b q))
def Fits (T:Tests p D ℝ) (s:Shell p):Prop:=
 ∀ i r, |r| ∉ Set.Ioo s.a s.b → T.threshold i r≤0
abbrev Turn:=Base ≃ₗᵢ[ℝ] Base
def turn (R:Turn):
  Reel Temp (CPlus p) D →* Reel Temp (CPlus p) D:=
 Reel.map (fun _ => Space.map R)
def Calls (T:Tests p D ℝ) (Y:Reel Temp (CPlus p) D):Prop:=
 ∀ (R:Turn) (P:Page) (s:Shell p),Fits T s →
  R (north:Base)=s.axis →
   Detector ((T.reindex (horizontal s.axis)).gaze P s) (turn R Y)
lemma Calls.base {T:Tests p D ℝ} {Y:Reel Temp (CPlus p) D}
  (h:Calls T Y) (P:Page) (s:Shell p) (f:Fits T s)
  (e:s.axis=north):
  Detector ((lift T).gaze P s) Y:=by
 have d:=h (.refl ..) P s f (congrArg Subtype.val e.symm)
 change Detector _ (Reel.map (fun _ => Space.map id) Y) at d
 rwa [show (Space.map id:Point → Point)=id from funext Space.map_id,
  Reel.map_id,e] at d
lemma Bubbly.exists_detect {T:Tests p D ℝ} (h:Bubbly T):
  ∃ Y,Close Y∧Calls T Y:=by
 let:Fintype T.ι:=Fintype.ofFinite _
 choose X near det using fun i => (h i).exists_blot (T.row i).read (T.row i).k
 refine ⟨∏ i,X i,Close.prod fun i _ => ?_,fun R P s f e => ?_⟩
 · obtain ⟨u,a,b⟩:=near i
   obtain ⟨C,c⟩:=(a.image (fun v => dist (Base.place v) 0)).bddAbove
   exact ⟨C,fun t => (b t).mono (by rintro _ ⟨v,hv,rfl⟩; exact ⟨⟨_,rfl⟩,c ⟨v,hv,rfl⟩⟩)⟩
 rw [map_prod]
 refine (Detector.prod_univ (fun i => det i R P)).congr ?_
 intro A m
 rw [Tests.gaze_global_iff _ (fun q h i => f i _ h)]
 have eq (q:Plane):horizontal north (Span.map R.symm.toLinearIsometry q) =
   horizontal s.axis q:=by
  rw [horizontal_fst,horizontal_fst,Span.map_fst,← e,R.inner_map_eq_flip]
  rfl
 simp [eq,Tests.Pass]
 rfl
def tent (R:ℕ+) (a b r:ℝ):=
 max 0 (min r (min (R*(r-a)) (R*(b-r))))
lemma tent_continuous (R:ℕ+) (a b):Continuous (tent R a b):=by
 unfold tent; fun_prop
namespace Tent
variable (R:ℕ+) {a b r:ℝ}
lemma nn:0≤tent R a b r:=le_max_left ..
lemma le:tent R a b r≤r⁺ :=
 max_le (posPart_nonneg _) ((min_le_left ..).trans (le_posPart _))
lemma off (h:r∉Set.Ioo a b):tent R a b r=0:=by
 unfold tent
 apply max_eq_left
 apply min_le_of_right_le
 rcases not_and_or.mp h with h|h
 · exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr (not_lt.mp h)))
 · exact min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr (not_lt.mp h)))
lemma bound:tent R a b r≤b⁺ := by
 by_cases h:r∈Set.Ioo a b
 · exact (le R).trans (max_le_max h.2.le le_rfl)
 · rw [off R h]; exact posPart_nonneg _
lemma eventually (h:r∈Set.Ioo a b):
  ∀ᶠ R in atTop,tent R a b r=r⁺ := by
 have l:Tendsto (fun R:ℕ+ => (R:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n =>
   (eventually_ge_atTop (⟨n+1,Nat.succ_pos _⟩:ℕ+)).mono fun _ h => le_trans (Nat.le_succ n) h)
 filter_upwards [(l.atTop_mul_const (sub_pos.mpr h.1)).eventually (eventually_ge_atTop r),
  (l.atTop_mul_const (sub_pos.mpr h.2)).eventually (eventually_ge_atTop r)] with R h g
 rw [tent,min_eq_left (le_min h g),max_comm]
 rfl
lemma profile (ha:0<a):
  IsProfile (fun q => tent R a b (horizontal north q)):=by
 refine IsProfile.of_roof ((IsRoof.axis north).min
  ((((IsRoof.axis north).sub_const a).mul (Nat.cast_nonneg (R:ℕ))).min ?_))
  ?_ b⁺ (fun q => (le_max_right ..).trans (bound R))
 · have roof:IsRoof (fun q => b-horizontal north q):=
    ((IsRoof.const b).add (IsRoof.slope north (-1))).congr fun _ => by ring
   exact roof.mul (by positivity)
 · rw [map_zero]
   exact (min_le_right ..).trans_lt ((min_le_left ..).trans_lt
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ha)))
lemma pulse:Collar.Pulse (tent R a b):=
 ⟨(tent_continuous ..).measurable,fun _ =>
  (abs_of_nonneg (nn R)).le.trans ((le R).trans (max_le (le_abs_self _) (abs_nonneg _)))⟩
end Tent
namespace Smooth
variable (k:ℝ) (f:Profile p D) (R:ℕ+)
def tests:Tests p D ℝ where
 ι:=f.ι
 row:=f.row
 threshold i r:=(k*f.d i)⁺ * tent R (max 1 (f.l i)) (min p (f.u i)) r
lemma dim:(tests k f R).Dim:=by
 intro i r hr
 simp only [tests]
 exact mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _)
  ((Tent.le R).trans (max_le hr le_rfl))
lemma bubbly:Bubbly (tests k f R):=
 fun _ => (Tent.profile R (zero_lt_one.trans_le (le_max_left ..))).mul (posPart_nonneg _)
lemma fits:Fits (tests k f R) (first p):=by
 intro i r hr
 simp only [tests]
 rw [Tent.off R _,mul_zero]
 rintro ⟨l,u⟩
 apply hr
 rw [abs_of_pos (zero_lt_one.trans (max_lt_iff.mp l).1)]
 simpa [first,Shell.b] using And.intro (max_lt_iff.mp l).1 (lt_min_iff.mp u).1
lemma ribbon : ∃ m, ∀ R,(tests k f R).Ribbon m:=by
 obtain ⟨c,h⟩:=(Set.finite_range fun i => (k*f.d i)⁺).bddAbove
 refine ⟨c⁺,fun R => ⟨posPart_nonneg _,?_,?_⟩⟩
 · intro i
   exact measurable_const.mul (tent_continuous R (max 1 (f.l i)) (min p (f.u i))).measurable
 intro i r hr
 exact mul_le_mul ((h (Set.mem_range_self i)).trans (le_posPart _))
  ((Tent.le R).trans (max_le le_rfl (belt_pos p hr).le))
  (Tent.nn R) (posPart_nonneg _)
lemma avoid (p:Nat.Primes) (x:ℝ) : ∀ᵐ r ∂ringMeasure p,r≠x:=by
 rw [ringMeasure,Lam_real,ae_iff]
 simp
lemma stable_row (i:f.ι):
  ∀ᵐ r ∂ringMeasure p, ∀ᶠ R in atTop,
   (tests k f R).threshold i r=((f.tests k).threshold i r)⁺ := by
 filter_upwards [belt_ae p,avoid p p,avoid p (f.u i)] with r hr hne hnu
 simp only [tests,Profile.tests]
 by_cases h:r∈Set.Ioc (f.l i) (f.u i)
 · have hin:r∈Set.Ioo (max 1 (f.l i)) (min p (f.u i)):=
    ⟨max_lt hr.1 h.1,lt_min (hr.2.lt_of_ne hne) (h.2.lt_of_ne hnu)⟩
   filter_upwards [Tent.eventually hin] with R he
   rw [he,posPart_of_nonneg (belt_pos p hr).le,Set.indicator_of_mem h]
   change max _ _*r=max (k*r*_) 0
   rw [max_mul_of_nonneg _ _ (belt_pos p hr).le,zero_mul,mul_right_comm]
 · refine Eventually.of_forall fun R => ?_
   rw [Tent.off R _,Set.indicator_of_notMem h,posPart_zero,mul_zero]
   rintro ⟨l,u⟩
   exact h ⟨(max_lt_iff.mp l).2,(lt_min_iff.mp u).2.le⟩
lemma stable:Tests.Stabilizes atTop (tests k f) (f.tests k):=by
 filter_upwards [eventually_all.mpr (stable_row k f)] with r hr
 filter_upwards [eventually_all.mpr hr] with R h
 exact iInf_congr (fun i => by rw [h i,DRow.ker_posPart]; rfl)
end Smooth
def tack {D:Type} (Y:ℕ+ → Reel Temp (CPlus p) D) (h : ∀ R,Close (Y R))
  (c:ℕ+ → ℝ):Loop (CPlus p) D where
 reel R:=Reel.record 0 id*Y R*coin (c R)
 close R:=((Close.record_zero _).mul (h R)).mul (.cash _)
 holds _ _:=((Factor.holds_record ..).mul _).mul _
lemma exists_portray (k:ℝ) (f:Profile p D):
  ∃ x,Portrays x k f:=by
 choose Y h a using fun R => (Smooth.bubbly k f R).exists_detect
 obtain ⟨m,b⟩:=Smooth.ribbon k f
 exact ⟨tack Y h _,_,m,fun R =>
  ⟨b R,Smooth.dim k f R,(Smooth.bubbly k f R).nice,Y R,rfl,
   (a R).base _ (first p) (Smooth.fits k f R) rfl⟩,Smooth.stable ..⟩
open P2 H2 Sync
variable {σ:Scale} {F:Level} {S:Finset (FPlace F)}
 {D E:CountCat σ}
def printed (f:Trace p D):Leaves p D:=
 fun n => (exists_portray (σ.k n) (f.val n)).choose
lemma printed_ok (f:Trace p D) (n):
  Portrays (printed f n) (σ.k n) (f.val n):=
 (exists_portray ..).choose_spec
lemma kpos (σ:Scale) (n):(0:ℝ)<σ.k n:=Nat.cast_pos.mpr (σ.k_pos n)
lemma printed_act (f:Trace p D) (n):(printed f n).Act:=
 Portrays.act (f.dies n) (kpos σ n) (printed_ok f n)
variable (v:S)
def page (z:Site v.val) (f:Trace v.val.p D):
  (stage σ z).geo.pt ((labels σ F).obj (tag D)):=
 play σ z (edition (printed f))
lemma page_vol (z:Site v.val) (f:Trace v.val.p D):
  vol (page v z f)=0:=Edition.vol z (printed_act ..)
lemma page_dist (f g:Trace v.val.p D):
  ∃ a:ℕ → ℝ,Tendsto a σ.f (𝓝 (f.energy g)) ∧
   ∀ z,dist (page v z f) (page v z g)^2=a z.n:=by
 refine ⟨_,f.energy_limit g,fun z => ?_⟩
 rw [page,page,Edition.dist_sq z (printed_act ..) (printed_act ..)
  (Portrays.earn (f.dies _) (kpos ..) (printed_ok ..) (printed_ok ..)),
  power,normalizer,sq,mul_assoc,mul_div_mul_left _ _ (kpos ..).ne']
lemma page_eq (z:Site v.val) (f:Trace v.val.p D) (x:Leaves v.val.p D)
  (h:Portrays (x z.n) (σ.k z.n) (f.val z.n)):
  page v z f=play σ z (edition x):=
 Edition.eq z (printed_act ..) (Portrays.act (f.dies _) (kpos ..) h)
  (Portrays.tied (f.dies _) (kpos ..) (printed_ok ..) h (fun _ _ => rfl))
lemma page_full (z:Site v.val) (d : ∀ n,Dies v.val.p (D n))
  {t:ℝ} (ht:0≤t):
  page v z (Trace.full d t)=trail (anchors S (tag D)) v z t:=by
 let x:Leaves v.val.p D:=fun n => pole (σ.k n*t)
 have eq:edition x=towers σ v.val.p (tag D) t:=funext fun _ => pole_pull ..
 exact (page_eq v z (Trace.full d t) x (Portrays.pole (d _) (kpos ..).le ht)).trans
  (congrArg (play σ z) eq)
lemma page_emit (z:Site v.val) (f:Trace v.val.p D)
  (g:Trace v.val.p E) (e : ∀ n,D n →+ E n)
  (h : ∀ r∈belt v.val.p,
   f.ker z.n r≤(g.ker z.n r).comap (Bits.map v.val.p (e z.n))):
  (assignment σ F).emits (page v z f) (asTag D E fun n => e n) (page v z g):=
 Edition.emit z (printed_act ..) (printed_act ..)
  (Portrays.link (f.dies _) (g.dies _) (kpos ..) (printed_ok ..) (printed_ok ..) _ h)
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Loops
open MeasureTheory Filter Filter Topology Model Approx
variable {p:Nat.Primes} {D E:Type}
def Tint (P:Gaze (CPlus p) D) (X:Reel Temp (CPlus p) D):Prop:=
 ∃ c:ℝ, ∃ Y,X=Y*coin c∧Detector P Y
variable {P:Gaze (CPlus p) D} {Q:Gaze (CPlus p) E}
 {X:Reel Temp (CPlus p) D} {Y:Reel Temp (CPlus p) E}
lemma Tint.tensor (h:Tint P X) (k:Tint Q Y):
  Tint (P.pull Prod.fst⊓Q.pull Prod.snd) (Reel.pull Prod.fst X*Reel.pull Prod.snd Y):=by
 obtain ⟨_,_,rfl,h⟩:=h
 obtain ⟨_,_,rfl,k⟩:=k
 rw [map_mul,map_mul,pull_coin,pull_coin,coin_pair]
 exact ⟨_,_,rfl,(h.pull _).mul (k.pull _)⟩
lemma Tint.copy (h:Tint P X) (I:Type) [Fintype I]:
  Tint (⨅ i,P.pull (fun u:I → D => u i)) (∏ i,Reel.pull (fun u => u i) X):=by
 obtain ⟨_,_,rfl,h⟩:=h
 simp only [map_mul,pull_coin,Finset.prod_mul_distrib,Finset.prod_const,← coin_nsmul]
 exact ⟨_,_,rfl,Detector.prod_univ (fun _ => h.pull _)⟩
variable {x:Loop (CPlus p) D} {y:Loop (CPlus p) E}
lemma meet_tint {z:Loop (CPlus p) D} {R} {a:ℝ}
  (h:z.reel R=X*coin a) (H):
  x.meet z R H=(x.meet 0 R H*coin a)*Reel.shift (fun _ => H•(east:Base)) X:=by
 have g:z.reel R*Reel.record 0 id=z.reel R:=
  funext fun _ => (z.holds R _).mul_record
 unfold Loop.meet
 rw [← g,h,Loop.reel_zero,map_mul,map_mul,shift_coin]
 ac_rfl
lemma tint_fix [Finite D] [Nonempty D]
  (e:Equiv.Perm D) (hx:x.Act)
  (h : ∀ R, ∃ P,Tint P (x.reel R)∧P.pull e=P):
  x.Earn (x.pull e) 0:=by
 refine hx.self.of_price fun R H hH s pr => ?_
 obtain ⟨_,_,_,al⟩:=hx.left
 obtain ⟨_,base,_⟩:=al R
 obtain ⟨P,⟨a,Z,hz,d⟩,fix⟩:=h R
 have hz':(x.pull e).reel R=Reel.pull e Z*coin a:=by
  rw [Loop.reel_pull,hz,map_mul,pull_coin]
 rw [meet_tint hz H] at pr
 rw [meet_tint hz' H]
 have d':=d.pull e
 rw [fix] at d'
 intro ι l
 specialize pr l
 rw [map_mul,Reel.reindex_shift,← Zoom.play_id] at pr ⊢
 have good:=((base H hH).cash a l).1
 have held:l.Holds (Reel.reindex l.t (x.meet 0 R H*coin a))
   (locs fun _ => H•(east:Base)) id:=by
  rw [Loop.meet,Loop.reel_zero,Reel.shift_record_zero,mul_comm (x.reel R),map_mul,map_mul,
   Reel.reindex_record]
  exact ((Zoom.holds_record ..).mul _).mul _
 exact ⟨d'.good good held,(d'.press_eq d good held).trans pr.2⟩
def inked [AddCommGroup E] (T:Tests p E ℝ):=
 (lift T).gaze default (first p)
lemma tint_link [Finite D] [Nonempty D] [Finite E] [AddCommGroup E]
  (hx:x.Act) (hy:y.Act)
  (f:D → E)
  (h : ∀ R, ∃ T,Tint ((inked T).pull f) (x.reel R)∧Tint (inked T) (y.reel R)):
  Link x y f:=by
 refine tint_fix _ (hx.tensor hy) fun R => ?_
 obtain ⟨T,a,b⟩:=h R
 refine ⟨_,a.tensor b,?_⟩
 let u:D×E → E:=fun z => f z.1
 let v:D×E → E:=Prod.snd
 change (inked T).pull u⊓(inked T).pull (v + -u) =
     (inked T).pull u⊓(inked T).pull v
 apply le_antisymm
 · refine le_inf inf_le_left ?_
   conv_rhs => rw [show v=u+(v + -u) by abel]
   exact Tests.gaze_add _ _ _ _ _
 · exact le_inf inf_le_left (le_trans (le_inf inf_le_right
    (inf_le_left.trans (Tests.gaze_le_neg _ _ _ _))) (Tests.gaze_add _ _ _ _ _))
open P2
def panel (B:FreqBox) (R:ℕ+):Ramp B where
 ψ:=tent R B.a B.b
 continuous:=tent_continuous ..
 nonneg _:=Tent.nn _
 le _ h:=(Tent.le _).trans (max_le le_rfl h)
 off _:=Tent.off _
lemma panel_hits (B:FreqBox) (r) (h:r∈Set.Ioo B.a B.b):
  ∀ᶠ R in atTop,(panel B R).ψ r=r:=by
 simpa only [panel,posPart_of_nonneg (B.a_pos.trans h.1).le] using Tent.eventually h
lemma sharpens (B:FreqBox):Sharpens (panel B):=
 fun r h => tendsto_const_nhds.congr' ((panel_hits B r h).mono fun _ e => e.symm)
variable {K:Type} [Field K] [NumberField K]
lemma read_injective (M:ℕ) [NeZero M]:Function.Injective (readLetter K M):=
 Function.LeftInverse.injective (stamp_readLetter K M)
structure Frame (p:Nat.Primes) (K:Type) [Field K] where
 B:FreqBox
 τ:K →+* CPlus p
 m:ℕ
namespace Frame
variable (F:Frame p K) {M:ℕ}
def box (e:Axis):BoxShape p K where
 shell:=⟨e,F.B.a,F.B.a_pos⟩
 page:=default
 σ:=F.τ
 m:=F.m
abbrev pane (R:ℕ+):=panel F.B R
abbrev curve (L:ℝ) (R:ℕ+) (r:ℝ):=L*(F.pane R).ψ r
abbrev flag (e:Axis) (L:ℝ) (R:ℕ+):=
 Stain.branch fun q => F.curve L R (horizontal e q)
def Lit (L:ℝ) (R:ℕ+) (X:Reel Temp (CPlus p) (Letter K M)):Prop:=
 ∀ Q:Turn,BoxOp (F.box (Approx.turn Q north)) (readLetter K M)
  (turn Q X) 0 (F.flag (Approx.turn Q north) L R)
def collar:Collar p:=⟨F.B.a,F.B.a_pos⟩
def credit (L:ℝ) (R:ℕ+):ℝ:=
 -(F.m*L/2 * ∫ r,(F.pane R).ψ r ∂F.collar.radial)
def Ready (L:ℝ) (x:Loop (CPlus p) (Letter K M)):Prop:=
 ∀ R, ∃ X,F.Lit L R X∧x.reel R=X*coin (F.credit L R)
lemma turn_record (Q:Turn):
  turn Q (Reel.record 0 id:Reel Temp (CPlus p) D)=Reel.record 0 id:=by
 have:Space.map Q (0:Point)=0:=by
  change (Q 0).place=_
  rw [Q.map_zero]; rfl
 unfold turn
 rw [Reel.map_record]
 simp [this]; rfl
lemma ready_zero [NeZero M]:F.Ready (M:=M) 0 0:=by
 intro R
 refine ⟨Reel.record 0 id, ?_,by simp [credit]⟩
 intro Q
 rw [turn_record]
 unfold flag
 simp only [curve,zero_mul]
 exact BoxOp.record_zero (read_injective M)
abbrev wash:=Wash.basic F.τ
abbrev nib (k):=F.wash.chalk F.m k
variable (k:ℕ) (L:ℝ) (R:ℕ+)
def filterSet:Tests p (Letter K ((p:ℕ)^k)) ℝ where
 ι:=Idx K
 row:=washRow (F.nib k) k
 threshold _:=F.curve L R
abbrev peek (e:Axis):=
 ((F.filterSet k L R).reindex (horizontal (F.box e).shell.axis)).gaze (F.box e).page (F.box e).shell
lemma bubbly (h:0≤L):Bubbly (F.filterSet k L R):=
 fun _ => (Tent.profile R F.B.a_pos).mul h
omit [NumberField K] in
lemma curve_off (r) (h:r∉Set.Ioo F.B.a F.B.b):
  F.curve L R r=0:=by rw [curve,(F.pane R).off r h,mul_zero]
lemma fits (e:Axis):Fits (F.filterSet k L R) (F.box e).shell:=by
 intro i r h
 refine (F.curve_off L R r ?_).le
 intro g; apply h
 rw [abs_of_pos (F.B.a_pos.trans g.1)]
 exact ⟨g.1,g.2.trans (F.B.b_lt p)⟩
omit [NumberField K] in
lemma curve_range (pos:0≤L) (r):
  F.curve L R r∈Set.Icc 0 (L*F.B.b):=
 ⟨mul_nonneg pos ((F.pane R).nonneg _),mul_le_mul_of_nonneg_left
  ((Tent.bound R).trans (max_le le_rfl F.B.b_pos.le)) pos⟩
omit [NumberField K] in
lemma curve_continuous:Continuous (F.curve L R):=
 continuous_const.mul (F.pane R).continuous
abbrev decode (p:Nat.Primes) (k:ℕ) (x:Letter K M):=
 stamp K ((p:ℕ)^k) (readLetter K M x)
lemma peek_eq (e:Axis):
  F.peek k L R e =
   (washOne (F.nib k) k (fun q => F.curve L R (horizontal e q))).gaze (F.box e).page (F.box e).shell:=by
 unfold peek
 exact congrArg (fun T:Etch p (Letter K ((p:ℕ)^k)) => T.gaze (F.box e).page (F.box e).shell) rfl
lemma lit [NeZero M] (pos : 0 ≤ L) (dip : L * F.B.b ≤ maxDip p F.m k)
  {Y} (h:Calls (F.filterSet k L R) Y):
  F.Lit (M:=M) L R (Reel.record 0 id*Reel.pull (decode p k) Y):=by
 intro Q
 let e:=Approx.turn Q north
 let f:=fun q => F.curve L R (horizontal e q)
 have hc:Continuous f:=(F.curve_continuous L R).comp (by fun_prop)
 have hb (q):f q∈Set.Icc 0 (L*F.B.b):=F.curve_range L R pos _
 have eq:(F.peek k L R e).pull (stamp K _)=(F.box e).gaze id f:=by
  simp only [peek_eq]
  exact washOne_pull (Wash.chalk_basic F.τ F.m k) (fun q _ => (hb q).2.trans dip)
 have call:Detector (F.peek k L R e) (turn Q Y):=
  h Q _ _ (F.fits k L R e) rfl
 have stamp:=call.pull (stamp K _)
 rw [eq] at stamp
 have read:=stamp.pull (readLetter K M)
 rw [BoxShape.gaze_pull,Reel.pull_pull] at read
 rw [map_mul,turn_record,turn,← Reel.pull_map]
 exact BoxOp.branch (read_injective M) read
  (hc.lowerSemicontinuous.lowerSemicontinuousOn _) (fun q _ => hb q)
  ((integrable_const (L*F.B.b)).mono' hc.aestronglyMeasurable (.of_forall fun q =>
   (Real.norm_of_nonneg (hb q).1).le.trans (hb q).2))
abbrev view:=
 (lift (F.filterSet k L R)).gaze default (F.box north).shell
lemma detect {Y} (h:Calls (F.filterSet k L R) Y):
  Detector (F.view k L R) Y:=
 h.base _ (F.box north).shell (F.fits k L R north) rfl
variable (I:Type) [Fintype I]
abbrev tests:=wet (F.nib k) k I F.B (F.curve L R)
lemma dim (pos:0≤L):(F.tests k L R I).Dim:=by
 intro j r hr
 simp only [tests,wet,curve]
 have h:=stretch_pos p j.1
 apply div_nonpos_of_nonpos_of_nonneg _ h.le
 exact mul_nonpos_of_nonneg_of_nonpos pos ((Tent.le R).trans
  (max_le (mul_nonpos_of_nonneg_of_nonpos h.le hr) le_rfl))
lemma ribbon (pos:0≤L):(F.tests k L R I).Ribbon L:=by
 refine ⟨pos,?_,?_⟩
 · intro j
   simp only [tests,wet]
   exact ((F.curve_continuous L R).comp (continuous_const.mul continuous_id)).measurable.div_const _
 intro j r hr
 simp only [tests,wet,curve]
 have h:=stretch_pos p j.1
 rw [div_le_iff₀ h,mul_assoc,mul_comm r]
 exact mul_le_mul_of_nonneg_left ((F.pane R).le _ (mul_pos h (belt_pos p hr)).le) pos
lemma nice:(lift (F.tests k L R I)).Nice (first p):=
 wet_nice (F.curve_continuous L R) north
private lemma fold_aux (s:Shell p) (e:Axis) (a:s.a=F.B.a)
  (he:s.axis=e):
  ((F.tests k L R I).reindex (horizontal e)).gaze default (.std p e) =
   ⨅ i,(((F.filterSet k L R).reindex (horizontal e)).gaze default s).pull
    (fun u => u i):=by
 subst e
 exact (wet_gaze a (F.curve_off L R)).trans washTests_gaze
lemma fold:
  inked (F.tests k L R I) = ⨅ i,(F.view k L R).pull (fun u => u i):=
 F.fold_aux k L R I _ _ rfl rfl
abbrev tile (t):=(F.wash.stencil F.B F.m k I).layer t
lemma stabilizes (s t:ℝ):
  Tests.Stabilizes atTop (fun R => F.tests k (s*t) R I) ((F.tile k I t).tests s):=
 F.wash.wet_stabilizes F.B F.m k I (F.curve_off _) fun r hr =>
  (panel_hits F.B r hr).mono fun _ => congrArg _
lemma screen (pos:0≤L):
  ∃ Y,Close Y∧Detector (inked (F.tests k L R I)) Y:=by
 obtain ⟨_,c,h⟩:=(F.bubbly k L R pos).exists_detect
 rw [fold]
 exact ⟨_,Close.prod fun _ _ => c.pull _,
  Detector.prod_univ fun _ => (F.detect k L R h).pull _⟩
lemma page_loop {s t : ℝ} (pos : 0 ≤ s*t) :
  ∃ y,Portrays y s (F.tile k I t) ∧
   ∀ R,Tint (inked (F.tests k (s*t) R I)) (y.reel R):=by
 choose Y c h using fun R => F.screen k _ R I pos
 refine ⟨tack Y c (fun R => -(F.tests k (s*t) R I).bill/2), ?_,
  fun R => ⟨_,_,rfl,(h R).add_record _⟩⟩
 exact ⟨_,s*t,fun R => ⟨F.ribbon k _ R I pos,F.dim k _ R I pos,F.nice k _ R I,
  _,rfl,h R⟩,F.stabilizes k I s t⟩
variable [NeZero M]
abbrev readPage (p:Nat.Primes) (k:ℕ) (x:Letters K I M):=
 fun i => decode p k (x i)
lemma box_loop (pos : 0 ≤ L) (dip : L * F.B.b ≤ maxDip p F.m k) :
  ∃ x,F.Ready (M:=M) L x ∧
   ∀ R,Tint ((F.view k L R).pull (decode p k)) (x.reel R):=by
 choose Y c h using fun R => (F.bubbly k L R pos).exists_detect
 exact ⟨tack _ (fun R => (c R).pull (decode p k)) (F.credit L),
  fun R => ⟨_,F.lit k L R pos dip (h R),rfl⟩,
  fun R => ⟨_,_,rfl,((F.detect k L R (h R)).pull _).add_record _⟩⟩
lemma duet {s t : ℝ} (pos : 0 ≤ s*t) (dip : s*t * F.B.b ≤ maxDip p F.m k) :
  ∃ x,F.Ready (M:=M) (s*t) x ∧
   ∃ y,Portrays y s (F.tile k I t) ∧
    ((Loop.pi (fun _:I => x)).Act → y.Act →
     Link (Loop.pi (fun _ => x)) y (readPage I p k)):=by
 obtain ⟨x,a,hx⟩:=F.box_loop (M:=M) k _ pos dip
 obtain ⟨y,b,hy⟩:=F.page_loop k I pos
 refine ⟨x,a,y,b,fun u v => tint_link u v _ fun R => ⟨_,?_,hy R⟩⟩
 rw [fold,Gaze.iInf_pull,Loop.reel_pi]
 exact (hx R).copy I
end Frame
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology MeasureTheory Approx Model P2
namespace Frame
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
 (F:Frame p K) {M:ℕ} [NeZero M]
open NumberField
lemma cube (x:Letter K M):
  InCube (RingOfIntegers.basis K) M (readLetter K M x):=by
 intro i
 change coef K (readLetter K M x) i∈_
 rw [coef_readLetter]
 exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
lemma size:
  Real.log (Nat.card (Letter K M))=Module.finrank ℚ K * Real.log M:=by
 rw [Letter,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,card_idx,
  Nat.cast_pow,Real.log_pow]
def Deep (M:ℕ):=p.val^F.m∣M
variable {X Y:Reel Temp (CPlus p) (Letter K M)} {a b:ℝ} {R:ℕ+}
lemma price (d:F.Deep M) {u x}
  (h:BoxOp (F.box north) (readLetter K M) X u x):
  Price X ((F.box north).area M x):=by
 intro _ l
 rw [← Zoom.play_id_zero]
 exact ⟨h.good_alone l 0,h.price_alone l 0 ⟨NeZero.pos _,d⟩ cube size⟩
omit [NeZero M] in
lemma as_is (h:F.Lit a R X):
  BoxOp (F.box north) (readLetter K M) X 0 (F.flag north a R):=by
 specialize h (.refl ..)
 change BoxOp _ _ (Reel.map (fun _ => Space.map id) X) _ _ at h
 rwa [show (Space.map id:Point → Point)=id from funext Space.map_id,Reel.map_id] at h
lemma price_pair (d:F.Deep M) (ha:F.Lit a R X) (hb:F.Lit b R Y) (H:ℝ):
  Price (X*Reel.shift (fun _ => H•(east:Base)) Y)
   (∫ q,Collar.peak ((F.box north).γ M) F.m a b (F.pane R).ψ H
    (horizontal north q) (horizontal east q) ∂F.collar.shell north):=by
 refine (F.price d ((F.as_is ha).mul ((F.as_is hb).shift _))).congr ?_
 refine integral_congr_ae (.of_forall fun q => ?_)
 simp [flag,Collar.peak,max_comm (0:ℝ)]
 rfl
omit [NumberField K] in
lemma pulse (R):Collar.Pulse (F.pane R).ψ:=Tent.pulse _
omit [NumberField K] in
lemma limit:
  Tendsto (fun R => F.collar.square (F.pane R).ψ) atTop (𝓝 F.B.len):=by
 rw [← F.B.band_len]
 refine F.collar.square_limit F.pulse F.B.asBand ?_ (fun R => (F.pane R).off) (sharpens _)
 intro r hr
 rw [Collar.strip,Set.mem_ofPred_eq,abs_of_pos (F.B.a_pos.trans hr.1)]
 exact ⟨hr.1,hr.2.trans (F.B.b_lt p)⟩
lemma earn (d:F.Deep M) {x y:Loop (CPlus p) (Letter K M)}
  (hx:F.Ready a x) (hy:F.Ready b y):
  x.Earn y (F.m*(a-b)^2*F.B.len):=by
 have sz:Real.log (Nat.card (Letter K M)) =
   ((F.box north).γ M+F.m)*Real.log p:=by
  rw [size,← div_mul_cancel₀ (_*Real.log M) (Model.log_pos p).ne',
   ← (F.box north).gamma_add]
  rfl
 refine ⟨_,F.limit.const_mul _,fun R => ?_⟩
 rw [sz]
 refine ⟨_, ?_,F.collar.ray_expands _ F.m a b north_east (F.pulse R)⟩
 intro H _
 obtain ⟨_,xa,ex⟩:=hx R
 obtain ⟨_,yb,ey⟩:=hy R
 rw [Loop.meet,ex,ey]
 exact ((F.price_pair d xa yb H).coin_pair _ _).congr (by unfold credit; ring)
end Frame
open Sync H2
open P2.Count (Scale)
variable {σ:Scale} {F:Level} {S:Finset (FPlace F)}
namespace BandTune
variable (r:Request σ F) (M:Radix σ) (v:FPlace F)
abbrev frame (n:ℕ):Frame v.p r.s.K:=
 ⟨r.B,r.s.branch v,rounds σ r.B.h n⟩
abbrev read (t:ℝ) (n:ℕ):r.reel M n → r.pad v t n:=
 Frame.readPage (r.c n) v.p (rounds σ (r.margin v t) n)
abbrev One (n:ℕ):=
 Loop (CPlus v.p) (Model.Letter r.s.K (M n))
abbrev copy (n) (x:One r M v n):Loop (CPlus v.p) (r.reel M n):=
 Loop.pi fun _ => x
def Partner (t:ℝ) (n:ℕ) (x:One r M v n):Prop:=
 ∃ y,Portrays y (σ.k n) ((r.mask v t).val n) ∧
  ((copy r M v n x).Act → y.Act → Link (copy r M v n x) y (read r M v t n))
lemma acquire {t:ℝ} (ht:0<t) (n:ℕ):
  ∃ x,(frame r v n).Ready (σ.k n*t) x∧Partner r M v t n x:=
 (frame r v n).duet _ _ (mul_pos (kpos ..) ht).le (Wash.dip_le _ le_rfl n)
def solo (t:ℝ) (n):One r M v n:=
 if h:0<t then (acquire r M v h n).choose else 0
lemma zero (n):solo r M v 0 n=0:=by simp [solo]
lemma partner {t:ℝ} (ht:0<t) (n):Partner r M v t n (solo r M v t n):=by
 rw [solo,dite_eq_left ht]
 exact (acquire r M v ht n).choose_spec.2
lemma ready {t:ℝ} (ht:0≤t) (n):
  (frame r v n).Ready (σ.k n*t) (solo r M v t n):=by
 rcases ht.eq_or_lt with rfl | ht
 · rw [zero,mul_zero]; exact Frame.ready_zero _
 rw [solo,dite_eq_left ht]
 exact (acquire r M v ht n).choose_spec.1
def tune (t:ℝ):Leaves v.p (r.reel M):=
 fun n => copy r M v n (solo r M v t n)
def pace (n:ℕ):ℝ:=
 Nat.card (r.c n)*(rounds σ r.B.h n*(σ.k n:ℝ)^2*r.B.len)
lemma phrase (n) (d:(frame r v n).Deep (M n)):
  Loop.Phrase (fun t => tune r M v t n) (pace r n):=by
 refine Loop.Phrase.copy (x:=fun t => solo r M v t n)
  (g:=rounds σ r.B.h n*(σ.k n:ℝ)^2*r.B.len) ⟨zero ..,?_⟩ (r.c n)
 intro t u ht hu
 rw [mul_right_comm _ r.B.len,mul_assoc _ ((σ.k n:ℝ)^2),← mul_pow,mul_sub]
 exact (frame r v n).earn d (ready r M v ht n) (ready r M v hu n)
lemma limit:
  Tendsto (fun n => power σ n (pace r n)) σ.f (𝓝 r.rank):=by
 apply (r.c.tendsto.mul ((rounds_tendsto σ r.B.pos.le).mul_const r.B.len)).congr
 intro n
 have kn:=kpos σ n
 have sn:=σ.s_pos n
 rw [pace,power,Nat.card_eq_fintype_card,Count.Index.card]
 field_simp
def score (S:Finset (FPlace F)):Score S (tag (r.reel M)):=
 fun v t => edition (tune r M v.val t)
variable {r M} (d:DeepBox S r.B M)
lemma song (d:DeepBox S r.B M):Song (score r M S) r.rank:=
 ⟨pace r,fun v => edition_melody fun n => phrase r M v.val n (d v n),limit r⟩
include d in
lemma sends_zero (v:S) (z:Site v.val) {t} (ht:0≤t):
  (assignment σ F).emits (trail (score r M S) v z t)
   (fun _ => id) (trail (anchors S _) v z 0):=by
 rw [anchor_zero]
 exact control_zero_play σ z
  (Edition.act z ((phrase r M v.val _ (d v _)).act ht)) (fun _ => Equiv.addRight)
include d in
lemma sends_digit (v:S) (z:Site v.val) {t} (ht:0<t):
  (assignment σ F).emits (trail (score r M S) v z t)
   (r.readTag v.val M t) (page v z (r.mask v.val t)):=by
 choose y hy g using partner r M v.val ht
 have ya:=Portrays.act ((r.mask v.val t).dies z.n) (kpos σ _) (hy z.n)
 rw [page_eq v z _ y (hy z.n)]
 have a:=(phrase r M v.val z.n (d v _)).act ht.le
 exact Edition.emit z a (f:=read r M v.val t) ya (g z.n a ya)
private lemma amplify {p:Nat.Primes} {D E I J:Type} [Fintype I] [Fintype J]
  (e:E ≃ (I → D)) {x:Loop (CPlus p) D} {Y} {a:ℝ} {R}
  (h:x.reel R=Y*coin a) (t):
  ∃ c,(Loop.pi fun _:J => (Loop.pi fun _ => x).pull e).reel R t =
   (∏ j, ∏ i,Factor.pull (fun u => e (u j) i) (Y t))*Factor.cash c:=by
 simp only [Loop.reel_pi,Loop.reel_pull,h,map_mul,pull_coin,map_prod,
  Reel.pull_pull,Finset.prod_mul_distrib,Finset.prod_const,← coin_nsmul]
 simp only [Pi.mul_apply,Finset.prod_apply]
 exact ⟨_,rfl⟩
private lemma lit_band (r:Request σ F) (M:Radix σ) (v:FPlace F)
  (i:Shot) (t:ℝ) (Y:Reel Temp (CPlus v.p) (Model.Letter r.s.K (M i.n)))
  (h:(frame r v i.n).Lit (σ.k i.n*t) i.R Y):
  TrailsBand r.s (rounds σ r.B.h i.n) (panel r.B i.R) (σ.k i.n*t) v Y:=h

private lemma tape_row (r:Request σ F) (M:Radix σ) (S:Finset (FPlace F))
  (i:Shot) (t:ℝ) (ht:0<t) (v:S):
  ∃ Y:Reel Temp (CPlus v.val.p) (Model.Letter r.s.K (M i.n)),
   TrailsBand r.s (rounds σ r.B.h i.n) (panel r.B i.R) (σ.k i.n*t) v.val Y ∧
   ∀ u, ∃ a,wagon (score r M S) t v ⟨i,u⟩ =
    (∏ j:Fin i.N, ∏ k:r.c i.n,Factor.pull
     (fun x => (enc (r.reel M) i.n).symm.toEquiv (x j) k) (Y u))*Factor.cash a:=by
 obtain ⟨Y,h,g⟩:=ready r M v.val ht.le i.n i.R
 refine ⟨Y,lit_band r M v.val i t Y h,fun u => ?_⟩
 simp only [wagon,score,amp,edition,tune,copy]
 exact amplify (J:=Fin i.N) (I:=r.c i.n) (x:=solo r M v.val t i.n) (enc (r.reel M) i.n).symm.toEquiv g u

lemma tape (r:Request σ F) (M:Radix σ) (S:Finset (FPlace F)):
  BoxTape r.s r.c (panel r.B) M (wagon (score r M S)):=by
 intro i
 let e:tag (r.reel M) i.n ≃ (_ → _):=(enc (r.reel M) i.n).symm.toEquiv
 exact ⟨fun _ => Equiv.piCongrRight (fun _ => e),tape_row r M S i⟩
include d in
lemma gen (ne:S.Nonempty) {t} (h:Covers t):
  Gen (trail (score r M S)) (r.price t M.width):=
 h ne (song d).fit (sharpens _) d (tape r M S) r.generators
end BandTune
def widen (M N:Radix σ):Radix σ where
 val n:=M n*N n
 pos n:=Nat.mul_pos (M.pos n) (N.pos n)
 width:=M.width+N.width
 tendsto:=(M.tendsto.add N.tendsto).congr fun _ => by
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _))
   (Nat.cast_ne_zero.mpr (NeZero.ne _)),add_div]
lemma depth (σ:Scale) (B:FreqBox) (w:ℝ) (S:Finset (FPlace F)):
  ∃ M:Radix σ,w≤M.width∧DeepBox S B M:=by
 classical
 induction S using Finset.induction_on with
 | empty =>
   exact ⟨.standard σ w,le_posPart _,fun v => False.elim (Finset.notMem_empty _ v.property)⟩
 | insert v S _ ih =>
   obtain ⟨M,h,d⟩:=ih
   let N:=pRadix σ v.p B.h
   refine ⟨widen M N,h.trans (le_add_of_nonneg_right N.nonneg),?_⟩
   rintro ⟨u,hu⟩ n
   rcases Finset.mem_insert.mp hu with rfl|hu
   · exact dvd_mul_left (N n) (M n)
   · exact dvd_mul_of_dvd_left (d ⟨_,hu⟩ n) _
lemma assemble:
  ∃ t:Tariff, ∀ (σ:Scale) (F:Level) (S:Finset (FPlace F)),
   S.Nonempty → Nonempty (Portfolio t σ F S):=by
 obtain ⟨t,h⟩:=exists_covers
 refine ⟨t,fun σ F S ne => ⟨{
  anchor:=fun A => trail (anchors S A)
  coil:=fun _ z => chorus_coil σ z σ
  anchor_law:=fun A => (anchor_song S A).law
  anchor_gen:=anchor_gen S
  page:=fun v z _ f => page v z f
  page_vol:=fun v z _ f => page_vol v z f
  page_dist:=fun v _ f => page_dist v f
  page_full:=fun v z _ d => page_full v z d
  page_emit:=fun v z _ _ f => page_emit v z f
  box := ?_
 }⟩⟩
 intro r w
 obtain ⟨M,wM,d⟩:=depth σ r.B w S
 exact ⟨M,wM,trail (BandTune.score r M S),
  (BandTune.song d).law,BandTune.gen d ne h,
  fun v z _ hp => ⟨BandTune.sends_zero d v z hp.le,BandTune.sends_digit d v z hp⟩⟩
end CurveBSD.BSD.H.Loops
end
namespace CurveBSD.BSD.H.Loops
open P2 P2.Count Model
lemma exists_portfolio:
  ∃ t:Tariff, ∀ (σ:Scale) (F:Level) (S:Finset (FPlace F)),
   S.Nonempty → Nonempty (Portfolio t σ F S):=by
 exact assemble
end CurveBSD.BSD.H.Loops
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory
namespace BSD.P7.Rank
open SharedCat P2 H
variable {A:Arith} {X:A.C}
section
variable [Bundle X]
private lemma cost_layer {S M T:Subobject X} (tm:T≤M) (ms:M≤S)
  (sat:Saturated T) (d:Depth A) (paid:d.onSub S≤M)
  {b:ℝ} (col:dgap S M=b*P2.H.mass (T.grade S)) (w:ℝ) (bd:b≤d.cost):
  H0 (T.grade M) w ≤
   H0 (T.grade S) 0+(w-b)⁺ * P2.H.mass (T.grade S)+(d.cost-b)*P2.H.mass (T.grade S):=by
 let f:=Subobject.gradeOfLE (d.onSub_le T) paid
 have ts:=tm.trans ms
 have ts':=d.onSub_mono ts
 have:Mono f:=by
  apply (Subobject.mono_gradeOfLE_iff ..).mpr
  rw [d.onSub_of_saturated _ sat]
  exact inf_le_inf (d.onSub_le_down _) le_rfl
 have:IsIso (A.η.map f):=by
  apply isIso_of_mono_of_len_le
  change P2.H.mass (T.grade M) ≤ P2.H.mass ((d.onSub T).grade _)
  rw [mass_grade tm,mass_grade ts',Depth.mass_onSub,Depth.mass_onSub,
   ← size_liftCut M, ← size_liftCut S]
  exact sub_le_sub_right (size_mono (liftCut_mono ms)) _
 have gain : P2.H.deg (T.grade M) - P2.H.deg ((d.onSub T).grade (d.onSub S)) =
   (d.cost-b)*P2.H.mass (T.grade S):=by
  rw [dgap_of_le ms,mass_grade ts] at col
  rw [deg_grade tm,deg_grade ts',Depth.subdeg_onSub,Depth.subdeg_onSub,mass_grade ts]
  linarith only [col]
 apply (H0_le_add_deg_sub f w).trans
 rw [gain,d.H0_onSub_grade ts]
 have cmp:w-d.cost≤(w-b)⁺ := (sub_le_sub_left bd w).trans (le_posPart _)
 exact add_le_add ((monotone_H0 _ cmp).trans (by
  linarith only [H0_sub_H0_le (T.grade S) (posPart_nonneg (w-b))])) le_rfl
private lemma tiny (f:ℝ → ℝ) (D:ℝ)
  (h : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → f s - f t ≤ D * (t-s)^2) :
  f 0≤f 1:=by
 have g (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (st : s < t) (ht : t ≤ 1) :
   (2:ℝ)^n*(f s-f t)≤D*(t-s)^2:=by
  induction n generalizing s t with
  | zero => simpa using h s t hs st ht
  | succ n ih =>
    have a:s<(s+t)/2:=by linarith
    have b:(s+t)/2<t:=by linarith
    rw [pow_succ]
    linarith only [ih hs a (b.le.trans ht),ih (hs.trans a.le) b ht]
 by_contra! k
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (D/(f 0-f 1)) (by norm_num:(1:ℝ)<2)
 apply ((div_lt_iff₀ (sub_pos.mpr k)).mp hn).not_ge
 simpa using g n le_rfl zero_lt_one le_rfl
lemma slicing (L:Subobject X) (K:ℝ → Subobject X)
  (p:ℝ → ℝ) (w μ b D:ℝ) (nn:0≤D) (k0:K 0=⊤) (k1:K 1≤L)
  (anti : ∀ s t, 0 ≤ s → s ≤ t → K t ≤ K s)
  (step : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
   Saturated (K t) ∧
   P2.H.mass ((K t).grade (K s))=(t-s)*μ ∧
   H0 ((K t).grade (K s)) 0≤p t-p s ∧
   dgap (K s) (K t⊔(K s⊓L))=b*((t-s)*μ) ∧
   ∃ d:Depth A,d.cost=b+(t-s)*D∧d.onSub (K s)≤K t⊔(K s⊓L)):
  H0 (L:A.C) w-H0 (K 1:A.C) w≤(p 1-p 0)+(w-b)⁺ * μ:=by
 have h:H0 (L:A.C) w-H0 (K 1:A.C) w≤H0 ((K 1).grade L) w:=
  sub_le_iff_le_add'.mpr (H0_shortExact (Subobject.gradeSC_shortExact k1) w)
 apply h.trans
 let f s:=H0 ((K 1).grade (K s⊓L)) w+p s+s*((w-b)⁺ * μ)
 suffices f 0≤f 1 by
  have endpt:H0 ((K 1).grade (K 1)) w≤0:=
   H0_grade_le le_rfl (fun R a b ↦ by rw [b.antisymm a,sub_self])
  dsimp [f] at this
  rw [k0,top_inf_eq,inf_eq_left.mpr k1] at this
  linarith only [this,endpt]
 apply tiny f (D*μ)
 intro s t hs st ht
 have ts:=anti s t hs st.le
 have layer:=H0_grade_add (le_inf (anti t 1 (hs.trans st.le) ht) k1)
  (inf_le_inf ts le_rfl) w
 have transport:=H0_iso
  (Subobject.gradeInfIso (K t) (K s⊓L) ≪≫ Subobject.gradeSupIso _ _) w
 rw [← inf_assoc,inf_eq_left.mpr ts] at transport
 rw [transport] at layer
 obtain ⟨sat,m,pot,gap,d,c,paid⟩:=step s t hs st ht
 rw [← m] at gap
 have bd:b≤d.cost:=c ▸ le_add_of_nonneg_right
  (mul_nonneg (sub_nonneg.mpr st.le) nn)
 have price:=cost_layer le_sup_left (sup_le ts inf_le_left) sat d paid gap w bd
 rw [c,m] at price
 dsimp [f]
 linarith only [layer,price,pot]
end
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
def K (w:ℝ) (p:Profile):Subobject (T.obj w):=
 sat (T.kernel w p)
variable {F:Level} {p q:Profile}
lemma ratK (h:p.Regular F) (w:ℝ):Rational (T.kernel w p):=
 T.rational_kernel h.nonneg h.compact h.bv
lemma liftK (h:p.Regular F) (w:ℝ):
  liftCut (K T w p)=T.kernel w p:=(ratK T h w).liftCut_sat
lemma Kmono (hp:p.Regular F) (hq:q.Regular F) (le:p≤q) (w:ℝ):
  K T w q≤K T w p:=
 (ratK T hq w).sat_mono (ratK T hp w) (T.kernel_antitone w hp.nonneg le)
lemma massK (h:p.Regular F) {w:ℝ} (hw:p.mu≤w):
  P2.H.mass (K T w p:A.C)=w-p.mu:=by
 rw [← size_liftCut,liftK T h,Tape.size_kernel _ _ h.nonneg,
  posPart_eq_self.mpr (sub_nonneg.mpr hw)]
lemma χK (h:p.Regular F) {w:ℝ} (hw:p.mu<w) (b:ℝ):
  subchi (K T w p) b=(b-p.nu)*(w-p.mu)-p.energy:=by
 rw [K,(ratK T h w).subchi_sat,cutChi,Tape.size_kernel _ _ h.nonneg,
  posPart_eq_self.mpr (sub_nonneg.mpr hw.le)]
 linarith only [T.cutDeg_kernel h.nonneg h.compact h.bv hw]
lemma diagK (h:p.Regular F) (w b:ℝ):
  H0 (K T w p:A.C) b=size (T.diag b w p):=by
 rw [K,(ratK T h w).H0_sat,T.size_diag b w h.nonneg]
private lemma grade_widen (hp:p.Regular F) (hq:q.Regular F) {w v:ℝ} (h:w≤v):
  H0 ((K T w p).grade (K T w q)) 0≤H0 ((K T v p).grade (K T v q)) 0:=by
 let f:=T.radix ⟨2,Nat.prime_two⟩ w v
 have e {p:Profile} (hp:p.Regular F):(K T v p).pull f=K T w p:=by
  rw [K, ← (ratK T hp v).sat_pull]
  simp only [f,K]
  erw [T.pull_radix_kernel ⟨2,Nat.prime_two⟩ h hp.nonneg]
 let g:=Subobject.gradeMap f (Subobject.push_le_iff_le_pull.mpr (e hp).ge)
  (Subobject.push_le_iff_le_pull.mpr (e hq).ge)
 have:Mono g:=(Subobject.mono_gradeMap_iff ..).mpr (by rw [e hp]; exact inf_le_right)
 exact H0_le_of_mono g _
lemma mass_layer (hp:p.Regular F) (m:p.mu≤1)
  {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1) :
  P2.H.mass ((K T 1 (t•p)).grade (K T 1 (s•p)))=(t-s)*p.mu:=by
 have nt:=hs.trans st
 have r {x} (hx:x≤(1:ℝ)):(x•p).mu≤1:=by
  rw [Profile.mu_smul]; exact le_trans (mul_le_of_le_one_left (Profile.mu_nonneg hp.nonneg) hx) m
 rw [mass_grade (Kmono T (hp.smul hs) (hp.smul nt)
  (smul_le_smul_of_nonneg_right st hp.nonneg) _),
  massK T (hp.smul hs) (r (st.trans ht)),massK T (hp.smul nt) (r ht)]
 simp only [Profile.mu_smul]; ring
def Cheap (C:ℝ):Prop:=
 1≤C ∧ ∃ q:Profile,0≤q∧(∀ x:TimeAxis, |x.t| ≤ 1/2 → q x=1) ∧
  q.mu≤C∧q.nu≤C ∧
  ∀ (r w:ℝ),0≤r → (r•q).mu<w →
   Rational (T.kernel w (r•q))∧H1 (K T w (r•q):A.C) (r•q).nu=0
lemma potential {C a:ℝ} (cheap:Cheap T C) (ha:0≤a)
  (hp:p.Regular F) (m:p.mu≤1)
  (flat : ∀ x,p x≠0 → |x.t| ≤ 1/2∧p x=a):
  ∃ φ:ℝ → ℝ,
   φ 1-φ 0≤p.energy+(2+C*a)*p.nu+(C*a)*p.mu ∧
   ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
    H0 ((K T 1 (t•p)).grade (K T 1 (s•p))) 0≤φ t-φ s:=by
 obtain ⟨-, q,nq,one,mq,vq,ctl⟩:=cheap
 let w:=2+a*q.mu
 let b:=a*q.nu
 have uq:=Profile.mu_nonneg nq
 have νq:=Profile.nu_nonneg nq
 have wide:1<w:=by dsimp [w]; linarith only [mul_nonneg ha uq]
 refine ⟨fun t ↦ -subchi (K T w (t•p)) b, ?_, ?_⟩
 · have z:(0:Profile).mu<w:=by simpa using zero_lt_one.trans wide
   dsimp only
   rw [one_smul,zero_smul,χK T hp (m.trans_lt wide),χK T (Profile.Regular.zero (F:=F)) z]
   simp only [Profile.mu_zero,Profile.nu_zero,Profile.energy_zero,w,b]
   have ν:=Profile.nu_nonneg hp.nonneg
   have μ:=Profile.mu_nonneg hp.nonneg
   linarith only [mul_nonneg μ ν,mul_nonneg (mul_nonneg ha μ) (sub_nonneg.mpr vq),
    mul_nonneg (mul_nonneg ha ν) (sub_nonneg.mpr mq)]
 intro s t hs st ht
 have rs:=hp.smul hs
 have rt:=hp.smul (hs.trans st.le)
 have le:=Kmono T rs rt (smul_le_smul_of_nonneg_right st.le hp.nonneg) w
 let r:=(s*a)•q
 have sa:=mul_nonneg hs ha
 have la:s*a≤a:=mul_le_of_le_one_left ha (st.le.trans ht)
 have nr:0≤r:=smul_nonneg sa nq
 have rn:r.nu≤b:=by rw [Profile.nu_smul]; exact mul_le_mul_of_nonneg_right la νq
 obtain ⟨rat,van⟩:=ctl (s*a) w sa (by
  rw [Profile.mu_smul]; dsimp [w]; linarith only [mul_le_mul_of_nonneg_right la uq])
 have kw:(t•p⊔r).mu≤w:=by
  have le':p≤a•q:=fun x ↦ by
   by_cases hx:p x=0
   · rw [hx]; exact smul_nonneg ha nq x
   · obtain ⟨i,j⟩:=flat x hx
     simp [j,one x i]
  have tp:t•p≤p:=by simpa using smul_le_smul_of_nonneg_right ht hp.nonneg
  apply (Profile.mu_mono (sup_le (tp.trans le')
   (smul_le_smul_of_nonneg_right la nq))).trans
  rw [Profile.mu_smul]; dsimp [w]; linarith
 have flat_eq:(t•p)⊓r=s•p:=by
  apply Profile.ext; intro x
  by_cases hx:p x=0
  · simp [hx]; exact nr x
  · obtain ⟨i,j⟩:=flat x hx
    simp [j,r,one x i,mul_le_mul_of_nonneg_right st.le ha]
 have one_way:K T w r≤K T w (s•p):=
  rat.sat_mono (ratK T rs w)
   (T.kernel_antitone w rs.nonneg (flat_eq.ge.trans inf_le_right))
 have gen:liftCut (K T w (s•p))≤liftCut (K T w (t•p))⊔liftCut (K T w r):=by
  rw [liftK T rs,liftK T rt,K,rat.liftCut_sat,
   ← T.kernel_inf rt.nonneg nr kw,flat_eq]
 apply (grade_widen T rt rs wide.le).trans
 apply (monotone_H0 _ (Profile.nu_nonneg nr)).trans
 rw [neg_sub_neg, ← chi_grade le]
 have h:=H1_grade_le_sub le one_way gen r.nu
 rw [van,H1] at h
 apply (sub_nonpos.mp h).trans
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right rn (mass_nonneg _))
end BSD.P7.Rank
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P7.Rank
open SharedCat P2 H
variable {A:Arith} [Shifts A] {F:Level}
 {X:A.C}
variable {d e:Depth A} {u v:ℝ}
def Sparse (d:Depth A):Prop:=
 ∀ᶠ p in cofinite, ∀ t,d.Coprm (A.shiftP p t)
lemma Sparse.zero:Sparse (0:Depth A):=by simp [Sparse]
lemma Sparse.add (h:Sparse d) (k:Sparse e):Sparse (d+e):=by
 filter_upwards [h,k] with _ hd he t using (hd t).add_left (he t)
lemma Sparse.sum {ι:Type*} {s:Finset ι} {f:ι → Depth A}
  (h : ∀ i∈s,Sparse (f i)):Sparse (s.sum f):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact .zero
 | insert i s hi ih =>
   rw [Finset.sum_insert hi]
   simp only [Finset.forall_mem_insert] at h
   exact h.1.add (ih h.2)
lemma Sparse.shiftAt (v:Place F) (s:ℝ):Sparse (A.shiftAt F v s):=by
 have:Function.Injective (fun p:Nat.Primes ↦ Place.finite (ratPlace p)):=
  fun _ _ e ↦ Place.finite.inj e
 filter_upwards [this.tendsto_cofinite.eventually (show ∀ᶠ x in cofinite,x≠(v.below ℚ) by simp)] with p ne t
 exact (A.shiftBase_coprm ne.symm s t).of_le_left (A.shiftAt_le_shiftBase ..)
def Safe (u:ℝ) (d:Depth A) (p:ℝ×Pole):Prop:=
 p.2.Drop u p.1∧d.Coprm (A.depth p.2)
def run (u:ℝ) (d:Depth A):Filter (ℝ×Pole):=
 comap Prod.fst atTop⊓𝓟 {p | Safe u d p}
private lemma grows:Tendsto Prod.fst (run u d) atTop:=map_le_iff_le_comap.mpr inf_le_left
private lemma safe : ∀ᶠ p in run u d,Safe u d p:=
 le_principal_iff.mp inf_le_right
private lemma narrow (h:d≤e):run u e≤run u d:=
 inf_le_inf_left _ (principal_mono.mpr fun _ he ↦ ⟨he.1,he.2.of_le_left h⟩)
lemma run_radix (p:Nat.Primes) (h : ∀ t,d.Coprm (A.shiftP p t)):
  Tendsto (fun v ↦ (v,(v-u)•Pole.atBase (.finite p))) atTop (run u d):=by
 rw [run,tendsto_inf,tendsto_comap_iff,tendsto_principal]
 refine ⟨tendsto_id,(eventually_ge_atTop u).mono fun v hv ↦ ⟨Pole.radix_drop p hv, ?_⟩⟩
 rw [A.depth_base _ (sub_nonneg.mpr hv)]
 exact h _
private lemma Sparse.nb (u:ℝ) (h:Sparse d):(run u d).NeBot:=by
 obtain ⟨p,hp⟩:=h.exists
 exact (run_radix p hp).neBot
variable (T:Tape A)
def back (u:ℝ) (K : ∀ v,Cut (T.obj v ⊗ X)) (p:ℝ×Pole):Cut (T.obj u ⊗ X):=
 pullCut (T.incl u p.1 p.2 ▷ X) (K p.1)
def Boat (d:Depth A) (K : ∀ v,Cut (T.obj v ⊗ X)) (L:Subobject X):Prop:=
 Sparse d∧d.down X≤L ∧
 ∃ (Y:A.C),Neutral Y ∧ ∃ (f:Y ⟶ X) (D:Subobject Y) (R : ∀ v,Cut (T.obj v ⊗ Y)),
  D.push f=L∧(∀ v,T.Weave v D (R v)) ∧ ∀ v,pushCut (T.obj v ◁ f) (R v)=K v
def Ferry (W:Cut (T.obj u ⊗ X)) (L:Subobject X):Prop:=
 ∃ d K,Boat T d K L∧Tendsto (back T u K) (run u d) (𝓝 W)
variable {T} [H.Good A] [T.Good]
section
variable [Neutral X] {W W':Cut (T.obj u ⊗ X)} {L L':Subobject X}
lemma Ferry.top:Ferry T (⊤:Cut (T.obj u ⊗ X)) ⊤:=by
 refine ⟨0,fun _ ↦ ⊤,⟨.zero,le_top,X,inferInstance,𝟙 X,⊤,fun _ ↦ ⊤,by simp,
  fun v ↦ ?_,by simp⟩,by unfold back; simp [tendsto_const_nhds]⟩
 let F:Level:=Classical.ofNonempty
 have h:=(T.core_top F).weave (rational_top X) v
 simpa [T.Γ_of_clear (clear_top X),cylR] using h
private lemma fiber {C:Type*} [Category* C] [Abelian C] {X Y Z W:C}
  {t:W ⟶ X} {l:W ⟶ Y} {r:X ⟶ Z} {b:Y ⟶ Z}
  (pb:IsPullback t l r b) (D:Subobject X) (D':Subobject Y):
  (D.pull t⊓D'.pull l).push (l ≫ b)=D.push r⊓D'.push b:=by
 rw [Subobject.push_comp,Subobject.push_inf_pull,Subobject.push_pull_of_isPullback pb,
  inf_comm,Subobject.push_inf_pull,inf_comm]
lemma Ferry.inf (h:Ferry T W L) (h':Ferry T W' L'):
  Ferry T (W⊓W') (L⊓L'):=by
 obtain ⟨d,K,⟨s,ann,Y,_,f,D,R,rfl,h,k⟩,lim⟩:=h
 obtain ⟨d',K',⟨s',ann',Y',_,f',D',R',rfl,h',k'⟩,lim'⟩:=h'
 have pb:=IsPullback.of_hasPullback f f'
 have n:=H.neutral_pullback f f'
 have l:d≤d+d':=by simp
 have l':d'≤d+d':=by simp
 refine ⟨d+d',fun v ↦ K v⊓K' v,⟨s.add s',le_inf ((Depth.down_mono l _).trans ann)
  ((Depth.down_mono l' _).trans ann'),pullback f f',n,_,_,_,fiber pb D D',
  fun v ↦ ((h v).pull _).inf ((h' v).pull _),fun v ↦ ?_⟩, ?_⟩
 · dsimp only
   rw [← k, ← k']
   unfold pushCut pullCut
   rw [whiskerLeft_comp,Functor.map_comp]
   exact fiber ((pb.map (tensorLeft (T.obj v))).map A.η) _ _
 · refine ((lim.mono_left (narrow l)).inf_nhds (lim'.mono_left (narrow l'))).congr (fun p ↦ ?_)
   rw [back,back, ← pullCut_inf]
   rfl
end
section
variable {Y:A.C}
private lemma projected [T.Detection] [Neutral Y] [Neutral X] (f:Y ⟶ X) {D:Subobject Y}
  {R:Cut (T.obj v ⊗ Y)} (h:T.Weave v D R):
  H0 (D.push f:A.C) v-size (pushCut (_ ◁ f) R) ∈
   Set.Icc 0 (H1 ((D⊓kernelSubobject f:Subobject Y):A.C) v):=by
 have k:T.Weave v (⊥:Subobject X) ⊥:=by
  let F:Level:=Classical.ofNonempty
  simpa [T.Γ_of_clear (clear_bot X),cylR] using (T.core_bot F).weave (rational_bot X) v
 have nul:=(h.inf (k.pull f)).rank
 rw [Subobject.pull_bot] at nul
 rw [size_pushCut,h.rank,nul,H1]
 constructor
 · rw [sub_nonneg,sub_le_iff_le_add']
   refine H0_sub_le_of_le (fun U hu ↦ ?_)
   rw [subchi_push f]
   exact add_le_add (subchi_le_H0_sub (inf_le_inf_right _ hu) _)
    (subchi_le_H0_sub (Subobject.push_mono _ hu) _)
 · have k:H0 (D.push f:A.C) v≤H0 (D:A.C) v-subchi (D⊓kernelSubobject f) v:=by
    refine H0_sub_le_of_le (fun U hu ↦ le_sub_iff_add_le'.mpr ?_)
    have g:=subchi_push f (D⊓U.pull f) v
    rw [Subobject.push_inf_pull,inf_eq_right.mpr hu,inf_assoc,
     inf_eq_right.mpr (Subobject.kernel_le_pull f U)] at g
    rw [← g]
    exact subchi_le_H0_sub inf_le_left _
   unfold subchi at k; linarith only [k]
private lemma projected_cap [T.Detection] [Neutral Y] [Neutral X] (f:Y ⟶ X) {D:Subobject Y}
  {R:Cut (T.obj v ⊗ Y)} (h:T.Weave v D R)
  {L:Subobject X} {S:Cut (T.obj v ⊗ X)} (k:T.Weave v L S):
  H0 ((D.push f⊓L:Subobject X):A.C) v-size (pushCut (_ ◁ f) R⊓S) ∈
   Set.Icc 0 (H1 ((D⊓kernelSubobject f:Subobject Y):A.C) v):=by
 have e:=projected f (h.inf (k.pull f))
 rw [Subobject.push_inf_pull,pushCut_inf_pullCut,inf_assoc D,
  inf_eq_right.mpr (Subobject.kernel_le_pull f L)] at e
 exact e
end
variable [T.Detection]
section
variable {a:ℝ} {K : ∀ v,Cut (T.obj v ⊗ T.obj a)} {L:Subobject (T.obj a)}
private lemma Boat.price (u:ℝ) (h:Boat T d K L):
  (∀ p,Safe u d p → size (back T u K p)≤H0 (L:A.C) u) ∧
  Tendsto (size∘back T u K) (run u d) (𝓝 (H0 (L:A.C) u)):=by
 obtain ⟨-, ann,Y,_,f,D,R,rfl,h,k⟩:=h
 have wk p (hp:Safe u d p):
   H0 (D.push f:A.C) u-size (back T u K p) ∈
    Set.Icc 0 (H1 ((D⊓kernelSubobject f:Subobject Y):A.C) p.1):=by
  obtain ⟨dr,off⟩:=hp
  let e:=A.depth p.2
  have shift:D.push f⊓e.down _=e.onSub (D.push f):=by
   apply le_antisymm _ (le_inf (e.onSub_le _) (e.onSub_le_down _))
   apply (off.onSub_sup _).ge.trans
   refine sup_le ((d.onSub_mono inf_le_right).trans ?_) (e.onSub_mono inf_le_left)
   rw [← Depth.add_down,add_comm,Depth.add_down]
   exact e.onSub_mono ann
  have g:=projected_cap f (h p.1) (T.weave_pin p.1 a dr.nonneg dr.isPin)
  rw [shift,e.H0_onSub,A.depth_cost dr.nonneg dr.isPin,dr.width_eq,sub_sub_cancel,k] at g
  have:=T.mono_incl dr
  rw [back, ← size_pushCut_mono (T.incl u p.1 p.2 ▷ T.obj a),pushCut_pullCut,
   ← tensorCut_top_top (T.obj u) _,pushCut_whiskerRight,T.push_incl_top dr,inf_comm _ (K p.1)]
  exact g
 refine ⟨fun p hp ↦ sub_nonneg.mp (wk p hp).1, ?_⟩
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
  (safe.mono fun p hp ↦ sub_le_comm.mp (wk p hp).2)
  (safe.mono fun p hp ↦ sub_nonneg.mp (wk p hp).1)
 simpa using ((lim_H1 _).comp (grows (u:=u) (d:=d))).const_sub (H0 (D.push f:A.C) u)
lemma Ferry.rank {W:Cut (T.obj u ⊗ T.obj a)}
  (h:Ferry T W L):size W=H0 (L:A.C) u:=by
 obtain ⟨d,K,k,l⟩:=h
 have:=k.1.nb u
 exact tendsto_nhds_unique ((continuous_size.tendsto _).comp l) (k.price u).2
private lemma Boat.land (u:ℝ) (h:Boat T d K L)
  (carry : ∀ {a' b P},P.Drop a' b →
   K a'≤pullCut (T.incl a' b P ▷ T.obj a) (K b)):
  ∃ W,K u≤W∧Ferry T W L∧Tendsto (back T u K) (run u d) (𝓝 W):=by
 have:=h.1.nb u
 suffices c:Cauchy (map (back T u K) (run u d)) by
  obtain ⟨W,l⟩:=cauchy_iff_exists_le_nhds.mp c
  change Tendsto _ _ _ at l
  exact ⟨W,ge_of_tendsto l (safe.mono fun _ hp ↦ carry hp.1),⟨_,_,h,l⟩,l⟩
 let g:=back T u K
 have inc p r (hp:Safe u d p) q (hq:Safe u d q)
   (ht:r.1=p.1+q.1-u) (hs:r.2=p.2+q.2):
   Safe u d r∧g p≤g r:=by
  have dr:q.2.Drop p.1 r.1:=⟨hq.1.1,hq.1.2,by linarith [hq.1.eq]⟩
  dsimp only [Safe,g,back]
  rw [hs,A.depth_add hp.1.1 hp.1.2 dr.1 dr.2, ← T.incl_comp hp.1 dr,
   comp_whiskerRight,pullCut_comp]
  exact ⟨⟨hp.1.add dr,hp.2.add_right hq.2⟩,pullCut_mono _ (carry dr)⟩
 rw [Metric.cauchy_iff]
 refine ⟨by infer_instance,fun ε he ↦ ?_⟩
 obtain ⟨bd,k⟩:=h.price u
 refine ⟨g '' {p | Safe u d p∧H0 (L:A.C) u-ε/2<size (g p)},image_mem_map
  (safe.and (k.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he))))), ?_⟩
 rintro _ ⟨p,⟨hp,x⟩,rfl⟩ _ ⟨q,⟨hq,y⟩,rfl⟩
 let r:=(p.1+q.1-u,p.2+q.2)
 obtain ⟨hr,l⟩:=inc p r hp q hq rfl rfl
 obtain ⟨-, k'⟩:=inc q r hq p hp (by rw [add_comm q.1]) (add_comm ..)
 apply (dist_triangle _ (g r) _).trans_lt
 rw [dist_comm,dist_eq_size_sub l,dist_eq_size_sub k']
 linarith only [x,y,bd r hr]
end
private lemma push_sum {C:Type*} [Category* C] [Abelian C] {X Y:C}
  (i j:X ⟶ Y) (p q:Y ⟶ X)
  (ip:i ≫ p=𝟙 X) (iq:i ≫ q=0) (jp:j ≫ p=0) (jq:j ≫ q=𝟙 X)
  (S R:Subobject X):
  (S.pull p⊓R.pull q).push (p+q)=S⊔R:=by
 refine le_antisymm ((Subobject.push_add_le ..).trans (sup_le_sup
  (Subobject.push_le_iff_le_pull.mpr inf_le_left)
  (Subobject.push_le_iff_le_pull.mpr inf_le_right))) (sup_le ?_ ?_)
 · have h:S=(S.push i).push (p+q):=by
    rw [← Subobject.push_comp,Preadditive.comp_add,ip,iq,add_zero,Subobject.push_id]
   refine h.le.trans (Subobject.push_mono _ (le_inf ?_ ?_))
   all_goals rw [Subobject.push_le_iff_le_pull, ← Subobject.pull_comp]; simp [ip,iq]
 · have h:R=(R.push j).push (p+q):=by
    rw [← Subobject.push_comp,Preadditive.comp_add,jp,jq,zero_add,Subobject.push_id]
   refine h.le.trans (Subobject.push_mono _ (le_inf ?_ ?_))
   all_goals rw [Subobject.push_le_iff_le_pull, ← Subobject.pull_comp]; simp [jp,jq]
lemma mk_edge {a:ℝ} {S R:Cut (T.obj a)} (s:T.Core F S) (r:T.Core F R)
  (sr:Rational S) (rr:Rational R) (u:ℝ) (sparse:Sparse d)
  (ann : d.down (T.obj a) ≤ sat S ⊔ sat R) :
  ∃ W,T.Γ u S⊔T.Γ u R≤W∧Ferry T W (sat S⊔sat R) ∧
   Tendsto (back T u (fun v ↦ T.Γ v S⊔T.Γ v R)) (run u d) (𝓝 W):=by
 refine Boat.land u ?_ (fun e ↦ sup_le
  ((s.pull_incl_Γ e.nonneg e.isPin e.eq).ge.trans (pullCut_mono _ le_sup_left))
  ((r.pull_incl_Γ e.nonneg e.isPin e.eq).ge.trans (pullCut_mono _ le_sup_right)))
 refine ⟨sparse,ann,T.obj a ⊞ T.obj a,inferInstance,biprod.fst+biprod.snd,_,_, ?_,
  fun v ↦ ((s.weave sr v).pull biprod.fst).inf ((r.weave rr v).pull biprod.snd),fun v ↦ ?_⟩
 · apply push_sum biprod.inl biprod.inr <;> simp
 · unfold pushCut pullCut
   rw [MonoidalPreadditive.whiskerLeft_add,Functor.map_add]
   apply push_sum (A.η.map (_ ◁ biprod.inl)) (A.η.map (_ ◁ biprod.inr))
   all_goals rw [← Functor.map_comp, ← whiskerLeft_comp]; simp
lemma Ferry.single
  {a:ℝ} {W:Cut (T.obj u ⊗ T.obj a)} {L:Subobject (T.obj a)}
  (h:Ferry T W L) (d:Depth A)
  (ann:d.down (T.obj a)≤L)
  (cost:d.cost≤u):
  size W=subdeg L+u*P2.H.mass (T.obj a):=by
 have gen:liftCut L=⊤:=top_unique (by
  rw [← d.liftCut_down (T.obj a)]
  exact liftCut_mono ann)
 have k:=H1_sub_le_sub ann (by simp) u
 rw [d.H1_down (T.obj a),H1_neutral _ (sub_nonneg.mpr cost)] at k
 rw [h.rank, ← sub_zero (H0 _ _), ← le_antisymm k (H1_nonneg ..),H0_sub_H1,chi,
  ← size_liftCut,gen,size_cut_top]
end BSD.P7.Rank
end CurveBSD
end
end
