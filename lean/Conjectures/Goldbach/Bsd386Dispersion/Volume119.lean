import Conjectures.Goldbach.Bsd386Dispersion.Volume103
import Conjectures.Goldbach.Bsd386Dispersion.Volume118
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open Filter
namespace CurveBSD.BSD.P2.Profile
lemma energy_le_decayNorm (F:Level) {a:ℝ} (ha:0<a):
  ∃ C>0, ∀ p:Profile,p.AtLevel F → p.HasDecay a →
   p.energy≤C*p.decayNorm a 1^2:=by
 obtain ⟨C,hC,h⟩:=energy_le F
 refine ⟨C*(2/a)^2,by positivity,fun p hp hd ↦ ?_⟩
 have he:=(hd.bound.mono le_rfl (hd.decay.monotone_norm zero_le_one)).integral_abs_bal_le ha
 rw [mul_comm] at he
 have:=h p hp 1 ⟨zero_lt_one,le_rfl⟩ _ (hd.hasVariation ha) (by rw [mul_one]; exact he)
 simpa [mul_pow,← mul_assoc] using this
open Filter
open scoped Topology
lemma tendsto_energy_zero_of_decayNorm {ι:Type*} {l:Filter ι}
  {F:Level} {p:ι → Profile} {a:ℝ} (ha:0<a)
  (hp : ∀ᶠ i in l,(p i).AtLevel F)
  (hd : ∀ᶠ i in l,(p i).HasDecay a)
  (ht:Tendsto (fun i ↦ (p i).decayNorm a 1) l (𝓝 0)):
  Tendsto (fun i ↦ (p i).energy) l (𝓝 0):=by
 obtain ⟨C,_,h⟩:=energy_le_decayNorm F ha
 have:=(ht.pow 2).const_mul C
 rw [zero_pow (by decide:2≠0),mul_zero] at this
 exact squeeze_zero' (Eventually.of_forall fun i ↦ energy_nonneg _)
  ((hp.and hd).mono fun i hi ↦ h _ hi.1 hi.2) this
end CurveBSD.BSD.P2.Profile
end
noncomputable section
namespace CurveBSD.BSD.P2
section
structure Padder (a b C:ℝ) where
 run (p:Seam) (T:ℝ) (E:Set ℝ) (h:P1.Room E T C):Seam
 nonneg (p T E h):0≤run p T E h
 packet (p T E h):run p T E h-p∈nulls Seam
 support (p T E h z):run p T E h z≠0 → z.t∈E
 fiber (p:Seam) (T E h) {g g':GQ}:p.signal g=p.signal g' →
  (run p T E h).signal g=(run p T E h).signal g'
 of_null (p:Seam) (T E h):p∈nulls Seam → run p T E h=0
 decay (p T E h):(run p T E h).HasDecay b
 bound (F:Level) : ∃ k:ℕ, ∀ j:ℕ, ∃ M>0,
  ∀ (p:Seam),p.AtLevel F → ∀ T E h,
   ((run p T E h).U ⟨-T,1⟩).decayNorm b j ≤
    M*Real.exp (a * |T|)*p.decayNorm a (j+k)
end
section
open P1 Interpolation
namespace PadderCore
variable {a b C:ℝ}
lemma seam {F:Level} {P:F.G → ℝ → ℝ} {E:Set ℝ}
  (hb:1/2<b) (hP:HasDecay b P) (hn:0≤P)
  (hz : ∀ g x,x∉E → P g x=0):
  ∃ q:Seam,q.AtLevel F∧q.signalDown F=P ∧
   q.signal=P∘F.res∧0≤q∧(∀ z,q z≠0 → z.t∈E):=by
 have hl:Function.FactorsThrough (P∘F.res) F.res:=fun _ _ => congrArg P
 refine ⟨Seam.ofSignal (P∘F.res) ⟨_,hl⟩ ⟨_,hb,hP.reindex _⟩,
  Seam.atLevel_ofSignal hl, ?_,Seam.signal_ofSignal .., ?_, ?_⟩
 · funext g
   change (Seam.ofSignal _ _ _).signal (F.surjective_res g).choose=_
   rw [Seam.signal_ofSignal,Function.comp_apply,(F.surjective_res g).choose_spec]
 · rw [Seam.nonneg_def]
   intro z
   rw [Seam.ofSignal_apply]
   exact mul_nonneg (Real.exp_pos _).le (hn _ _)
 · intro z
   rw [Seam.ofSignal_apply,Function.comp_apply]
   contrapose!
   intro h
   rw [hz _ _ h,mul_zero]
private def Fits (F:Level) (n:ℕ):Prop:=
 LogSparse (maxMult F) (n+1)∧ZeroGap (maxMult F) (1/(n+1))
private lemma exists_fits (F:Level) : ∃ n,Fits F n:=by
 obtain ⟨D,_,hm⟩:=maxMult_sparse F
 obtain ⟨δ,hg⟩:=hm.exists_zeroGap
 obtain ⟨n,hn⟩:=exists_nat_gt (max D (1/δ))
 have ⟨hn,hn'⟩:=max_le_iff.mp (hn.le.trans (le_add_of_nonneg_right zero_le_one))
 refine ⟨n,⟨by positivity,fun u s hs => (hm.count u s hs).trans
  (mul_le_mul_of_nonneg_right hn
   (Real.log_nonneg (by linarith [abs_nonneg u])))⟩,
  ⟨by positivity,fun y hy hy' => le_trans ?_ (hg.le y hy hy')⟩⟩
 rw [div_le_iff₀ hg.pos] at hn'
 rwa [div_le_iff₀ (by positivity),mul_comm]
private def FitsSeam (p:Seam) (n:ℕ):Prop:=
 ∃ F,p.AtLevel F∧Fits F n
private lemma exists_cost (p:Seam) : ∃ n,FitsSeam p n:=by
 obtain ⟨F,hF⟩:=p.level
 obtain ⟨n,hn⟩:=exists_fits F
 exact ⟨n,F,hF,hn⟩
open Classical
private def cost (p:Seam):ℕ:=Nat.find (exists_cost p)
private structure Good (a b:ℝ) (k:ℕ) (M:ℕ → ℝ) (p:Seam) (T:ℝ) (E:Set ℝ)
  (q:Seam):Prop where
 nonneg:0≤q
 packet:q-p∈nulls Seam
 support (z):q z≠0 → z.t∈E
 fiber (g g':GQ):p.signal g=p.signal g' → q.signal g=q.signal g'
 of_null:p∈nulls Seam → q=0
 decay:q.HasDecay b
 bound (j:ℕ):(q.U ⟨-T,1⟩).decayNorm b j ≤
  M j*Real.exp (a * |T|)*p.decayNorm a (j+k)
variable (ha:0<a) (ha':a≤1/2) (hb:1/2<b) (hc:1≤C)
include ha ha' hb hc
private lemma fixed (n:ℕ):
  ∃ k M,(∀ j,0<M j) ∧ ∀ (p:Seam) (T:ℝ) (E:Set ℝ),Room E T C →
   FitsSeam p n → ∃ q,Good a b k M p T E q:=by
 obtain ⟨k,H,M,_,hM,h⟩:=padding.{0} ha (ha'.trans hb.le)
  (zero_lt_one.trans_le hc) (show (0:ℝ)<n+1 by positivity)
 let M' (j):=M j*Real.exp (H/(1/(n+1)))
 have hM' (j):0<M' j:=mul_pos (hM j) (Real.exp_pos _)
 refine ⟨k,M',hM',?_⟩
 rintro p T E hE ⟨F,hF,hm,hg⟩
 by_cases hp:p∈nulls Seam
 · refine ⟨0,le_rfl,(nulls Seam).sub_mem (nulls Seam).zero_mem hp, ?_,?_,
    fun _ => rfl, .zero,fun j => ?_⟩
   · simp
   · simp
   · simpa using mul_nonneg (mul_nonneg (hM' j).le (Real.exp_pos (a*|T|)).le)
      (p.decayNorm_nonneg a (j+k))
 have hp':=(p.smooth.hasDecay ha').decay
 have hdown:HasDecay a (p.signalDown F):=
  hp'.reindex (fun g:F.G => (F.surjective_res g).choose)
 obtain ⟨P,hP,hfiber,hbound⟩:=h (maxMult_neg F) hm hg hE hdown
 obtain ⟨q,hqF,hqd,hq,hn,hs⟩:=seam hb hP.decay hP.nonneg hP.zero
 refine ⟨q,hn,?_,hs,fun g g' he => ?_,(hp · |>.elim), ?_,fun j => ?_⟩
 · rw [Seam.mem_nulls,Seam.toProfile_sub,hqF.isNull_sub_iff_packetEq hF,hqd]
   exact (hP.jets.artinMatch (ha.trans_le (ha'.trans hb.le)) hP.decay ha hdown).packetEq
 · rw [hq]
   apply hfiber
   funext t
   rw [hF.signalDown_res,hF.signalDown_res]
   exact congrFun he t
 · rw [Profile.HasDecay,hq]
   exact hP.decay.reindex F.res
 · rw [Seam.toProfile_U,Profile.decayNorm,Profile.signal_U,hq]
   simp only [inv_one,mul_one]
   exact le_trans ((hP.decay.shift (-T)).norm_reindex F.res j)
    ((hbound j).trans (mul_le_mul_of_nonneg_left
     (hp'.norm_reindex (fun g:F.G => (F.surjective_res g).choose) _)
     (mul_nonneg (hM' j).le (Real.exp_pos _).le)))
end PadderCore
open PadderCore
lemma nonempty_padder_core {a b C:ℝ} (ha:0<a) (ha':a≤1/2)
  (hb:1/2<b) (hc:1≤C):Nonempty (Padder a b C):=by
 classical
 choose k M hM h using fixed ha ha' hb hc
 choose q hq using fun (p:Seam) T E hE =>
  h (PadderCore.cost p) p T E hE (Nat.find_spec (exists_cost p))
 refine ⟨⟨q,fun p T E hE => (hq p T E hE).nonneg,
  fun p T E hE => (hq p T E hE).packet,
  fun p T E hE => (hq p T E hE).support,
  fun p T E hE => (hq p T E hE).fiber _ _,
  fun p T E hE => (hq p T E hE).of_null,
  fun p T E hE => (hq p T E hE).decay,
  fun F => ?_⟩⟩
 obtain ⟨n,hn⟩:=exists_fits F
 let s:=Finset.Iic n
 refine ⟨s.sup k,fun j => ?_⟩
 refine ⟨∑ i∈s,M i j,
  Finset.sum_pos (fun i _ => hM i j) ⟨n,Finset.mem_Iic.mpr le_rfl⟩, ?_⟩
 intro p hp T E hE
 have hcost:PadderCore.cost p∈s:=
  Finset.mem_Iic.mpr (Nat.find_min' (exists_cost p) ⟨F,hp,hn⟩)
 refine ((hq p T E hE).bound j).trans ?_
 refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hM (PadderCore.cost p) j).le (Real.exp_pos _).le)
  |>.trans (mul_le_mul_of_nonneg_right ?_ (p.decayNorm_nonneg _ _))
 · exact (p.smooth.hasDecay ha').decay.monotone_norm
    (Nat.add_le_add_left (Finset.le_sup (f:=k) hcost) j)
 · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f:=fun i => M i j) (fun i _ => (hM i j).le) hcost) (Real.exp_pos _).le
end
section
lemma nonempty_padder {a b C:ℝ} (ha:0<a) (ha':a≤1/2)
  (hb:1/2<b) (hc:1≤C):Nonempty (Padder a b C):=by
 exact nonempty_padder_core ha ha' hb hc
end
end CurveBSD.BSD.P2
section
open Real.Bound
namespace CurveBSD.BSD.P2
open Real CurveBSD.BSD.Bound Real.Bound
namespace Padder
variable {a b C:ℝ} (W:Padder a b C)
lemma atLevel {F:Level} {p:Seam} (hp:p.AtLevel F) (T E h):
  (W.run p T E h).AtLevel F:=
 Profile.factors_signal_iff.mp (fun _ _ he => W.fiber p T E h (hp.factors_signal he))
lemma mass_bound (hb:1/2<b) (F:Level):
  ∃ k:ℕ, ∃ M>0, ∀ (p:Seam),p.AtLevel F → ∀ T E h,
   (W.run p T E h).mu≤M*exp (a * |T| - T/2)*p.decayNorm a k ∧
   (W.run p T E h).nu≤M*exp (a * |T| + T/2)*p.decayNorm a k:=by
 obtain ⟨k,hk⟩:=W.bound F
 obtain ⟨M,hM,hb0⟩:=hk 0
 have hc:0<2/(b-1/2):=div_pos (by norm_num) (sub_pos.mpr hb)
 refine ⟨0+k,_,mul_pos hc hM,fun p hp T E h => ?_⟩
 have hd:=(W.decay p T E h).U ⟨-T,1⟩
 constructor
 · apply le_of_mul_le_mul_left _ (exp_pos (- -T/2))
   refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb0 p hp T E h) hc.le).trans ?_)
   · simpa using (le_abs_self _).trans (hd.abs_mu_le hb)
   · exact le_of_eq (by rw [neg_neg,exp_sub]; field_simp)
 · apply le_of_mul_le_mul_left _ (exp_pos (-T/2))
   refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb0 p hp T E h) hc.le).trans ?_)
   · simpa using (le_abs_self _).trans (hd.abs_nu_le hb)
   · exact le_of_eq (by rw [neg_div,exp_neg,exp_add]; field_simp)
variable {I:Type} {u:I → ℝ} {p:I → Seam} {T:I → ℝ}
end Padder
namespace Seam
open P1.Room
def panelPadder:Padder (1/4) 2 (bankConst 3):=
 (nonempty_padder (by norm_num) (by norm_num) (by norm_num) (bankConst_ge 3)).some
def panel (p:Seam) (T:ℝ) (i:Fin 3) (u:Bool):Seam:=
 panelPadder.run p T _ (room_bank T i u)
variable (p:Seam) (T:ℝ) (i:Fin 3) (u:Bool)
lemma panel_nonneg:0≤p.panel T i u:=panelPadder.nonneg _ _ _ _
lemma panel_nulls:p.panel T i u-p∈nulls Seam:=panelPadder.packet p T _ (room_bank T i u)
lemma panel_decay:(p.panel T i u).HasDecay 2:=panelPadder.decay ..
lemma panel_zero_of_nulls (hp:p∈nulls Seam):p.panel T i u=0:=
 panelPadder.of_null _ _ _ _ hp
@[simp] lemma zero_panel:panel 0 T i u=0:=
 panel_zero_of_nulls _ _ _ _ (nulls Seam).zero_mem
variable {p}
lemma panel_atLevel {F:Level} (hp:p.AtLevel F) (T i u):(p.panel T i u).AtLevel F:=
 panelPadder.atLevel hp ..
variable {T i u} {z:TimeAxis}
lemma panel_support (h:p.panel T i u z≠0):z.t∈bank T i u:=
 panelPadder.support _ _ _ _ _ h
lemma panel_above (h:p.panel T i false z≠0):T+1≤z.t:=
 (bank_near (panel_support h)).1
lemma panel_mass (F:Level):
  ∃ k:ℕ, ∃ M>0, ∀ (p:Seam),p.AtLevel F → ∀ T i u,
   (p.panel T i u).mu≤M*exp (|T|/4-T/2)*p.decayNorm (1/4) k ∧
   (p.panel T i u).nu≤M*exp (|T|/4+T/2)*p.decayNorm (1/4) k:=by
 obtain ⟨k,_,h,b⟩:=panelPadder.mass_bound (by norm_num) F
 refine ⟨k,_,h,fun p hp T i u => ?_⟩
 rw [show |T|/4=1/4 * |T| by ring]
 exact b p hp T _ (room_bank T i u)
end Seam
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {T:I → ℝ}
namespace Seam
structure WeakCtrl (u:I → ℝ) (p:I → Seam):Prop where
 level : ∃ F, ∀ i,(p i).AtLevel F
 decay:CtrlDecay u p (1/4)
namespace WeakCtrl
end WeakCtrl
end Seam
namespace Controlled
end Controlled
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.Bound Filter Topology
namespace Seam
lemma tendsto_energy_sub_cut (p:Seam):
  Tendsto (fun T => (p-p.cut T).energy) atTop (𝓝 0):=by
 obtain ⟨F,hF⟩:=p.level
 exact Profile.tendsto_energy_zero_of_decayNorm (F:=F) (by norm_num:0<(1:ℝ)/2)
  (.of_forall (fun T => hF.sub (cut_atLevel hF T)))
  (.of_forall (fun T => (p-p.cut T).smooth.hasDecay le_rfl))
  (p.tendsto_cut_tail_norm le_rfl 1)
lemma tendsto_energy_cut_sub (p:Seam):
  Tendsto (fun T => (p.cut T-p).energy) atTop (𝓝 0):=
 p.tendsto_energy_sub_cut.congr (fun T => by
  rw [← neg_sub (p.cut T),toProfile_neg,Profile.energy_neg])
lemma tendsto_energy_cut (p:Seam):
  Tendsto (fun T => (p.cut T).energy) atTop (𝓝 p.energy):=
 Profile.tendsto_energy_of_sub p.bv (.of_forall (fun T => (p.cut T).bv))
  p.tendsto_energy_cut_sub
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {a:ℝ}
lemma CtrlDecay.energy (hp:CtrlDecay u p a) (ha:0<a)
  (hl : ∃ F, ∀ i,(p i).AtLevel F):
  ExpLin u (fun i => (p i).energy):=by
 obtain ⟨F,hF⟩:=hl
 obtain ⟨C,_,h⟩:=Profile.energy_le_decayNorm F ha
 refine ((ExpLin.const u C).mul ((hp.norm 1).pow 2)).of_le' (fun i => ?_)
 rw [abs_of_nonneg (p i).energy_nonneg]
 exact h _ (hF i) (hp.decay i)
end Seam
section
open CurveBSD.BSD.P2.Seam
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {a:ℝ}
lemma Controlled.energy (hp:Controlled u p):
  ExpLin u (fun i => (p i).energy):=
 (hp.seam_decay_of_le le_rfl).energy (by norm_num) hp.seam_level
end
namespace Seam
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {a:ℝ}
end Seam
section
open CurveBSD.BSD.P2.Seam
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {a:ℝ}
lemma Controlled.seam_cross (hp:Controlled u p) (hq:Controlled u q):
  ExpLin u (fun i => (p i).cross (q i)):=
 ((hp.add hq).energy.sub hp.energy).sub hq.energy
end
namespace Seam
variable {I:Type} {u:I → ℝ} {p q:I → Seam} {a:ℝ}
end Seam
end CurveBSD.BSD.P2
end
section
open Real.Bound
namespace CurveBSD.BSD.P2
open Real CurveBSD.BSD.Bound Real.Bound
namespace Seam
def padTimes (p:Seam) (d:ℝ):Set ℝ:=
 {t | 0≤t∧(0<d → ∀ T≥t, ∀ i v,
  (p.panel T i v).mu≤d/4 ∧
  ((-p).panel T i v).mu≤d/4 ∧
  (p.panel (-T) i v).nu≤d/4 ∧
  ((-p).panel (-T) i v).nu≤d/4)}
def padBound (p:Seam) (d L:ℝ):ℝ:=
 max (2*L) (sInf (p.padTimes d)+1)
private lemma small_aux (M N d T:ℝ) (hd:0<d)
  (hT:4*ell (4*M*N*d⁻¹)≤T):
  M*exp (-(T/4))*N≤d/4:=by
 have h:4*M*N*d⁻¹≤exp (T/4):=by
  refine le_trans ?_ (exp_le_exp.mpr (by linarith:ell (4*M*N*d⁻¹)≤T/4))
  rw [exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
 rw [exp_neg]
 field_simp at h ⊢
 linarith
private lemma good_times (F:Level):
  ∃ k:ℕ, ∃ M>0, ∀ (p:Seam),p.AtLevel F → ∀ d,
   4*ell (4*M*p.decayNorm (1/4) k*d⁻¹)∈p.padTimes d:=by
 obtain ⟨k,M,hM,b⟩:=panel_mass F
 refine ⟨k,M,hM,fun p hp d => ?_⟩
 have h:0≤4*ell (4*M*p.decayNorm (1/4) k*d⁻¹):=
  mul_nonneg (by norm_num) (ell_nonneg _)
 refine ⟨h,fun hd T ht i v => ?_⟩
 have hT:=h.trans ht
 have h':=small_aux _ _ _ _ hd ht
 have hneg:(-p).decayNorm (1/4) k≤p.decayNorm (1/4) k:=
  (p.smooth.hasDecay (by norm_num)).norm_neg k
 have h'':=(mul_le_mul_of_nonneg_left hneg (mul_nonneg hM.le (exp_nonneg _))).trans h'
 refine ⟨(b p hp T i v).1.trans ?_,(b (-p) hp.neg T i v).1.trans ?_,
  (b p hp _ i v).2.trans ?_,(b (-p) hp.neg _ i v).2.trans ?_⟩
 · rwa [abs_of_nonneg hT,show T/4-T/2 = -(T/4) by ring]
 · rwa [abs_of_nonneg hT,show T/4-T/2 = -(T/4) by ring]
 · rwa [abs_neg,abs_of_nonneg hT,show T/4 + -T/2 = -(T/4) by ring]
 · rwa [abs_neg,abs_of_nonneg hT,show T/4 + -T/2 = -(T/4) by ring]
variable (p:Seam) (d L:ℝ)
def pad:Seam:=p.panel (p.padBound d L) 0 false
lemma pad_zero_of_nulls (hp:p∈nulls Seam):p.pad d L=0:=
 p.panel_zero_of_nulls _ _ _ hp
@[simp] lemma zero_pad:pad 0 d L=0:=
 pad_zero_of_nulls _ _ _ (nulls Seam).zero_mem
variable {p d L}
namespace WeakCtrl
variable {I:Type} {u:I → ℝ} {p:I → Seam} {d L:I → ℝ}
end WeakCtrl
end Seam
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.Bound
namespace Seam
def cover (p:Seam) (T:ℝ) (i:Fin 3) (v:Bool):=
 p+(-p).panel T i v
variable (p:Seam) (T:ℝ) (i:Fin 3) (v:Bool)
lemma le_cover:p≤p.cover T i v:=le_add_of_nonneg_right (panel_nonneg _ _ _ _)
lemma cover_nulls:p.cover T i v∈nulls Seam:=by
 rw [cover,add_comm, ← sub_neg_eq_add]
 exact panel_nulls (-p) T i v
@[simp] lemma zero_cover:cover 0 T i v=0:=by simp [cover]
lemma cover_atLevel {p:Seam} {F:Level} (hp:p.AtLevel F) (T i v):
  (p.cover T i v).AtLevel F:=
 hp.add (panel_atLevel (p := -p) hp.neg T i v)
variable {p T i v}
def OneSided (p:Seam) (b:Bool) (L:ℝ):Prop:=
 ∀ z,p z≠0 → if b then -L≤z.t else z.t≤L
variable {b c:Bool} {L M:ℝ}
private def side (b:Bool) (L:ℝ):=if b then -L else L
variable {q:Seam}
end Seam
variable {I:Type} {u:I → ℝ}
namespace Seam
variable {p q:Ctrl u Seam} {b c:I → Bool} {L M:I → ℝ}
end Seam
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {F:Level}
lemma wild_comparison {p a b r α β:Profile} {w:ℝ} (v:ℝ)
  (hp:p.Regular F) (ha:a.Regular F) (hb:b.Regular F) (hr:r.Regular F)
  (hα:α.Regular F) (hβ:β.Regular F)
  (hw:(p+a+b).mu<w) (hu:r.TestPair a α)
  (hl : ∀ x y:TimeAxis,0<b x → 0<r (y*x⁻¹) →
   x.R*b x+y.R*r (y*x⁻¹)≤y.R*β y):
  (Subobject.tensor (sat (T.kernel w p)) (sat (T.kernel v β))) ≤
   (Subobject.tensor (sat (T.kernel w (p+a))) ⊤)⊔(Subobject.tensor (sat (T.kernel w (p+b))) ⊤) ⊔
   (Subobject.tensor (sat (T.kernel w p)) (sat (T.kernel v α))):=by
 exact Compare.wild_comparison T v hp ha hb hr hα hβ hw hu hl
lemma wild_pressure {a b:Profile} {v:ℝ}
  (ha:a.Regular F) (hb:b.Regular F) (hab:a⊓b=0) (hv:(a+b).mu<v)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ w:ℝ in atTop, ∃ L:Subobject (T.obj w ⊗ T.obj v),
   Saturated L∧P2.H.mass (T.obj w ⊗ T.obj v)-size (liftCut L)<a.contact b+ε ∧
   ∀ f u t:Profile,f.Regular F → u.Regular F → t.Regular F →
    a.TestPair f u → b.TestPair f t →
    L≤(Subobject.tensor (sat (T.kernel w f)) ⊤)⊔(Subobject.tensor ⊤ (sat (T.kernel v u)))⊔(Subobject.tensor ⊤ (sat (T.kernel v t))):=by
 exact Compare.wild_pressure T ha hb hab hv hε
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory MonoidalCategory H Realm Tape Rx
open Filter Topology
universe u
variable {A:Arith.{u}}
section
variable {X:A.C} [Bundle X] {a b x y:Realm X} {m c c':ℝ}
structure Mark (b a x:Realm X) (m c:ℝ):Prop where
 closed:Closed a
 below:a≤x
 above:x≤b
 rank:wt b-wt a=m
 full:wt x=wt b
 price:valn b-valn x=c
namespace Mark
variable (h:Mark b a x m c)
include h
lemma le:a≤b:=h.below.trans h.above
lemma nn : 0 ≤ m := h.rank ▸ sub_nonneg.mpr (wt_mono h.le)
lemma band {s : Ray A} (hs : 0 ≤ s) :
  Mark b a (a⊔slide s b) m (m*cost s):=
 ⟨h.closed,le_sup_left,sup_le h.le (slide_le ..),h.rank,wt_band h.le _,by
  rw [slide,h.closed.valn_band h.le,Ray.step_charge hs,h.rank,sub_sub_cancel]⟩
lemma nested (k:Mark b a y m c') (le:y≤x):GLE x y (c'-c):=by
 rw [gle_nested le,h.full,k.full, ← k.price, ← h.price]
 exact ⟨rfl,by linarith⟩
lemma shrink {s t : Ray A} (hs : 0 ≤ s) (ht : s ≤ t) (deep : slide t b ≤ x)
  {ε:ℝ} (hi:cost t≤cost s+ε/2) (lo:m*cost s≤c+m*(ε/2)):
  GLE x (a⊔slide s b) (m*ε)∧GLE (a⊔slide s b) x (m*(ε/2)):=by
 have cheap:=mul_le_mul_of_nonneg_left hi h.nn
 have left:=sup_le h.below deep
 have right:=sup_le_sup (le_refl a) (slide_anti b ht)
 have k:=h.band (hs.trans ht)
 exact ⟨((h.nested k left).mono le_rfl right).weaken (by linarith),
  (((h.band hs).nested k right).mono le_rfl left).weaken (by linarith)⟩
end Mark
end
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {w:ℝ} {p q d:Profile}
variable {P Q D:Rx}
def L (w:ℝ) (P:Rx):=orig (T.lat w P)
abbrev K (w:ℝ) (p:Profile):=L T w (ofSeam p)
omit [H.Good A] in
lemma K_kernel (w:ℝ) (p:Profile):K T w p=orig (sat (T.kernel w p)):=by
 rw [K,L,T.lat_ofSeam]
omit [H.Good A] in
@[simp] lemma L_zero (w:ℝ):L T w 0=⊤:=by simp [L]
omit [H.Good A] in
@[simp] lemma K_zero (w:ℝ):K T w 0=⊤:=by simp [K]
omit [H.Good A] in
lemma closed_L (w:ℝ) (hp:P.Reg F):Closed (L T w P):=
 closed_orig (T.saturated_lat w hp)
omit [H.Good A] in
lemma closed_K (w:ℝ) (p:Profile):Closed (K T w p):=by
 rw [K_kernel]; exact closed_orig (saturated_sat _)
lemma L_anti (w:ℝ) (hp:P.Reg F) (hq:Q.Reg F) (le:P≤Q):
  L T w Q≤L T w P:=orig_mono (T.lat_antitone w hp.mixed hq.mixed le)
lemma K_anti (w:ℝ) (hp:p.Regular F) (hq:q.Regular F) (le:p≤q):
  K T w q≤K T w p:=
 L_anti T w (.ofSeam hp) (.ofSeam hq) (by simpa using le)
lemma L_drop (w:ℝ) (hp:P.Reg F) (hq:Q.Reg F):
  L T w (P+Q)≤L T w P:=
 L_anti T w hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)
lemma K_drop (hp:p.Regular F) (hq:q.Regular F):K T w (p+q)≤K T w p:=
 K_anti T w hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)
section
variable [T.Detection]
lemma wt_L (hp:P.Reg F) (hw:P.mu≤w):wt (L T w P)=w-P.mu:=by
 rw [L,wt_orig,vol, ← size_liftCut,T.liftCut_lat w hp.mixed,
  T.size_latCut_of_le hp.mixed hw]
lemma wt_slot (hd:D.Reg F) (hp:P.Reg F) (hw:(D+P).mu≤w):
  wt (L T w D)-wt (L T w (D+P))=P.mu:=by
 rw [wt_L T (hd.add hp) hw,wt_L T hd
  ((mu_mono (le_add_of_nonneg_right hp.nonneg)).trans hw),mu_add]
 ring
lemma wt_drop (hd:d.Regular F) (hp:p.Regular F) (hw:(d+p).mu≤w):
  wt (K T w d)-wt (K T w (d+p))=p.mu:=by
 rw [K,K,ofSeam_add,wt_slot T (.ofSeam hd) (.ofSeam hp)
  (by rwa [← ofSeam_add,mu_ofSeam]),mu_ofSeam]
lemma codim_K (hp:p.Regular F) (hw:p.mu≤w):
  wt (⊤:Realm (T.obj w))-wt (K T w p)=p.mu:=by
 simpa using wt_drop T (w:=w) .zero hp (by rwa [zero_add])
lemma mark (h:Square F w D P Q):
  Mark (L T w D) (L T w (D+P)) (orig (T.sumKernel w D P Q)) P.mu (P.contact Q):=by
 obtain ⟨e,d⟩:=T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide
 refine ⟨closed_L T w (h.prior.add h.left),orig_mono le_sup_left,orig_mono (h.sum_le T),
  wt_slot T h.prior h.left h.wide_left.le, ?_, ?_⟩
 · simp only [L,wt_orig,vol, ← size_liftCut,sumKernel,e,T.liftCut_lat w h.prior.mixed]
 · rw [L,valn_orig,valn_orig]; exact d
end
def Hit (F:Level) (p q:Profile) (s:Stride A):Prop:=
 ∀ ⦃w d⦄,Profile.Regular F d → (d+p+q).mu<w →
  act s (K T w d)≤K T w (d+p)⊔K T w (d+q)
abbrev Cover (F:Level) (p q:Profile) (s:Ray A):=Hit T F p q s.step
variable {T}
omit [H.Good A] in
lemma Hit.wide {s:Stride A} (h:Hit T F p q s) (hw:(p+q).mu<w):
  act s ⊤≤K T w p⊔K T w q:=by
 simpa using h (w:=w) .zero (by rwa [zero_add])
lemma Hit.add {q':Profile} {s t:Stride A} (h:Hit T F p q s)
  (h':Hit T F p q' t) (hp:p.Regular F) (hq:q.Regular F) (hq':q'.Regular F):
  Hit T F p (q+q') (s+t):=by
 intro w d hd hw
 rw [add_act, ← add_assoc d q]
 rw [← add_assoc] at hw
 have hw₁:(d+p+q).mu<w:=
  (Profile.mu_mono (le_add_of_nonneg_right hq'.nonneg)).trans_lt hw
 refine (act_mono t (h hd hw₁)).trans ?_
 rw [act_sup]
 refine sup_le ((act_le ..).trans le_sup_left) ?_
 rw [add_right_comm d] at hw
 refine (h' (hd.add hq) hw).trans (sup_le_sup ?_ le_rfl)
 rw [add_right_comm]
 exact K_drop T (hd.add hp) hq
namespace Cover
variable {s t:Ray A}
omit [H.Good A] in
lemma after (h:Cover T F p q s) (hd:d.Regular F) (hw:(d+p+q).mu<w):
  slide s (K T w d)≤K T w (d+p)⊔K T w (d+q):=
 h hd hw
omit [H.Good A] in
lemma lim {ι:Type*} {l:Filter ι} [l.NeBot] {f:ι → Ray A} (hf:Tendsto f l (𝓝 s))
  (h : ∀ᶠ i in l,Cover T F p q (f i)):Cover T F p q s:=
 fun _ _ hd hw => slide_le_of_lim hf (h.mono fun _ hi => hi.after hd hw)
lemma detect [T.Detection] (h:Cover T F p q s) (hp:p.Regular F)
  (pos : 0 < p.mu) (nn : 0 ≤ s)
  (lower : ∀ w, K T w q ≤ K T w p ⊔ slide t ⊤) : t ≤ s := by
 obtain ⟨w,hw⟩:=exists_gt (max p.mu (p+q).mu)
 obtain ⟨u,v⟩:=max_lt_iff.mp hw
 have g:=sub_pos.mp ((codim_K T hp u.le).symm ▸ pos)
 rw [← (closed_K T w p).slide_le_band le_top g nn]
 exact (h.wide v).trans (sup_le le_sup_left (lower w))
end Cover
structure View (F:Level) (w:ℝ) (p q:Profile):Prop where
 left:p.Regular F
 right:q.Regular F
 sep:p⊓q=0
 wide:(p+q).mu<w
 pos:0<p.mu
lemma seam_contact (p q:Profile):(ofSeam p).contact (ofSeam q)=p.contact q:=by
 simp [contact,Profile.contact,mul_comm]
lemma seam_square (hd:d.Regular F) (hp:p.Regular F) (hq:q.Regular F)
  (sep:p⊓q=0) (wide:(d+p+q).mu<w):
  Square F w (ofSeam d) (ofSeam p) (ofSeam q):=
 ⟨.ofSeam hd,.ofSeam hp,.ofSeam hq,by rw [←ofSeam_inf,sep,ofSeam_zero],
  by rwa [←ofSeam_add,←ofSeam_add,mu_ofSeam]⟩
variable (T) [T.Detection]
omit [H.Good A] [T.Good] [T.Detection] in
lemma seam_sum (w:ℝ) (d p q:Profile):
  orig (T.sumKernel w (ofSeam d) (ofSeam p) (ofSeam q)) =
   K T w (d+p)⊔K T w (d+q):=by
 simp only [sumKernel,orig_sup,K,L,ofSeam_add]
lemma seam_mark (hd:d.Regular F) (hp:p.Regular F) (hq:q.Regular F)
  (sep:p⊓q=0) (wide:(d+p+q).mu<w):
  Mark (K T w d) (K T w (d+p)) (K T w (d+p)⊔K T w (d+q)) p.mu (p.contact q):=by
 have h:=mark T (seam_square hd hp hq sep wide)
 rw [seam_sum, ←ofSeam_add,mu_ofSeam,seam_contact] at h
 exact h
namespace View
variable (h:View F w p q)
include h
lemma codim:P2.H.mass (T.obj w)-vol (T.lat w (ofSeam p))=p.mu:=by
 have wp:=(Profile.mu_mono (le_add_of_nonneg_right h.right.nonneg)).trans h.wide.le
 simpa [K,L] using codim_K T h.left wp
lemma full:
  liftCut (T.lat w (ofSeam p)⊔T.lat w (ofSeam q))=⊤ ∧
  deg (T.obj w)-subdeg (T.lat w (ofSeam p)⊔T.lat w (ofSeam q))=p.contact q:=by
 have s:=seam_square (w:=w) .zero h.left h.right h.sep (by rw [zero_add]; exact h.wide)
 simpa only [ofSeam_zero,zero_add,T.latCut_zero,T.lat_zero,subdeg_top,seam_contact] using
  T.lat_contact s.prior.mixed s.left.mixed s.right.mixed s.apart s.wide
def reader:Reader A where
 B:=T.obj w
 bundled:=inferInstance
 p:=T.lat w (ofSeam p)
 q:=T.lat w (ofSeam q)
 sat:=T.saturated_lat w (.ofSeam h.left)
 full:=(h.full T).1
 pos:=sub_pos.mp ((h.codim T).symm ▸ h.pos)
lemma price:(h.reader T).price=p.contact q/p.mu:=
 congrArg₂ (· / ·) (h.full T).2 (h.codim T)
variable {a b:Profile} {v:ℝ}
lemma deep (ha:a.Regular F) (hb:b.Regular F)
  (hd:d.Regular F) (hw:(d+a+b).mu<v) (g:Into F a b p q):
  (h.reader T).Deep (T.lat v (ofSeam d)) (T.lat v (ofSeam (d+a))) (T.lat v (ofSeam (d+b))):=by
 obtain ⟨_,reg,pair,cmp⟩:=g
 simpa only [Reader.Deep,reader,T.lat_ofSeam] using!
  T.wild_comparison w hd ha hb reg h.left h.right hw pair cmp
lemma shallow (ha:a.Regular F) (hb:b.Regular F) (v:ℝ) (g:Into F p q a b):
  (h.reader T).Shallow (T.lat v (ofSeam a)) (T.lat v (ofSeam b)):=by
 obtain ⟨_,reg,pair,cmp⟩:=g
 have hc:=T.wild_comparison (w:=w) v .zero h.left h.right reg ha hb
  (by rw [zero_add]; exact h.wide) pair cmp
 simp only [zero_add, ← T.lat_ofSeam,ofSeam_zero,T.lat_zero] at hc
 exact hc
lemma split (k:View F v a b) (g:Into F a b p q):
  (h.reader T).Deep ⊤ (k.reader T).p (k.reader T).q:=
 k.shallow T h.left h.right w g
end View
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
open CategoryTheory MeasureTheory
namespace CurveBSD
namespace BSD.P2
namespace Wild
open CategoryTheory CategoryTheory MonoidalCategory H Realm Tape Rx
open Filter Topology
universe u
variable {A:Arith.{u}}
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {w:ℝ} {p q d:Profile}
variable [T.Detection]
open MeasureTheory MeasureTheory
open scoped Pointwise
namespace Test
variable {t u:Test F}
def total (t:Test F) := ∫ x,t.f x ∂(gammaTotal F)
lemma lim_total {t:Test F} {u:ℕ → Test F}
  (ht:Tendsto (fun n => (u n).cls) atTop (𝓝 t.cls)):
  Tendsto (fun n => (u n).total) atTop (𝓝 t.total):=by
 simp_rw [total, ← integral_cls]
 exact L1.integralCLM.continuous.continuousAt.tendsto.comp ht
lemma aboveData (ov:Over u.p t.f):
  ∀ᶠ d in 𝓝[>] 0, ∀ᶠ e in 𝓝[>] 0,Into F (pip F d) t.p (pip F e) u.p:=by
 have h:=Over.thin (x:=1) (by rwa [view_one]) u.reg t.reg
 filter_upwards [h,eventually_pos] with d h hd
 exact h _ (pip_thin hd)
structure Shot (t:Test F) where
 size:ℕ → ℝ
 lim:Tendsto size atTop (𝓝[>] 0)
 width:ℕ → ℝ
 view (n):View F (width n) (pip F (size n)) t.p
lemma Shot.exists (t:Test F):Nonempty (Shot t):=by
 obtain ⟨d,h,k⟩:=exists_seq_forall_of_frequently (eventually_pos.and t.sep).frequently
 exact ⟨d,h,_,fun n => ⟨(pip_cap (k n).1).reg,t.reg,(k n).2,
  lt_add_one _,pip_pos (k n).1⟩⟩
def pipShot (t:Test F):Shot t:=Classical.choice (Shot.exists t)
def read (t:Test F) (n:ℕ):Reader A:=(t.pipShot.view n).reader T
lemma read_price (t:Test F):
  Tendsto (fun n => (t.read T n).price) atTop (𝓝 t.total):=by
 simp_rw [read,View.price]
 exact t.price.comp t.pipShot.lim
lemma read_deep (ov:Over u.p t.f):
  ∀ᶠ i in atTop, ∀ᶠ j in atTop,(u.read T j).Deep ⊤ (t.read T i).p (t.read T i).q:=by
 filter_upwards [t.pipShot.lim.eventually (aboveData ov)] with i hi
 filter_upwards [u.pipShot.lim.eventually hi] with j hj
 exact (u.pipShot.view j).split T (t.pipShot.view i) hj
lemma convergence (t:Test F) : ∃ s,Reader.Follows (t.read T) s:=by
 obtain ⟨v,ov,lim⟩:=t.high.approx
 apply exists_srep_of_stable _ (fun _ => Reader.sample_full _)
 rw [stable_iff]
 intro ε he
 have upper:=lt_add_of_pos_right t.total (half_pos he)
 obtain ⟨i,hi⟩:=((lim_total lim).eventually (gt_mem_nhds upper)).exists
 obtain ⟨n,hn⟩:=eventually_atTop.mp ((read_deep T (ov i)).and
  ((t.read_price T).eventually (le_mem_nhds (sub_lt_self t.total (half_pos he)))))
 refine ⟨n,fun a ha b hb => ?_⟩
 obtain ⟨j,da,db,c⟩:=((hn a ha).1.and ((hn b hb).1.and
  (((v i).read_price T).eventually (ge_mem_nhds hi)))).exists
 exact (da.xle_rev.trans db.xle).weaken (by linarith [(hn a ha).2])
def step (t:Test F):Stride A:=(t.convergence T).choose
lemma follows (t:Test F):Reader.Follows (t.read T) (t.step T):=
 (t.convergence T).choose_spec
lemma charge (t:Test F):(t.step T).charge=t.total:=
 (t.follows T).charge (t.read_price T)
lemma change_hit (t:Test F) {E} (le:F≤E)
  (hp:p.Regular E) (hq:q.Regular E)
  (h : ∀ᶠ e in 𝓝[>] 0,Into E p q (pip F e) t.p):
  Hit T E p q (t.step T):=by
 intro v d hd hw
 apply (t.follows T).upper
 filter_upwards [t.pipShot.lim.eventually h] with n g
 have v:=t.pipShot.view n
 have k:=View.mk (v.left.mono le) (v.right.mono le) v.sep v.wide v.pos
 exact k.deep T hp hq hd hw g
lemma lower (t:Test F) (hp:p.Regular F) (hq:q.Regular F)
  (h : ∀ᶠ e in 𝓝[>] 0,Into F (pip F e) t.p p q) (w:ℝ):
  K T w q≤K T w p⊔act (t.step T) ⊤:=
 (t.follows T).lower ((t.pipShot.lim.eventually h).mono fun n g =>
  (t.pipShot.view n).shallow T hp hq w g)
lemma over_hit (ov:Over u.p t.f):
  ∀ᶠ d in 𝓝[>] 0,Hit T F (pip F d) t.p (u.step T):=by
 filter_upwards [eventually_pos,aboveData ov] with d hd g
 exact u.change_hit T le_rfl (pip_cap hd).reg t.reg g
lemma detect (t:Test F) {s:Stride A}
  (h : ∀ᶠ d in 𝓝[>] 0,Hit T F (pip F d) t.p s):
  t.step T ≤ s:=
 (t.follows T).detect ((t.pipShot.lim.eventually h).mono fun n hn =>
  hn.wide (t.pipShot.view n).wide)
lemma step_le (ov:Over u.p t.f):
  t.step T≤u.step T:=t.detect T (over_hit T ov)
open Flux
lemma step_approx (t:Test F):
  ∃ v:ℕ → Test F,(∀ n,Over (v n).p t.f) ∧
   Tendsto (fun n => embed ((v n).step T)) atTop (𝓝 (embed (t.step T))):=by
 obtain ⟨v,ov,lim⟩:=t.high.approx
 refine ⟨v,ov,?_⟩
 rw [tendsto_iff_dist_tendsto_zero, ← sub_self t.total]
 apply ((lim_total lim).sub_const _).congr
 intro n
 rw [dist_eq_norm,norm_nonneg_eq (sub_nonneg.mpr (embed_le.mpr (step_le T (ov n)))),
  map_sub,charge_embed,charge_embed,Test.charge,Test.charge]
lemma step_mono (le:t.f≤u.f):t.step T≤u.step T:=by
 obtain ⟨v,ov,lim⟩:=u.step_approx T
 exact embed_le.mp (ge_of_tendsto lim (.of_forall fun n =>
  embed_le.mpr (step_le T ((ov n).mono le))))
lemma step_add (t u:Test F):(t+u).step T=t.step T+u.step T:=by
 apply Stride.eq_of_charge
 · obtain ⟨v,ov,lim⟩:=t.step_approx T
   obtain ⟨w,ov',lim'⟩:=u.step_approx T
   rw [← embed_le,map_add]
   refine ge_of_tendsto (lim.add lim') (.of_forall fun n => ?_)
   rw [← map_add,embed_le]
   apply detect
   filter_upwards [eventually_pos,over_hit T (ov n),over_hit T (ov' n)] with d hd h k
   exact h.add k (pip_cap hd).reg t.reg u.reg
 · simp only [Stride.charge_add,Test.charge,total,add_f]
   exact (integral_add t.high.integrable u.high.integrable).ge
lemma into_ray (t : Test F) : ∃ s : Ray A, 0 ≤ s ∧ s.step = t.step T := by
 let f (a:ℝ):=(t.scale a⁺ (posPart_nonneg a)).step T
 have e a (h:0≤a):f a=(t.scale a h).step T:=by
  dsimp only [f]
  congr 1
  exact Test.ext (by simp [h])
 suffices hs : ∃ s : Ray A, 0 ≤ s ∧ cost s = t.total ∧
   ∀ a:ℝ,0≤a → (a•s).step=f a by
  obtain ⟨s,ns,_,k⟩:=hs
  refine ⟨s,ns,?_⟩
  simpa [e 1 zero_le_one,show t.scale 1 zero_le_one=t from Test.ext (by simp)]
   using k 1 zero_le_one
 apply Ray.realize
 · intro a b ha le
   rw [e _ ha,e _ (ha.trans le)]
   exact step_mono T (fun x => mul_le_mul_of_nonneg_right le (t.nonneg x))
 · intro a ha
   rw [e _ ha,Test.charge,total,total]
   exact integral_const_mul ..
 · have add {a b} (ha:0≤a) (hb:0≤b):f (a+b)=f a+f b:=by
    rw [e _ ha,e _ hb,e _ (add_nonneg ha hb), ← step_add]
    congr 1
    exact Test.ext (add_smul a b t.p)
   intro n a ha
   induction n with
   | zero => simpa using (add (a:=0) le_rfl le_rfl).symm
   | succ n ih => rw [succ_nsmul,succ_nsmul,add (nsmul_nonneg ha n) ha,ih]
end Test
structure Spectrum (F:Level) where
 D:(F.Time →₁[gammaTotal F] ℝ) →L[ℝ] Ray A
 test (t:Test F):(D t.cls).step=t.step T
 charge (x):cost (D x)=L1.integralCLM x
 bound (x) : ‖D x‖ ≤ ‖x‖
 positive (x):0≤x → 0≤D x
def spectrum (F:Level):Spectrum T F:=Classical.choice (by
 choose d nn step using fun t:Test F => t.into_ray T
 have c t:cost (d t)=t.total:=by
  rw [← Ray.step_charge (nn _),step,Test.charge]
 refine (Test.extension d ?_ c ?_).elim fun D ⟨g,h,b,n⟩ =>
  ⟨D,fun t => by rw [g,step],h,b,n⟩
 · intro t u le
   rw [← Ray.step_le_iff (nn _),step,step]
   exact Test.step_mono T le
 · intro t u
   rw [le_antisymm_iff, ← Ray.step_le_iff (add_nonneg (nn _) (nn _)),
    ← Ray.step_le_iff (nn _),Ray.step_add (nn _) (nn _)]
   simp [step,Test.step_add])
open scoped Classical in
def depth (f:F.Time → ℝ):Ray A:=
 if i:Integrable f (gammaTotal F) then (spectrum T F).D (i.toL1 f) else 0
variable {f g:F.Time → ℝ}
lemma depth_eq (i:Integrable f (gammaTotal F)):
  depth T f=(spectrum T F).D (i.toL1 f):=by rw [depth,dite_eq_left i]
lemma cost_depth (h:High f):cost (depth T f) = ∫ x,f x ∂(gammaTotal F):=by
 rw [depth_eq T h.integrable,(spectrum T F).charge, ← L1.integral_eq,
  L1.integral_eq_integral]
 exact integral_congr_ae h.integrable.coeFn_toL1
lemma depth_nn (h:High f):0≤depth T f:=by
 rw [depth_eq T h.integrable]
 apply (spectrum T F).positive
 rw [← Lp.coeFn_nonneg]
 filter_upwards [h.integrable.coeFn_toL1] with x e
 exact (h.nonneg x).trans_eq e.symm
lemma depth_mono (h:High f) (k:High g) (le:f≤g):depth T f≤depth T g:=by
 rw [depth_eq T h.integrable,depth_eq T k.integrable,← sub_nonneg, ← map_sub]
 apply (spectrum T F).positive
 rw [sub_nonneg, ← Lp.coeFn_le]
 filter_upwards [h.integrable.coeFn_toL1,k.integrable.coeFn_toL1] with x e d
 exact e.trans_le ((le x).trans_eq d.symm)
lemma depth_test (t:Test F):(depth T t.f).step=t.step T:=by
 rw [depth_eq T t.high.integrable]
 exact (spectrum T F).test _
lemma depth_approx (h:High f):
  ∃ t:ℕ → Test F,(∀ n,Over (t n).p f) ∧
   Tendsto (fun n => depth T (t n).f) atTop (𝓝 (depth T f)):=by
 obtain ⟨t,ov,lim⟩:=h.approx
 refine ⟨t,ov,?_⟩
 rw [depth_eq T h.integrable]
 exact ((spectrum T F).D.continuous.continuousAt.tendsto.comp lim).congr
  (fun n => (depth_eq T (t n).high.integrable).symm)
variable {X J:Set F.Time} {x:F.Time} {a b r:ℝ}
lemma depth_upper (h:High f)
  (hp:Cap F p a) (hq:q.Regular F) (cx:IsCompact X)
  (hx:On p X) (hr : ∀ x∈X,x.t≤r)
  (fee : ∀ x∈X, ∀ z,0<q.down F z → (a+q.down F z)*Real.exp r≤f (x⁻¹*z)):
  Cover T F p q (depth T f):=by
 obtain ⟨t,ov,lim⟩:=depth_approx T h
 refine Cover.lim lim (.of_forall fun n => ?_)
 rw [Cover,depth_test]
 exact (t n).change_hit T le_rfl hp.reg hq ((ov n).into (t n).reg hp hq cx hx hr fee)
lemma shrink (h:Center q x) {ε:ℝ} (he:0<ε):
  ∀ᶠ δ in 𝓝[>] 0, ∀ p,Thin p x δ →
   ∀ ⦃w d⦄,Profile.Regular F d → (d+p+q).mu<w →
   let contact:=K T w (d+p)⊔K T w (d+q)
   let band:=K T w (d+p)⊔slide (depth T (view q x)) (K T w d)
   GLE contact band (p.mu*ε)∧GLE band contact (p.mu*ε):=by
 obtain ⟨t,ov,lim⟩:=depth_approx T h.high
 obtain ⟨n,cheap⟩:=((cost.continuous.continuousAt.tendsto.comp lim).eventually
  (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))).exists
 filter_upwards [h.sep,(ov n).thin (t n).reg h.reg,h.price_total (half_pos he)]
  with δ sep thin price p ht w d hd hw
 have cov:Cover T F p q (depth T (t n).f):=by
  rw [Cover,depth_test]
  exact (t n).change_hit T le_rfl ht.cap.reg h.reg (thin p ht)
 have hi:=depth_mono T h.high (t n).high ((ov n).le (t n).reg)
 have m:=seam_mark T hd ht.cap.reg h.reg (sep p ht) hw
 have lo:p.mu*cost (depth T (view q x))≤p.contact q+p.mu*(ε/2):=by
  rw [cost_depth T h.high, ← pred]
  linarith [(abs_le.mp (price p ht)).1]
 obtain ⟨u,v⟩:=m.shrink (depth_nn T h.high) hi (cov.after hd hw) cheap lo
 exact ⟨u,v.weaken (mul_le_mul_of_nonneg_left (half_le_self he.le) m.nn)⟩
def xi (J:Set F.Time):=depth T (J.indicator fun _ => 1)
lemma xi_nn (h:Good J):0≤xi T J:=depth_nn T (h.high zero_le_one)
lemma cost_xi (h:Good J):cost (xi T J)=(gammaTotal F).real J:=by
 rw [xi,cost_depth T (h.high zero_le_one),integral_indicator h.meas,
  setIntegral_const,smul_eq_mul,mul_one]
lemma depth_ind (h:Good J) (hb:0≤b):
  depth T (J.indicator fun _ => b)=b•xi T J:=by
 rw [depth_eq T (h.high hb).integrable,xi,depth_eq T (h.high zero_le_one).integrable,
  ← map_smul, ← Integrable.toL1_smul]
 congr 2
 ext z; by_cases z∈J <;> simp [*]
lemma xi_lower (hp:Cap F p a) (hq:q.Regular F)
  (cx:IsCompact X) (hx:On p X) (hr : ∀ x∈X,r≤x.t)
  (floor:Floor q (X*J) b) (hJ:Good J) (w:ℝ):
  K T w q≤K T w p⊔slide (((b-a)*Real.exp r)•xi T J) ⊤:=by
 apply le_band_of_lim (l:=𝓝[<] ((b-a)*Real.exp r))
  ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const _)
 filter_upwards [self_mem_nhdsWithin] with k hk
 rcases le_total k 0 with kn|kn
 · refine le_top.trans (le_sup_of_le_right ?_)
   simpa [slide_zero] using slide_anti (⊤:Realm (T.obj w))
    (smul_nonpos_of_nonpos_of_nonneg kn (xi_nn T hJ))
 obtain ⟨d,pos,good,key⟩:=(eventually_pos.and (hJ.tube_eventually.and
  (from_floor hp hq cx hx hr hJ floor hk))).exists
 obtain ⟨v,hv,onv,fl,c⟩:=plateau_cont hJ.1 pos kn
 let t:Test F:=⟨v,hv.reg,c,notMem_tsupport_iff_eventuallyEq.mp (good.tsupp onv).2⟩
 have l:k•xi T J≤depth T t.f:=by
  rw [← depth_ind T hJ kn]
  apply depth_mono T (hJ.high kn) t.high
  exact Set.indicator_le' (fun _ hx => fl hx) (fun _ _ => t.nonneg _)
 refine (t.lower T hp.reg hq (key v hv onv) w).trans (sup_le_sup le_rfl ?_)
 rw [← depth_test]
 exact slide_anti ⊤ l
lemma Test.projection_le {E} (le:F≤E) (t:Test F):
  depth T (t.raise le).f≤depth T t.f:=by
 obtain ⟨v,ov,lim⟩:=depth_approx T t.high
 refine ge_of_tendsto lim (.of_forall fun n => ?_)
 rw [← Ray.step_le_iff (depth_nn T (v n).high),depth_test,depth_test]
 apply Test.detect
 filter_upwards [Test.aboveData (ov n),eventually_pos] with d h hd
 apply (v n).change_hit T le (pip_cap hd).reg (t.raise le).reg
 filter_upwards [h] with e into
 obtain ⟨g,hg,pair,cmp⟩:=into
 refine ⟨g,hg.mono le,?_,cmp⟩
 intro x y xp yp
 have low:=pip_le le hd x
 exact (add_le_add (mul_le_mul_of_nonneg_left low x.R_pos.le) le_rfl).trans
  (pair x y (xp.trans_le low) yp)
lemma xi_preimage {E} (le:F≤E) (hJ:Good J):
  xi T (Level.restrTime le ⁻¹' J)=xi T J:=by
 apply eq_of_cost
 · obtain ⟨t,ov,lim⟩:=depth_approx T (hJ.high zero_le_one)
   refine ge_of_tendsto lim (.of_forall fun n => le_trans ?_ ((t n).projection_le T le))
   apply depth_mono T ((hJ.preimage le).high zero_le_one) ((t n).raise le).high
   intro x
   rw [Test.raise_f]
   exact (ov n).le (t n).reg (Level.restrTime le x)
 · rw [cost_xi T hJ,cost_xi T (hJ.preimage le),Measure.real,
    gammaTotal_preimage_restr le hJ.meas hJ.2]
   rfl
end Wild
end BSD.P2
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real
open scoped Pointwise
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable [T.Detection]
variable {F E:Level} {w:ℝ}
variable {d:ℝ}
lemma mesh_steps (hd:0<d) (P:ℝ → Prop) (h0:P 0)
  (step : ∀ r t:ℝ,0≤r → r≤t → t≤1 → t-r≤d → P r → P t):
  P 1:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (1/d)
 suffices h : ∀ (k:ℕ) t,0≤t → t≤1 → t≤k*d → P t from
  h n 1 zero_le_one le_rfl ((div_lt_iff₀ hd).mp hn).le
 intro k
 induction k with
 | zero =>
   intro t ht _ hle
   simp only [Nat.cast_zero,zero_mul] at hle
   simpa [hle.antisymm ht] using h0
 | succ k ih =>
   intro t ht h1 hle
   rcases le_total t (k*d) with h | h
   · exact ih t ht h1 h
   · refine step _ t (by positivity:0≤k*d) h h1 ?_
      (ih _ (by positivity) (h.trans h1) le_rfl)
     rw [Nat.cast_succ] at hle
     linarith
section
variable {α:Type*} [Lattice α] [IsModularLattice α] {x y z a b:α}
lemma half_le (h:x≤a⊔b) (k:a⊓(x⊔b)≤z):
  x≤a⊓z⊔b:=by
 have e:x⊔b=(b⊔a)⊓(x⊔b):=by
  rw [sup_comm b a,inf_eq_right.mpr (sup_le h le_sup_right)]
 refine (le_sup_left.trans e.le).trans ?_
 rw [sup_inf_assoc_of_le _ le_sup_right,sup_comm]
 exact sup_le_sup (le_inf inf_le_left k) le_rfl
lemma weave_half {X Z:α}
  (hd:0<d) (a b:ℝ → α)
  (h0:a 0⊓(X⊔b 0)≤Z)
  (hx : ∀ t,0≤t → t≤1 → X≤a t⊔b t)
  (cross : ∀ r t,0≤r → r≤t → t≤1 → t-r≤d →
   a r≤a t∧a t⊓(b r⊔b t)≤Z):
  a 1⊓(X⊔b 1)≤Z:=by
 apply mesh_steps hd (fun t => a t⊓(X⊔b t)≤Z) h0
 intro r t hr hs ht hm ih
 obtain ⟨ha,hc⟩:=cross r t hr hs ht hm
 refine (inf_le_inf le_rfl (sup_le_sup (half_le (hx r hr (hs.trans ht)) ih) le_rfl)).trans ?_
 rw [sup_assoc,sup_comm, ← inf_sup_assoc_of_le _ (inf_le_left.trans ha)]
 exact sup_le hc inf_le_right
lemma weave {X Z:α}
  (hd:0<d) (a b:ℝ → α)
  (h0:X≤a 0⊓Z⊔b 0)
  (h1:b 1≤Z)
  (hx : ∀ t,0≤t → t≤1 → X≤a t⊔b t)
  (cross : ∀ r t,0≤r → r≤t → t≤1 → t-r≤d →
   a r≤a t∧a t⊓(b r⊔b t)≤Z):
  X≤Z:=by
 suffices h:X≤a 1⊓Z⊔b 1 from h.trans (sup_le inf_le_right h1)
 refine half_le (hx 1 zero_le_one le_rfl) (weave_half hd a b ?_ hx cross)
 have z:=(cross 0 0 le_rfl le_rfl zero_le_one (by linarith)).2
 refine (inf_le_inf le_rfl (sup_le_sup h0 le_rfl)).trans ?_
 rw [sup_assoc,sup_comm, ← inf_sup_assoc_of_le _ inf_le_left]
 exact sup_le z inf_le_right
end
omit [Shifts A] [H.Good A] in
lemma weave_depth {B:A.C} [Bundle B] {x p:Realm B} {s:Ray A}
  (hs : 0 ≤ s) (hd : 0 < d)
  (f:ℝ → Realm B)
  (hc : ∀ t,Closed (f t))
  (anti : ∀ r t,0≤r → r≤t → f t≤f r)
  (low : ∀ r,0≤r → r≤1 → f r≤p⊔slide (r•s) ⊤)
  (up : ∀ t,0≤t → t≤1 → x≤f t⊔slide ((1+d-t)•s) ⊤):
  x≤p⊔slide s ⊤:=by
 apply weave hd (fun t => slide ((1+d-t)•s) ⊤) f
 · rw [sup_comm]
   refine (up 0 le_rfl zero_le_one).trans
    (sup_le_sup le_rfl (le_inf le_rfl ((slide_anti _ ?_).trans le_sup_right)))
   exact (one_smul ℝ s).symm.le.trans (smul_le_smul_of_nonneg_right (by linarith) hs)
 · simpa using low 1 zero_le_one le_rfl
 · intro t h k
   rw [sup_comm]
   exact up t h k
 · intro r t hr h ht hm
   refine ⟨slide_anti _ (smul_le_smul_of_nonneg_right (by linarith) hs), ?_⟩
   rw [sup_eq_left.mpr (anti r t hr h),inf_comm,(hc r).inf_slide_of_le _ le_top]
   refine (slide_mono _ (low r hr (h.trans ht))).trans ?_
   rw [slide_sup, ← add_slide (smul_nonneg (by linarith) hs) (smul_nonneg hr hs),
    ← add_smul]
   exact sup_le_sup (slide_le ..) (slide_anti _
    ((one_smul ℝ s).symm.le.trans (smul_le_smul_of_nonneg_right (by linarith) hs)))
lemma comp_via_floor {I J:Set F.Time} {a:ℝ}
  (hI:Good I) (hJ:Good J) (ha : ∀ x∈I,a≤x.t)
  {q:Profile} (hq:q.Regular F) (pos:0<d) (fl:Floor q (tube (2*d) (I*J)) (1+2*d)):
  ∀ w,K T w q≤K T w (pip F d)⊔slide (xi T I⊓(exp (a-2*d)•xi T J)) ⊤:=by
 obtain ⟨p,hp,hx,hf⟩:=plateau (tube_compact (r:=d) hI.1) pos zero_le_one
 have d0:=pos.le
 intro w
 apply weave_depth
  (le_inf (xi_nn T hI) (smul_nonneg (exp_pos _).le (xi_nn T hJ))) pos
  (fun t => K T w ((d+t)•p)) (fun t => closed_K T w _)
 · intro r t hr h
   exact K_anti T w (hp.reg.smul (add_nonneg d0 hr))
    (hp.reg.smul (add_nonneg d0 (hr.trans h)))
    (smul_le_smul_of_nonneg_right (by linarith) hp.reg.nonneg)
 · intro r hr _
   have hr':=add_nonneg d0 hr
   have floor:Floor ((d+r)•p) (bud d*I) ((d+r)*1):=
    (hf.smul hr').mono (Set.mul_subset_mul bud_wind .rfl) le_rfl
   refine (xi_lower T (pip_cap pos) (hp.reg.smul hr')
    (bud_compact pos) (pip_on pos) bud_low floor hI w).trans
    (sup_le_sup le_rfl (slide_anti _ ?_))
   rw [exp_zero,mul_one,mul_one,add_sub_cancel_left]
   exact smul_le_smul_of_nonneg_left inf_le_left hr
 · intro t ht ht1
   have hx':On ((d+t)•p) (tube (2*d) I):=
    (hx.smul _).mono (tube_tube.trans (tube_mono (by linarith) .rfl))
   have low : ∀ x∈tube (2*d) I,a-2*d≤x.t:=by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [TimeType.mul_t]; linarith [hx.1.1,ha y hy]
   have floor:Floor q (tube (2*d) I*J) (1+2*d):=by rw [tube_mul]; exact fl
   refine (xi_lower T (hp.smul (add_nonneg d0 ht)) hq
    (tube_compact hI.1) hx' low floor hJ w).trans
    (sup_le_sup le_rfl (slide_anti _ ?_))
   rw [show 1+2*d-(d+t)*1=1+d-t by ring,mul_smul]
   exact smul_le_smul_of_nonneg_left inf_le_right (by linarith)
lemma bound_test (t:Test F) {s:Ray A} {f:ℝ → Ray A}
  (lim:Tendsto f (𝓝[>] 0) (𝓝 s))
  (lower : ∀ᶠ d in 𝓝[>] 0, ∀ w,K T w t.p≤K T w (pip F d)⊔slide (f d) ⊤):
  s≤depth T t.f:=by
 obtain ⟨u,ov,hu⟩:=depth_approx T t.high
 refine ge_of_tendsto hu (.of_forall fun n => le_of_tendsto lim ?_)
 filter_upwards [eventually_pos,lower,Test.over_hit T (ov n)] with d hd low h
 have cov:Cover T F (pip F d) t.p (depth T (u n).f):=by rwa [Cover,depth_test]
 exact cov.detect (pip_cap hd).reg (pip_pos hd) (depth_nn T (u n).high) low
lemma over_floor {J:Set F.Time} {q:Profile}
  (g:Over q (J.indicator fun _ => 1)):
  ∀ᶠ d in 𝓝[>] 0,Floor q (tube (2*d) J) (1+2*d):=by
 obtain ⟨e,he,aboveData⟩:=g
 filter_upwards [small.eventually (ge_mem_nhds (half_pos he))] with d low
 rintro _ ⟨w,hw,x,hx,rfl⟩
 specialize aboveData x (by simp [hx]) w (wind_mono (by linarith) hw)
 rw [Set.indicator_of_mem hx] at aboveData
 nlinarith [one_le_exp he.le]
lemma xi_comp {I J:Set F.Time} {a:ℝ}
  (hI:Good I) (hJ:Good J) (h:Good (I*J)) (ha : ∀ x∈I,a≤x.t):
  xi T I⊓(exp a•xi T J)≤xi T (I*J):=by
 have hl:Tendsto (fun d => exp (a-2*d)) (𝓝[>] 0) (𝓝 (exp a)):=by
  simpa using ((small.const_mul 2).const_sub a).rexp
 obtain ⟨t,ov,lim⟩:=depth_approx T (h.high zero_le_one)
 refine ge_of_tendsto lim (.of_forall fun n => bound_test T (t n)
  (tendsto_const_nhds.inf_nhds (hl.smul_const (xi T J))) ?_)
 filter_upwards [eventually_pos,over_floor (ov n)] with d hd fl
 exact comp_via_floor T hI hJ ha (t n).reg hd fl
end BSD.P2.Wild
end CurveBSD
end
end
section
open CurveBSD
namespace CurveBSD.BSD.P2.TimeCell
open CurveBSD
open Set Real
lemma hasVariation_cutProfile (c:TimeCell) (e:Cut):
  (c.cutProfile e).HasVariation (3*exp (c.b/2)):=by
 let f (t:ℝ):=exp (t/2)
 have hf:Monotone f:=fun _ _ h ↦ exp_le_exp.mpr (by gcongr)
 have hf' {t} (ht:t∈c.span e):=hf (c.span_subset_Icc e ht).2
 have hb:=exp_pos (c.b/2)
 intro g
 by_cases hg:c.F.res g=c.g
 · have he:(fun t ↦ (c.cutProfile e).bal ⟨t,g⟩)=(c.span e).indicator f:=by
    ext t
    rw [Profile.bal,cutProfile_apply]
    by_cases ht:t∈c.span e
    · rw [indicator_of_mem (show (⟨t,g⟩:TimeAxis)∈c.window e from ⟨ht,hg⟩),
       Pi.one_apply,mul_one,indicator_of_mem ht]
    · rw [indicator_of_notMem (show (⟨t,g⟩:TimeAxis)∉c.window e from fun h ↦ ht h.1),
       mul_zero,indicator_of_notMem ht]
   rw [he]
   have hv:=(hf.monotoneOn _).variationBound hb.le
    (fun _ _ ↦ (exp_pos _).le) (fun _ h ↦ hf' h)
   have ho:(c.span e).OrdConnected:=by cases e <;> simp [span] <;> infer_instance
   refine (hv.indicator ho hb.le (fun t ht ↦ ?_)).mono (by linarith)
   simpa [f,abs_of_pos (exp_pos _)] using hf' ht
 · have he:(fun t ↦ (c.cutProfile e).bal ⟨t,g⟩)=fun _ ↦ 0:=by
    ext t
    rw [Profile.bal,cutProfile_apply,indicator_of_notMem
     (show (⟨t,g⟩:TimeAxis)∉c.window e from fun h ↦ hg h.2),mul_zero]
   rw [he]
   exact (VariationBound.const _ _).mono (by positivity)
lemma energy_cutProfile_le:
  ∃ C>0, ∀ c:TimeCell,c.dur≤1 → ∀ e,
   (c.cutProfile e).energy≤C *
    (log |(NumberField.discr c.F:ℝ)| / c.F.degree+log (2+1/c.dur)) *
    exp c.b*c.mass:=by
 obtain ⟨C,hC,h⟩:=Profile.energy_cell
 refine ⟨9*C,by positivity,fun c hc e ↦ ?_⟩
 have hs (z) (hz:c.cutProfile e z≠0):
   c.F.res z.g=c.g∧z.t∈Icc c.a (c.a+c.dur):=by
  have hm:z∈c.window e:=mem_of_indicator_ne_zero hz
  rw [dur,add_sub_cancel]
  exact ⟨hm.2,c.span_subset_Icc e hm.1⟩
 refine (h c.F _ (c.atLevel_cutProfile e) _ ⟨c.dur_pos,hc⟩ c.a c.g _ hs
  (c.hasVariation_cutProfile e)).trans (le_of_eq ?_)
 rw [mass,mul_pow, ← exp_nat_mul]
 push_cast
 ring_nf
end CurveBSD.BSD.P2.TimeCell
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.Bound P1.Room
namespace Seam
namespace Reserve
variable (T:ℝ) (i:Fin 3) (v:Bool)
def center:ℝ:=(room_bank T i v 1 le_rfl).choose
def bankBump:Seam:=bump (center T i v) (1/2)
def fund:Seam:=(bankBump T i v).cover T i v
variable {I:Type} {u T:I → ℝ}
end Reserve
variable (p:Seam) (d T:ℝ) (i:Fin 3) (v:Bool)
variable {p d T i v}
variable (p d) (L:ℝ)
variable {p d L}
namespace WeakCtrl
variable {I:Type} {u d T L:I → ℝ} {p:I → Seam}
end WeakCtrl
lemma exists_null_plateau (L:ℝ):
  ∃ p:Seam,0≤p∧p∈nulls Seam∧(∀ F,p.AtLevel F) ∧
   (∀ z:TimeAxis, |z.t| ≤ L → p z=1)∧p.HasDecay 2:=by
 let b:=plateau (-L-1) (-L) L (L+1)
 refine ⟨b.cover L 0 false,(plateau_nonneg _ _ _ _).trans (le_cover _ _ _ _),
  cover_nulls b L 0 false,fun _ => cover_atLevel (plateau_atLevel ..) .., fun z hz => ?_,
  (b.smooth.hasDecay_of_compact (plateau_compact ..) _).add (panel_decay ..)⟩
 have hn:(-b).panel L 0 false z=0:=by
  by_contra h
  linarith [panel_above h,(abs_le.mp hz).2]
 simp only [cover,toProfile_add,Profile.add_apply,hn,add_zero]
 exact plateau_one (by linarith) (by linarith) (abs_le.mp hz)
open Filter
end Seam
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory H Filter Topology
universe u
variable {A:Arith.{u}}
namespace Realm
variable {X:A.C} {a b c:Realm X}
def Accounts (a b:Realm X):Prop:=wt (a⊔b)=wt b
lemma Accounts.gle (h:Accounts a b):GLE a b (gap a b):=⟨h,le_rfl⟩
lemma Accounts.left (h:Accounts a b) (k:c≤a):Accounts c b:=
 (h.gle.mono k le_rfl).fin
lemma Accounts.right (h:Accounts a b) (k:b≤c):Accounts a c:=
 (h.gle.mono le_rfl k).fin
lemma nested_accounts (k:b≤a) (h:wt b=wt a):Accounts a b:=by
 rwa [Accounts,sup_eq_left.mpr k,eq_comm]
lemma nested_gap (k:b≤a):gap a b=valn a-valn b:=by
 rw [gap,sup_eq_left.mpr k]
variable [Bundle X] {s t:Ray A}
def duty (s:Ray A) (a b:Realm X):ℝ:=gap a (b⊔slide s a)
lemma gle_duty (s:Ray A) (a b:Realm X):GLE a (b⊔slide s a) (duty s a b):=
 ((nested_accounts (slide_le s a) (wt_slide ..)).right le_sup_right).gle
lemma duty_nonneg (s:Ray A) (a b:Realm X):0≤duty s a b:=
 (gle_duty s a b).nonneg
lemma duty_mono (le:s≤t) (a b:Realm X):duty s a b≤duty t a b:=
 ((gle_duty t a b).mono le_rfl (sup_le_sup le_rfl (slide_anti _ le))).le
lemma duty_le (s:Ray A) (h:Accounts a b):duty s a b≤gap a b:=
 (h.gle.mono le_rfl le_sup_left).le
lemma duty_balance (s:Ray A) (a b:Realm X):
  duty s a b+gap (slide s a) b=gap a b:=by
 rw [duty,gap,sup_comm b,← sup_assoc,sup_eq_left.mpr (slide_le ..),gap,gap]
 ring
lemma duty_lip (s:Ray A) (a:Realm X) {r:ℝ} (h:GLE b c r):
  duty s a c≤duty s a b+r:=
 ((gle_duty s a b).trans (h.sup_right _)).le
lemma duty_shuttle (s:Ray A) (a b:Realm X):
  duty s (a⊔b) b=duty s a (a⊓b):=by
 rw [duty,duty,slide_sup,sup_comm (slide _ _), ← sup_assoc,
  sup_eq_left.mpr (slide_le _ b),inf_comm,sup_comm (b⊓a),
  ← sup_inf_assoc_of_le b (slide_le ..),sup_comm (slide _ _)]
 let d:=b⊔slide s a
 change gap (a⊔b) d=gap a (d⊓a)
 rw [gap,gap,sup_assoc,sup_eq_right.mpr (show b≤d from le_sup_left),
  sup_eq_left.mpr (show d⊓a≤a from inf_le_right),sup_comm]
 linarith [valn_modular d a]
lemma duty_chain (s:Ray A) (le:b≤a) (c:Realm X):
  duty s a c≤duty s a b+duty s b c:=by
 refine ((gle_duty s a b).trans ?_).le
 have h:=(gle_duty s b c).mono le_rfl (sup_le_sup le_rfl (slide_mono s le))
 simpa [sup_assoc] using h.sup_right (slide s a)
lemma chain_duty (hs : 0 ≤ s) (ba : b ≤ a) (cb : c ≤ b) (h : Accounts a c) :
  duty s a b+duty s b c≤duty (s+s) a c:=by
 have h₁:=((h.right cb).left (slide_le s a)).gle.slide s
 rw [← add_slide hs hs] at h₁
 have h₂:=(h.left ((slide_le s b).trans ba)).gle
 have ht:gap a c=gap a b+gap b c:=by
  rw [nested_gap (cb.trans ba),nested_gap ba,nested_gap cb]; ring
 linarith [(h₁.trans h₂).le,duty_balance s a b,duty_balance s b c,duty_balance (s+s) a c]
def lens (s:Ray A) (a b:Realm X):ℝ := ⨆ n:ℕ,duty (n•s) a b
lemma lens_nonneg (s:Ray A) (a b:Realm X):0≤lens s a b:=
 Real.iSup_nonneg fun _ => duty_nonneg ..
lemma lens_le (s:Ray A) (h:Accounts a b):lens s a b≤gap a b:=
 ciSup_le fun _ => duty_le _ h
lemma duty_bdd (s:Ray A) (h:Accounts a b):
  BddAbove (Set.range fun n:ℕ => duty (n•s) a b):=
 ⟨gap a b,Set.forall_mem_range.mpr fun _ => duty_le _ h⟩
lemma duty_len (s:Ray A) (h:Accounts a b) (n:ℕ):
  duty (n•s) a b≤lens s a b:=
 le_ciSup (duty_bdd s h) n
lemma tendsto_lens (hs : 0 ≤ s) (h : Accounts a b) :
  Tendsto (fun n:ℕ => duty (n•s) a b) atTop (𝓝 (lens s a b)):=
 tendsto_atTop_ciSup (fun _ _ le => duty_mono (nsmul_le_nsmul_left hs le) _ _) (duty_bdd s h)
lemma lens_lip (s:Ray A) (h:Accounts a b) {r:ℝ} (le:GLE b c r):
  lens s a c≤lens s a b+r:=
 ciSup_le fun n => (duty_lip _ _ le).trans (add_le_add (duty_len s h n) le_rfl)
lemma lens_chain (hs : 0 ≤ s) (ba : b ≤ a) (cb : c ≤ b) (h : Accounts a c) :
  lens s a c=lens s a b+lens s b c:=by
 have ab:=h.right cb
 have bc:=h.left ba
 refine le_antisymm (ciSup_le fun n => (duty_chain _ ba c).trans
  (add_le_add (duty_len _ ab n) (duty_len _ bc n))) ?_
 apply le_of_tendsto ((tendsto_lens hs ab).add (tendsto_lens hs bc))
 exact Eventually.of_forall fun n => (chain_duty (nsmul_nonneg hs n) ba cb h).trans
  (by rw [← add_nsmul]; exact duty_len _ h _)
lemma lens_filtration (hs : 0 ≤ s) (ba : b ≤ a) (ca : c ≤ a) (h : Accounts a c) :
  lens s a c=lens s a (b⊔c)+lens s b (b⊓c):=by
 rw [lens_chain hs (sup_le ba ca) le_sup_right h]
 simp only [lens,duty_shuttle]
lemma duty_coin [Shifts A] {F:Level} (v:Place F) {u:ℝ} (hu:0≤u)
  (a b:Subobject X):
  duty (u•coin A F v) (orig a) (orig b)=(A.shiftAt F v u).redGap a b:=by
 rw [duty,coin_slide _ hu,← orig_sup,gap_orig,Depth.redGap]
lemma lens_coin [Shifts A] {F:Level} (v:Place F) {a b:Subobject X}
  (h:liftCut a≤liftCut b):
  lens (coin A F v) (orig a) (orig b)=(A.shiftAt F v).localGap a b:=by
 have h':Accounts (orig a) (orig b):=by
  simp only [Accounts,← orig_sup,wt_orig,vol,← size_liftCut,liftCut_sup,sup_eq_right.mpr h]
 exact tendsto_nhds_unique (tendsto_lens (coin_nonneg ..) h')
  (((Shift.tendsto_localGap _ h).comp tendsto_natCast_atTop_atTop).congr fun n => by
   rw [← Nat.cast_smul_eq_nsmul ℝ,duty_coin v (Nat.cast_nonneg _)]; rfl)
end Realm
open Realm Tape
lemma Mark.accounts {X:A.C} [Bundle X] {b a x:Realm X} {m p:ℝ}
  (h:Mark b a x m p):Accounts b x:=nested_accounts h.above h.full
lemma Mark.gap_eq {X:A.C} [Bundle X] {b a x:Realm X} {m p:ℝ}
  (h:Mark b a x m p):gap b x=p:=(nested_gap h.above).trans h.price
lemma Mark.duty_band {X:A.C} [Bundle X] {b a x:Realm X} {m p:ℝ}
  (h : Mark b a x m p) {s t : Ray A} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  duty t b (a⊔slide s b)=m*cost (s⊓t):=by
 rw [duty,sup_assoc,← inf_slide]
 exact (h.band (le_inf hs ht)).gap_eq
variable [Shifts A] (T:Tape A) [T.Good]
variable {F:Level} {w:ℝ} {P Q R S D:Rx} {s:Ray A}
def event (s:Ray A) (w:ℝ) (D P Q:Rx):=
 lens s (L T w D) (orig (T.sumKernel w D P Q))
lemma event_symm (s:Ray A) (w:ℝ) (D P Q:Rx):
  event T s w D P Q=event T s w D Q P:=by rw [event,sumKernel_comm]; rfl
lemma event_nonneg (s:Ray A) (w:ℝ) (D P Q:Rx):
  0≤event T s w D P Q:=lens_nonneg ..
variable [H.Good A] [T.Detection]
lemma event_coin (h:Square F w D P Q) (v:Place F):
  event T (coin A F v) w D P Q=T.placeLen w D P Q v:=
 lens_coin v (h.full T)
lemma event_le (h:Square F w D P Q) (s:Ray A):
  event T s w D P Q≤P.contact Q:=
 (lens_le s (mark T h).accounts).trans_eq (mark T h).gap_eq
lemma event_mono (h:Square F w D P Q) (k:Square F w D R S)
  (r:R≤P) (u:S≤Q) (s:Ray A):
  event T s w D R S≤event T s w D P Q ∧
  R.contact S-event T s w D R S≤P.contact Q-event T s w D P Q:=by
 let m:=mark T h
 let m':=mark T k
 have le:=orig_mono (h.sum_anti T k r u)
 refine ⟨(lens_lip s m.accounts (GLE.of_le le)).trans_eq (add_zero _), ?_⟩
 unfold event
 suffices g:GLE (orig (T.sumKernel w D R S)) (orig (T.sumKernel w D P Q))
   (P.contact Q-R.contact S) by
  linarith [lens_lip s m'.accounts g]
 rw [gle_nested le,m.full,m'.full]
 exact ⟨rfl,by linarith [m.price,m'.price]⟩
lemma event_add (hs : 0 ≤ s) (h : Square F w D (P+R) Q) (hp : P.Reg F) (hr : R.Reg F) :
  event T s w D (P+R) Q=event T s w D P Q+event T s w (D+P) R Q:=by
 unfold event L
 rw [← h.sum_first T hp hr, ← h.sum_second T hp hr,orig_sup,orig_inf]
 exact lens_filtration hs (orig_mono ((h.first hp hr).le_left T))
  (mark T h).above (mark T h).accounts
open MeasureTheory MeasureTheory Rx
variable {d p p':Profile}
structure Charge (F:Level) (w:ℝ) (Q:Rx) where
 f:Rx → Rx → ℝ
 nn {D P:Rx}:Square F w D P Q → 0≤f D P
 add {D P R:Rx}:Square F w D (P+R) Q → P.Reg F → R.Reg F →
  f D (P+R)=f D P+f (D+P) R
 mono {D P R:Rx}:Square F w D P Q → Square F w D R Q → R≤P → f D R≤f D P
def eventCharge (F : Level) (w : ℝ) (Q : Rx) (hs : 0 ≤ s) : Charge F w Q where
 f D P:=event T s w D P Q
 nn _:=event_nonneg ..
 add:=event_add T hs
 mono h k le:=(event_mono T h k le le_rfl s).1
def remainderCharge (F : Level) (w : ℝ) (Q : Rx) (hs : 0 ≤ s) : Charge F w Q where
 f D P:=P.contact Q-event T s w D P Q
 nn h:=sub_nonneg.mpr (event_le T h _)
 add h hp hr:=by
  rw [event_add T hs h hp hr,Rx.contact_add_left hp.reg.bv hr.reg.bv h.right.reg.bv]
  ring
 mono h k le:=(event_mono T h k le le_rfl s).2
namespace Charge
variable (C:Charge F w Q) {δ:ℝ}
def Floor (δ:ℝ) (x:F.Time) (c:ℝ):Prop:=
 ∀ ⦃d p⦄,Square F w (ofSeam d) (ofSeam p) Q → Thin p x δ →
  p.mu*c≤C.f (ofSeam d) (ofSeam p)
def Bound (δ:ℝ) (p:Profile) (r:ℝ):Prop:=
 ∃ f:F.Time → ℝ,0≤f∧Integrable f∧(∫ x,f x)≤r ∧
  ∀ᵐ x, ∀ c,C.Floor δ x c → p.down F x*c≤f x
structure Covered (δ:ℝ) (p:Profile):Prop where
 reg:p.Regular F
 ok ⦃d:Profile⦄:Square F w (ofSeam d) (ofSeam p) Q →
  C.Bound δ p (C.f (ofSeam d) (ofSeam p))
lemma zeroBound {r} (hr:0≤r) (hp:p.down F =ᵐ[volume] 0):
  C.Bound δ p r:=
 ⟨0,le_rfl,integrable_zero _ _ _,by simpa,hp.mono fun x hx c _ => by simp [hx]⟩
lemma zeroCovered:C.Covered δ 0:=
 ⟨.zero,fun _ h => zeroBound C (C.nn h) .rfl⟩
variable {C}
lemma Covered.add (hp:C.Covered δ p) (hq:C.Covered δ p'):
  C.Covered δ (p+p'):=by
 refine ⟨hp.reg.add hq.reg,fun d h => ?_⟩
 rw [ofSeam_add] at h ⊢
 have r:=Reg.ofSeam hp.reg
 have r':=Reg.ofSeam hq.reg
 obtain ⟨f,n,i,l,hf⟩:=hp.ok (h.first r r')
 have s:=h.second r r'
 rw [← ofSeam_add] at s
 obtain ⟨g,m,j,l',hg⟩:=hq.ok s
 rw [C.add h r r',← ofSeam_add]
 refine ⟨f+g,add_nonneg n m,i.add j,(integral_add i j).trans_le (add_le_add l l'),?_⟩
 filter_upwards [hf,hg] with x hf hg c hc
 change (p.down F x+p'.down F x)*_≤_
 rw [add_mul]
 exact add_le_add (hf c hc) (hg c hc)
variable (C)
lemma covered_of_thin (hp:p.Regular F)
  (small : ∀ x,p.down F x≠0 → Thin p x δ):
  C.Covered δ p:=by
 refine ⟨hp,fun d h => ?_⟩
 have nn (x):0≤p.down F x:=hp.nonneg _
 have i:=p.integrable_down F
 rcases (Profile.mu_nonneg hp.nonneg).eq_or_lt with e | pos
 · rw [hp.atLevel.mu_eq] at e
   exact C.zeroBound (C.nn h) ((integral_eq_zero_iff_of_nonneg nn i).mp e.symm)
 refine ⟨fun x => p.down F x*(C.f (ofSeam d) (ofSeam p)/p.mu),
  fun x => mul_nonneg (nn x) (div_nonneg (C.nn h) pos.le),i.mul_const _,?_,?_⟩
 · rw [integral_mul_const,← hp.atLevel.mu_eq,mul_div_cancel₀ _ pos.ne']
 refine .of_forall fun x c hc => ?_
 by_cases ne:p.down F x=0
 · simp [ne]
 exact mul_le_mul_of_nonneg_left ((le_div_iff₀' pos).mpr (hc h (small x ne))) (nn x)
lemma slat {I:Strip F} {a:ℝ} (ha:0≤a) (pos:0<δ) (fit:I.b-I.a≤δ):
  C.Covered δ (a•I.slat):=by
 classical
 obtain ⟨n,hn⟩:=exists_nat_gt (a/δ)
 have nz:0<(n:ℝ):=lt_of_le_of_lt (by positivity) hn
 let b:=a/n
 have lo:0≤b:=by unfold b; positivity
 have hi:b≤δ:=(div_le_iff₀ nz).mpr ((div_lt_iff₀' pos).mp hn).le
 have hp:=I.regular.smul lo
 have h:C.Covered δ (b•I.slat):=by
  apply C.covered_of_thin hp
  intro x hx
  have core {x} (k:(b•I.slat).down F x≠0):x∈I.core:=
   by_contra fun ne => k (by simp [Strip.slat_down,ne])
  refine ⟨⟨hp,fun y => ?_⟩,?_⟩
  · simp only [Profile.down_smul,Strip.slat_down]
    split; simpa; simpa using pos.le
  intro y hy
  obtain ⟨⟨_,_⟩,g⟩:=core hx
  obtain ⟨⟨_,_⟩,g'⟩:=core hy
  exact (tube_iff_mem ..).mpr ⟨abs_le.mpr (by constructor <;> linarith),g'.trans g.symm⟩
 have times (m:ℕ):C.Covered δ (m•(b•I.slat)):=by
  induction m with
  | zero => rw [zero_smul]; exact C.zeroCovered
  | succ m ih => rw [succ_nsmul]; exact ih.add h
 have:=times n
 rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,show n*b=a from mul_div_cancel₀ _ nz.ne'] at this
lemma cuts {G:Fence} (pos:0<δ) (fine:G.Fine δ)
  (hp:p.Regular F) (k:G.Cuts p):C.Covered δ p:=by
 obtain ⟨s,a,g,t⟩:=Fence.panels k hp
 let q := ∑ I∈s,a I•I.slat
 have cov:C.Covered δ q:=
  Finset.sum_induction _ _ (fun _ _ => Covered.add) C.zeroCovered
   (fun I hi => C.slat (g I hi).2.1.le pos (fine.gap (g I hi).1))
 simp only [Strip.panel,← ofSeam_sum] at t
 change (ofSeam p).Trim (ofSeam q) at t
 have ae:q.down F =ᵐ[volume] p.down F:=by
  have i:=p.integrable_down F
  have j:=q.integrable_down F
  have z:(∫ x,(p.down F-q.down F) x)=0:=by
   rw [integral_sub' i j, ← hp.atLevel.mu_eq, ← cov.reg.atLevel.mu_eq]
   exact sub_eq_zero.mpr (integral_congr_ae t.ae.symm)
  have e:=(integral_eq_zero_iff_of_nonneg
   (fun x => sub_nonneg.mpr (t.le.1 _)) (i.sub j)).mp z
  exact e.mono fun _ h => (sub_eq_zero.mp h).symm
 refine ⟨hp,fun d h => ?_⟩
 have k':=h.smaller (.ofSeam cov.reg) h.right t.le le_rfl
 obtain ⟨f,n,i,l,hf⟩:=cov.ok k'
 refine ⟨f,n,i,l.trans (C.mono h k' t.le),?_⟩
 filter_upwards [hf,ae] with x hx e
 rwa [← e]
lemma lower {a:F.Time → ℝ} (h:Square F w (ofSeam d) (ofSeam p) Q)
  (i:Integrable (fun x => p.down F x*a x))
  (density : ∀ᵐ x,0<p.down F x → ∀ c<a x, ∀ᶠ δ in 𝓝[>] 0,C.Floor δ x c):
  (∫ x,p.down F x*a x)≤C.f (ofSeam d) (ofSeam p):=by
 let G:=Fence.dyadic zero_lt_one
 let q n:=(G n).lower p
 let δ (n:ℕ):=(1:ℝ)/2^n
 have pos n:0<δ n:=by unfold δ; positivity
 have lim:Tendsto δ atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr
   ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
    .of_forall pos⟩
 have hp:p.Regular F:=h.left.reg
 have app n:C.Bound (δ n) (q n) (C.f (ofSeam d) (ofSeam p)):=by
  have cov:=C.cuts (pos n) (Fence.fine_dyadic zero_lt_one n) ((G n).lower_reg hp)
   ((G n).cuts_lower hp.lsc)
  have le:ofSeam (q n)≤ofSeam p:=⟨(G n).lower_le hp.lsc,le_rfl⟩
  have k:=h.smaller (.ofSeam cov.reg) h.right le le_rfl
  obtain ⟨f,e,j,l,s⟩:=cov.ok k
  exact ⟨f,e,j,l.trans (C.mono h k le),s⟩
 choose f nn j l s using app
 refine le_of_tendsto
  (tendsto_integral_of_dominated_convergence _
   (fun n => (i.inf (j n)).aestronglyMeasurable) i.norm ?_ ?_)
  (.of_forall fun n => (integral_mono (i.inf (j n)) (j n) inf_le_right).trans (l n))
 · refine fun n => .of_forall fun x => ?_
   rw [Pi.inf_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
   exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans (nn n x)),
    (min_le_left _ _).trans (le_abs_self _)⟩
 · filter_upwards [density,ae_all_iff.mpr s] with x hx sx
   refine tendsto_order.mpr ⟨fun b hb => ?_,fun _ ht => .of_forall fun n =>
    lt_of_le_of_lt (min_le_left _ _) ht⟩
   rcases (show 0≤p.down F x from hp.nonneg _).eq_or_lt with hz|hn
   · apply Eventually.of_forall
     refine fun n => lt_min hb (lt_of_lt_of_le ?_ (nn n x))
     rwa [← hz,zero_mul] at hb
   obtain ⟨c,bc,ca⟩:=exists_between ((div_lt_iff₀' hn).mpr hb)
   have t:Tendsto (fun n => (q n).down F x) atTop (𝓝 (p.down F x)):=
    Fence.tendsto_lower _ hp.lsc _
   filter_upwards [lim.eventually (hx hn c ca),
    (t.mul_const c).eventually (lt_mem_nhds ((div_lt_iff₀' hn).mp bc))]
    with n h lo using lt_min hb (lo.trans_le (sx n c h))
end Charge
variable {ρ:Measure F.Time} {q:Profile} {x:F.Time}
structure Selects (s:Ray A) (ρ:Measure F.Time):Prop where
 nn : 0 ≤ s
 part:ρ≤gammaTotal F
 lim {f}:High f →
  Tendsto (fun n:ℕ => cost (depth T f⊓n•s)) atTop (𝓝 (∫ y,f y ∂ρ))
namespace Selects
variable {T} (sel:Selects T s ρ)
include sel
lemma band {X:A.C} [Bundle X] {b a z:Realm X} {m c:ℝ} (h:Mark b a z m c)
  (k:Center q x):
  lens s b (a⊔slide (depth T (view q x)) b)=m*pred ρ q x:=by
 have nn:=depth_nn T k.high
 exact tendsto_nhds_unique (tendsto_lens sel.nn (h.band nn).accounts)
  (((sel.lim k.high).const_mul _).congr fun _ =>
   (h.duty_band nn (nsmul_nonneg sel.nn _)).symm)
lemma thin (k:Center q x) {ε:ℝ} (he:0<ε):
  ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃d p⦄,Square F w (ofSeam d) (ofSeam p) (ofSeam q) → Thin p x δ →
   |event T s w (ofSeam d) (ofSeam p) (ofSeam q)-p.mu*pred ρ q x| ≤ p.mu*ε:=by
 filter_upwards [shrink T k he] with δ sh d p h th
 have m:=mark T h
 rw [← ofSeam_add,seam_sum,mu_ofSeam] at m
 have b:=m.band (depth_nn T k.high)
 have wide:(d+p+q).mu<w:=by
  rw [← mu_ofSeam,ofSeam_add,ofSeam_add]
  exact h.wide
 obtain ⟨u,v⟩:=sh p th h.prior.reg wide
 rw [event,seam_sum, ← sel.band m k,abs_sub_le_iff]
 exact ⟨sub_le_iff_le_add'.mpr (lens_lip s b.accounts v),
  sub_le_iff_le_add'.mpr (lens_lip s m.accounts u)⟩
lemma formula (h:Square F w (ofSeam d) (ofSeam p) (ofSeam q)):
  event T s w (ofSeam d) (ofSeam p) (ofSeam q)=bill ρ p q:=by
 have hp:p.Regular F:=h.left.reg
 have hq:q.Regular F:=h.right.reg
 have sep:p⊓q=0:=congrArg Rx.seam h.apart
 have ae:=ae_center hp hq sep
 have i:=pred_slot hp hq sep sel.part
 have j:=pred_slot hp hq sep le_rfl
 refine le_antisymm ?_ ?_
 · suffices t:bill (gammaTotal F) p q-bill ρ p q ≤
     (remainderCharge T F w (ofSeam q) sel.nn).f (ofSeam d) (ofSeam p) by
    simp only [remainderCharge,bill_total hp hq sep,seam_contact] at t
    linarith only [t]
   rw [bill,bill,← integral_sub j i]
   simp_rw [← mul_sub]
   refine Charge.lower (a:=fun x => pred (gammaTotal F) q x-pred ρ q x) _ h
    (by simp only [mul_sub]; exact j.sub i) ?_
   filter_upwards [ae] with x hx pos c hc
   have k:=hx pos
   filter_upwards [sel.thin (w:=w) k (half_pos (sub_pos.mpr hc)),
    k.price_total (half_pos (sub_pos.mpr hc))] with δ h₁ h₂ d p h th
   simp only [remainderCharge,seam_contact]
   linarith only [(abs_le.mp (h₁ h th)).2,(abs_le.mp (h₂ p th)).1]
 · exact (eventCharge T F w (ofSeam q) sel.nn).lower h i
    (ae.mono fun x hx pos c hc => (sel.thin (w:=w) (hx pos) (sub_pos.mpr hc)).mono
     fun δ hp _ _ h th => by
      simp only [eventCharge]
      linarith only [(abs_le.mp (hp h th)).1])
lemma inv:reverse ρ=ρ:=by
 refine inversion sel.part fun p q hp hq sep => ?_
 obtain ⟨w,wide⟩:=exists_gt (p+q).mu
 have h:=seam_square (w:=w) .zero hp hq sep (by rwa [zero_add])
 rw [← sel.formula h, ← sel.formula h.symm,event_symm]
end Selects
end Wild
end CurveBSD.BSD.P2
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
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
theorem pin_leak (F : Level) (v : Place F) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
  ∃ δ>0, ∀ (w:ℝ) (y:TimeAxis) {p q:Profile},p.Regular F → q.Regular F →
   p≤q → q.mu<w → (q-p).Within F y δ →
   GapLE (sat (T.kernel w p⊓T.cut w (s•(Cell.place F v).pole)))
    (sat (T.kernel w q) ⊔
     (A.shiftAt F ((F.res y.g)⁻¹•v) (y.R*s)).down _)
    (ε*y.R*(q-p).mu):=by
 rcases hs.eq_or_lt with e|g
 · refine ⟨1,one_pos,fun w y p q _ _ pq _ _ ↦ ?_⟩
   subst s
   rw [mul_zero,Shift.of_nonpos _ le_rfl,Depth.zero_down,sup_top_eq]
   exact (GapLE.of_le le_top).weaken (mul_nonneg (mul_nonneg hε.le y.R_pos.le)
    (Profile.mu_nonneg (sub_nonneg.mpr pq)))
 obtain ⟨δ,hδ,k⟩:=T.stage v g hε
 refine ⟨δ,hδ,fun w y p q hp hq pq qm wd ↦ ?_⟩
 have i:Inc F w p q:=⟨hp,⟨hq,qm⟩,pq⟩
 specialize k y i wd (T.amplified_anchor v g ((Profile.mu_nonneg hq.nonneg).trans_lt qm))
 rw [wall,wall,cylL,cylL,cylL, ← inf_tensorCut,inf_comm (T.mute ..),
  ((T.rational_safe i.lo).inf (T.clear_mute _ hs _).rational).sat_tensor_top,
  (T.rational_safe i.hi).sat_tensor_top,Depth.gap_tensor_top,mass_obj] at k
 rw [Depth.gapLE_sup_down]
 simpa [wind,mute] using k
end Tape
end BSD.P2
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F E:Level} {w:ℝ}
open Tape Rx
def pin (v:Place F) (s:ℝ):Rx:=
 ofX (s•(P2.Cell.place F v).pole)
variable {s t:ℝ} {p q d:Profile}
lemma pin_reg (v : Place F) (hs : 0 ≤ s) : (pin v s).Reg F :=
 .ofX (smul_nonneg hs (Cell.pole_nonneg _)) ((Cell.isPin_place _ _).smul _)
  ((Cell.place F v).atLevel.smul _)
lemma pin_mu (v:Place F) (s:ℝ):(pin v s).mu=s*F.mass v:=by simp [pin]
lemma seam_pin (hp : 0 ≤ p) (v : Place F) (hs : 0 ≤ s) :
  ofSeam p⊓pin v s=0:=by
 have h:=(pin_reg v hs).x
 apply Rx.ext <;> simp [pin,hp]
 exact h
namespace Realm
variable {X:A.C} {x y z:Realm X}
omit [Shifts A] [H.Good A]
lemma GLE.clip (h:GLE x y s) (k:x≤z):GLE x (y⊓z) s:=by
 simpa only [inf_eq_left.mpr k] using h.inf_right z
lemma GLE.close (h:GLE x y s) (k:z≤y):GLE (x⊔z) y s:=by
 simpa only [sup_eq_left.mpr k] using h.sup_right z
variable [Bundle X] {u:Ray A}
lemma Closed.clip_band (hx:Closed x) (yx:y≤x) (zx:z≤x)
  (h:GLE z (y⊔slide u ⊤) s):GLE z (y⊔slide u x) s:=by
 have k:=h.clip zx
 rw [sup_inf_assoc_of_le _ yx,inf_comm,hx.inf_slide_of_le _ le_top] at k; exact k
end Realm
def Access (v:Place F) (s ε δ:ℝ):Prop:=
 ∀ ⦃w d p⦄ (x:F.Time),Profile.Regular F d → Thin p x δ → (d+p).mu<w →
  GLE (L T w (ofSeam d+pin v s))
   (K T w (d+p)⊔slide ((x.R*s)•coin A F (x.g⁻¹•v)) (K T w d))
   (ε*x.R*p.mu)
variable [T.Detection]
lemma access (v : Place F) {ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
  ∀ᶠ δ in 𝓝[>] 0,Access T v s ε δ:=by
 obtain ⟨δ,pos,leak⟩:=T.pin_leak F v hs he
 filter_upwards [small.eventually (ge_mem_nhds pos)] with a ha w d p x hd th hw
 have hp:=th.cap.reg
 have reg y (hy:p y≠0):=(tube_iff_mem x (F.resTime y) a).mp
  (th.region (by rwa [hp.atLevel.down_resTime]))
 have gx:F.res (F.liftTime x).g=x.g:=congrArg (·.g) (F.resTime_liftTime x)
 have tw:p.Within F (F.liftTime x) a:=
  ⟨th.cap.bound',fun y hy => (reg y hy).1,fun y hy => (reg y hy).2.trans gx.symm⟩
 apply (closed_K T _ _).clip_band (K_drop T hd hp)
  (L_drop T _ (.ofSeam hd) (pin_reg v hs))
 rw [← orig_top,coin_slide _ (mul_nonneg x.R_pos.le hs),K_kernel,L, ← orig_sup,
  gle_orig,Depth.onSub_top]
 have h:=leak w (F.liftTime x) hd (hd.add hp) (le_add_of_nonneg_right hp.nonneg) hw
 rw [add_sub_cancel_left,gx] at h
 simpa [pin,Tape.lat,Tape.latCut] using h (tw.mono ha)
lemma pin_sub {Q:Rx} (hq:Q.Reg F) (v:Place F):pin v (Q.x.down F v)≤Q:=by
 refine ⟨hq.nonneg.1,?_,hq.nonneg.2.2⟩
 change (pin _ _).x≤Q.x
 rintro (x|z)
 · simp only [pin,x_ofX,Pole.smul_apply,Cell.place_pole_inl]
   split
   · rename_i h
     rw [mul_one,← h,hq.level.x.down_res]
   · rw [mul_zero]
     exact hq.nonneg.2.1 _
 · simp [pin]
   exact hq.nonneg.2.1 (.inr z)
variable {Q:Rx} {x:F.Time}
lemma pin_floor (hq:Q.Reg F) (x:F.Time) (v:Place F) {c:ℝ}
  (hc:c<F.mass v*x.R*Q.x.down F (x.g•v)):
  ∀ᶠ δ in 𝓝[>] 0,(eventCharge T F w Q (coin_nonneg A F v)).Floor δ x c:=by
 let u:=x.g•v
 let s:=Q.x.down F u
 have hs:0 ≤ s:=Pole.down_nonneg hq.nonneg.2.1 u
 have ts:=mul_nonneg x.R_pos.le hs
 have nn:=smul_nonneg ts (coin_nonneg A F v)
 filter_upwards [access T u hs (div_pos (sub_pos.mpr hc) x.R_pos)] with δ leak d p h th
 rw [eventCharge]
 dsimp
 rw [event_coin T h]
 have l:=leak x h.prior.reg th (w:=w) (by
  rw [← mu_ofSeam,ofSeam_add]; exact h.wide_left)
 rw [show x.g⁻¹•u=v from inv_smul_smul _ _,div_mul_cancel₀ _ x.R_pos.ne'] at l
 simp only [seam_ofSeam,K,ofSeam_add] at l
 have l':GLE (orig (T.sumKernel w (ofSeam d) (ofSeam p) Q))
   (L T w (ofSeam d+ofSeam p)⊔slide ((x.R*s)•coin A F v) (L T w (ofSeam d)))
   ((F.mass v*x.R*s-c)*p.mu):=by
  rw [sumKernel,orig_sup,sup_comm]
  refine (l.mono (L_anti T w (h.prior.add (pin_reg u hs)) (h.prior.add hq)
   (add_le_add le_rfl (pin_sub hq u))) le_rfl).close ?_
  exact le_sup_left
 have k:=duty_lip ((x.R*s)•coin A F v) (L T w (ofSeam d)) l'
 rw [(mark T h).duty_band nn nn,inf_idem,map_smul,cost_coin,smul_eq_mul,
  mu_ofSeam,L,duty_coin _ ts] at k
 refine le_trans ?_ (Shift.redGap_le_localGap _ (h.full T) (x.R*s))
 linarith only [k]
open MeasureTheory MeasureTheory
lemma pin_length {V:Pole} (h:Square F w (ofSeam d) (ofSeam p) (ofX V)) (v:Place F):
  T.placeLen w (ofSeam d) (ofSeam p) (ofX V) v=(ofSeam p).localContact (ofX V) v:=by
 have lo (u:Place F):(ofSeam p).localContact (ofX V) u ≤
   T.placeLen w (ofSeam d) (ofSeam p) (ofX V) u:=by
  rw [localContact, ← integral_const_mul, ← event_coin T h]
  have i:=(Rx.integrable_integrand h.left h.right h.apart u).const_mul (F.mass u)
  let a (x:F.Time):=F.mass u*x.R*V.down F (x.g•u)
  have eq (x:F.Time):
    F.mass u*(ofSeam p).integrand (ofX V) u x=p.down F x*a x:=by
   simp [a,integrand,seamTerm,pinTerm]; ring
  simp only [eq] at i ⊢
  exact (eventCharge T F w (ofX V) (coin_nonneg A F u)).lower h i (.of_forall fun x _ c hc =>
   pin_floor T h.right x u hc)
 exact (lo v).antisymm' <| not_lt.mp (not_lt.mpr (h.len_tsum_le T)∘fun lt =>
  hasSum_lt lo lt (hasSum_localContact h.left h.right h.apart) (h.len_summable T).hasSum)
lemma moved_slot (v:Place F) (hq:q.Regular F)
  (hm:On q {x:F.Time | x.g•v≠v}) (hw:(ofSeam q+pin v 1).mu<w):
  duty (coin A F v) ⊤ (K T w q⊔L T w (pin v 1))≤0:=by
 have sq:Square F w (ofSeam 0) (ofSeam q) (pin v 1):=
  ⟨.ofSeam .zero,.ofSeam hq,pin_reg _ zero_le_one,seam_pin hq.nonneg _ zero_le_one,by simpa using hw⟩
 have l:event T (coin A F v) w (ofSeam 0) (ofSeam q) (pin v 1)=0:=by
  rw [event_coin T sq,pin,pin_length T sq,localContact_pin]
  rw [integral_eq_zero_of_ae,mul_zero]
  refine .of_forall fun x => ?_
  by_cases e:q.down F x=0
  · simp [e]
  · have mv:x.g•v≠v:=hm e
    simp [Pole.down_place,mv]
 have d:=duty_len _ (mark T sq).accounts 1 |>.trans_eq l
 simpa [sumKernel,K,L] using d
lemma Test.moving (q:Test F) (v:Place F) (hm:On q.p {x:F.Time | x.g•v≠v}):
  depth T q.f⊓coin A F v=0:=by
 have dn:=depth_nn T q.high
 have cn:=coin_nonneg A F v
 by_contra h
 have c:=cost_strictMono ((le_inf dn cn).lt_of_ne (Ne.symm h))
 rw [map_zero] at c
 let ε:=cost (depth T q.f⊓coin A F v)/3
 have he:0<ε:=by unfold ε; positivity
 obtain ⟨δ,po,sep,sh,leak⟩:=(eventually_pos.and (q.center.sep.and
  ((shrink T q.center he).and (access T v zero_le_one he)))).exists
 let p:=pip F δ
 obtain ⟨w,hw⟩:=exists_gt (max (0+p+q.p).mu (ofSeam q.p+pin v 1).mu)
 obtain ⟨w₁,w₂⟩:=max_lt_iff.mp hw
 have wp:=(Profile.mu_mono (le_add_of_nonneg_right q.reg.nonneg)).trans_lt w₁
 have th:Thin p (1:F.Time) δ:=pip_thin po
 have mark:=seam_mark T .zero th.cap.reg q.reg (sep p th) w₁
 have cut:=(sh p th .zero w₁).1
 have pin:=leak _ .zero th wp
 simp at pin
 simp only [zero_add,K_zero,view_one] at mark cut
 have h₁:=duty_lip (coin A F v) ⊤ (pin.sup_left (K T w q.p))
 replace h₁:=h₁.trans (add_le_add (moved_slot T v q.reg hm w₂) le_rfl)
 rw [← sup_assoc,sup_comm (K T w q.p),duty,sup_assoc,sup_idem] at h₁
 have h₂:=duty_lip (coin A F v) ⊤ cut
 have h₃:=(mark.duty_band dn cn).symm.trans_le (h₂.trans (add_le_add h₁ le_rfl))
 have pp:0<p.mu:=pip_pos po
 unfold ε at h₃
 linarith only [h₃,mul_pos pp c]
lemma xi_moving (v:Place F) {J:Set F.Time} (h:Good J)
  (mv : ∀ x∈J,x.g•v≠v):
  xi T J⊓coin A F v=0:=by
 obtain ⟨r,pr,ok⟩:=(eventually_pos.and h.tube_eventually).exists
 obtain ⟨p,hp,sup,fl,cp⟩:=plateau_cont h.1 pr zero_le_one
 have quiet:p.down F =ᶠ[𝓝 1] 0:=by
  filter_upwards [ok.1.isClosed.isOpen_compl.mem_nhds ok.2] with x hx
  exact not_ne_iff.mp (fun ne => hx (sup ne))
 let q:Test F:=⟨p,hp.reg,cp,quiet⟩
 have hm:On q.p {x:F.Time | x.g•v≠v}:=sup.mono (by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change (x.g*y.g)•v≠v
  rw [hx.2,one_mul]
  exact mv y hy)
 refine le_antisymm ((inf_le_inf ?_ le_rfl).trans_eq (q.moving T v hm))
  (le_inf (xi_nn T h) (coin_nonneg ..))
 apply depth_mono T (h.high zero_le_one) q.high
 intro x
 by_cases hx:x∈J
 · rw [Set.indicator_of_mem hx]
   exact fl hx
 · rw [Set.indicator_of_notMem hx]
   exact hp.down_nn _
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory H Realm Tape
open Filter Topology Set MeasureTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise
universe u
variable {F L:Level}
open TopologicalSpace MeasurableSpace in
private lemma ae_block {p:Measure Sample} {μ ν:Sample → Measure F.Time}
  (h : ∀ I,Good I → ∀ᵐ ω ∂p,μ ω I=ν ω I∧μ ω I < ∞)
  {K:Set F.Time} (k:Good K):
  ∀ᵐ ω ∂p,(μ ω).restrict K=(ν ω).restrict K:=by
 classical
 obtain ⟨b,c,-,base⟩:=exists_countable_basis F.Time
 have:=c.to_subtype
 let f (s:Finset b):=(⋃ i∈s,i.val)ᶜ
 have cl s:IsClosed (f s):=
  (isOpen_iUnion fun i => isOpen_iUnion fun _ => base.isOpen i.prop).isClosed_compl
 have gen:MeasurableSpace.generateFrom (range f)=inferInstanceAs (MeasurableSpace F.Time):=by
  apply le_antisymm
  · exact generateFrom_le (by rintro _ ⟨s,rfl⟩; exact (cl s).measurableSet)
  · refine le_trans (BorelSpace.measurable_eq.trans base.borel_eq_generateFrom).le
     (generateFrom_le fun U hu => ?_)
    rw [← compl_compl U]
    exact (measurableSet_generateFrom
     (show Uᶜ∈range f from ⟨{⟨U,hu⟩},by
      simp only [f,Finset.mem_singleton,iUnion_iUnion_eq_left]⟩)).compl
 filter_upwards [h K k,ae_all_iff.mpr fun s =>
  h _ (k.mono (k.1.inter_left (cl s)) inter_subset_right)] with ω hk he
 refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
  gen.symm ?_ (iUnion_const _) (fun _ => ⟨∅,by simp [f]⟩)
  (fun _ => by simpa using hk.2.ne) ?_
 · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
   exact ⟨s∪t,by simp only [f,Finset.set_biUnion_union,compl_union]⟩
 · rintro _ ⟨s,rfl⟩
   rw [Measure.restrict_apply (cl s).measurableSet,Measure.restrict_apply (cl s).measurableSet]
   exact (he s).1
private lemma sig {U:Set F.Time} (o:IsOpen U):IsSigmaCompact U:=by
 have:=o.locallyCompactSpace
 exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
private lemma ae_off {p:Measure Sample} {μ ν:Sample → Measure F.Time}
  (h : ∀ I,Good I → ∀ᵐ ω ∂p,μ ω I=ν ω I∧μ ω I < ∞):
  ∀ᵐ ω ∂p, ∀ I,1∉I → μ ω I=ν ω I:=by
 obtain ⟨K,k,e⟩:=sig (show IsOpen ({1}ᶜ:Set F.Time) from isOpen_compl_singleton)
 have good (n):Good (K n):=
  ⟨k n,subset_compl_singleton_iff.mp (e ▸ subset_iUnion K n)⟩
 filter_upwards [ae_all_iff.mpr fun n => ae_block h (good n)] with ω h I no
 have sub:I ⊆ ⋃ n,K n:=e.symm ▸ subset_compl_singleton_iff.mpr no
 rw [← Measure.restrict_eq_self _ sub,Measure.restrict_iUnion_congr.mpr h,
  Measure.restrict_eq_self _ sub]
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
def scores:Scores (Ray A) where
 D F:=(spectrum T F).D
 coin:=coin A
 D_mono F _ _ le:=by
  rw [← sub_nonneg, ← map_sub]
  exact (spectrum T F).positive _ (sub_nonneg.mpr le)
 D_cost F f:=(spectrum T F).charge f |>.trans (by
  rw [integral_eq _ (L1.integrable_coeFn f),L1.integral_eq]
  simp)
 coin_nonneg:=coin_nonneg A
 coin_cost:=cost_coin A
 coin_disjoint:=coin_inf A
 coin_below:=coin_below A
variable {C:Casting}
abbrev Light (C:Casting):=Record (scores T) C
variable {T} (R:Light T C)
namespace Light
def Shows (s:Ray A) (f:Sample → ℝ):Prop:=
 ∃ x,R.read x=s∧x =ᵐ[C.P] f
variable {s t:Ray A} {f g:Sample → ℝ}
lemma shows (i:Integrable f C.P):R.Shows (R.read (i.toL1 _)) f:=
 ⟨_,rfl,i.coeFn_toL1⟩
lemma zero:R.Shows 0 (fun _ => 0):=⟨0,map_zero _,Lp.coeFn_zero ..⟩
lemma show_e (F w):R.Shows (coin A F w) (C.e F w):=
 ⟨_,R.read_e F w,(C.e_integrable F w).coeFn_toL1⟩
lemma show_depth {k:F.Time → ℝ} (i:Integrable k (gammaTotal F)):
  R.Shows (depth T k) (fun ω => ∫ x,k x ∂C.xi F ω):=by
 rw [depth_eq T i]
 exact ⟨_,R.read_xi i,(C.integrable_xi i).coeFn_toL1⟩
lemma show_xi {I:Set F.Time} (i:Good I):
  R.Shows (xi T I) (fun ω => (C.xi F ω).real I):=by
 simpa [xi,integral_indicator i.meas] using R.show_depth (i.high zero_le_one).integrable
namespace Shows
variable {R}
lemma integrable (h:R.Shows s f):Integrable f C.P:=
 let ⟨x,_,e⟩:=h; (L1.integrable_coeFn x).congr e
lemma cost_eq (h:R.Shows s f):cost s = ∫ ω,f ω ∂C.P:=by
 obtain ⟨x,rfl,e⟩:=h
 exact (R.read_cost x).trans (integral_congr_ae e)
lemma smul (h:R.Shows s f) (c:ℝ):R.Shows (c•s) (fun ω => c*f ω):=by
 obtain ⟨x,rfl,e⟩:=h
 exact ⟨_,map_smul R.read c x,(Lp.coeFn_smul c x).trans (e.fun_comp (c * ·))⟩
lemma add (h:R.Shows s f) (k:R.Shows t g):
  R.Shows (s+t) (fun ω => f ω+g ω):=by
 obtain ⟨x,rfl,e⟩:=h
 obtain ⟨y,rfl,d⟩:=k
 exact ⟨_,map_add R.read x y,(Lp.coeFn_add x y).trans (e.add d)⟩
lemma sub (h:R.Shows s f) (k:R.Shows t g):
  R.Shows (s-t) (fun ω => f ω-g ω):=by
 obtain ⟨x,rfl,e⟩:=h
 obtain ⟨y,rfl,d⟩:=k
 exact ⟨_,map_sub R.read x y,(Lp.coeFn_sub x y).trans (e.sub d)⟩
lemma inf (h:R.Shows s f) (k:R.Shows t g):
  R.Shows (s⊓t) (fun ω => f ω⊓g ω):=by
 obtain ⟨x,rfl,e⟩:=h
 obtain ⟨y,rfl,d⟩:=k
 exact ⟨_,R.read_inf x y,(Lp.coeFn_inf x y).trans (e.inf d)⟩
lemma positive (h:R.Shows s f):R.Shows s⁺ (fun ω => (f ω)⁺):=by
 obtain ⟨x,rfl,e⟩:=h
 refine ⟨_,R.read_pos _,?_⟩
 rw [posPart]
 filter_upwards [e,Lp.coeFn_sup x 0,Lp.coeFn_zero (α:=Sample) (E:=ℝ) (p:=1) (μ:=C.P)]
  with ω e h z
 simp only [Pi.sup_apply,e,z] at h
 exact h
lemma order (h:R.Shows s f) (k:R.Shows t g):
  s≤t ↔ f ≤ᵐ[C.P] g:=by
 obtain ⟨x,rfl,e⟩:=h
 obtain ⟨y,rfl,d⟩:=k
 rw [R.read_le_iff, ← Lp.coeFn_le]
 exact ⟨fun le => e.ge.trans (le.trans d.le),fun le => e.le.trans (le.trans d.ge)⟩
lemma nn (h : R.Shows s f) : 0 ≤ s ↔ ∀ᵐ ω ∂C.P, 0 ≤ f ω :=
 R.zero.order h
lemma eq (h:R.Shows s f) (k:R.Shows t g):
  s=t ↔ f =ᵐ[C.P] g:=by
 rw [le_antisymm_iff,h.order k,k.order h]
 exact ⟨fun u => u.1.antisymm u.2,fun u => ⟨u.le,u.ge⟩⟩
lemma clean (h:R.Shows s f):s=0 ↔ ∀ᵐ ω ∂C.P,f ω=0:=
 h.eq R.zero
lemma selects (F:Level) (h:R.Shows s f) (nn:0≤f)
  {B:Set Sample} (me:MeasurableSet B) (ev : ∀ ω,ω∈B ↔ 0<f ω):
  Selects T s (C.xi F ∘ₘ C.P.restrict B):=by
 have part:C.xi F ∘ₘ C.P.restrict B≤gammaTotal F:=by
  rw [← C.mean F]
  refine Measure.le_iff.mpr (fun I i => ?_)
  rw [Measure.bind_apply i (C.xi F).aemeasurable,Measure.bind_apply i (C.xi F).aemeasurable]
  exact lintegral_mono' Measure.restrict_le_self le_rfl
 refine ⟨h.nn.mpr (.of_forall nn),part,fun {k} hk => ?_⟩
 let g (ω) := ∫ x,k x ∂C.xi F ω
 have eq:(∫ x,k x ∂(C.xi F ∘ₘ C.P.restrict B)) = ∫ ω,B.indicator g ω ∂C.P:=by
  have i:=hk.integrable.mono_measure part
  rw [Measure.comp_eq_comp_const_apply] at i ⊢
  rw [integral_indicator me]
  exact Kernel.integral_comp i
 rw [eq]
 have d:R.Shows (depth T k) g:=R.show_depth hk.integrable
 let fee (n:ℕ) (ω:Sample):=min (g ω) (n*f ω)
 have pr n:R.Shows (depth T k⊓n•s) (fee n):=by
  rw [← Nat.cast_smul_eq_nsmul ℝ]; exact d.inf (h.smul _)
 have gn (ω):0≤g ω:=integral_nonneg hk.nonneg
 simp_rw [fun n => (pr n).cost_eq]
 refine tendsto_integral_of_dominated_convergence g
  (fun n => (pr n).integrable.aestronglyMeasurable) d.integrable ?_ (.of_forall fun ω => ?_)
 · exact fun n => .of_forall (fun ω => by
    rw [Real.norm_of_nonneg (show 0≤fee n ω from
     le_min (gn ω) (mul_nonneg (Nat.cast_nonneg _) (nn ω)))]
    exact min_le_left ..)
 · refine tendsto_const_nhds.congr' ?_
   by_cases hb:ω∈B
   · rw [indicator_of_mem hb]
     filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ((ev ω).mp hb)).eventually
      (eventually_ge_atTop (g ω))] with n hn using (min_eq_left hn).symm
   rw [indicator_of_notMem hb]
   have z:f ω=0:=(nn ω).antisymm' (not_lt.mp (hb∘(ev ω).mpr))
   exact .of_forall fun n => by simp [fee,z,gn]
end Shows
include R
lemma mean_inversion (F:Level) {B:Set Sample} (me:MeasurableSet B):
  (C.xi F ∘ₘ C.P.restrict B).map (·⁻¹) =
  (C.xi F ∘ₘ C.P.restrict B).withDensity (fun x => ENNReal.ofReal x⁻¹.R):=by
 let f:Sample → ℝ:=B.indicator (fun _ => 1)
 have i:Integrable f C.P:=(integrable_const 1).indicator me
 have eq:=((R.shows i).selects F (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
  me (fun ω => by by_cases hb:ω∈B <;> simp [f,hb])).inv
 conv_lhs => rw [← eq]
 simp [reverse,Measure.map_map measurable_inv measurable_inv]
lemma inversion (F:Level):
  ∀ᵐ ω ∂C.P,(C.xi F ω).map (·⁻¹) =
   (C.xi F ω).withDensity (fun x => ENNReal.ofReal x⁻¹.R):=by
 let weight (x:F.Time):=ENNReal.ofReal x⁻¹.R
 let μ (ω):=(C.xi F ω).map (·⁻¹)
 let ν (ω):=(C.xi F ω).withDensity weight
 have off : ∀ᵐ ω ∂C.P, ∀ I,1∉I → μ ω I=ν ω I:=by
  refine ae_off fun I i => ?_
  let g:=I.indicator weight
  have mg:Measurable g:=((TimeType.measurable_R.comp measurable_inv).ennreal_ofReal:Measurable weight).indicator i.meas
  have h:(fun ω => C.xi F ω I⁻¹) =ᵐ[C.P] (fun ω => ∫⁻ x,g x ∂C.xi F ω):=by
   refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((C.xi F).measurable_coe i.inv.meas) mg.lintegral_kernel (fun B b _ => ?_)
   rw [← Measure.bind_apply i.inv.meas (C.xi F).aemeasurable]
   change (C.xi F ∘ₘ C.P.restrict B) ((·⁻¹) ⁻¹' I)=_
   rw [← Measure.map_apply measurable_inv i.meas,R.mean_inversion F b,withDensity_apply _ i.meas,
    ← lintegral_indicator i.meas,Measure.comp_eq_comp_const_apply]
   exact Kernel.lintegral_comp _ _ _ mg
  filter_upwards [h] with ω hw
  unfold μ ν
  rw [Measure.map_apply measurable_inv i.meas,withDensity_apply _ i.meas,
   ← lintegral_indicator i.meas]
  exact ⟨hw,C.xi_finite ω i.inv⟩
 filter_upwards [off] with ω eq
 have a:μ ω {1}=0:=by
  unfold μ
  rw [Measure.map_apply measurable_inv (measurableSet_singleton _)]
  simp [C.xi_one]
 have b:ν ω {1}=0:=withDensity_absolutelyContinuous _ _ (C.xi_one ..)
 change μ ω=ν ω
 ext I
 rw [← measure_sdiff_null a,← measure_sdiff_null b]
 exact eq _ (by simp)
lemma project (h:F≤L):
  ∀ᵐ ω ∂C.P, ∀ I,MeasurableSet I → 1∉I →
   C.xi L ω (Level.restrTime h ⁻¹' I)=C.xi F ω I:=by
 have ms:=(Level.continuous_restrTime h).measurable
 have off : ∀ᵐ ω ∂C.P, ∀ I,1∉I →
   C.xi F ω I=(C.xi L ω).map (Level.restrTime h) I:=by
  refine ae_off fun I i => ?_
  have j:=i.preimage h
  filter_upwards [((R.show_xi j).eq (R.show_xi i)).mp (xi_preimage T h i)] with ω eq
  rw [Measure.map_apply ms i.meas]
  have k:=C.xi_finite ω i
  exact ⟨(ENNReal.toReal_eq_toReal_iff' k.ne (C.xi_finite ω j).ne).mp eq.symm,k⟩
 filter_upwards [off] with ω he I i no
 rw [he I no,Measure.map_apply ms i]
lemma compose (I J:Set F.Time) (r:ℝ) (i:Good I) (j:Good J) (k:Good (I*J))
  (_:Disjoint I (I*J)) (hr:0<r) (lo : ∀ x∈I,r≤x.R):
  ∀ᵐ ω ∂C.P,
   min ((C.xi F ω).real I) (r*(C.xi F ω).real J)≤(C.xi F ω).real (I*J):=by
 apply (((R.show_xi i).inf ((R.show_xi j).smul r)).order (R.show_xi k)).mp
 rw [← Real.exp_log hr]
 exact xi_comp T i j k (fun x hx => (Real.log_le_iff_le_exp hr).mpr (lo x hx))
lemma support (F:Level) (w:Place F):
  ∀ᵐ ω ∂C.P,ω∈C.event F w → ∀ᵐ x ∂(C.xi F ω),x.g•w=w:=by
 let S:Set F.Time:={x | x.g•w≠w}
 have o:IsOpen S:=
  (isOpen_discrete {g:F.G | g•w≠w}).preimage TimeType.continuous_g
 obtain ⟨K,cov,e⟩:=sig o
 have z (n) : ∀ᵐ ω ∂C.P,ω∈C.event F w → C.xi F ω (K n)=0:=by
  have mv:K n⊆S:=e ▸ subset_iUnion K n
  have k:Good (K n):=⟨cov n,fun h => mv h (one_smul ..)⟩
  have x:=xi_moving T w k mv
  filter_upwards [((R.show_xi k).inf (R.show_e F w)).clean.mp x] with ω eq pos
  rw [← measureReal_eq_zero_iff (C.xi_finite ω k).ne]
  by_contra h
  exact (lt_min (lt_of_le_of_ne measureReal_nonneg (Ne.symm h)) pos).ne' eq
 filter_upwards [ae_all_iff.mpr z] with ω hw pos
 change C.xi F ω S=0
 rw [← e]
 exact measure_iUnion_null fun n => hw n pos
end Light
end Wild
end CurveBSD.BSD.P2
end
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
 {p:Seam} {w:ℝ}
lemma mu_cut_lt (hp:0≤p) (hw:p.mu<w) (i:ℝ):(p.cut i).mu<w:=
 (Profile.mu_mono (Seam.cut_le hp i)).trans_lt hw
lemma lim_cut_deg (hp:0≤p) (hw:p.mu<w):
  Tendsto (fun i => cutDeg (T.kernel w (p.cut i).toProfile)) atTop
   (𝓝 (-((w-p.mu)*p.nu+p.energy))):=by
 refine (((p.tendsto_mu_cut.const_sub w).mul p.tendsto_nu_cut).add
  p.tendsto_energy_cut).neg.congr (fun i => ?_)
 exact neg_eq_iff_eq_neg.mpr (T.cutDeg_kernel (Seam.cut_nonneg hp i)
  (p.cut_compact i) (p.cut i).bv (mu_cut_lt hp hw i)).symm
lemma cut_deg_bound (hp:0≤p) (hw:p.mu<w):
  Rational (T.kernel w p.toProfile) ∧
   -((w-p.mu)*p.nu+p.energy)≤cutDeg (T.kernel w p.toProfile):=by
 refine le_cutDeg_of_tendsto ?_ (T.lim_cut_deg hp hw) (Eventually.of_forall fun i =>
  ⟨T.rational_kernel (Seam.cut_nonneg hp i) (p.cut_compact i) (p.cut i).bv,le_rfl⟩)
 refine T.tendsto_kernel w hp (Eventually.of_forall (Seam.cut_nonneg hp)) ?_
 have l:=p.tendsto_mu_cut.const_sub p.mu
 rw [sub_self] at l
 refine l.congr (fun i => ?_)
 rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Seam.cut_le hp i)),Profile.mu_sub]
lemma rational_kernel_seam (hp:0≤p) (w:ℝ):
  Rational (T.kernel w p.toProfile):=by
 rcases le_or_gt w p.mu with hw | hw
 · rw [(T.kernel_eq_bot_iff _ hp).mpr hw]
   exact rational_bot _
 exact (T.cut_deg_bound hp hw).1
lemma Hcut_kernel_seam (hp:0≤p) (w:ℝ):
  Hcut (T.kernel w p.toProfile) p.nu=0:=by
 refine le_antisymm (Hcut_le fun U hU le => ?_) (Hcut_nonneg ..)
 unfold cutChi
 refine le_of_tendsto ((p.tendsto_nu_cut.mul_const (size U)).const_add _)
  (Eventually.of_forall fun i => ?_)
 have h:(p.cut i).Lsc:=
  ⟨⟨Seam.cut_nonneg hp i,p.cut_compact i⟩,(p.cut i).continuous.lowerSemicontinuous⟩
 rw [← T.Hcut_kernel_zero w h]
 exact hU.le_Hcut (le.trans (T.kernel_antitone w h.nonneg (Seam.cut_le hp i))) _
lemma null_H1 (hp:0≤p) (en:p.energy=0) (hw:p.mu<w)
  {b:ℝ} (hb:p.nu≤b):
  H1 (sat (T.kernel w p.toProfile):A.C) b=0:=by
 obtain ⟨r,h⟩:=T.cut_deg_bound hp hw
 refine le_antisymm ((antitone_H1 _ hb).trans ?_) (H1_nonneg ..)
 rw [H1,r.H0_sat, ← subchi.eq_1,r.subchi_sat,Hcut_kernel_seam T hp,
  cutChi,T.size_kernel _ hp,posPart_of_nonneg (sub_nonneg.mpr hw.le)]
 rw [en] at h
 linarith
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer
open Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical
variable {F:Level}
structure Gap (F:Level) where
 D:Shade F
 e:Axis
 z:Axis
 ortho:⟪e.val,z.val⟫=0
 d:ℝ
 d_pos:0<d
 L:ℝ
 L_pos:0<L
 ε:ℝ
 ε_pos:0<ε
 ε_le:ε≤1/2
 B:FreqBox
 P:Ramp B
 m:ℕ
 M:ℕ
 Mpos:0<M
namespace Gap
variable (g:Gap F)
instance:NeZero g.M:=⟨g.Mpos.ne'⟩
def κ:=g.ε^2/2
def left := -(2*g.ε)*g.L/g.d
def right:=(1+g.ε)*g.L/g.d
def slab:=Sector.slab g.e g.z g.left g.right
def wedge:=g.slab.region
def band:Set Plane:=horizontal g.e ⁻¹' g.B.asBand.range
def req:Request:=⟨g.slab,⟨g.B.asBand,g.m⟩,g.M⟩
def A:Base:=(-g.d)•g.z.val
def tap:Base:=g.ε•(g.A+g.L•g.e.val)
def T:Base:=g.A+(2*g.L)•g.e.val
def J (q:Plane):=pitch g.A q+g.L*g.P.ψ (horizontal g.e q)
def primary (c:ℝ):Stain:=⟨fun q => c*pitch g.A q,fun q => c*g.J q⟩
def back (c:ℝ):Stain:=⟨fun q => c*pitch g.A q,fun q =>
 c*g.band.piecewise (fun x => max (pitch g.A x) (pitch g.tap x)) (pitch g.A) q⟩
def before:Stain:=
 ⟨g.wedge.piecewise (pitch g.A) (pitch g.tap),
  g.wedge.piecewise (g.band.piecewise (fun q => max (pitch g.A q) (g.κ*g.J q))
   (pitch g.A)) (pitch g.tap)⟩
def copyOld (c:ℝ):Stain:=
 ⟨fun q => c*g.wedge.piecewise (fun q => max (pitch g.A q) (pitch g.tap q)) (pitch g.T) q,
  fun q => c*g.wedge.piecewise (g.band.piecewise (pitch g.T)
   (fun q => max (pitch g.A q) (pitch g.tap q))) (pitch g.T) q⟩
lemma ε_lt:g.ε<1:=g.ε_le.trans_lt (by norm_num)
lemma κ_pos:0<g.κ:=div_pos (pow_pos g.ε_pos _) (by norm_num)
lemma κ_lt:g.κ<g.ε:=by unfold κ; nlinarith [g.ε_pos,g.ε_lt]
lemma wedge_meas:MeasurableSet g.wedge:=g.slab.measurableSet_region
lemma band_meas:MeasurableSet g.band:=
 measurableSet_Ioo.preimage (horizontal g.e).measurable
variable {q:Plane}
lemma band_pos (hb:q∈g.band):0<horizontal g.e q:=g.B.a_pos.trans hb.1
lemma tap_pitch (q:Plane):
  pitch g.tap q=g.ε*(pitch g.A q+g.L*horizontal g.e q):=by simp [tap,mul_add]
lemma A_J (q:Plane):pitch g.A q≤g.J q:=
 le_add_of_nonneg_right (mul_nonneg g.L_pos.le (g.P.nonneg _))
lemma J_off (hb:q∉g.band):g.J q=pitch g.A q:=by
 rw [J,g.P.off _ hb,mul_zero,add_zero]
lemma tap_band (hb:q∈g.band):g.ε*g.J q≤pitch g.tap q:=by
 rw [g.tap_pitch,J]
 gcongr
 · exact g.ε_pos.le
 · exact g.L_pos.le
 · exact g.P.le _ (g.band_pos hb).le
lemma mem_wedge:
  q∈g.wedge ↔ 0<horizontal g.e q ∧
   -(1+g.ε)*(g.L*horizontal g.e q)≤pitch g.A q ∧
   pitch g.A q≤2*g.ε*(g.L*horizontal g.e q):=by
 rw [wedge,slab,Sector.mem_slab]
 refine and_congr_right fun h => ?_
 rw [Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h,left,right,A,pitch_smul,pitch_axis,
  div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ g.d_pos,le_div_iff₀ g.d_pos]
 constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
lemma wedge_forward (hw:q∈g.wedge):max (pitch g.A q) (pitch g.tap q)≤pitch g.T q:=by
 rw [T,pitch_add,pitch_smul,pitch_axis,g.tap_pitch,mul_assoc]
 obtain ⟨p,l,_⟩:=g.mem_wedge.mp hw
 have hn:=mul_pos g.L_pos p
 apply max_le
 · exact le_add_of_nonneg_right (by positivity)
 · have e:(1-g.ε)*(1+g.ε)+g.ε≤2:=by linarith [g.ε_lt,sq_nonneg g.ε]
   linarith [mul_le_mul_of_nonneg_right e hn.le,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr g.ε_lt.le)]
lemma off_wedge (hw:q∉g.wedge):
  pitch g.tap q ≤ max (pitch g.A q) (g.κ * pitch g.A q) := by
 rw [g.tap_pitch]
 rw [g.mem_wedge] at hw
 by_cases hp:0<horizontal g.e q
 · have hn:=mul_pos g.L_pos hp
   rw [and_iff_right hp] at hw
   rcases not_and_or.mp hw with hl|hr
   · apply le_max_of_le_right
     have e:g.ε≤(g.ε-g.κ)*(1+g.ε):=by
      unfold κ
      linarith [mul_le_mul_of_nonneg_left g.ε_lt.le (sq_nonneg g.ε)]
     linarith [mul_le_mul_of_nonneg_left (not_le.mp hl).le (sub_nonneg.mpr g.κ_lt.le),
      mul_le_mul_of_nonneg_right e hn.le]
   · apply le_max_of_le_left
     have e:g.ε≤(1-g.ε)*(2*g.ε):=by nlinarith [g.ε_pos,g.ε_le]
     linarith [mul_le_mul_of_nonneg_left (not_le.mp hr).le (sub_nonneg.mpr g.ε_lt.le),
      mul_le_mul_of_nonneg_right e hn.le]
 · refine le_trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos g.L_pos.le (not_lt.mp hp))) g.ε_pos.le) ?_
   rcases le_total 0 (pitch g.A q) with p|p
   · exact le_max_of_le_left (mul_le_of_le_one_left p g.ε_lt.le)
   · exact le_max_of_le_right (mul_le_mul_of_nonpos_right g.κ_lt.le p)
def box (v:FPlace F):=form g.D g.B g.m v g.e
variable {c:ℝ} (v:FPlace F)
lemma intJ:Integrable g.J (g.box v).shell.μ:=by
 refine ((g.box v).shell.integrable_pitch _).add (Integrable.const_mul ?_ _)
 refine (g.box v).shell.integrable_norm.mono' (g.P.continuous.comp
  (horizontal g.e).continuous).aestronglyMeasurable (.of_forall fun q => ?_)
 rw [Real.norm_of_nonneg (g.P.nonneg _)]
 by_cases h:q∈g.band
 · refine (g.P.le _ (g.band_pos h).le).trans ((le_abs_self _).trans ?_)
   simpa [g.e.property] using abs_pitch_le g.e.val q
 · rw [g.P.off _ h]; exact norm_nonneg _
lemma primary_fit (hc:0≤c):(g.primary c).Fit (g.box v).shell:=
 ⟨((g.box v).shell.integrable_pitch _).const_mul _,(g.intJ v).const_mul _,
  .of_forall fun q => mul_le_mul_of_nonneg_left (g.A_J q) hc⟩
private lemma pieces {μ:Measure Plane} {s:Set Plane} {f h:Plane → ℝ}
  (hs:MeasurableSet s) (hf:Integrable f μ) (hh:Integrable h μ):
  Integrable (s.piecewise f h) μ:=
 Integrable.piecewise hs.nullMeasurableSet hf.integrableOn hh.integrableOn
lemma back_fit (hc:0≤c):(g.back c).Fit (g.box v).shell:=by
 have i:=(g.box v).shell.integrable_pitch
 refine ⟨(i _).const_mul _,(pieces g.band_meas ((i _).sup (i _)) (i _)).const_mul _,
  .of_forall fun q => ?_⟩
 exact mul_le_mul_of_nonneg_left (by by_cases h:q∈g.band <;> simp [h]) hc
lemma before_fit:g.before.Fit (g.box v).shell:=by
 have i:=(g.box v).shell.integrable_pitch
 refine ⟨pieces g.wedge_meas (i _) (i _),pieces g.wedge_meas
  (pieces g.band_meas ((i _).sup ((g.intJ v).const_mul _)) (i _)) (i _),
  .of_forall fun q => ?_⟩
 by_cases h:q∈g.band <;> by_cases w:q∈g.wedge <;> simp [before,h,w]
lemma copyOld_fit (hc:0≤c):(g.copyOld c).Fit (g.box v).shell:=by
 have i:=(g.box v).shell.integrable_pitch
 refine ⟨(pieces g.wedge_meas ((i _).sup (i _)) (i _)).const_mul _,
  (pieces g.wedge_meas (pieces g.band_meas (i _) ((i _).sup (i _))) (i _)).const_mul _,
  .of_forall fun q => mul_le_mul_of_nonneg_left ?_ hc⟩
 by_cases hw:q∈g.wedge
 · rw [Set.piecewise_eq_of_mem _ _ _ hw,Set.piecewise_eq_of_mem _ _ _ hw]
   by_cases hb:q∈g.band
   · rw [Set.piecewise_eq_of_mem _ _ _ hb]
     exact g.wedge_forward hw
   · rw [Set.piecewise_eq_of_notMem _ _ _ hb]
 · simp [hw]
structure Weighs (f:Plane → ℝ) (x:ℝ):Prop where
 int:Integrable f (g.box v).shell.μ
 eqn : ∫ q,f q ∂(g.box v).shell.μ=x
section
variable {g v} {f h:Plane → ℝ} {x y:ℝ}
lemma Weighs.le (a:g.Weighs v f x) (b:g.Weighs v h y) (cmp : ∀ q,f q≤h q):x≤y:=by
 rw [← a.eqn, ← b.eqn]
 exact integral_mono a.int b.int cmp
lemma Weighs.congr (a:g.Weighs v f x) (cmp : ∀ q,f q=h q) (val:x=y):
  g.Weighs v h y:=funext cmp ▸ val ▸ a
lemma Weighs.add (a:g.Weighs v f x) (b:g.Weighs v h y):
  g.Weighs v (fun q => f q+h q) (x+y):=
 ⟨a.int.add b.int,by rw [integral_add a.int b.int,a.eqn,b.eqn]⟩
lemma Weighs.sub (a:g.Weighs v f x) (b:g.Weighs v h y):
  g.Weighs v (fun q => f q-h q) (x-y):=
 ⟨a.int.sub b.int,by rw [integral_sub a.int b.int,a.eqn,b.eqn]⟩
lemma Weighs.mul (a:g.Weighs v f x) (r:ℝ):
  g.Weighs v (fun q => r*f q) (r*x):=
 ⟨a.int.const_mul _,by rw [integral_const_mul,a.eqn]⟩
end
lemma band_subset:g.band⊆(g.box v).shell.region:=by
 intro q h
 rw [Shell.mem]
 change |horizontal g.e q| ∈ Set.Ioo _ _
 rw [abs_of_pos (g.band_pos h)]
 exact ⟨h.1,h.2.trans (g.B.b_lt v.p)⟩
def slopes:=Set.Icc g.left g.right
def whole:Band:=⟨g.B.a,(g.box v).shell.b,g.B.a_pos,(g.box v).shell.lt⟩
lemma whole_len:(g.whole v).len=Real.log v.p:=by
 simp [Band.len,whole,Shell.b,box,form,mul_div_cancel_right₀ _ g.B.a_pos.ne']
private lemma slice (I:Band) {f h:ℝ → ℝ} (hf:Measurable f) (hh:Measurable h)
  {u:Plane → ℝ}
  (on_ : ∀ q∈g.wedge,u q=f (horizontal g.e q)*h (horizontal g.z q/horizontal g.e q)):
  ∫ q in g.wedge∩horizontal g.e ⁻¹' I.range,u q ∂Lam =
   (∫ x in I.range,f x ∂Lam)*(∫ y in g.slopes,h y ∂SlopeLaw.law):=by
 let π:=fun q => (horizontal g.e q,horizontal g.z q / |horizontal g.e q|)
 let W:=I.range ×ˢ g.slopes
 have mW:MeasurableSet W:=measurableSet_Ioo.prod measurableSet_Icc
 have eq:g.wedge∩horizontal g.e ⁻¹' I.range=π ⁻¹' W:=by
  ext q
  simp only [wedge,slab,Set.mem_inter_iff,Sector.mem_slab,Set.mem_preimage,π,W,Set.mem_prod]
  rw [and_comm]
  exact and_congr_right fun h => by
   rw [and_iff_right (I.pos.trans h.1),abs_of_pos (I.pos.trans h.1)]
   rfl
 calc
  _ = ∫ q in π ⁻¹' W,f (π q).1*h (π q).2 ∂Lam:=by
   rw [← eq]
   refine setIntegral_congr_fun (g.wedge_meas.inter
    (measurableSet_Ioo.preimage (horizontal g.e).measurable)) ?_
   intro q hq
   rw [on_ q hq.1]
   simp only [π,abs_of_pos (g.mem_wedge.mp hq.1).1]
  _ = ∫ p in W,f p.1*h p.2 ∂Lam.prod SlopeLaw.law:=by
   have mp:=(SlopeLaw.horizontal_mp g.ortho).restrict_preimage mW
   rw [← mp.map_eq]
   exact (integral_map mp.measurable.aemeasurable
    ((hf.comp measurable_fst).mul (hh.comp measurable_snd)).aestronglyMeasurable).symm
  _=_:=by
   unfold W
   have:SFinite (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
   rw [← Measure.prod_restrict,integral_prod_mul]
private lemma wedge_all {f h:ℝ → ℝ} (hf:Measurable f) (hh:Measurable h)
  {u:Plane → ℝ} (hu:Integrable u (g.box v).shell.μ)
  (on_ : ∀ q∈g.wedge,u q=f (horizontal g.e q)*h (horizontal g.z q/horizontal g.e q)):
  g.Weighs v (g.wedge.indicator u)
   ((∫ x in (g.whole v).range,f x ∂Lam) * ∫ y in g.slopes,h y ∂SlopeLaw.law):=by
 refine ⟨hu.indicator g.wedge_meas, ?_⟩
 rw [Shell.μ,setIntegral_indicator g.wedge_meas,Set.inter_comm,← g.slice _ hf hh on_]
 congr 1
 congr 1
 ext q
 simp only [Set.mem_inter_iff,Shell.mem,Set.mem_preimage]
 apply and_congr_right
 intro w
 rw [abs_of_pos (show 0<horizontal (g.box v).shell.axis q from (g.mem_wedge.mp w).1)]
 rfl
private lemma wedge_band {f h:ℝ → ℝ} (hf:Measurable f) (hh:Measurable h)
  {u:Plane → ℝ} (hu:Integrable u (g.box v).shell.μ)
  (on_ : ∀ q∈g.wedge,u q=f (horizontal g.e q)*h (horizontal g.z q/horizontal g.e q)):
  g.Weighs v ((g.wedge∩g.band).indicator u)
   ((∫ x in g.B.asBand.range,f x ∂Lam) * ∫ y in g.slopes,h y ∂SlopeLaw.law):=by
 have hm:=g.wedge_meas.inter g.band_meas
 refine ⟨hu.indicator hm, ?_⟩
 rw [Shell.μ,setIntegral_indicator hm,Set.inter_eq_self_of_subset_right
  (Set.inter_subset_right.trans (g.band_subset v))]
 exact g.slice _ hf hh on_
def rate (q:Plane):=
 if q∈g.wedge then
  (g.box v).γ (2*g.M)+(if q∈g.band then 0 else (g.m:ℝ))
 else 0
def capacity:=g.D.deg*Real.log (2*g.M)-g.m*g.B.asBand.len
lemma γ_total (m:ℕ):
  ((g.box v).γ m+g.m)*Real.log v.p=g.D.deg*Real.log m:=
 congrArg (· * Real.log v.p) ((g.box v).gamma_add m)
  |>.trans (div_mul_cancel₀ _ (Model.log_pos _).ne')
private lemma rate_eq {h:ℝ → ℝ} (hh:Measurable h)
  {u:Plane → ℝ} (hu:Integrable u (g.box v).shell.μ)
  (on_ : ∀ q∈g.wedge,u q=horizontal g.e q*h (horizontal g.z q/horizontal g.e q)):
  g.Weighs v (fun q => g.rate v q*u q)
   (g.capacity * ∫ y in g.slopes,h y ∂SlopeLaw.law):=by
 apply (((g.wedge_all v measurable_id' hh hu on_).mul ((g.box v).γ (2*g.M)+g.m)).sub
  ((g.wedge_band v measurable_id' hh hu on_).mul g.m)).congr
 · intro q
   by_cases w:q∈g.wedge <;> by_cases b:q∈g.band <;> simp [rate,Set.indicator,w,b]
   ring
 · rw [Sector.integral_lam_len,Sector.integral_lam_len,g.whole_len,← mul_assoc,g.γ_total,capacity]
   push_cast
   ring
lemma slope_one:(∫ _ in g.slopes,(1:ℝ) ∂SlopeLaw.law)=g.slab.share:=by
 rw [setIntegral_const,smul_eq_mul,mul_one,slab,Sector.share_slab g.ortho]
 rfl
def bar:=g.capacity*g.slab.share
lemma bar_weighs:g.Weighs v (fun q => g.rate v q*horizontal g.e q) g.bar:=by
 rw [bar,← g.slope_one]
 exact g.rate_eq v measurable_const ((g.box v).shell.integrable_horizontal _) (fun _ _ => (mul_one _).symm)
def rent:=g.capacity *
 ∫ y in g.slopes,max (g.ε*(-g.d*y+g.L)- -g.d*y) 0 ∂SlopeLaw.law
lemma rent_weighs:g.Weighs v
  (fun q => g.rate v q*max (pitch g.tap q-pitch g.A q) 0) g.rent:=by
 have i:=(g.box v).shell.integrable_pitch
 apply g.rate_eq
 · fun_prop
 · exact ((i _).sub (i _)).sup (integrable_zero ..)
 intro q w
 have h:=(g.mem_wedge.mp w).1
 rw [mul_max_of_nonneg _ _ h.le,mul_zero,g.tap_pitch,A,pitch_smul,pitch_axis]
 congr 1
 field_simp
end Gap
def loss {B:FreqBox} (p:Ramp B) := ∫ x in B.asBand.range,x-p.ψ x ∂Lam
lemma loss_nonneg {B:FreqBox} (p:Ramp B):0≤loss p:=
 setIntegral_nonneg measurableSet_Ioo
  (fun x h => sub_nonneg.mpr (p.le x (B.a_pos.trans h.1).le))
lemma loss_limit {B:FreqBox} {p:ℕ+ → Ramp B} (hp:Sharpens p):
  Tendsto (fun i => loss (p i)) atTop (𝓝 0):=by
 have ae : ∀ᵐ x ∂Lam.restrict B.asBand.range,x∈Set.Ioo B.a B.b:=
  ae_restrict_mem measurableSet_Ioo
 rw [← show (∫ _ in B.asBand.range,(0:ℝ) ∂Lam)=0 by simp]
 refine tendsto_integral_filter_of_dominated_convergence (fun x => x)
  (.of_forall fun i => (continuous_id'.sub (p i).continuous).aestronglyMeasurable) ?_
  ((integrable_Lam B.a_pos B.b).mono_set Set.Ioo_subset_Ioc_self) ?_
 · refine .of_forall fun i => ae.mono fun x h => ?_
   rw [Real.norm_of_nonneg (sub_nonneg.mpr ((p i).le x (B.a_pos.trans h.1).le))]
   exact sub_le_self _ ((p i).nonneg _)
 · exact ae.mono fun x h => by simpa using (hp x h).const_sub x
namespace Gap
variable (g:Gap F)
def err:=(g.m:ℝ)*(g.ε*g.L*loss g.P*g.slab.share)
def peel:=g.D.deg*Real.log g.M * ‖g.A‖ + (g.m:ℝ) *
 ∫ q in g.band,max (max (pitch g.A q) 0) (g.ε*g.J q)-max (pitch g.A q) 0 ∂Lam
variable (v:FPlace F)
lemma err_weighs:g.Weighs v
  (fun q => g.m*(g.wedge∩g.band).indicator
   (fun x => pitch g.tap x-g.ε*g.J x) q) g.err:=by
 rw [err,loss,← g.slope_one,← integral_const_mul (g.ε*g.L)]
 apply Weighs.mul
 refine g.wedge_band v (f:=fun x => g.ε*g.L*(x-g.P.ψ x)) (measurable_const.mul (measurable_id'.sub g.P.continuous.measurable))
  measurable_const (((g.box v).shell.integrable_pitch _).sub ((g.intJ v).const_mul _)) ?_
 intro q _
 rw [g.tap_pitch,J]
 ring
lemma peel_weighs:g.Weighs v
  (fun q => (g.box v).γ g.M*max (pitch g.A q) 0 +
   g.m*max (max (pitch g.A q) 0) (g.ε*g.J q)) g.peel:=by
 have ia:g.Weighs v (fun q => max (pitch g.A q) 0) (Real.log v.p * ‖g.A‖):=
  ⟨((g.box v).shell.integrable_pitch _).sup (integrable_zero ..),Shell.integral_pitch_pos ..⟩
 let f:=fun q => max (max (pitch g.A q) 0) (g.ε*g.J q)-max (pitch g.A q) 0
 have ib:g.Weighs v f (∫ q in g.band,f q ∂Lam):=by
  refine ⟨(ia.int.sup ((g.intJ v).const_mul _)).sub ia.int, ?_⟩
  rw [Shell.μ, ← integral_indicator (g.box v).shell.measurableSet, ← integral_indicator g.band_meas]
  refine integral_congr_ae (.of_forall fun q => ?_)
  by_cases h:q∈g.band
  · simp [h,g.band_subset v h]
  have e:f q=0:=by
   unfold f
   rw [g.J_off h,sub_eq_zero,max_eq_left_iff]
   exact (mul_le_mul_of_nonneg_left (le_max_left _ _) g.ε_pos.le).trans
    (mul_le_of_le_one_left (le_max_right _ _) g.ε_lt.le)
  simp [Set.indicator,e]
 refine (((ia.mul ((g.box v).γ g.M+g.m)).add (ib.mul g.m))).congr ?_ ?_
 · intro q; unfold f; ring
 · rw [← mul_assoc,g.γ_total]; rfl
end Gap
end CurveBSD.BSD.H.Approx.Transfer
end
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer.Gap
open Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical
variable {F:Level}
variable (g:Gap F) (v:FPlace F)
lemma diff_weighs (m:ℕ) {x y:Stain} (hx:x.Fit (g.box v).shell)
  (hy:y.Fit (g.box v).shell):
  g.Weighs v (fun q => (g.box v).γ m*max (y.h q-x.h q) 0 +
   (g.m:ℝ)*max (y.j q-x.j q) 0) ((g.box v).diff m x y):=
 ⟨(g.box v).integrable_diff m hx hy,rfl⟩
private lemma back_branch (q:Plane):
  max (g.J q-g.band.piecewise (fun x => max (pitch g.A x) (pitch g.tap x))
   (pitch g.A) q) 0 +
   max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (g.J q) 0 := by
 have mid : max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (g.J q) 0 :=
  max_le (max_le_max (g.A_J q) le_rfl)
   ((mul_le_mul_of_nonneg_left (le_max_left _ _) g.ε_pos.le).trans
    (mul_le_of_le_one_left (le_max_right _ _) g.ε_lt.le))
 by_cases b:q∈g.band
 · rw [Set.piecewise_eq_of_mem _ _ _ b,← max_add_add_right]
   refine max_le ?_ (by simpa using mid)
   by_cases h:0≤g.J q
   · have hb:=g.tap_band b
     have hx : max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (pitch g.A q) (pitch g.tap q) :=
      max_le (max_le_max le_rfl ((mul_nonneg g.ε_pos.le h).trans hb))
       (hb.trans (le_max_right _ _))
     linarith [le_max_left (g.J q) 0]
   · have hb:=g.tap_band b
     have hl:g.J q≤g.ε*g.J q:=by
      simpa using mul_le_mul_of_nonpos_right g.ε_lt.le (not_le.mp h).le
     exact (add_le_of_nonpos_left (sub_nonpos.mpr
      ((hl.trans hb).trans (le_max_right _ _)))).trans mid
 · rw [Set.piecewise_eq_of_notMem _ _ _ b, ← g.J_off b,sub_self,max_self,zero_add]
   rwa [← g.J_off b] at mid
variable {c:ℝ}
lemma back_fee (hc:0≤c):
  (g.box v).diff g.M (g.back c) (g.primary c)+c*g.peel ≤
  (g.box v).diff g.M 0 (g.primary c):=by
 have i:=g.primary_fit v hc
 apply ((g.diff_weighs v _ (g.back_fit v hc) i).add ((g.peel_weighs v).mul _)).le
  (g.diff_weighs v _ .zero i)
 intro q
 have rule (x:ℝ):max (c*x) 0=c*max x 0:=by rw [mul_max_of_nonneg _ _ hc,mul_zero]
 simp only [primary,back,Stain.zero_h,Stain.zero_j,Pi.zero_apply,sub_zero,sub_self,max_self]
 rw [← mul_sub,rule,rule,rule]
 linarith [mul_le_mul_of_nonneg_left (g.back_branch q) (show 0≤(g.m:ℝ)*c from by positivity)]
lemma copy_fee (hc:0≤c):
  (g.box v).diff (2*g.M) (g.copyOld c) (.linear (c•g.T))+c*g.rent≤c*(2*g.L*g.bar):=by
 apply ((g.diff_weighs v _ (g.copyOld_fit v hc) .linear).add ((g.rent_weighs v).mul _)).le
  (((g.bar_weighs v).mul _).mul _)
 intro q
 simp only [copyOld,Stain.linear_h,Stain.linear_j,pitch_smul]
 by_cases w:q∈g.wedge
 · have h:0≤c*pitch g.T q-c*max (pitch g.A q) (pitch g.tap q):=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (g.wedge_forward w) hc)
   have tot:pitch g.T q=pitch g.A q+2*g.L*horizontal g.e q:=by simp [T]
   have rule:max (pitch g.tap q-pitch g.A q) 0 =
     max (pitch g.A q) (pitch g.tap q)-pitch g.A q:=by
    rw [← max_sub_sub_right,sub_self,max_comm]
   by_cases b:q∈g.band <;> simp [w,b,rate,max_eq_left h,rule] <;>
    rw [tot] <;> apply le_of_eq <;> ring
 · simp [w,rate]
private lemma hinge (x y:ℝ) (h:x<0 → y≤x):
  max x 0+max (y-x) 0=max (max y x) 0:=by
 rcases lt_or_ge x 0 with hx | hx
 · rw [max_eq_right hx.le,max_eq_right (sub_nonpos.mpr (h hx)),
    max_eq_right (max_le ((h hx).trans hx.le) hx.le),zero_add]
 rw [max_eq_left hx, ← max_add_add_left,add_sub_cancel,add_zero,
  max_eq_left (hx.trans (le_max_right _ _))]
private lemma k_hinge (a x:ℝ) (h:a≤x):
  max (g.κ*x) 0+max (a-g.κ*x) 0=max (max a (g.κ*x)) 0:=by
 refine hinge _ _ fun h' => h.trans ?_
 have hx:x<0:=neg_of_mul_neg_right h' g.κ_pos.le
 simpa using mul_le_mul_of_nonpos_right (g.κ_lt.trans g.ε_lt).le hx.le
private lemma full_upper (a:ℝ):
  max (g.κ*a) 0+max (a-g.κ*a) 0=max a 0:=by
 rw [g.k_hinge _ _ le_rfl]
 have h : g.κ*a ≤ max a 0 :=
  (mul_le_mul_of_nonneg_left (le_max_left a 0) g.κ_pos.le).trans
   (mul_le_of_le_one_left (le_max_right _ _) (g.κ_lt.trans g.ε_lt).le)
 rw [max_right_comm,max_eq_left h]
private lemma branch_upper (a x:ℝ) (h:a≤x):
  max (g.κ*x) 0+max (a-g.κ*x) 0 +
   max (g.ε*x-max a (g.κ*x)) 0=max (max a 0) (g.ε*x):=by
 rw [g.k_hinge _ _ h,hinge]
 · have e : g.κ*x ≤ max 0 (g.ε*x) :=
    (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) x) g.κ_pos.le).trans (by
     have hu:=mul_le_mul_of_nonneg_right g.κ_lt.le (le_max_left 0 x)
     rwa [mul_max_of_nonneg _ _ g.ε_pos.le,mul_zero] at hu)
   grind
 · intro hh
   have hx:x<0:=neg_of_mul_neg_right ((le_max_right _ _).trans_lt hh) g.κ_pos.le
   exact (mul_le_mul_of_nonpos_right g.κ_lt.le hx.le).trans (le_max_right _ _)
private lemma one_sided {x y:ℝ} (h:x≤y) (z:ℝ):
  max (y-z) 0 ≤ max (x-z) 0 + (y-x) := by
 rw [← max_add_add_right]
 exact max_le_max (by linarith) (by linarith)
lemma short_fee:
  (g.box v).diff g.M 0 (g.primary g.κ) +
  (g.box v).diff g.M (g.primary g.κ) (.linear g.A) +
  (g.box v).diff (2*g.M) g.before (.linear g.tap)≤g.peel+g.rent+g.err:=by
 have i:=g.primary_fit v g.κ_pos.le
 apply (((g.diff_weighs v _ .zero i).add (g.diff_weighs v _ i .linear)).add
  (g.diff_weighs v _ (g.before_fit v) .linear)).le
  (((g.peel_weighs v).add (g.rent_weighs v)).add (g.err_weighs v))
 intro q
 simp only [Stain.zero_h,Stain.zero_j,Pi.zero_apply,primary,sub_zero,
  Stain.linear_h,Stain.linear_j]
 rw [← g.branch_upper _ _ (g.A_J q), ← g.full_upper (pitch g.A q)]
 have saved:0≤(g.m:ℝ)*max (g.ε*g.J q-max (pitch g.A q) (g.κ*g.J q)) 0:=by positivity
 by_cases w:q∈g.wedge
 · by_cases b:q∈g.band
   · simp [before,w,b,rate]
     linarith only [mul_le_mul_of_nonneg_left
      (one_sided (g.tap_band b) (max (pitch g.A q) (g.κ*g.J q))) (Nat.cast_nonneg g.m)]
   · simp [before,w,b,rate,Set.indicator]
     linarith only [saved]
 · simp [before,w,rate,Set.indicator]
   linarith only [saved]
end CurveBSD.BSD.H.Approx.Transfer.Gap
end
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer.Gap
open Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical
variable {F:Level}
variable (g:Gap F) {v:FPlace F}
variable {Λ:Type} [Finite Λ] [Nonempty Λ] {R:Reel DeskIx (CPlus v.p) Λ}
def Paid (a:Base) (x:Stain):Prop:=
 ∀ q∈g.wedge,x.h q≤pitch a q∧(q∉g.band → x.j q≤pitch a q)
structure Cut (v:FPlace F) (R:Reel DeskIx (CPlus v.p) Λ) (a:Base) (y:Λ → 𝓞 g.D.K):Prop where
 held:DeskZoom.Holds R (fun _ => a.place) y
 bounds {x} (paid:g.Paid a x):DeskZoom.Bounds R 0 y (g.box v) x
lemma left_neg:g.left<0:=
 div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [g.ε_pos]) g.L_pos) g.d_pos
lemma right_pos:0<g.right:=
 div_pos (mul_pos (by linarith [g.ε_pos]) g.L_pos) g.d_pos
private lemma escape {q:Plane} (nw:q∉g.wedge) (ne:horizontal g.e q≠0):
  ∃ d∈g.slab.dirs,0<pitch d q:=by
 by_contra! h
 refine nw ⟨?_,h⟩
 have l:=h _ (Sector.mem_dirs_slab.mpr (Or.inl rfl))
 have r:=h _ (Sector.mem_dirs_slab.mpr (Or.inr rfl))
 simp only [pitch_sub,pitch_smul,pitch_axis] at l r
 by_contra! hn
 change horizontal g.e q≤0 at hn
 linarith [mul_lt_mul_of_neg_right (g.left_neg.trans g.right_pos) (lt_of_le_of_ne hn ne)]
abbrev basis:Packet.Basis g.D.K:=NumberField.RingOfIntegers.basis g.D.K
abbrev Pad (I:Type):=Stock F (I → 𝓞 g.D.K)
abbrev Symbol:=Model.Letter g.D.K g.M
abbrev decode:=readLetter g.D.K g.M
variable {I:Type}
structure Loaded (Y:g.Pad I):Prop extends Fits g.basis g.D.τ g.req Y where
 also : ∀ d∈g.slab.dirs,Y.Also d
variable {g} {Y:g.Pad I}
lemma Loaded.port (hy:g.Loaded Y) (v:FPlace F) (i:I):
  g.Cut v (Y.reel v) 0 (fun b => Y.sym b i):=by
 refine ⟨(Y.held v).comp (· i), ?_⟩
 intro x h
 apply Zoom.Bounds.of_center (c:=0) (Y.live v) ((Y.held v).comp (· i))
 suffices (g.box v).Reads ((Y.mic v).readK (· i)) 0 x by
  simpa [Stock.mic,Zoom.mic_readK] using this
 filter_upwards [(g.box v).shell.ae_region] with q reg
 by_cases w:q∈g.wedge
 · obtain ⟨h₁,h₂⟩:=h q w
   refine ⟨.nonpos (sub_nonpos.mpr h₁), ?_⟩
   by_cases b:q∈g.band
   · exact (hy.tagged i).gTint b v _ _
   · exact .nonpos (sub_nonpos.mpr (h₂ b))
 · obtain ⟨d,hd,p⟩:=g.escape w (abs_pos.mp ((g.box v).shell.pos.trans reg.1))
   obtain ⟨δ,hδ,lt⟩:=exists_between p
   let U:Cell := .cut (-Base.plane d) (-δ)
   have m (q):q∈U ↔ δ<pitch d q:=by
    rw [Cell.mem_cut (neg_ne_zero.mpr hδ.ne'),inner_neg_left,neg_lt_neg_iff]; rfl
   exact .vanished ((m q).mpr lt)
    (((hy.also d hd).page _).zero_readK hδ (fun r h => ((m r).mp h).le) _)
lemma Loaded.cut (hy:g.Loaded Y) (live:DeskZoom.Live R)
  {a:Base} {f:Λ → Y.Label}
  (dvd:Reel.pull f (Reel.shift (fun _ => a) (Y.reel v))∣R)
  (i:I):
  g.Cut v R a (fun b => Y.sym (f b) i):=by
 let d:DeskIx → Base:=fun _ => a
 have port:=hy.port v i
 have dv:Reel.attach d f (Y.reel v)∣R:=by
  rwa [Reel.attach_def, ← Reel.pull_shift]
 refine ⟨?_, ?_⟩
 · have holds:DeskZoom.Holds (Y.reel v) (locs 0) (fun b => Y.sym b i):=port.held
   have j:=(holds.attach d f).dvd dv
   rw [zero_add] at j
   exact j
 · intro x h
   have paid:g.Paid 0 (x.shift (-a)):=by
    intro q w
    obtain ⟨h₁,h₂⟩:=h q w
    simpa [← sub_eq_add_neg,sub_nonpos] using And.intro h₁ h₂
   have j:=(port.bounds paid).attach (d:=d) (f:=f) live (.of_forall fun i => by
    obtain ⟨_,rfl⟩:=dv; exact dvd_mul_right ..)
   rw [zero_add,show d=jog 0 a from (zero_jog a).symm] at j
   simpa using j.shift
variable {x y:Λ → 𝓞 g.D.K} {c:ℝ}
omit [Finite Λ] [Nonempty Λ] in
lemma jog0 {d:Base} {z:Λ → 𝓞 g.D.K} (h:DeskZoom.Holds R (fun _ => d.place) z):
  DeskZoom.Holds R (locs (jog 0 d)) z:=by rw [zero_jog]; exact h
lemma Cut.back (hc:0≤c)
  (hy:g.Cut v R (c•g.A) y)
  (hx:DeskZoom.Holds R (fun _ => (c•g.A).place) x)
  (ht:DeskZoom.Holds R (fun _ => (c•g.tap).place) (x+y)):
  DeskZoom.Bounds R 0 x (g.box v) (g.back c):=by
 have paid:g.Paid (c•g.A) (g.back c):=by
  intro q _
  exact ⟨by simp [Gap.back],fun h => by simp [Gap.back,h]⟩
 rw [← add_sub_cancel_right x y]
 have ha:DeskZoom.Holds R (fun _ => (c•g.A).place) (x+y):=hx.zip_call hy.held (·+·)
 have b:=hy.bounds paid
 refine Zoom.Bounds.sub ?_ b (jog0 ha) (jog0 hy.held)
 apply ((Zoom.Bounds.linear b.live (jog0 ha)).join (.linear b.live (jog0 ht))).mono
 · exact .of_forall fun q => le_max_of_le_left (pitch_smul ..).symm.le
 · refine .of_forall fun q => ?_
   by_cases h:q∈g.band
   · simp [Gap.back,h,mul_max_of_nonneg _ _ hc]
   · simp [Gap.back,h]
lemma Cut.before
  (hy:g.Cut v R g.A y)
  (hx:DeskZoom.Holds R (fun _ => g.A.place) x)
  (bx:DeskZoom.Bounds R 0 x (g.box v) (g.primary g.κ)):
  DeskZoom.Bounds R 0 (x+y) (g.box v) g.before:=by
 have paid:g.Paid g.A g.before:=by
  intro q w
  exact ⟨by simp [Gap.before,w],fun b => by simp [Gap.before,w,b]⟩
 refine Zoom.Bounds.add ?_ (hy.bounds paid) (jog0 hx) (jog0 hy.held)
 apply ((Zoom.Bounds.linear bx.live (jog0 hx)).join bx).mono
 · refine .of_forall fun q => ?_
   by_cases w:q∈g.wedge
   · simp [Gap.before,w]
   · simpa [Gap.before,w,primary] using g.off_wedge w
 · refine .of_forall fun q => ?_
   by_cases w:q∈g.wedge
   · by_cases b:q∈g.band <;> simp [Gap.before,primary,w,b]
   · simpa [Gap.before,w,primary] using (g.off_wedge w).trans (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left (g.A_J q) g.κ_pos.le))
lemma Cut.copyOld (hc:0≤c)
  (hy:g.Cut v R (c•g.A) y)
  (ht:DeskZoom.Holds R (fun _ => (c•g.tap).place) y):
  DeskZoom.Bounds R 0 y (g.box v) (g.copyOld c):=by
 let z:Stain:=
  ⟨g.wedge.piecewise (pitch (c•g.A)) ((g.copyOld c).h),
   (g.wedge \ g.band).piecewise (pitch (c•g.A)) ((g.copyOld c).j)⟩
 have paid:g.Paid (c•g.A) z:=by
  intro q w
  exact ⟨by simp [z,w],fun b => by
   simp only [z]
   rw [Set.piecewise_eq_of_mem _ _ _ (show q∈g.wedge \ g.band from ⟨w,b⟩)]⟩
 have b:=hy.bounds paid
 apply (b.join (.linear b.live (jog0 ht))).mono
 · refine .of_forall fun q => ?_
   by_cases w:q∈g.wedge
   · simp [z,Gap.copyOld,w,mul_max_of_nonneg _ _ hc]
   · simp [z,w]
 · refine .of_forall fun q => ?_
   simp only [z,Stain.join_j]
   by_cases w:q∈g.wedge \ g.band
   · rw [Set.piecewise_eq_of_mem _ _ _ w]
     simp [Gap.copyOld,w.1,w.2,mul_max_of_nonneg _ _ hc]
   · rw [Set.piecewise_eq_of_notMem _ _ _ w]
     exact le_max_left _ _
variable (g)
lemma size:Real.log (Nat.card g.Symbol)=Module.finrank ℚ g.D.K * Real.log g.M:=by
 rw [Nat.card_eq_fintype_card]
 simp only [Symbol,Letter,Fintype.card_fun,ZMod.card,card_idx,Nat.cast_pow,Real.log_pow]
lemma dec_cube (a:g.Symbol):InCube g.basis g.M (g.decode a):=by
 intro i
 change coef g.D.K (readLetter g.D.K g.M a) i∈_
 rw [coef_readLetter]
 exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
abbrev Deep (v:FPlace F):=(g.box v).Width g.M
variable {g}
lemma Deep.wide (hw:g.Deep v):(g.box v).Width (2*g.M):=
 ⟨by have:=hw.pos; omega,dvd_mul_of_dvd_right hw.dvd _⟩
lemma Loaded.small (hy:g.Loaded Y) (i:I) (a:Y.Label):
  InCube g.basis (2*g.M) (Y.sym a i):=
 InCube.mono (n:=g.M) (hy.cube _ (Y.sym_mem a) i) (by omega)
lemma Loaded.plus (hy:g.Loaded Y) (i:I) (a:Y.Label) (b:g.Symbol):
  InCube g.basis (2*g.M) (g.decode b+Y.sym a i):=by
 intro j
 rw [map_add,Finsupp.add_apply,two_mul,Nat.cast_add]
 have h:=g.dec_cube b j
 have k:=hy.cube _ (Y.sym_mem a) i j
 exact ⟨add_nonneg h.1 k.1,add_lt_add h.2 k.2⟩
end CurveBSD.BSD.H.Approx.Transfer.Gap
end
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer.Gap
open Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical
variable {F:Level}
open Reel
variable (g:Gap F) {I:Type} [Fintype I] {c:ℝ}
abbrev Desk (u:Submean F):=Reel DeskIx (CPlus u.place.p)
def Film (v:FPlace F) (c:ℝ) (R:Reel DeskIx (CPlus v.p) g.Symbol):Prop:=
 ∃ r:Reel Temp (CPlus v.p) g.Symbol,
  BoxOp (g.box v) g.decode r (c•g.A) (g.primary c) ∧
  R=reindex DeskZoom.t r
abbrev Row (I:Type):=I → g.Symbol
def word (p:g.Row I) (i:I):=g.decode (p i)
variable {g} {u:Submean F} {R:Desk u g.Symbol}
 {Λ:Type} [Finite Λ] [Nonempty Λ] {X:Desk u Λ}
namespace Film
variable (f:g.Film u.place c R)
include f
lemma stable:u.lens.Stable R:=by
 obtain ⟨r,op,rfl⟩:=f
 intro B good
 have h:=u.lens.stable_record ((c•g.A).place) good
 have k:=op.safe (c:=0) (s:=id) (v:=c•g.A) h
  (by rw [zero_jog]; exact (DeskZoom.holds_record ..).mul_left _)
 have held:=op.held_play u.lens.toZoom 0 id
 rw [zero_jog] at held
 have hk:=k.1
 rw [mul_right_comm] at hk
 rw [← DeskZoom.play_id_zero]
 exact hk.congr (held.mul_left B).mul_record
lemma pin (I:Type) [Fintype I] (deep:g.Deep u.place):
  u.lens.pin (reps I R) =
   Fintype.card I*(g.box u.place).diff g.M 0 (g.primary c):=by
 rw [(stable f).pin_reps I]
 obtain ⟨r,op,rfl⟩:=f
 have k:=((BoxOp.record_zero op.injective).mul op).price_alone
  u.lens 0 deep g.dec_cube g.size
 rw [map_mul,Zoom.play_record_zero,Zoom.play_id_zero] at k
 have zero:=(g.box u.place).area_linear g.M 0
 rw [Stain.linear_zero] at zero
 rw [BoxShape.diff_eq _ _ .zero op.fit,zero,sub_zero,Lens.pin,mul_comm _ (Reel.record _ _)]
 exact congrArg (_ * ·) k
lemma held (I:Type) [Fintype I]:
  DeskZoom.Holds (reps I R) (fun _ => (c•g.A).place) id:=by
 obtain ⟨r,op,rfl⟩:=f
 have h:=op.held_play DeskZoom 0 id
 rw [zero_jog,Zoom.play_id_zero] at h
 have parts (i:I):=(h.pull (fun p:g.Row I => p i)).dvd
  (Finset.dvd_prod_of_mem (fun j => pull (fun p:g.Row I => p j) _) (Finset.mem_univ i))
 filter_upwards [eventually_all.mpr parts] with n hn
 exact fun _ _ eq => funext fun i => hn i eq
lemma safe (z:Λ → g.Row I) {a:Base} (good:u.lens.Good X)
  (hx:DeskZoom.Holds X (fun _ => a.place) z):
  u.lens.Good (X*pull z (reps I R)) ∧
   u.lens.press X≤u.lens.press (X*pull z (reps I R)):=by
 obtain ⟨r,op,rfl⟩:=f
 simp only [reps_def,map_prod,pull_pull]
 apply ups good
 intro i B d k
 rw [← DeskZoom.play_zero]
 exact op.safe (v:=a) k (by rw [zero_jog]; exact (hx.dvd d).comp (· i))
lemma range (deep:g.Deep u.place) (z:Λ → g.Row I) {w:Stain}
  (fit:w.Fit (g.box u.place).shell) (good:u.lens.Good X)
  (old : ∀ i,DeskZoom.Bounds X 0 (fun b => g.word (z b) i) (g.box u.place) w):
  u.lens.Range X (pull z (reps I R)) 0
   (Fintype.card I*(g.box u.place).diff g.M w (g.primary c)):=by
 obtain ⟨r,op,rfl⟩:=f
 simp only [reps_def,map_prod,pull_pull]
 apply ranges good
 intro i B d k
 rw [← DeskZoom.play_zero]
 exact op.range k ((old i).dvd k.live d) fit deep (fun _ => g.dec_cube _)
lemma bounds (z:Λ → g.Row I) (good:u.lens.Good X)
  (d:pull z (reps I R)∣X) (i:I):
  DeskZoom.Bounds X 0 (fun b => g.word (z b) i) (g.box u.place) (g.primary c):=by
 obtain ⟨r,op,rfl⟩:=f
 refine op.enforce (s:=fun b => z b i) good.live ?_
 rw [DeskZoom.play_zero]
 simp only [reps_def,map_prod,pull_pull] at d
 have dvd:=(Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans d
 exact .of_forall fun _ => by obtain ⟨_,rfl⟩:=dvd; exact dvd_mul_right ..
end Film
lemma vector_fee {w:Stain} {m:ℕ}
  (good:u.lens.Good X)
  (z:Λ → I → 𝓞 g.D.K) (a:Base)
  (fit:w.Fit (g.box u.place).shell)
  (deep:(g.box u.place).Width m)
  (cube : ∀ i b,InCube g.basis m (z b i))
  (old : ∀ i,DeskZoom.Bounds X 0 (fun b => z b i) (g.box u.place) w):
  u.lens.Range X (recAt a z) 0
   (Fintype.card I*(g.box u.place).diff m w (.linear a)):=by
 rw [recAt_pi]
 apply ranges good
 intro i B d k
 have fee:=k.record_bound ((old i).dvd k.live d) fit deep (cube i) a
 rw [zero_jog] at fee
 exact fee
variable (g) in
omit [Fintype I] in
lemma word_injective:Function.Injective (g.word (I:=I)):=by
 intro p p' e
 funext i
 simpa [word,decode] using congrArg (stamp g.D.K g.M) (congrFun e i)
def packet (g:Gap F) (Y:g.Pad I) (u:Submean F) (c:ℝ):Desk u Y.Label:=
 shift (fun _ => c•g.A) (Y.reel u.place)
variable (Y:g.Pad I)
omit [Fintype I] in
lemma good_packet (u:Submean F) (c):u.lens.Good (packet g Y u c):=by
 rw [packet,Lens.good_shift]
 exact Y.good u
omit [Fintype I] in
lemma held_packet (u:Submean F) (c):
  DeskZoom.Holds (packet g Y u c) (fun _ => (c•g.A).place) Y.sym:=by
 have h:=(Y.held u.place).shift (c:=0) (fun _ => c•g.A)
 rw [zero_add] at h
 exact h
variable {Y}
lemma Loaded.tap_inc (hy:g.Loaded Y) (deep:g.Deep u.place) (hc:0≤c):
  c*(2*g.L*Y.entropy g.e.val+Fintype.card I*(g.rent-2*g.L*g.bar)) ≤
  u.lens.inc (packet g Y u c) (recAt (c•g.tap) Y.sym):=by
 have good:=good_packet Y u c
 have held:=held_packet Y u c
 have gt:=(record_cost good held (c•g.tap)).good
 have fee:=vector_fee gt Y.sym (c•g.T) (g.copyOld_fit _ hc) deep.wide hy.small
  (fun i => (hy.cut gt.live (f:=id) (a:=c•g.A)
   (by rw [pull_id]; exact dvd_mul_right ..) i).copyOld hc
   (((DeskZoom.holds_record (fun _ => (c•g.tap).place) Y.sym).mul_left (packet g Y u c)).comp (· i)))
 have hi:=fee.hi
 have lo:=(record_cost
  (record_cost good held (c•g.T)).good (held.mul (recAt (c•g.T) Y.sym)) (c•g.tap)).lo
 have forth:
   u.lens.inc (packet g Y u c) (recAt (c•g.T) Y.sym) =
    (c*(2*g.L))*Y.entropy g.e.val:=by
  have eq:c•g.T=(c*(2*g.L))•g.e.val+c•g.A:=by
   rw [T,smul_add,smul_smul,add_comm]
  rw [eq, ← shift_recAt,packet,Lens.inc,← map_mul,Lens.press_shift,Lens.press_shift]
  exact (hy.ready.range_copy u (t:=c*(2*g.L)) (mul_nonneg hc (by linarith only [g.L_pos]))).eq
 unfold Lens.inc at hi lo forth ⊢
 rw [mul_right_comm] at lo
 linarith only [hi,lo,forth,mul_le_mul_of_nonneg_left (g.copy_fee u.place hc)
  (Nat.cast_nonneg (Fintype.card I))]
end CurveBSD.BSD.H.Approx.Transfer.Gap
end
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology CAT P2.Count P2 Model Approx Sync H2 Ink
variable {σ:Scale} {F:Level} {S:Finset (FPlace F)}
abbrev assignment (σ:Scale) (F:Level):Assignment (G F) σ where
 F:=labels σ F
 count _:=rfl
abbrev Path (S:Finset (FPlace F)) (A:Label σ):=
 Trail σ S ((labels σ F).obj A)
structure Law {A:Label σ} (x:Path S A) (r:ℝ):Prop where
 zero (v z):x v z 0=0
 vol (v z t) (ht:0≤t):vol (x v z t)=0
 dist : ∃ f:ℕ → ℝ,Tendsto f σ.f (𝓝 r) ∧
  ∀ v z t u,0≤t → 0≤u → dist (x v z t) (x v z u)^2=f z.n*(t-u)^2
structure Portfolio (t:Tariff) (σ:Scale) (F:Level) (S:Finset (FPlace F)) where
 anchor (A:Label σ):Path S A
 coil (v:S) (z:Site v.val):
  Device.Coil (X:=(assignment σ F).dev (stage σ z).geo)
   (Set.Ici 0) (fun h A => anchor A v z h)
 anchor_law A:Law (anchor A) A.rate
 anchor_gen A:Gen (anchor A) 0
 page (v:S) (z:Site v.val) {D:CountCat σ} (f:Trace v.val.p D):
  (stage σ z).geo.pt ((labels σ F).obj (tag D))
 page_vol (v:S) (z:Site v.val) {D:CountCat σ} (f:Trace v.val.p D):
  vol (page v z f)=0
 page_dist (v:S) {D:CountCat σ} (f g:Trace v.val.p D):
  ∃ a:ℕ → ℝ,Tendsto a σ.f (𝓝 (f.energy g)) ∧
   ∀ z,dist (page v z f) (page v z g)^2=a z.n
 page_full (v:S) (z:Site v.val) {D:CountCat σ} (d : ∀ n,Dies v.val.p (D n))
   {h:ℝ} (hh:0≤h):
  page v z (Trace.full d h)=anchor (tag D) v z h
 page_emit (v:S) (z:Site v.val) {D E:CountCat σ} (f:Trace v.val.p D)
   (g:Trace v.val.p E) (e : ∀ n,D n →+ E n)
   (h : ∀ r∈belt v.val.p,
    f.ker z.n r≤(g.ker z.n r).comap (Bits.map v.val.p (e z.n))):
  (assignment σ F).emits (page v z f) (asTag D E fun n => e n) (page v z g)
 box (r:Request σ F) (w:ℝ):
  ∃ M:Radix σ,w≤M.width ∧ ∃ x:Path S (tag (r.reel M)),
   Law x r.rank ∧
   Gen x (r.price t M.width) ∧
   ∀ (v:S) (z:Site v.val) (h:ℝ),0<h →
    (assignment σ F).emits (x v z h) (fun _ => id) (anchor _ v z 0) ∧
    (assignment σ F).emits (x v z h) (r.readTag v.val M h) (page v z (r.mask v.val h))
end CurveBSD.BSD.H.Loops
end
end
