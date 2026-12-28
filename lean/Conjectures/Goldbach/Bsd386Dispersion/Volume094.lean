import Conjectures.Goldbach.Bsd386Dispersion.Volume084
import Conjectures.Goldbach.Bsd386Dispersion.Volume089
import Conjectures.Goldbach.Bsd386Dispersion.Volume091
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
namespace Tape
lemma slotMod {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L] (a b:L):
  size (a⊔b)=size a+size b-size (a⊓b):=by
 linarith only [size_inf_add_size_sup a b]
variable {F:Level} {p q r:Profile} {w v:ℝ} {P:Pole}
  {X Y:A.C} {s:Cut X}
structure Safe (F:Level) (w:ℝ) (p:Profile):Prop where
 reg:p.Regular F
 lt:p.mu<w
structure Inc (F:Level) (w:ℝ) (p q:Profile):Prop where
 reg:p.Regular F
 hi:Safe F w q
 le:p≤q
lemma Safe.pos (h:Safe F w p):0<w:=
 (Profile.mu_nonneg h.reg.nonneg).trans_lt h.lt
lemma Safe.mono (h:Safe F w p) (hw:w≤v):Safe F v p:=⟨h.reg,h.lt.trans_le hw⟩
lemma Safe.inc (h:Safe F w p):Inc F w 0 p:=⟨.zero,h,h.reg.nonneg⟩
lemma Inc.lo (h:Inc F w p q):Safe F w p:=
 ⟨h.reg,(Profile.mu_mono h.le).trans_lt h.hi.lt⟩
lemma Inc.mono (h:Inc F w p q) (hw:w≤v):Inc F v p q:=
 ⟨h.reg,h.hi.mono hw,h.le⟩
structure Rise (w:ℝ) where
 v:ℝ
 P:Pole
 drop:P.Drop w v
namespace Rise
lemma drop_zero (w:ℝ):(0:Pole).Drop w w:=⟨le_rfl,fun _ => rfl,by simp⟩
instance:Nonempty (Rise w):=⟨⟨_,_,drop_zero w⟩⟩
instance:Preorder (Rise w) where
 le i j := ∃ P,P.Drop i.v j.v∧i.P+P=j.P
 le_refl _:=⟨_,drop_zero _,add_zero _⟩
 le_trans i j k:=by
  rintro ⟨P,h,e⟩ ⟨Q,k,d⟩
  exact ⟨_,h.add k,by rw [← add_assoc,e,d]⟩
instance:IsDirectedOrder (Rise w):=by
 constructor
 intro i j
 have h:j.P.Drop i.v (i.v+j.P.width):=⟨j.drop.nonneg,j.drop.isPin,rfl⟩
 have k:i.P.Drop j.v (i.v+j.P.width):=
  ⟨i.drop.nonneg,i.drop.isPin,by rw [i.drop.eq,j.drop.eq]; ring⟩
 exact ⟨⟨_,_,i.drop.add h⟩,⟨_,h,rfl⟩,⟨_,k,add_comm _ _⟩⟩
lemma tends (w):Tendsto Rise.v (atTop (α:=Rise w)) atTop:=by
 refine tendsto_atTop.2 fun b ↦ ?_
 let i:Rise w:=⟨_,_,Pole.radix_drop ⟨2,Nat.prime_two⟩ (le_max_left w b)⟩
 filter_upwards [eventually_ge_atTop i] with j hj
 obtain ⟨_,h,_⟩:=hj
 exact le_trans (le_max_right w _) h.le
end Rise
variable (T:Tape A)
def wall (w:ℝ) (q:Profile) (X:A.C):Cut (T.obj w ⊗ X):=
 cylL (T.kernel w q) X
def mover (q:Profile) (s:Cut X) (i:Rise w):Cut (T.obj w ⊗ X):=
 pullCut (T.incl w i.v i.P ▷ X) (T.slotSection i.v q s)
lemma sweep_eq (w q) (s:Cut X):
  T.sweep w q s = ⨆ i:Rise w,T.mover q s i:=by
 apply le_antisymm
 · exact iSup_le fun v ↦ iSup_le fun P ↦ iSup_le fun h ↦ iSup_le fun k ↦ iSup_le fun l ↦
    le_iSup (T.mover q s) ⟨_,_,h,k,l⟩
 · refine iSup_le fun i ↦ le_iSup_of_le i.v (le_iSup_of_le i.P ?_)
   exact le_iSup_of_le i.drop.nonneg (le_iSup_of_le i.drop.isPin (le_iSup_of_le i.drop.eq le_rfl))
lemma mover_le_sweep (q) (s:Cut X) (i:Rise w):
  T.mover q s i≤T.sweep w q s:=by rw [sweep_eq]; exact le_iSup ..
section
variable [T.Base]
lemma slotSection_le_sweep (w q) (s:Cut X):
  T.slotSection w q s≤T.sweep w q s:=by
 have h:=T.mover_le_sweep q s ⟨_,_,Rise.drop_zero w⟩
 simpa only [mover,incl_zero,id_whiskerRight,pullCut_id] using h
lemma wall_le_sweep (w q) (s:Cut X):T.wall w q X≤T.sweep w q s:=
 le_trans le_sup_right (T.slotSection_le_sweep w q s)
lemma Γ_le_sweep (w q) (s:Cut X):T.Γ w s≤T.sweep w q s:=
 le_trans le_sup_left (T.slotSection_le_sweep w q s)
@[simp] lemma wall_zero (w) (X:A.C):T.wall w 0 X=⊤:=by
 rw [wall,kernel_zero,cylL,tensorCut_top_top]
@[simp] lemma induced_zero (w q) (s:Cut X):T.induced w 0 q s=T.sweep w q s:=by
 rw [induced,kernel_zero,cylL,tensorCut_top_top,inf_top_eq]
lemma wall_anti (g:Inc F w p q) (X:A.C):T.wall w q X≤T.wall w p X:=
 tensorCut_mono (T.kernel_antitone w g.reg.nonneg g.le) le_rfl
lemma wall_le_induced (g:Inc F w p q) (s:Cut X):
  T.wall w q X≤T.induced w p q s:=
 le_inf (T.wall_le_sweep ..) (T.wall_anti g X)
lemma size_kernel_safe (h:Safe F w q):size (T.kernel w q)=w-q.mu:=by
 rw [T.size_kernel w h.reg.nonneg,posPart_eq_self.mpr (sub_nonneg.mpr h.lt.le)]
lemma size_wall (h:Safe F w q) (X:A.C):size (T.wall w q X)=(w-q.mu)*P2.H.mass X:=by
 rw [wall,cylL,size_tensorCut,T.size_kernel_safe h,size_cut_top]
lemma size_top_tape (hw:0≤w) (X:A.C):
  size (⊤:Cut (T.obj w ⊗ X))=w*P2.H.mass X:=by
 rw [size_cut_top,mass_tensor,mass_obj,posPart_eq_self.mpr hw]
lemma pull_wall (h:Safe F w q) (k:P.Drop w v) (X:A.C):
  pullCut (T.incl w v P ▷ X) (T.wall v q X)=T.wall w q X:=by
 simp only [wall,cylL,pullCut_whiskerRight,
  T.pull_incl_kernel k.nonneg k.isPin k.eq h.reg.nonneg]
lemma size_pull_of_wall_le (h:Safe F w q) (k:P.Drop w v)
  {z} (hz:T.wall v q X≤z):
  size (pullCut (T.incl w v P ▷ X) z)=size z-(v-w)*P2.H.mass X:=by
 have a:=dirDist_pullCut_le (T.incl w v P ▷ X) z (T.wall v q X)
 have b:=dirDist_pullCut_le (T.incl w v P ▷ X) ⊤ z
 have h':=h.mono k.le
 rw [dirDist,dirDist,inf_of_le_right hz,inf_of_le_right (pullCut_mono _ hz),
  T.pull_wall h k,T.size_wall h,T.size_wall h'] at a
 rw [pullCut_top,dirDist,dirDist,top_inf_eq,top_inf_eq,T.size_top_tape h.pos.le,
  T.size_top_tape h'.pos.le] at b
 linarith only [a,b]
lemma pull_sup_of_wall_le (h:Safe F w q) (k:P.Drop w v)
  {y z} (hy:T.wall v q X≤y) (hz:T.wall v q X≤z):
  pullCut (T.incl w v P ▷ X) (y⊔z) =
   pullCut (T.incl w v P ▷ X) y⊔pullCut (T.incl w v P ▷ X) z:=by
 symm
 apply eq_of_le_of_size_eq
 · exact sup_le (pullCut_mono _ le_sup_left) (pullCut_mono _ le_sup_right)
 rw [slotMod, ← pullCut_inf,T.size_pull_of_wall_le h k hy,T.size_pull_of_wall_le h k hz,
  T.size_pull_of_wall_le h k (le_inf hy hz),T.size_pull_of_wall_le h k (le_sup_of_le_left hy),
  slotMod]
 ring
lemma mover_sup_wall (g:Inc F w p q) (s:Cut X) (i:Rise w):
  T.mover q s i⊔T.wall w p X=T.mover p s i:=by
 have e:=T.wall_anti (g.mono i.drop.le) X
 unfold mover
 rw [← T.pull_wall g.lo i.drop,
  ← T.pull_sup_of_wall_le g.hi i.drop (show T.wall _ q X≤T.slotSection _ q s from le_sup_right) e]
 unfold slotSection
 unfold wall at *
 rw [sup_assoc,sup_of_le_right e]
lemma sweep_sup_wall (g:Inc F w p q) (s:Cut X):
  T.sweep w q s⊔T.wall w p X=T.sweep w p s:=by
 simp only [sweep_eq,iSup_sup,T.mover_sup_wall g]
lemma induced_sup_wall (g:Inc F w p r) (k:Inc F w r q) (s:Cut X):
  T.induced w p q s⊔T.wall w r X=T.induced w p r s:=by
 change (T.sweep w q s⊓T.wall w p X)⊔_=T.sweep w r s⊓T.wall w p X
 rw [← T.sweep_sup_wall k,sup_comm, ← sup_inf_assoc_of_le _ (T.wall_anti g X),
  sup_comm]
lemma induced_inf_wall (g:Inc F w p r) (q) (s:Cut X):
  T.induced w p q s⊓T.wall w r X=T.induced w r q s:=by
 change (T.sweep w q s⊓T.wall w p X)⊓_=T.sweep w q s⊓T.wall w r X
 rw [inf_assoc,inf_of_le_right (T.wall_anti g X)]
end
variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X]
lemma Core.tendsto_mover (hs:T.Core F s) (h:Safe F w q):
  Tendsto (T.mover q s) atTop (𝓝 (T.sweep w q s)):=by
 rw [sweep_eq]
 apply tendsto_atTop_iSup
 intro i j e
 obtain ⟨P,k,d⟩:=e
 rw [mover,mover, ← d, ← T.incl_comp i.drop k,comp_whiskerRight,pullCut_comp]
 apply pullCut_mono
 refine sup_le ?_ ?_
 · rw [← hs.pull_incl_Γ k.nonneg k.isPin k.eq]
   exact pullCut_mono _ le_sup_left
 · change T.wall _ q X≤_
   rw [← T.pull_wall (h.mono i.drop.le) k X]
   exact pullCut_mono _ le_sup_right
lemma Core.size_slotSection (hs:T.Core F s) (h:Safe F w q):
  size (T.slotSection w q s) =
   (w-q.mu)*P2.H.mass X+(Hcut s w-Hcut s (w-q.mu)):=by
 rw [slotSection,slotMod,hs.size_Γ,hs.size_Γ_inf_kernel _ h.reg.basic,
  ← wall,T.size_wall h]
 ring
lemma Core.size_sweep (hs:T.Core F s) (rs:Rational s) (h:Safe F w q):
  size (T.sweep w q s)=size (T.wall w q X)+q.mu*size s:=by
 refine tendsto_nhds_unique ((continuous_size.tendsto _).comp (hs.tendsto_mover h)) ?_
 rw [T.size_wall h]
 have t:Tendsto (fun b ↦ Hcut s b-b*size s) atTop (𝓝 (cutDeg s)):=
  (hasRational_bot s).lim_upper rs
 have v:Tendsto (fun i:Rise w ↦ i.v-q.mu) atTop atTop:=by
  simp only [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ (Rise.tends w)
 have l:=(t.comp (Rise.tends w)).sub (t.comp v)
 rw [sub_self] at l
 convert l.const_add ((w-q.mu)*P2.H.mass X+q.mu*size s) using 1
 · ext i
   simp only [Function.comp_apply,mover]
   rw [T.size_pull_of_wall_le h i.drop (z:=T.slotSection _ q s) le_sup_right,
    hs.size_slotSection (h.mono i.drop.le)]
   ring
 · rw [add_zero]
lemma Core.size_induced (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  size (T.induced w p q s)=size (T.wall w q X)+(q.mu-p.mu)*size s:=by
 have l:=size_inf_add_size_sup (T.sweep w q s) (T.wall w p X)
 rw [T.sweep_sup_wall g,hs.size_sweep rs g.hi,hs.size_sweep rs g.lo] at l
 change size (T.sweep w q s⊓T.wall w p X)=_
 linarith only [l]
lemma Core.pull_sweep (hs:T.Core F s) (rs:Rational s) (h:Safe F w q) (k:P.Drop w v):
  pullCut (T.incl w v P ▷ X) (T.sweep v q s)=T.sweep w q s:=by
 have h':=h.mono k.le
 apply eq_of_le_of_size_eq
 · refine le_of_tendsto' (((continuous_pullCut _).tendsto _).comp (hs.tendsto_mover h')) ?_
   intro i
   rw [Function.comp_apply,mover, ← pullCut_comp, ← comp_whiskerRight,
    T.incl_comp k i.drop]
   exact T.mover_le_sweep q s ⟨_,_,k.add i.drop⟩
 · rw [T.size_pull_of_wall_le h k (T.wall_le_sweep ..),hs.size_sweep rs h,hs.size_sweep rs h',
    T.size_wall h,T.size_wall h']
   ring
lemma Core.pull_induced (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) (k:P.Drop w v):
  pullCut (T.incl w v P ▷ X) (T.induced v p q s)=T.induced w p q s:=by
 change pullCut _ (T.sweep _ _ _⊓T.wall _ _ _)=T.sweep _ _ _⊓T.wall _ _ _
 rw [pullCut_inf,hs.pull_sweep rs g.hi k,T.pull_wall g.lo k]
omit [Shifts A] [H.Good A] [T.Good] [Neutral X] in
lemma maps_wall (T:Tape A) (w p) (f:X ⟶ Y):
  T.wall w p X≤pullCut (_ ◁ f) (T.wall w p Y):=by
 rw [← pushCut_le_iff,wall,cylL,pushCut_whiskerLeft]
 exact tensorCut_mono le_rfl le_top
lemma Core.maps_induced [Neutral Y] {t:Cut Y} (hs:T.Core F s) (ht:T.Core F t)
  (f:X ⟶ Y) (hf:s≤pullCut f t) (w p q):
  T.induced w p q s≤pullCut (_ ◁ f) (T.induced w p q t):=by
 rw [induced,induced,pullCut_inf]
 refine inf_le_inf ?_ (T.maps_wall w p f)
 rw [sweep_eq]
 refine iSup_le fun i ↦ le_trans ?_ (pullCut_mono _ (T.mover_le_sweep q t i))
 rw [mover,mover, ← pullCut_comp,whisker_exchange,pullCut_comp]
 refine pullCut_mono _ (sup_le ?_ ?_)
 · exact (hs.Γ_mono (ht.pull f) hf _).trans <| by
    rw [ht.Γ_pull]
    exact pullCut_mono _ le_sup_left
 · exact (T.maps_wall _ _ f).trans (pullCut_mono _ le_sup_right)
lemma Core.sweep_mono {t:Cut X} (hs:T.Core F s) (ht:T.Core F t) (hst:s≤t) (w q):
  T.sweep w q s≤T.sweep w q t:=by
 simpa using hs.maps_induced ht (𝟙 _) (by simpa) w 0 q
end Tape
namespace Tape
variable {F:Level} {p q:Profile} {w v:ℝ} {P:Pole}
  {X:A.C} {s:Cut X} (T:Tape A)
def shield (w:ℝ) (q:Profile) (u:Cut X):Cut (T.obj w ⊗ X):=
 T.wall w q X⊔(BSD.P2.H.tensorCut ⊤ u)
section
variable [T.Base]
lemma size_shield (h:Safe F w q) (u:Cut X):
  size (T.shield w q u)=size (T.wall w q X)+q.mu*size u:=by
 rw [shield,slotMod,size_tensorCut,size_cut_top,mass_obj,posPart_eq_self.mpr h.pos.le,
  wall,cylL, ← tensorCut_inf_inf,inf_top_eq,top_inf_eq,size_tensorCut (V:=u),
  T.size_kernel_safe h]
 ring
lemma pull_shield (h:Safe F w q) (k:P.Drop w v) (u:Cut X):
  pullCut (T.incl w v P ▷ X) (T.shield v q u)=T.shield w q u:=by
 have h':=h.mono k.le
 symm
 apply eq_of_le_of_size_eq
 · refine sup_le ?_ ?_
   · rw [← T.pull_wall h k]
     exact pullCut_mono _ le_sup_left
   · rw [← pushCut_le_iff,pushCut_whiskerRight]
     exact le_sup_of_le_right (tensorCut_mono le_top le_rfl)
 · rw [T.size_pull_of_wall_le h k (z:=T.shield _ q u) le_sup_left,
    T.size_shield h,T.size_shield h',T.size_wall h,T.size_wall h']
   ring
end
variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X]
private lemma mover_gap (g:Inc F w p q) (i:Rise w) (u:Cut X):
  dirDist (T.mover q s i⊓T.wall w p X) (T.shield w q u) ≤
   dirDist (T.Γ i.v s⊓T.wall i.v p X) (T.shield i.v q u):=by
 rw [mover, ← T.pull_wall g.lo i.drop, ← pullCut_inf, ← T.pull_shield g.hi i.drop]
 refine (dirDist_pullCut_le ..).trans ?_
 change dirDist ((T.Γ i.v s⊔T.wall i.v q X)⊓T.wall i.v p X) _≤_
 rw [sup_comm,sup_inf_assoc_of_le _ (T.wall_anti (g.mono i.drop.le) X)]
 have l:T.wall i.v q X≤T.shield i.v q u:=le_sup_left
 exact (show dirDist _ (T.shield i.v q u)≤_ from by
  conv_lhs => rhs; rw [← sup_of_le_right l]
  exact dirDist_sup_left_le ..)
private lemma cut_lim {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
  {I:Type*} {l:Filter I} [l.NeBot] {f:I → Z} {z:Z}
  (hf:Tendsto f l (𝓝 z)) (u v:Z) (r:ℝ)
  (hk : ∀ i,dirDist (f i⊓u) v≤r):dirDist (z⊓u) v≤r:=by
 have t:Tendsto (fun i => f i⊓u) l (𝓝 (z⊓u)):=hf.inf_nhds tendsto_const_nhds
 exact le_of_tendsto' ((continuous_dirDist.tendsto (z⊓u,v)).comp
  (t.prodMk_nhds (tendsto_const_nhds (x:=v)))) hk
lemma Core.induced_thin (hs:T.Core F s) {ε:ℝ} (he:0<ε):
  ∃ δ>0, ∀ {w p q},Inc F w p q → ∀ y,(q-p).Within F y δ →
   dirDist (T.induced w p q s) (T.shield w q (T.tr y s))≤(q.mu-p.mu)*ε:=by
 obtain ⟨δ,hδ,k⟩:=hs.Γ_leak he
 refine ⟨δ,hδ,fun {w p q} g y hy ↦ ?_⟩
 unfold induced
 refine cut_lim (hs.tendsto_mover g.hi) _ _ _ (fun i => ?_)
 refine (mover_gap (T:=T) (s:=s) g i (T.tr y s)).trans ?_
 have m:=k i.v y g.reg.basic g.reg.atLevel (hy.basic (sub_nonneg.mpr g.le))
   (g.hi.reg.atLevel.sub g.reg.atLevel) hy
 rw [Profile.mu_sub,add_sub_cancel] at m
 unfold shield wall
 exact m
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
open MeasureTheory
private lemma ae_gap {L:Type*} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L] {f:Score L} {g:ℕ → Score L}
  (hf:f.L1) (hg : ∀ n,(g n).L1) (hs:Summable fun n => (g n).d₁ f):
  ∀ᵐ t ∂volume,Tendsto (fun n => (g n).level t) atTop (𝓝 (f.level t)):=by
 let d (n) (t):=dist ((g n).level t) (f.level t)
 have hi (n):Integrable (d n):=Score.integrable_gap (hg n) hf
 have hm (n):=(hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
 have he : ∀ᵐ t ∂volume, ∑' n,ENNReal.ofReal (d n t)<⊤:=by
  refine ae_lt_top' (AEMeasurable.tsum hm) ?_
  have ht (n):(∫⁻ t,ENNReal.ofReal (d n t))=ENNReal.ofReal ((g n).d₁ f):=
   (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => dist_nonneg)).symm
  rw [lintegral_tsum hm,tsum_congr ht, ← ENNReal.ofReal_tsum_of_nonneg _ hs]
  · exact ENNReal.ofReal_ne_top
  · exact fun n => Score.d₁_nonneg _ _
 filter_upwards [he] with t ht
 apply tendsto_iff_dist_tendsto_zero.mpr
 simpa only [d,ENNReal.toReal_ofReal dist_nonneg] using
  (ENNReal.summable_toReal ht.ne).tendsto_atTop_zero
private lemma transported {X:A.C} {s:Cut X} (r:Rational s) (t:ℝ):
  pushCut (sat s).arrow (geCut _ t)=betweenGE ⊥ s t:=by
 have win (y:ℝ):Wins ⊥ s (-y) (pushCut (sat s).arrow (geCut _ y)):=by
  have g:=rational_geCut (sat s:A.C) y
  refine ⟨g.push _,bot_le,(pushCut_mono _ le_top).trans ?_, ?_⟩
  · rw [pushCut_top,imageSubobject_mono,Subobject.mk_arrow,r.liftCut_sat]
  · rw [cutChi,g.cutDeg_push_mono,size_pushCut_mono, ← cutChi,cutChi_geCut,
     r.H0_sat,Hcut]
    rw [imageSubobject_mono,Subobject.mk_arrow]
    exact r.saturated
 apply tendsto_nhds_unique _ ((hasRational_bot s).tendsto_GE win t)
 exact (continuous_pushCut _).continuousAt.tendsto.comp (tendsto_geCut_left _ t)
variable {T:Tape A}
private lemma Shuttle.level_web (P:T.Shuttle F X) (h:liftCut P.web=⊤) (t:ℝ):
  (tone P.web).level t=pushCut P.f (betweenGE ⊥ P.s t):=by
 obtain ⟨e,eq⟩:=P.iso_web
 rw [level_tone h,level_pitch]
 have z:pushCut e.hom (geCut _ t)=geCut _ t:=by
  refine le_antisymm (push_geCut_le ..) ?_
  simpa [← pushCut_comp] using pushCut_mono e.hom (push_geCut_le e.inv t)
 rw [← z, ← pushCut_comp,eq,pushCut_comp,transported P.rat]
variable [Shifts A] [H.Good A] [T.Good] [Neutral X]
private lemma Shuttle.orbit_level (P:T.Shuttle F X) (h:liftCut P.web=⊤) (t:ℝ):
  T.Orbit F ((tone P.web).level t) (fun y => (tone (P.thread y)).level (y.R*t)):=by
 rw [P.level_web h]
 convert! (P.core.orbit.betweenGE t).push P.f using 1
 funext y
 apply (P.move y).level_web
 change liftCut (P.thread y)=⊤
 rw [P.lift_thread,h,tr_top]
private lemma closed_graph (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]
  (y:TimeAxis):
  IsClosed {p:Cut X×Cut X | T.Core F p.1∧T.tr y p.1=p.2}:=by
 apply IsSeqClosed.isClosed
 intro u x hu hx
 have hg (n):T.Core F (u n).1:=(hu n).1
 have h (z):CauchySeq (fun n => T.tr z (u n).1):=by
  rw [Metric.cauchySeq_iff]
  simp_rw [fun m n => (hg m).dist_tr (hg n) z]
  exact Metric.cauchySeq_iff.mp hx.fst_nhds.cauchySeq
 choose f hf using fun z => cauchySeq_tendsto_of_complete (h z)
 have hf':Tendsto (fun n z => T.tr z (u n).1) atTop (𝓝 f):=tendsto_pi_nhds.mpr hf
 have o:T.Orbit F x.1 f:=(T.isClosed_orbit F X).mem_of_tendsto (hx.fst_nhds.prodMk_nhds hf')
  (Eventually.of_forall (fun n => (hg n).orbit))
 exact ⟨o.core,(o.tr_eq y).trans (tendsto_nhds_unique
  ((hf y).congr fun n => (hu n).2) hx.snd_nhds)⟩
private lemma ae_left {p:ℝ → Prop} (t:ℝ) (h : ∀ᵐ u ∂volume,p u):
  ∃ᶠ u in 𝓝[<] t,p u:=by
 intro k
 obtain ⟨a,ha,he⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp k
 have z:=measure_mono_null he (ae_iff.mp h)
 rw [Real.volume_Ioo] at z
 exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' z
omit [Shifts A] [H.Good A] in
private lemma ae_tone (L:Subobject X) (h:liftCut L=⊤) (M:ℕ → Subobject X)
  (hm : ∀ n,DNear (M n) L ((1/2)^n)):
  ∀ᵐ u ∂volume,Tendsto (fun n => (tone (M n)).level u) atTop (𝓝 ((tone L).level u)):=by
 have k (n):=(hm n).lift.trans h
 refine ae_gap (l1_tone h) (fun n => l1_tone (k n)) ?_
 refine .of_nonneg_of_le (fun n => Score.d₁_nonneg ..) ?_
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num:(1:ℝ)/2<1)).mul_left 2)
 intro n
 refine (d₁_tone (k n) h).trans ?_
 have a:=(hm n).fwd.le
 have b:=(hm n).bwd.le
 rw [dgap_eq] at a
 rw [dgap_eq,inf_comm] at b
 linarith only [a,b]
lemma orbit_of_shuttle (L:TimeAxis → Subobject X) (h : ∀ y,liftCut (L y)=⊤)
  (app : ∀ (y:TimeAxis) (r:ℝ),0<r → ∃ P:T.Shuttle F X,
   DNear P.web (L 1) r∧DNear (P.thread y) (L y) r)
  (t:ℝ):
  T.Orbit F ((tone (L 1)).level t) (fun y => (tone (L y)).level (y.R*t)):=by
 have H (y:TimeAxis):
   T.Core F ((tone (L 1)).level t) ∧
   T.tr y ((tone (L 1)).level t)=(tone (L y)).level (y.R*t):=by
  choose P hw hy using fun n:ℕ => app y ((1/2)^n) (by positivity)
  have w:=ae_tone _ (h 1) _ hw
  have v:=(Measure.quasiMeasurePreserving_smul volume y.R_pos.ne').ae
   (ae_tone _ (h y) _ hy)
  have m:Tendsto (fun u => y.R*u) (𝓝[<] t) (𝓝[<] (y.R*t)):=by
   exact tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.mul continuous_id).continuousWithinAt,
    eventually_mem_nhdsWithin.mono fun _ g => mul_lt_mul_of_pos_left g y.R_pos⟩
  have c:=closed_graph T F X y
  refine c.mem_of_frequently_of_tendsto (ae_left t ?_) (((tone (L 1)).tendsto_level_left t)
   |>.prodMk_nhds (((tone (L y)).tendsto_level_left _).comp m))
  filter_upwards [w,v] with u a b
  refine c.mem_of_tendsto (a.prodMk_nhds b) (Eventually.of_forall fun n => ?_)
  have p:=(P n).orbit_level ((hw n).lift.trans (h 1)) u
  exact ⟨p.core,p.tr_eq y⟩
 convert! (H 1).1.orbit using 1
 exact funext fun y => (H y).2.symm
lemma subdeg_of_orbit (L:TimeAxis → Subobject X) (h : ∀ y,liftCut (L y)=⊤)
  (o : ∀ t,T.Orbit F ((tone (L 1)).level t) (fun y => (tone (L y)).level (y.R*t)))
  (y:TimeAxis):
  subdeg (L y)=y.R*subdeg (L 1):=by
 let f:=(tone (L 1)).scale y.R
 have law:(tone (L y)).law=f.law:=by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [← ofReal_measureReal (μ:=(tone (L y)).law), ← ofReal_measureReal (μ:=f.law),
   Score.law_Ici,Score.law_Ici,Score.level_scale _ y.R_pos]
  congr 1
  simpa only [mul_div_cancel₀ _ y.R_pos.ne'] using (o (t/y.R)).size y
 rw [← trace_tone (h y), ← trace_tone (h 1), ← Score.trace_scale _ y.R_pos.le,
  Score.trace,law]
 rfl
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open MeasureTheory
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
namespace Venue
variable (v:Venue J K M R)
variable {v} {x y:v.Bands X} {a b:v.raw.pt X} {d:ℝ}
lemma mgf_earnings (hx:Holds a x) (hy:Holds b y) (hd:0<d):
  Integrable (fun t => Real.exp (t/d)) (disp (v.raw.cmp b) (v.raw.cmp a)) ∧
  ∫ t,Real.exp (t/d) ∂disp (v.raw.cmp b) (v.raw.cmp a) =
   earnings v.axis (v.lot X) d x 1 y/wt X:=by
 unfold earnings
 rw [← integral_div]
 simp_rw [mul_div_assoc]
 refine mgf_transfer hd _ _ ?_ fun s => ⟨?_,?_⟩
 · simp_rw [← mul_div_assoc]
   exact (curve.integrable hx.ok hy.ok (v.hub.limited_one _) hd).div_const _
 · exact ((disp_integrable ..).sub (integrable_const (-s))).pos_part
 · rw [disp_call,← Raw.cmp_shift,gap,← Raw.cmp_sup,
    Raw.vol_cmp,Raw.vol_cmp,← gap,hx.call hy,neg_neg]
private lemma mgf_prod {G:Rig} {S:Raw G} [S.Factor] [S.AllTight]
  {A B:G} (a a':S.pt A) (b b':S.pt B) (d:ℝ):
  ∫ t,Real.exp (t/d) ∂disp ((BSD.H2.Device.ten _ a b)) ((BSD.H2.Device.ten _ a' b')) =
   (∫ t,Real.exp (t/d) ∂disp a a')*(∫ t,Real.exp (t/d) ∂disp b b'):=by
 have h:IsTensorFactor (fun (x:S.pt A) (y:S.pt B) => (BSD.H2.Device.ten _ x y)):=
  ⟨S.mass_eq _,S.mass_eq _,Raw.ten_mono,S.shift_ten,(fun _ _ _ => Raw.ten_shift ..),
   fun _ _ _ _ => by rw [dist_ten_sq,Raw.Factor.eq]; ring⟩
 rw [h.convolution,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
 simp_rw [add_div,Real.exp_add]
 exact integral_prod_mul (fun t => Real.exp (t/d)) (fun t => Real.exp (t/d))
lemma product {z w:v.Bands Y}
  (hx:v.Valid X x) (hy:v.Valid X y) (hz:v.Valid Y z) (hw:v.Valid Y w)
  (hd:0<d):
  earnings v.axis (v.lot (X ⊗ Y)) d (bind x z) 1 (bind y w) =
   earnings v.axis (v.lot X) d x 1 y*earnings v.axis (v.lot Y) d z 1 w:=by
 have h:=v.holds_usher X hx
 have k:=v.holds_usher X hy
 have h':=v.holds_usher Y hz
 have k':=v.holds_usher Y hw
 apply div_left_inj' (wt_pos (X ⊗ Y)).ne' |>.mp
 rw [← (mgf_earnings (h.ten h') (k.ten k') hd).2]
 have ce (a:v.raw.pt X) (b:v.raw.pt Y):v.raw.cmp (ten a b)=_:=v.raw.cmp_ten a b
 rw [ce,ce,mgf_prod,(mgf_earnings h k hd).2,(mgf_earnings h' k' hd).2,wt_tensor]
 ring
end Venue
lemma logVal_int (f:LogVal K) (z:ℤ):f (z:K)≤0:=by
 induction z using Int.induction_on with
 | zero => simp
 | succ i ih =>
   rw [Int.cast_add,Int.cast_one]
   exact (f.map_add_le_max ..).trans (max_le ih (by simp))
 | pred i ih =>
   rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg]
   refine (f.map_add_le_max ..).trans (max_le ih ?_)
   by_contra! h
   have:=h.trans_le (le_add_of_nonneg_right h.le)
   rw [← f.map_mul] at this
   simp at this
variable {A B:Shape J} {m:Hub J K} {g:Lot J} {e:Axis}
 {x y:Band m A} {d:ℝ}
namespace earnings
section
variable {l:Lot J} {C D:Shape J}
variable {y':Band m B} {z:Band m C} {w:Band m D}
variable {a:Mat B A K} {b:Mat D C K}
lemma transport (hx:Ready e g x) (hy:Ready e g y') (ha:m.Limited a)
  {p:Mat C A K} {q:Mat D B K} {q'} (hq:m.Frame q q')
  (h:(Mat.mm q a)=(Mat.mm b p)):
  earnings e g d x a y'=earnings e g d (push p x) b (push q y'):=by
 rw [← out, ← h]
 unfold earnings
 refine integral_congr_ae (.of_forall fun s => ?_)
 simp only [curve,gain, ← push_push, ← push_sup,
  (hy.sup_push (hx.raise s) ha).value_frame hq,hy.value_frame hq]
lemma frame (hx:Ready e g x) (hy:Ready e g y)
  {p:Mat B A K} {q} (h:m.Frame p q):
  earnings e g d (push p x) 1 (push p y)=earnings e g d x 1 y:=by
 symm
 exact transport hx hy (m.limited_one _) h (by simp)
lemma unit_product {z w:Band m B} {l:Lot J}
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e l z) (hw:Ready e l w)
  (ha:g.Whole A) (hb:l.Whole B) (hd:0<d):
  earnings e (g*l) d (bind x z) 1 (bind y w)=earnings e g d x 1 y*earnings e l d z 1 w:=by
 have:Nonempty J:=Filter.nonempty_of_neBot (m.u:Filter J)
 let N:Menu J:=⟨Lot J,fun g => grid g.val,
  fun g j => by rw [card_grid]; exact g.property _⟩
 let v:Venue J K N ℤ:=⟨m,e,id,Int.castRingHom K,fun _ _ => logVal_int ..⟩
 have realizes {A:Shape J} {g:Lot J} (ha:g.Whole A):
   ∃ Y,v.lot Y=g∧Nonempty (Reindex A (v.shape Y)):=by
  let X:N.rig ℤ:=Reg.atom g
  have hxg:v.lot X=g:=Subtype.ext (card_grid _)
  obtain ⟨Y,k,r⟩:=Venue.find_reg (v:=v) (X:=X) (A:=A) (by rw [hxg];exact ha)
  exact ⟨Y,(v.lot_eq k).symm.trans hxg,r⟩
 obtain ⟨S,rfl,⟨r⟩⟩:=realizes ha
 obtain ⟨T,rfl,⟨s⟩⟩:=realizes hb
 have hr:=m.frame_mat r
 have hs:=m.frame_mat s
 rw [← earnings.frame hx hy hr, ← earnings.frame hz hw hs,
  ← earnings.frame (hx.bound hz) (hy.bound hw) (hr.kron hs),
  bind_basis hr.basis hs.basis,bind_basis hr.basis hs.basis]
 exact Venue.product (v:=v) (X:=S) (Y:=T) (hx.basis hr.basis) (hy.basis hr.basis)
  (hz.basis hs.basis) (hw.basis hs.basis) hd
private lemma reduce (hx:Ready e g x) (hy:Ready e g y') (ha:m.Limited a)
  (hz:Ready e l z) (hw:Ready e l w) (hb:m.Limited b) (hd:0<d)
  (base : ∀ {U} {u v:Band m U},Ready e g u → Ready e g v → g.Whole U →
   earnings e (g*l) d (bind u z) ((Mat.kron 1 b)) (bind v w) =
    earnings e g d u 1 v*earnings e l d z b w):
  earnings e (g*l) d (bind x z) ((Mat.kron a b)) (bind y' w) =
   earnings e g d x a y'*earnings e l d z b w:=by
 obtain ⟨U,hU,u,hu,c,hc,hc0,p,q⟩:=Covered.square hx hy ha
 rw [(p.le hx hy hu hu hc hd).antisymm (q.le hu hu hx hy ha hd),
   ((p.tensor b).le (hx.bound hz) (hy.bound hw) (hu.bound hz) (hu.bound hw) (hc.kron hb) hd).antisymm
    ((q.tensor b).le (hu.bound hz) (hu.bound hw) (hx.bound hz) (hy.bound hw) (ha.kron hb) hd)]
 refine tendsto_nhds_unique_of_eventuallyEq
  (tendsto (hu.bound hz) (hu.bound hw) (hc.kron hb) ((m.limited_one _).kron hb) hd)
  ((tendsto hu hu hc (m.limited_one _) hd).mul_const _) (.of_forall fun t => ?_)
 obtain ⟨_,h⟩:=hc.perturb hc0 t
 have h0:=base (hu.basis h) hu hU
 have h1:=bind_basis h (m.frame_one C).basis u z
 rw [push_one] at h1
 rw [← h1, ← out, ← out,kron_mm,mm_one,one_mm,add_kron,smul_kron] at h0
 exact h0
lemma swap (hx:Ready e g x) (hy:Ready e g y') (ha:m.Limited a)
  (hz:Ready e l z) (hw:Ready e l w) (hb:m.Limited b):
  earnings e (g*l) d (bind x z) ((Mat.kron a b)) (bind y' w) =
   earnings e (l*g) d (bind z x) ((Mat.kron b a)) (bind w y'):=by
 rw [← hx.bind_swap hz, ← hy.bind_swap hw, ← Lot.mul_comm g]
 exact transport (hx.bound hz) (hy.bound hw) (ha.kron hb) (m.frame_mat _) (Reindex.swap_nat ..)
lemma product (hx:Ready e g x) (hy:Ready e g y') (ha:m.Limited a)
  (hz:Ready e l z) (hw:Ready e l w) (hb:m.Limited b) (hd:0<d):
  earnings e (g*l) d (bind x z) ((Mat.kron a b)) (bind y' w) =
   earnings e g d x a y'*earnings e l d z b w:=by
 apply reduce hx hy ha hz hw hb hd
 intro U u v hu hv hU
 rw [swap hu hv (m.limited_one U) hz hw hb,mul_comm (earnings _ _ _ _ _ _)]
 apply reduce hz hw hb hu hv (m.limited_one U) hd
 intro U' u' v' hu' hv' hU'
 rw [kron_one,unit_product hu' hv' hu hv hU' hU hd]
end
end earnings
lemma earnings.unit_square (hx:Ready e g x) (hy:Ready e g y) (hd:0<d):
  earnings e (g*g) d (bind x x) 1 (bind y y) =
   earnings e g d x 1 y^2:=by
 simpa [sq] using earnings.product hx hy (m.limited_one _) hx hy (m.limited_one _) hd
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open MeasureTheory
section
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
open Filter Filter Topology MeasureTheory
variable {a:Mat B A K} {d:ℝ} {v:Plane m B}
def cap (d t:ℝ):ℝ:=
 (∫ s in Set.Iic (0:ℝ),Real.exp ((d⁻¹-t⁻¹)*s)*(d/t^2)) +
 (∫ s in Set.Ioi (0:ℝ),Real.exp (((2*t)⁻¹-t⁻¹)*s)*((2*t)/t^2))
lemma Opp.cap_le (h:Opp e g u v) {p:Plane m B} (hp:Frayed e g p)
  (hd:0<d) {t:ℝ} (ht:d<t)
  (hq:Q e g d p v≤g.size m B):
  earnings e g t (sheet p) 1 (sheet u)≤cap d t*g.size m B:=by
 let n:ℝ:=g.size m B
 let G:=curve e g (sheet p) 1 (sheet u)
 have hn:0≤n:=hp.fits.nonneg
 have ht0:0<t:=hd.trans ht
 have hu:=h.aligned.frayed.ready
 have low (s):G s≤d*Real.exp (s/d)*n:=by
  have:=curve.sharp hp h (m.limited_one B) hd s
  rw [act_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left hq (by positivity))
 have hi (s) (hs:0<s):G s≤(2*t)*Real.exp (s/(2*t))*n:=by
  have k : G s - G 0 ≤ s * n := by
   simpa using curve.diff hp.ready hu (m.limited_one B) hs.le
  have h0:G 0≤2*t*n:=
   (low 0).trans (mul_le_mul_of_nonneg_right (by simp; linarith) hn)
  have he:=Real.add_one_le_exp (s/(2*t))
  field_simp at he
  linarith only [mul_le_mul_of_nonneg_right he hn,k,h0]
 have i:=curve.integrable hp.ready hu (m.limited_one B) ht0
 unfold earnings cap
 rw [← integral_add_compl (s:=Set.Iic (0:ℝ)) measurableSet_Iic i,
  Set.compl_Iic,add_mul,← integral_mul_const,← integral_mul_const]
 apply add_le_add
 · refine setIntegral_mono_on i.integrableOn
    ((((integrableOn_exp_mul_Iic (sub_pos.mpr ((inv_lt_inv₀ ht0 hd).mpr ht)) _).integrable
     ).mul_const _).mul_const _) measurableSet_Iic (fun s _ => ?_)
   exact (curve.weighted_le _ _ (low s)).trans_eq (by unfold n; ring)
 · have hneg:(2*t)⁻¹-t⁻¹<0:=sub_neg.mpr ((inv_lt_inv₀
    (by positivity) ht0).mpr (by linarith))
   refine setIntegral_mono_on i.integrableOn
    (((integrableOn_exp_mul_Ioi hneg _).integrable.mul_const _).mul_const _)
    measurableSet_Ioi (fun s hs => ?_)
   exact (curve.weighted_le _ _ (hi s hs)).trans_eq (by unfold n; ring)
private lemma bounded_of (E:ℝ → Prop)
  (sq : ∀ r,E r → E (r^2)) (c:ℝ) (bd : ∀ r,E r → r≤c) (r) (h:E r):r≤1:=by
 let S:={r | E r}
 have hb:BddAbove S:=⟨c,fun _ hr => bd _ hr⟩
 have hs:sSup S≤(sSup S+1)/2:=
  csSup_le ⟨_,h⟩ (fun x hx => by linarith [sq_nonneg (x-1),le_csSup hb (sq _ hx)])
 exact (le_csSup hb h).trans (by linarith)
variable {p:Plane m B}
lemma floor_one (h:Opp e g u v) (hp:Frayed e g p) (hd:0<d)
  (hq:Q e g d p v≤g.size m B):
  earnings e g d (sheet p) 1 (sheet u)≤g.size m B:=by
 have cont:=earnings.continuous hp.ready h.aligned.frayed.ready (m.limited_one B) hd
 refine le_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi d)))
  (eventually_nhdsWithin_of_forall (fun t (ht:d<t) => ?_))
 rcases (hp.fits.nonneg (m:=m)).eq_or_lt.imp_left Eq.symm with k|k
 · simpa [k] using h.cap_le hp hd ht hq
 let E:ℝ → Prop:=fun r =>
  ∃ (A:Shape J), ∃ (p u v:Plane m A) (g:Lot J),
   Opp e g u v∧Frayed e g p∧0<g.size m A∧Q e g d p v≤g.size m A ∧
   r=earnings e g t (sheet p) 1 (sheet u)/g.size m A
 refine (div_le_one (by positivity)).mp
  (bounded_of E ?_ (cap d t) ?_ _ ⟨_,_,_,_,_,h,hp,k,hq,rfl⟩)
 · rintro _ ⟨A,p,u,v,g,h,hp,k,hq,rfl⟩
   refine ⟨_,_,_,_,_,h.ten h,hp.ten hp,?_,?_,?_⟩
   · rw [Lot.size_mul hp.fits hp.fits]; positivity
   · rw [Q_ten hd hp.full.good h.right hp.full.good h.right,Lot.size_mul hp.fits hp.fits]
     exact mul_self_le_mul_self Q_nonneg hq
   · rw [← bind_sheet,← bind_sheet,earnings.unit_square hp.ready h.aligned.frayed.ready (hd.trans ht),
      Lot.size_mul hp.fits hp.fits,div_pow,sq (g.size m A:ℝ)]
 · rintro _ ⟨A,p,u,v,g,h,hp,k,hq,rfl⟩
   exact (div_le_iff₀ (by positivity)).mpr (h.cap_le hp hd ht hq)
lemma floor_id (h:Opp e g u v) (hp:Frayed e g p) (hd:0<d):
  earnings e g d (sheet p) 1 (sheet u)≤Q e g d p v:=by
 rcases (hp.fits.nonneg (m:=m)).eq_or_lt.imp_left Eq.symm with k|k
 · have he:=Q_null hd hp.full.good h.right k
   simpa [he,k] using floor_one h hp hd (by rw [he,k])
 refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
 have hr0:0<r:=Q_nonneg.trans_lt hr
 let s:=Real.log (g.size m B/r)*d
 have he:Real.exp (s/d)=g.size m B/r:=by
  rw [mul_div_cancel_right₀ _ hd.ne',Real.exp_log (by positivity)]
 have hq:Q e g d (shift s p) v≤g.size m B:=by
  rw [Q_shift hd,he,div_mul_eq_mul_div]
  exact (div_le_iff₀ hr0).mpr (mul_le_mul_of_nonneg_left hr.le (by positivity))
 have:=floor_one h (hp.shift s) hd hq
 rw [← raise_sheet,earnings.raised hp.ready,he] at this
 exact le_of_mul_le_mul_left (this.trans_eq (div_mul_cancel₀ _ hr0.ne').symm) (by positivity)
lemma aligned_exact {p:Plane m A} (h:Opp e g u v) (hp:Aligned e g p)
  (ha:m.Limited a) (hd:0<d):
  earnings e g d (sheet p) a (sheet u)=Q e g d (act a p) v:=by
 apply le_antisymm _ (h.ceiling hp ha hd)
 by_contra! hg
 obtain ⟨t,ht⟩:=((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hd)).eventually
  (eventually_gt_atTop (Q e g d u v /
   (earnings e g d (sheet p) a (sheet u)-Q e g d (act a p) v)))).exists
 rw [div_lt_iff₀ (by linarith),Function.comp_apply,id_eq] at ht
 have hm:=earnings.merge (hp.shift t) h.aligned ha hd
 have hf:=(h.aligned.frayed).sup_push (hp.frayed.shift t) ha
 have k:=(hm.trans (floor_id h hf hd)).trans
  (Q_sup hd h.left ((hp.good.shift t).act h.fits ha) h.right)
 rw [act_shift,Q_shift hd, ← raise_sheet,earnings.raised hp.frayed.ready] at k
 linarith
lemma Opp.earnings_eq {p:Plane m A} (h:Opp e g u v) (hp:Frayed e g p)
  (ha:m.Limited a) (hd:0<d):
  earnings e g d (sheet p) a (sheet u)=Q e g d (act a p) v:=by
 obtain ⟨_,_,k,rfl⟩:=hp.out
 rw [← (m.split_right _ _).pushes, ← earnings.out,act_act]
 exact aligned_exact h k (ha.mm (m.limited_fst ..)) hd
end
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
variable {d:ℝ}
namespace Venue
variable (v:Venue J K M R)
abbrev room:=v.raw.completion
abbrev Planes (X:M.rig R):=Plane v.hub (v.shape X)
abbrev Fit {X:M.rig R} (p:v.Planes X):=Frayed v.axis (v.lot X) p
abbrev Pair {X:M.rig R} (p u:v.Planes X):=Opp v.axis (v.lot X) p u
def sit (X:M.rig R) (p:v.Planes X):v.raw.pt X:=
 if h:v.Fit p then v.usher X h.ready else 0
def point (X:M.rig R) (p:v.Planes X):v.room.pt X:=
 v.raw.cmp (v.sit X p)
variable {p q u:v.Planes X} {r:v.Planes Y}
open Plane hiding act shift
lemma holds_sit (hp:v.Fit p):Holds (v.sit X p) (sheet p):=by
 rw [sit,dite_eq_left hp]
 exact v.holds_usher ..
lemma point_le (hp:v.Fit p) (hq:v.Fit q) (h:p≤q):v.point X p≤v.point X q:=
 v.raw.cmpEmb.mono X ((v.holds_sit hp).le (v.holds_sit hq) (sheet_mono h))
lemma point_base (X:M.rig R):v.point X (base _ _)=0:=by
 rw [point,← v.raw.cmp_zero X]
 apply congrArg _
 exact (v.holds_sit (Aligned.origin (v.fits X)).frayed).eq (v.holds_zero X) rfl
lemma point_ten (hp:v.Fit p) (hr:v.Fit r):
  v.point (X ⊗ Y) (p.ten r)=(BSD.H2.Device.ten _ (v.point X p) (v.point Y r)):=by
 rw [point,point,point,← Raw.cmp_ten]
 apply congrArg _
 exact (v.holds_sit (X:=X ⊗ Y) (hp.ten hr)).eq ((v.holds_sit hp).ten (v.holds_sit hr))
  (bind_sheet ..).symm
lemma point_shift (hp:v.Fit p) (t):
  v.point X (Plane.shift t p)=shift t (v.point X p):=by
 rw [point,point,← Raw.cmp_shift]
 apply congrArg _
 exact (v.holds_sit (hp.shift t)).eq ((v.holds_sit hp).shift t) (raise_sheet ..).symm
lemma fit_act (hp:v.Fit p) (f:X ≅ Y):
  v.Fit (Plane.act (v.mat f.hom) p):=by
 unfold Fit
 rw [← v.lot_eq (gd_iso f)]
 exact hp.basis (v.frame f).basis
lemma point_act (hp:v.Fit p) (f:X ≅ Y):
  v.point Y (Plane.act (v.mat f.hom) p)=(BSD.H2.Device.act _ f (v.point X p)):=by
 rw [point,point,← Raw.cmp_act]
 apply congrArg _
 exact (v.holds_sit (v.fit_act hp f)).eq ((v.holds_sit hp).act f)
  ((v.frame f).basis.sheet_push p)
def joinMat (s:SumFrame X Y Z):=cols (v.mat s.inl) (v.mat s.inr)
lemma fit_blk (hp:v.Fit p) (hr:v.Fit r) (s:SumFrame X Y Z):
  v.Fit (Plane.act (v.joinMat s) (p.sum r)):=by
 unfold Fit at hp hr
 rw [v.lot_eq s.gd₁] at hp; rw [v.lot_eq s.gd₂] at hr
 exact (hp.sum hr).basis (v.parts s).frame.basis
lemma point_blk (hp:v.Fit p) (hr:v.Fit r) (s:SumFrame X Y Z):
  v.point Z (Plane.act (v.joinMat s) (p.sum r))=(BSD.H2.Raw.blk _ s (v.point X p) (v.point Y r)):=by
 rw [point,point,point,← Raw.cmp_blk]
 apply congrArg _
 apply (v.holds_sit (v.fit_blk hp hr s)).eq ((v.holds_sit hp).blk s (v.holds_sit hr))
 rw [joinMat,(v.parts s).frame.basis.sheet_push,sheet_sum,pair_cols]
lemma mellin (h:v.Pair q u) (hp:v.Fit p) (hd:0<d):
  Integrable (fun t => Real.exp (t/d)) (disp (v.point X q) (v.point X p)) ∧
  ∫ t,Real.exp (t/d) ∂disp (v.point X q) (v.point X p) =
   Q v.axis (v.lot X) d p u/wt X:=by
 simpa [point,h.earnings_eq hp (v.hub.limited_one _) hd] using
  mgf_earnings (v.holds_sit hp) (v.holds_sit h.aligned.frayed) hd
lemma positive (h:v.Pair q u) (hp:v.Fit p) (hd:0<d):
  0<Q v.axis (v.lot X) d p u/wt X:=by
 obtain ⟨i,g⟩:=v.mellin h hp hd
 have:=disp_prob (v.room.mass_eq _) (v.point X q) (v.point X p)
 rw [← g,integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) i]
 simp [Function.support]
private lemma zero_sq (μ:Measure ℝ) [IsProbabilityMeasure μ]
  (h : ∀ d>0,Integrable (fun t => Real.exp (t/d)) μ ∧
   ∫ t,Real.exp (t/d) ∂μ=1) : ∫ t,t^2 ∂μ=0:=by
 obtain ⟨i,g⟩:=h 1 (by norm_num)
 simp only [div_one] at i g
 obtain ⟨j,k⟩:=h (1/2) (by norm_num)
 simp_rw [one_div,div_inv_eq_mul,mul_two,Real.exp_add,← sq] at j k
 have e : ∀ᵐ t ∂μ,Real.exp t^2-2*Real.exp t+1=0:=by
  have m:Integrable (fun t => Real.exp t^2-2*Real.exp t) μ:=j.sub (i.const_mul 2)
  have n:Integrable (fun t => Real.exp t^2-2*Real.exp t+1) μ:=
   m.add (integrable_const _)
  apply (integral_eq_zero_iff_of_nonneg (fun t => by
   simp only [Pi.zero_apply]
   nlinarith [sq_nonneg (Real.exp t-1)]) n).mp
  rw [integral_add m (integrable_const _),
   integral_sub j (i.const_mul 2),integral_const_mul,k,g]
  norm_num
 apply integral_eq_zero_of_ae
 filter_upwards [e] with t ht
 have:t=0:=Real.exp_injective (by rw [Real.exp_zero]; nlinarith)
 simp [this]
lemma point_eq (h:v.Pair q u) (k:v.Pair p u):
  v.point X q=v.point X p:=by
 have:=disp_prob (v.room.mass_eq _) (v.point X q) (v.point X p)
 rw [← dist_eq_zero,← sq_eq_zero_iff,← (H2.near (v.point X q) (v.point X p)).disp_sq]
 apply zero_sq
 intro d hd
 simpa [k.equal hd,v.size_wt,(wt_pos X).ne'] using v.mellin h k.aligned.frayed hd
end Venue
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open Ink NumberField P2 Count Filter Set
variable {p:Nat.Primes} {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]
section rows
variable (c:Twist (Ink p) K) (k:ℕ)
def washRead (i:Idx K):𝓞 K →+ Ink p where
 toFun x:=Twist.coeff (RingOfIntegers.basis K) i (c*Twist.inc _ x)
 map_zero':=by rw [map_zero,mul_zero,map_zero]
 map_add' _ _:=by rw [map_add,mul_add,map_add]
lemma washRead_dvd (i:Idx K) (x) (h:stamp K ((p:ℕ)^k) x=0):
  (p:Ink p)^k∣washRead c i x:=by
 obtain ⟨y,rfl⟩:=(stamp_eq_zero ..).mp h
 rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow]
 exact dvd_mul_right ..
def washRow (i:Idx K):DRow p (Letter K ((p:ℕ)^k)):=
 DRow.descend k (washRead c i) (stamp K _) (readLetter K _) (stamp_readLetter K _) (washRead_dvd c k i)
@[simp] lemma washRow_k (i:Idx K):(washRow c k i).k=k:=rfl
lemma washRow_read (i:Idx K) (x):
  (p:Ink p)^k∣(washRow c k i).read (stamp K _ x) -
   Twist.coeff (RingOfIntegers.basis K) i (c*Twist.inc _ x):=
 DRow.descend_dvd k (washRead c i) (stamp K ((p:ℕ)^k)) (readLetter K _) (stamp_readLetter K _)
  (washRead_dvd c k i) x
private lemma row_ext {D:Type} [AddCommGroup D] (r s:DRow p D)
  (h:r.k=s.k) (he:r.read=s.read):r=s:=by cases r; cases s; simp_all
lemma washRow_phi (j:ℤ) (i:Idx K):
  washRow (Twist.phi j c) k i=(washRow c k i).twist j:=by
 refine row_ext _ _ rfl (funext fun x => ?_)
 let y:=readLetter K _ x
 change Twist.coeff _ i (Twist.phi j c*Twist.inc _ y) =
  Font.phi j (Twist.coeff _ i (c*Twist.inc _ y))
 rw [← Twist.coeff_phi,map_mul (Twist.phi j),Twist.phi_inc]
variable (I:Type) [Finite I]
def washSlot (i:I) (s:Idx K):DRow p (Letters K I ((p:ℕ)^k)):=
 (washRow c k s).comp (Pi.evalAddMonoidHom _ i)
omit [Finite I] in
lemma washSlot_phi (j:ℤ) (i:I) (s:Idx K):
  washSlot (Twist.phi j c) k I i s=(washSlot c k I i s).twist j:=by
 rw [washSlot,washRow_phi]
 rfl
def washTests {T:Type*} (t:T → ℝ):Tests p (Letters K I ((p:ℕ)^k)) T:=
 ⟨I×Idx K,fun is => washSlot c k I is.1 is.2,fun _ => t⟩
def wet (B:FreqBox) (t:ℝ → ℝ):Tests p (Letters K I ((p:ℕ)^k)) ℝ where
 ι:=(jumps p B)×I×Idx K
 row is:=(washSlot c k I is.2.1 is.2.2).twist (-is.1.1)
 threshold is r:=t (stretch p is.1.1*r)/stretch p is.1.1
lemma washSlot_fits (i:I) (s:Idx K) (x:Work (Ink p) K I):
  (washSlot c k I i s).Fits (Work.encode _ _ _ _ x)
   (Twist.coeff (RingOfIntegers.basis K) s (c*x i)):=by
 induction x using Work.induction with
 | start x =>
   rw [Work.encode_enter]
   exact ((DRow.fits_inc (washSlot c k I i s) (record K I _ x)).iff).mpr (washRow_read c k s (x i))
 | add x y h g =>
   rw [map_add,Pi.add_apply,mul_add,map_add]
   exact h.add g
 | smul a x h =>
   rw [map_smul,Pi.smul_apply,mul_smul_comm,map_smul]
   exact h.smul a
end rows
def Fills (a c:Twist (Ink p) K) (d:ℝ) (k:ℕ):Prop:=
 algebraMap _ _ (shade p d)∣(p:Twist (Ink p) K)^k-a*c
namespace Fills
variable {a c:Twist (Ink p) K} {d:ℝ} {k:ℕ}
omit [NumberField K] in
lemma mono (h:Fills a c d k) {e} (he:e≤d):Fills a c e k:=
 dvd_trans (map_dvd _ (shade_dvd _ he)) h
omit [NumberField K] in
lemma phi (h:Fills a c d k) (j:ℤ):
  Fills (Twist.phi j a) (Twist.phi j c) (stretch p j*d) k:=by
 have h':=map_dvd (Twist.phi j) h
 rwa [Twist.phi_left,phi_shade,map_sub,map_pow,map_natCast,map_mul] at h'
omit [NumberField K] [NumberField L] in
lemma raise (h:Fills a c d k) (f:K →+* L):
  Fills (Twist.raise _ f a) (Twist.raise _ f c) d k:=by
 have h':=map_dvd (Twist.raise _ f) h
 rwa [AlgHom.commutes,map_sub,map_pow,map_natCast,map_mul] at h'
lemma test (h:Fills a c d k) (x:Twist (Ink p) K):
  x∈slab p a d ↔ c*x∈panelOn p _ k d:=by
 rw [mem_slab,mem_panelOn']
 simp only [Algebra.smul_def]
 let s:=(p:Twist (Ink p) K)^k
 let b:=algebraMap (Ink p) (Twist (Ink p) K) (shade p d)
 constructor
 · rintro ⟨y,z,rfl⟩
   refine ⟨y,?_⟩
   rw [show c*(a*y+b*z)-s*y=b*(c*z)-(s-a*c)*y by ring]
   exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left h _)
 · rintro ⟨y,hx⟩
   have hm:b∣x-a*y:=by
    apply (Twist.shade_dvd_pow_mul (k:=k)).mp
    rw [show s*(x-a*y)=(s-a*c)*x+a*(c*x-s*y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hx _)
   obtain ⟨z,hz⟩:=hm
   exact ⟨y,z,sub_eq_iff_eq_add'.mp hz⟩
lemma test_rows (h:Fills a c d k) {I:Type} [Finite I] (x:Work (Ink p) K I) (i:I):
  x i∈slab p a d ↔
   ∀ s,Work.encode (Ink p) K I _ x∈(washSlot c k I i s).ker d:=by
 rw [h.test,Twist.mem_panel (RingOfIntegers.basis K)]
 exact forall_congr' fun s => (washSlot_fits c k I i s x).mem_ker.symm
end Fills
def maxDip (p:Nat.Primes) (q k:ℕ):ℝ:=
 ((k:ℝ)-q+1)*Real.log p
structure Wash (p:Nat.Primes) (K:Type) [Field K] where
 gen:ℤ → Twist (Ink p) K
 phi (j:ℤ):Twist.phi (-j) (gen 0)=gen j
 has (q k:ℕ) : ∃ c,Fills (gen 0^q) c (maxDip p q k) k
namespace Wash
def basic (τ:K →+* CPlus p):Wash p K where
 gen j:=beta j τ
 phi j:=by rw [phi_beta]; simp
 has q k:=exists_nib (j:=0) (σ:=τ) (m:=q) (k:=k) (b:=maxDip p q k)
  (by simp [maxDip])
def raise (W:Wash p K) (f:K →+* L):Wash p L where
 gen j:=Twist.raise _ f (W.gen j)
 phi j:=by rw [← Twist.raise_phi,W.phi]
 has q k:=by
  obtain ⟨c,hc⟩:=W.has q k
  exact ⟨_,by rw [← map_pow]; exact hc.raise f⟩
def chalk (W:Wash p K) (q k:ℕ):=(W.has q k).choose
omit [NumberField K] in
lemma chalk_fills (W:Wash p K) (q k:ℕ):
  Fills (W.gen 0^q) (W.chalk q k) (maxDip p q k) k:=(W.has q k).choose_spec
lemma chalk_basic (τ:K →+* CPlus p) (q k:ℕ):
  Nib 0 τ q (maxDip p q k) k ((basic τ).chalk q k):=chalk_fills (basic τ) q k
variable (W:Wash p K) (B:FreqBox) (q k:ℕ) (I:Type) [Finite I]
def stencil:Job.Stencil p (Letters K I ((p:ℕ)^k)) where
 ι:=(jumps p B)×I×Idx K
 row is:=(washSlot (W.chalk q k) k I is.2.1 is.2.2).twist (-is.1.1)
 l is:=B.a/stretch p is.1.1
 u is:=B.b/stretch p is.1.1
open MeasureTheory
lemma wet_stabilizes {ι:Type*} {l:Filter ι} {g:ι → ℝ → ℝ} {s t:ℝ}
  (off : ∀ R, ∀ r∉Ioo B.a B.b,g R r=0)
  (interior : ∀ r∈Ioo B.a B.b, ∀ᶠ R in l,g R r=s*t*r):
  ∀ᵐ r ∂ringMeasure p, ∀ᶠ R in l,
   (wet (W.chalk q k) k I B (g R)).kernel r=((W.stencil B q k I).layer t).ker s r:=by
 have:NullSingletonClass (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
 have:NullSingletonClass (ringMeasure p):=by unfold ringMeasure; infer_instance
 have hetk : ∀ᵐ r ∂ringMeasure p, ∀ j:jumps p B,stretch p j*r≠B.b:=by
  refine eventually_all.mpr fun j => ?_
  have : ∀ᵐ r ∂ringMeasure p,r≠B.b/stretch p j:=by rw [ae_iff]; simp
  exact this.mono fun r hr h => hr ((eq_div_iff (stretch_pos p _).ne').mpr ((mul_comm ..).trans h))
 filter_upwards [hetk] with r hr
 have hc : ∀ᶠ R in l, ∀ j:jumps p B,
   g R (stretch p j*r)/stretch p j =
    (slice p B j).indicator (fun r => s*r*t) r:=by
  refine eventually_all.mpr fun j => ?_
  by_cases h:r∈slice p B j
  · have hb:=(mem_slice p B).mp h
    filter_upwards [interior _ ⟨hb.1,lt_of_le_of_ne hb.2 (hr j)⟩] with R hR
    rw [hR,indicator_of_mem h,div_eq_iff (stretch_pos p _).ne']
    ring
  · exact Eventually.of_forall fun R => by
     rw [indicator_of_notMem h,off,zero_div]
     exact fun hx => h ((mem_slice p B).mpr (Ioo_subset_Ioc_self hx))
 filter_upwards [hc] with R hR
 refine iInf_congr fun is => ?_
 change DRow.ker _ (g R (stretch p is.1*r)/stretch p is.1)=_
 rw [hR]
 rfl
variable {σ:Scale}
def pattern (c:Coords σ) (x:ℝ):Job.Pattern p K c x:=
 fun n => W.stencil B (rounds σ B.h n) (rounds σ x n) (c n)
def sketch (c:Coords σ) (x t:ℝ):Trace p (digits K c p x):=
 (W.pattern B c x).showAt t
lemma cap (c:Coords σ) (x t:ℝ):(W.sketch B c x t).Cap t:=
 (W.pattern B c x).cap t
def high (p:Nat.Primes) (B:FreqBox) (t:ℝ):=
 B.h+(B.b/Real.log p)*t
lemma dip_le {x t:ℝ} (hx:high p B t≤x) (n:ℕ):
  σ.k n * t * B.b ≤ maxDip p (rounds σ B.h n) (rounds σ x n) := by
 have hp:=Real.log_pos (p_one p)
 have hs:=Radix.k_pos σ n
 have hb:=B.pos
 rw [maxDip,← div_le_iff₀ hp]
 have hu:(rounds σ B.h n:ℝ)<σ.k n*B.h+1:=Nat.ceil_lt_add_one (by positivity)
 have hl:(σ.k n:ℝ)*high p B t≤rounds σ x n:=
  (mul_le_mul_of_nonneg_left hx hs.le).trans (Nat.le_ceil _)
 unfold high at hl
 simp only [div_eq_mul_inv] at hl ⊢
 linarith
omit [NumberField K] in
private lemma translated {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
  (hx : s*t*B.b ≤ maxDip p q k) {r : ℝ} {j} (hj : r ∈ slice p B j) :
  Fills (W.gen j^q) (Twist.phi (-j) (W.chalk q k)) (s*r*t) k:=by
 rw [← W.phi, ← map_pow]
 apply ((W.chalk_fills q k).phi (-j)).mono
 rw [show stretch p (-j)=(stretch p j)⁻¹ from zpow_neg ..,
  le_inv_mul_iff₀ (stretch_pos p _)]
 refine le_trans ?_ hx
 rw [show stretch p j*(s*r*t)=s*t*(stretch p j*r) by ring]
 exact mul_le_mul_of_nonneg_left ((mem_slice p B).mp hj).2 (mul_nonneg hs ht)
def job (c:Coords σ) (t:ℝ):Job p K c:=
 fun n r => Submodule.pi Set.univ fun _ =>
  (cellIdeal p σ W.gen t B n r).restrictScalars (Ink p)
omit [NumberField K] in
lemma mem_job {c:Coords σ} {t} {n} {r} {z:DeskCell p K c n}:
  z∈W.job B c t n r ↔ ∀ i,z i∈cellIdeal p σ W.gen t B n r:=by
 simp [job,Submodule.mem_pi]
lemma presents (c:Coords σ) {x t} (ht:0≤t) (hx:high p B t≤x):
  Job.Presents (W.job B c t) (W.sketch B c x t):=by
 refine Eventually.of_forall fun n r hr => ?_
 ext z
 let q:=rounds σ B.h n
 let k:=rounds σ x n
 have h {j:ℤ} (hj:r∈slice p B j) (i:c n):
   z i∈cellIdeal p σ W.gen t B n r ↔
    ∀ s,printCell K c p x n z ∈
     ((washSlot (W.chalk q k) k (c n) i s).twist (-j)).ker (σ.k n*r*t):=by
  rw [cell_on _ _ _ _ _ hj]
  simp only [← washSlot_phi]
  exact (W.translated B q k (Nat.cast_nonneg _) ht (dip_le B hx n) hj).test_rows z i
 rw [Submodule.mem_comap,mem_job]
 change _∈((W.stencil B q k (c n)).layer t).ker _ _ ↔ _
 erw [Job.Stencil.mem_layer]
 constructor
 · intro hp i
   by_cases he : ∃ j,r∈slice p B j
   · obtain ⟨j,hj⟩:=he
     exact (h hj i).mpr fun s => hp (⟨j,jump_mem _ _ hr hj⟩,i,s) hj
   · rw [cell_off _ _ _ _ _ (not_exists.mp he)]
     exact Submodule.mem_top
 · rintro hz ⟨j,i,s⟩ hj
   exact (h (j:=j) hj i).mp (hz i) s
lemma steep (c:Coords σ):
  Job.Steep (W.job B c) B.h (B.b/Real.log p):=
 Job.steep_pattern (div_nonneg B.b_pos.le (Real.log_pos (p_one p)).le) (W.pattern B c)
  fun ht hx => W.presents B c ht hx.le
end Wash
end CurveBSD.BSD.H.Model
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory Filter Topology
namespace BSD.H.Model
open P2 P2.Count
variable {σ:Scale}
open NumberField
variable (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
structure Spread where
 ι:Type
 [ft:Fintype ι]
 card:Module.finrank ℚ L=Module.finrank ℚ K * Fintype.card ι
 fw:𝓞 L →ₗ[𝓞 K] (ι → 𝓞 K)
 bw:(ι → 𝓞 K) →ₗ[𝓞 K] 𝓞 L
 n:ℕ
 pos:0<n
 left x:bw (fw x)=n•x
 right x:fw (bw x)=n•x
noncomputable instance projection2225L35p1:BsdAux.TypeOf (@Spread.ft) := @Spread.ft
lemma spread_exists:Nonempty (Spread K L):=by
 obtain ⟨s,b,hb⟩:=FiniteDimensional.exists_is_basis_integral (𝓞 K) K L
 let:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite s
 have card:Module.finrank ℚ L=Module.finrank ℚ K * Fintype.card s:=by
  rw [← Module.finrank_eq_card_basis b,Module.finrank_mul_finrank]
 let z (i):𝓞 L:=⟨b i,isIntegral_trans _ (hb i)⟩
 let f:(s → 𝓞 K) →ₗ[𝓞 K] 𝓞 L:={
  toFun x := ∑ i,x i•z i
  map_add' _ _:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _:=by simp [Finset.smul_sum,mul_smul] }
 have hinj:Function.Injective f:=by
  rw [injective_iff_map_eq_zero f]
  intro x hx
  have hli:LinearIndependent (𝓞 K) b:=
   b.linearIndependent.restrict_scalars (by
    simp only [Algebra.smul_def,mul_one]
    exact FaithfulSMul.algebraMap_injective ..)
  change ∑ i,x i•z i=0 at hx
  have hm:=congrArg ((IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L)) hx
  simp only [map_sum,map_smul,map_zero] at hm
  exact funext (Fintype.linearIndependent_iff.mp hli x hm)
 let M:=LinearMap.range (f.restrictScalars ℤ)
 have hM:Module.finrank ℤ M=Module.finrank ℤ (𝓞 L):=by
  rw [LinearMap.finrank_range_of_inj (f:=f.restrictScalars ℤ) hinj,Module.finrank_pi_fintype,
   RingOfIntegers.rank L,card,Finset.sum_const,RingOfIntegers.rank K]
  simp [mul_comm]
 have:=M.finiteQuotientOfFreeOfRankEq hM
 let n:=Nat.card (𝓞 L ⧸ M)
 have hlo (x) : ∃ y,f y=n•x:=
  M.toAddSubgroup.nsmul_index_mem x
 choose g hg using hlo
 let g':𝓞 L →ₗ[𝓞 K] (s → 𝓞 K):={
  toFun:=g
  map_add' _ _:=hinj (by rw [map_add,hg,hg,hg,smul_add])
  map_smul' a x:=hinj (by
   rw [RingHom.id_apply,map_smul,hg,hg,smul_comm n]) }
 exact ⟨{
  ι:=s,card:=card,fw:=g',bw:=f,n:=n,pos:=Nat.card_pos
  left:=hg
  right:=fun x => hinj ((hg _).trans (map_nsmul f n x).symm)
 }⟩
namespace Spread
variable {K L} (s:Spread K L) (c:Coords σ)
def idx:Index where val n:=c n×s.ι
lemma tendsto:
  Tendsto (fun n => (σ.k n:ℝ)*(s.idx c).card n/σ.s n)
   σ.f (𝓝 (c.volume*Fintype.card s.ι)):=
 (c.tendsto.mul_const _).congr fun n => by
  have h:(s.idx c).card n=c.card n*Fintype.card s.ι:=Fintype.card_prod (c n) s.ι
  rw [h,Nat.cast_mul]
  ring
def copies:Coords σ where
 val n:=c n×s.ι
 fits:=Index.fits_of_tendsto (s.tendsto c)
lemma copies_volume:(s.copies c).volume=c.volume*Fintype.card s.ι:=
 (s.copies c).volume_eq (s.tendsto c)
variable (I:Type)
def fwList:(I → 𝓞 L) →ₗ[𝓞 K] (I×s.ι → 𝓞 K) where
 toFun x ij:=s.fw (x ij.1) ij.2
 map_add' x y:=funext fun ij => congrFun (s.fw.map_add (x ij.1) (y ij.1)) ij.2
 map_smul' a x:=funext fun ij => congrFun (s.fw.map_smul a (x ij.1)) ij.2
def bwList:(I×s.ι → 𝓞 K) →ₗ[𝓞 K] (I → 𝓞 L) where
 toFun x i:=s.bw (fun j => x (i,j))
 map_add' x y:=funext fun i => s.bw.map_add (fun j => x (i,j)) (fun j => y (i,j))
 map_smul' a x:=funext fun i => s.bw.map_smul a (fun j => x (i,j))
lemma leftList (x):s.bwList I (s.fwList I x)=s.n•x:=
 funext fun i => s.left (x i)
lemma rightList (x):s.fwList I (s.bwList I x)=s.n•x:=
 funext fun ij => congrFun (s.right (fun j => x (ij.1,j))) ij.2
open CountCat
variable (M:Radix σ)
abbrev fwMod (n):spool L c M n →+ spool K (s.copies c) M n:=
 modMap dvd_rfl (s.fwList (c n)).toAddMonoidHom
abbrev bwMod (n):spool K (s.copies c) M n →+ spool L c M n:=
 modMap dvd_rfl (s.bwList (c n)).toAddMonoidHom
def toCopies:spool L c M ⟶ spool K (s.copies c) M:=
 ofAdd _ _ (s.fwMod c M)
def fromCopies:spool K (s.copies c) M ⟶ spool L c M:=
 ofAdd _ _ (s.bwMod c M)
lemma bw_fw (n) (x):s.bwMod c M n (s.fwMod c M n x)=s.n•x:=by
 obtain ⟨x,rfl⟩:=record_surj L (c n) (M n) x
 unfold fwMod bwMod
 erw [modMap_record (x:=x),modMap_record, ← map_nsmul]
 exact congrArg (record L _ _) (s.leftList (c n) x)
lemma fw_bw (n) (x):s.fwMod c M n (s.bwMod c M n x)=s.n•x:=by
 obtain ⟨x,rfl⟩:=record_surj K _ (M n) x
 unfold fwMod bwMod
 erw [modMap_record (x:=x),modMap_record, ← map_nsmul]
 exact congrArg (record K _ _) (s.rightList (c n) x)
lemma to_from:s.toCopies c M ≫ s.fromCopies c M=s.n•𝟙 _:=
 ((rep_ofAdd _).comp (rep_ofAdd _)).eq_of_eventually (Rep.id.nsmul _)
  (Eventually.of_forall fun _ _ => s.bw_fw ..)
lemma from_to:s.fromCopies c M ≫ s.toCopies c M=s.n•𝟙 _:=
 ((rep_ofAdd _).comp (rep_ofAdd _)).eq_of_eventually (Rep.id.nsmul _)
  (Eventually.of_forall fun _ _ => s.fw_bw ..)
instance:IsIso (s.toCopies c M):=by
 have hn:(s.n:ℚ)≠0:=by exact_mod_cast s.pos.ne'
 refine ⟨(s.n:ℚ)⁻¹•s.fromCopies c M, ?_, ?_⟩
 · rw [Linear.comp_smul,to_from, ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn]
 · rw [Linear.smul_comp,from_to, ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn]
lemma digit_to (p:Nat.Primes) (x:ℝ):
  s.toCopies c M ≫ digit K (s.copies c) M p x =
   digit L c M p x ≫ s.toCopies c (pRadix σ p x):=by
 obtain ⟨C,hC⟩:=coeff_bound L s.fw.toAddMonoidHom
 refine digit_natural (rep_ofAdd (s.fwMod c M))
  (fun n => (s.fwList (c n)).toAddMonoidHom) ?_ p le_rfl
 refine cost_carry K (s.copies c) M (fun n z => s.fwList (c n) (unpack L c M n z)) C ?_
 filter_upwards with n z ij k
 exact hC (unpack L c M n z ij.1) _ (fun j => coeff_recover ..) ij.2 k
instance:IsIso (s.fromCopies c M):=by
 have hn:(s.n:ℚ)≠0:=by exact_mod_cast s.pos.ne'
 refine ⟨(s.n:ℚ)⁻¹•s.toCopies c M, ?_, ?_⟩
 · rw [Linear.comp_smul,from_to, ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn]
 · rw [Linear.smul_comp,to_from, ← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn]
lemma digit_from (p:Nat.Primes) (x:ℝ):
  s.fromCopies c M ≫ digit L c M p x =
   digit K (s.copies c) M p x ≫ s.fromCopies c (pRadix σ p x):=by
 rw [← cancel_epi (s.toCopies c M), ← Category.assoc,to_from,
  Preadditive.nsmul_comp,Category.id_comp, ← Category.assoc,digit_to,
  Category.assoc,to_from,Preadditive.comp_nsmul,Category.comp_id]
end Spread
open Ink
variable {p:Nat.Primes}
section
variable {A D:Type} [Field A] [Field D] {c d:Coords σ}
 (U:Wash p A) (V:Wash p D) (B:FreqBox) (t:ℝ)
 (e:Lines A c D d)
lemma Wash.sub_pull (he : ∀ j n (k:ℕ) z,
  Work.act (Ink p) (e n) (U.gen j^k•z)=V.gen j^k•Work.act _ (e n) z):
  U.job B c t≤Job.pull e (V.job B d t):=by
 intro n r z hz
 rw [mem_job] at hz
 rw [Job.pull,Submodule.mem_comap,mem_job]
 by_cases hj : ∃ j,r∈slice p B j
 · obtain ⟨j,hj⟩:=hj
   simp only [cell_on _ _ _ _ _ hj,mem_slab] at hz ⊢
   choose x y hz using hz
   rw [show z=U.gen j^rounds σ B.h n•x+shade p (σ.k n*r*t)•y from funext hz,
    map_add,he,map_smul]
   intro i; exact ⟨_,_,rfl⟩
 · rw [cell_off _ _ _ _ _ (not_exists.mp hj)]
   exact fun _ => Submodule.mem_top
lemma relay_raise {R:Type} [CommRing R] (f:A →+* D) (x:Twist R A):
  Work.relay R (RingOfIntegers.mapRingHom f) x=Twist.raise R f x:=by
 induction x using Twist.induction with
 | zero => simp
 | add _ _ h g => simp [h,g]
 | simple r x => rw [map_smul,map_smul,Twist.raise_inc]; rfl
lemma relay_id {R:Type} [CommRing R] (x:Twist R A):
  Work.relay R (.id _) x=x:=by
 induction x using Twist.induction with
 | zero => simp
 | add _ _ h g => simp [h,g]
 | simple r x => rw [map_smul]; rfl
end
namespace Spread
variable {K L} (s:Spread K L) (c:Coords σ) (W:Wash p K) (B:FreqBox) (t:ℝ)
def fwLines:Lines L c K (s.copies c):=
 fun _ => (s.fwList _).toAddMonoidHom
def bwLines:Lines K (s.copies c) L c:=
 fun _ => (s.bwList _).toAddMonoidHom
lemma fw_job:
  (W.raise (algebraMap K L)).job B c t≤Job.pull (s.fwLines c) (W.job B (s.copies c) t):=by
 let f:=RingOfIntegers.mapRingHom (algebraMap K L)
 refine Wash.sub_pull _ _ _ _ _ fun j n k z => ?_
 have lin (x y):s.fwLines c n (f x•y)=x•s.fwLines c n y:=by
  rw [show f x•y=x•y from algebraMap_smul (𝓞 L) x y]
  exact (s.fwList _).map_smul ..
 have h:=Work.act_relay _ _ f (.id _) lin (W.gen j^k) z
 rw [relay_raise,relay_id,map_pow] at h
 exact h
lemma bw_job:
  W.job B (s.copies c) t≤Job.pull (s.bwLines c) ((W.raise (algebraMap K L)).job B c t):=by
 let f:=RingOfIntegers.mapRingHom (algebraMap K L)
 refine Wash.sub_pull _ _ _ _ _ fun j n k z => ?_
 have lin (x y):s.bwLines c n (x•y)=f x•s.bwLines c n y:=by
  rw [show f x•s.bwLines c n y=x•s.bwLines c n y from algebraMap_smul (𝓞 L) x _]
  exact (s.bwList _).map_smul ..
 have h:=Work.act_relay _ _ (.id _) f lin (W.gen j^k) z
 rw [relay_raise,relay_id,map_pow] at h
 exact h
end Spread
section
variable {A D:Type} [Field A] [Field D] {c d:Coords σ} (e:Lines A c D d)
def scal (A:Type) [Field A] (c:Coords σ) (q:ℕ → ℕ):Lines A c A c:=
 fun n => q n • .id _
lemma scal_mem (q:ℕ → ℕ) {U:Job p A c} {n r z}:
  z∈Job.pull (scal A c q) U n r ↔ q n•z∈U n r:=by
 rw [Job.pull,Submodule.mem_comap,scal,Work.act_nat]
lemma scal_pull_le {U:Job p A c} {V:Job p D d} (h:U≤Job.pull e V)
  (q:ℕ → ℕ):
  Job.pull (scal A c q) U≤Job.pull e (Job.pull (scal D d q) V):=by
 intro n r z hz
 rw [Job.pull,Submodule.mem_comap,scal_mem,← map_nsmul]
 exact h n r ((scal_mem q).mp hz)
variable [NumberField A] [NumberField D] {M N:Radix σ}
def digitMap (e:Lines A c D d) (p:Nat.Primes) (x:ℝ):
  digits A c p x ⟶ digits D d p x:=
 CountCat.ofAdd _ _ (dMap A c D d p le_rfl e)
def Digitizes (p:Nat.Primes) (e:Lines A c D d) (u:spool A c M ⟶ spool D d N):Prop:=
 ∀ x,u ≫ digit D d N p x=digit A c M p x ≫ digitMap e p x
lemma digitizes_launch {q} (hq : ∀ᶠ n in σ.f,q n*M n≤N n):
  Digitizes p (scal A c q) (launch A c M N q):=launch_digit A c hq p
end
namespace Spread
variable {K L} (s:Spread K L) (c:Coords σ) (p:Nat.Primes) (M:Radix σ)
instance (x:ℝ):IsIso (digitMap (s.fwLines c) p x):=
 inferInstanceAs (IsIso (s.toCopies c (pRadix σ p x)))
instance (x:ℝ):IsIso (digitMap (s.bwLines c) p x):=
 inferInstanceAs (IsIso (s.fromCopies c (pRadix σ p x)))
lemma digitizes_toCopies:Digitizes p (s.fwLines c) (s.toCopies c M):=s.digit_to c M p
lemma digitizes_fromCopies:Digitizes p (s.bwLines c) (s.fromCopies c M):=s.digit_from c M p
end BSD.H.Model.Spread
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {ι:Type} [Fintype ι] {c:Coords σ}
open Finset
namespace Reel
variable {r:Reel}
lemma Pick.one {n} (u:r.A n):r.Pick σ 1 u:=Or.inl le_rfl
lemma Pick.mono (ha:0≤r.a) {x y:ℝ} {n} {u:r.A n}
  (h:r.Pick σ x u) (hle:x≤y):r.Pick σ y u:=
 h.imp (·.trans hle) fun hu ↦ hu.trans_le (Nat.floor_mono (by gcongr))
lemma Good.moderate (hr:r.Good σ F) (x):Moderate σ F (r.J x):=
 let ⟨_,_,h⟩:=hr.allow x; h.moderate
lemma Good.head_subrow (r:Reel) (σ:Scale) (x y):Subrow σ (r.head σ x y) (r.J x):=by
 refine .of_forall fun _ i ↦ ?_
 by_cases h:r.Pick σ y i
 · exact Or.inr ⟨i,funext fun _ ↦ ite_eq_left h⟩
 · exact Or.inl (funext fun _ ↦ ite_eq_right h)
lemma Good.hm (hr:r.Good σ F) (x y):Moderate σ F (r.head σ x y):=
 (hr.moderate x).subrow (head_subrow ..)
end Reel
namespace Loom
variable (l:Loom ι c)
lemma tensor_apply (M:l.Mats) (n u v):
  l.tensor M n u v = ∏ i,M i n (l.e n u i) (l.e n v i):=rfl
lemma tensor_congr {M N:l.Mats} {n} (h : ∀ i,M i n=N i n):
  l.tensor M n=l.tensor N n:=by
 ext; simp [tensor_apply,h]
lemma tensor_one:l.tensor 1=1:=by
 ext
 simp only [tensor_apply,Pi.one_apply,Matrix.one_apply,prod_boole,
  mem_univ,forall_const,← funext_iff,Equiv.apply_eq_iff_eq]
lemma tensor_mul (M N:l.Mats):l.tensor (M*N)=l.tensor M*l.tensor N:=by
 ext n u v
 simp only [tensor_apply,Pi.mul_apply,Matrix.mul_apply,Fintype.prod_sum,← prod_mul_distrib]
 exact ((l.e n).sum_comp _).symm
lemma tensor_inj {M:l.Mats} (h : ∀ i, ∀ᶠ n in σ.f,(M i n).det≠0):
  Inj σ (l.tensor M):=by
 filter_upwards [eventually_all.mpr h] with n hn
 have e:=l.tensor_congr (M:=M⁻¹*M) (N:=1) (n:=n)
  (fun i ↦ Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i)))
 rw [tensor_mul,tensor_one,Pi.mul_apply,Pi.one_apply] at e
 refine Function.LeftInverse.injective (g:=(l.tensor M⁻¹ n).mulVec) (fun x ↦ ?_)
 rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]
lemma tensor_allowed {M:l.Mats} {s:ι → ℝ} (h : ∀ i,Allowed σ F (s i) (M i)):
  Allowed σ F (∑ i,s i) (l.tensor M):=by
 constructor
 · suffices ∀ t:Finset ι,Bound σ F ((∑ i∈t,s i)•Pole.H)
     (fun n (u:c n×c n) ↦ ∏ i∈t,M i n (l.e n u.1 i) (l.e n u.2 i)) by
    exact this univ
   intro t
   induction t using Finset.induction_on with
   | empty =>
     simp only [sum_empty,zero_smul,prod_empty]
     exact Bound.one
   | insert i t hi ih =>
     simp only [sum_insert hi,add_smul,prod_insert hi]
     exact (Bound.reindex (h i).bound
      (fun n (u:c n×c n) ↦ (l.e n u.1 i,l.e n u.2 i))).mul ih
 · filter_upwards [eventually_all.mpr fun i ↦ (h i).entire] with n hn u v
   rw [tensor_apply]
   exact IsIntegral.prod _ fun _ _ ↦ hn ..
lemma tensor_mod {M:l.Mats} (h : ∀ i,Moderate σ F (M i)):
  Moderate σ F (l.tensor M):=by
 choose _ hs using h
 exact (l.tensor_allowed hs).moderate
lemma solo_allowed (i) {M:(l.reel i).EndMat} {s} (h:Allowed σ F s M):
  Allowed σ F s (l.solo i M):=by
 let t (j:ι):=if i=j then s else 0
 rw [show s = ∑ j,t j by simp [t]]
 apply tensor_allowed
 intro j
 by_cases e:j=i
 · subst j; simpa [t]
 · simpa [t,e,Ne.symm e] using (Allowed.one (σ:=σ) (F:=F)
    (A:=(l.reel j).A) le_rfl)
lemma solo_apply (i M n u v):
  l.solo i M n u v=if (∀ j,j≠i → l.e n v j=l.e n u j)
   then M n (l.e n u i) (l.e n v i) else 0:=by
 rw [solo,tensor_apply]
 split
 next h =>
  rw [prod_eq_single i,Function.update_self]
  · intro j _ hj; simp [hj,h j hj]
  · simp
 next h =>
  push Not at h
  obtain ⟨j,hj,hne⟩:=h
  apply prod_eq_zero (mem_univ j)
  simp [hj,Ne.symm hne]
omit [Fintype ι] in
def insert (i:ι) {n} (u:c n) (v:(l.reel i).A n):c n:=
 (l.e n).symm (Function.update (l.e n u) i v)
section
omit [Fintype ι]
@[simp] lemma get_insert (i:ι) {n} (u:c n) (v):l.e n (l.insert i u v) i=v:=by
 simp [insert]
@[simp] lemma insert_get (i:ι) {n} (u:c n):l.insert i u (l.e n u i)=u:=by
 simp [insert]
@[simp] lemma insert_insert (i:ι) {n} (u:c n) (v z):
  l.insert i (l.insert i u v) z=l.insert i u z:=by simp [insert]
end
lemma solo_mulVec (i M n) (x:c n → Qbar) (u:c n):
  (l.solo i M n).mulVec x u =
   (M n).mulVec (fun v ↦ x (l.insert i u v)) (l.e n u i):=by
 symm
 apply Fintype.sum_of_injective (l.insert i u)
  (Function.LeftInverse.injective (g:=fun t ↦ l.e n t i) (l.get_insert i u))
 · intro t ht
   dsimp only
   rw [solo_apply,ite_eq_right,zero_mul]
   intro h
   refine ht ⟨l.e n t i,(l.e n).injective (funext fun j ↦ ?_)⟩
   by_cases e:j=i
   · subst j; simp
   · simp [insert,e,h j e]
 · intro v
   dsimp only
   rw [solo_apply,ite_eq_left,get_insert]
   intro j e; simp [insert,e]
abbrev Labels (l:Loom ι c) := ∀ i,(l.reel i).Label
def basis (p:l.Labels):Mat c c:=
 l.tensor fun i ↦ (l.reel i).J (p i)
def pick (y:ι → ℝ):Mask c:=
 fun n ↦ {u | ∀ i,(l.reel i).Pick σ (y i) (l.e n u i)}
def strip (y:ι → ℝ) (J:l.Mats):l.Mats:=
 fun i n ↦ .of fun u v ↦ if (l.reel i).Pick σ (y i) u then J i n u v else 0
lemma keep_tensor (y) (J:l.Mats):
  (l.pick y).keep (l.tensor J)=l.tensor (l.strip y J):=by
 ext n u v
 simp [Mask.keep,pick,tensor_apply,strip,prod_ite_zero]
 have independent {α:Type} {P:Prop} {r s:Decidable P} {a b:α}:
   @ite α P r a b = @ite α P s a b:=by rw [Subsingleton.elim r s]
 exact independent
lemma keep_basis (y) (p:l.Labels):
  (l.pick y).keep (l.basis p)=l.tensor (fun i ↦ (l.reel i).head σ (p i) (y i)):=
 l.keep_tensor ..
lemma allowed_take (p:l.Labels) (y s:ι → ℝ)
  (h : ∀ i,(l.reel i).Costs σ F (p i) (y i) (s i)):
  Allowed σ F (∑ i,s i) ((l.pick y).take (l.basis p)):=by
 apply Allowed.subrow _ ((l.pick y).take_keep _)
 rw [keep_basis]
 exact l.tensor_allowed h
omit [Fintype ι] in
lemma pick_one:l.pick 1=⊤:=
 top_unique fun _ _ _ _ ↦ .one _
namespace Good
variable {l} (hl:l.Good F)
include hl
omit [Fintype ι] in
lemma pick_mono:Monotone l.pick:=
 fun _ _ h _ _ hu i ↦ (hu i).mono (hl i).pos.le (h i)
lemma inj (p:l.Labels):Inj σ (l.basis p):=
 l.tensor_inj fun i ↦ (hl i).unit _
lemma moderate (p:l.Labels):Moderate σ F (l.basis p):=
 l.tensor_mod fun i ↦ (hl i).moderate _
lemma drop (w:World σ F) [w.Good] {W} (hw:0≤W)
  (p:l.Labels) {y:ι → ℝ} (s:Set ι) (hy : ∀ i∉s,y i=1) (B t):
  w.probe W (l.basis p) (l.pick y) B t =
   w.send W (l.tensor fun i ↦ if i∈s then (l.reel i).head σ (p i) (y i) else 1) B t:=by
 let A:l.Mats:=fun i ↦ if i∈s then 1 else (l.reel i).J (p i)
 let D:l.Mats:=fun i ↦ if i∈s then (l.reel i).head σ (p i) (y i) else 1
 have hh:A*D=(fun i ↦ (l.reel i).head σ (p i) (y i):l.Mats):=by
  funext i
  by_cases h:i∈s
  · simp [A,D,h]
  · ext; simp [A,D,h,hy i h,Reel.head,Reel.Pick.one]
 rw [w.probe_keep hw (hl.moderate _),keep_basis,← hh,tensor_mul]
 apply w.send_mul hw (l.tensor_mod _) (l.tensor_mod _) (l.tensor_inj _)
 · intro i; dsimp [D]; split
   · exact (hl i).hm ..
   · exact ⟨0,.one le_rfl⟩
 · intro i; dsimp [A]; split
   · exact ⟨0,.one le_rfl⟩
   · exact (hl i).moderate _
 · intro i
   by_cases h:i∈s
   · simp [A,h]
   · simpa [A,h] using (hl i).unit (p i)
lemma one_axis (w:World σ F) [w.Good] {W} (hw:0≤W)
  (p:l.Labels) (i:ι) {y} (hy : ∀ j,j≠i → y j=1) (B t):
  w.probe W (l.basis p) (l.pick y) B t =
   w.send W (l.solo i ((l.reel i).head σ (p i) (y i))) B t:=by
 rw [hl.drop w hw p {i} hy]
 unfold solo
 congr 2
 funext j
 by_cases e:j=i
 · subst j; simp
 · simp [e]
lemma change_label (w:World σ F) [w.Good] {W} (hw:0≤W)
  {p q:l.Labels} (y:ι → ℝ) (hy:y≤1) (hp : ∀ i,y i<1 → p i=q i) (B t):
  w.probe W (l.basis p) (l.pick y) B t=w.probe W (l.basis q) (l.pick y) B t:=by
 let s:={i | y i<1}
 have hs (i) (hi:i∉s):y i=1:=(hy i).antisymm (not_lt.mp hi)
 rw [hl.drop w hw p s hs,hl.drop w hw q s hs]
 congr 2
 funext i; split
 · rw [hp i ‹_›]
 · rfl
end Good
lemma keep_solo (i) (x:(l.reel i).Label) {y} (hy : ∀ j,j≠i → y j=1):
  (l.pick y).keep (l.solo i ((l.reel i).J x))=l.solo i ((l.reel i).head σ x (y i)):=by
 unfold solo
 rw [keep_tensor]
 congr 1
 ext j n u v
 by_cases e:j=i
 · subst j; simp [strip,Reel.head]
 · simp [strip,e,hy j e,Reel.Pick.one]
namespace Good
variable {l} (hl:l.Good F)
include hl
lemma solo_mod (i) (x:(l.reel i).Label):Moderate σ F (l.solo i ((l.reel i).J x)):=
 let ⟨_,h⟩:=(hl i).moderate x
 (l.solo_allowed i h).moderate
lemma stack_surj (i) {K:Type} [Fintype K]
  (p:K → (l.reel i).Label) (y:K → ι → ℝ) (hp:Function.Injective p)
  (hy : ∀ j,0≤y j i) (hs : ∑ j,y j i<1):
  Surj σ (stack (fun j ↦ (l.pick (y j)).take (l.solo i ((l.reel i).J (p j))))):=by
 filter_upwards [(hl i).free p _ hp hy hs] with n hn z
 choose g hg using hn
 let b j (u:c n):=if h:u∈l.pick (y j) n then z ⟨j,⟨u,h⟩⟩ else 0
 let r (u:c n) j v:=b j (l.insert i u v)
 let a (u:c n):=g (r u) (l.e n u i)
 refine ⟨a,funext ?_⟩
 rintro ⟨j,⟨u,hu⟩⟩
 change (l.solo i ((l.reel i).J (p j)) n).mulVec a u=_
 have e:(fun v ↦ a (l.insert i u v))=g (r u):=by
  funext v
  have hr:r (l.insert i u v)=r u:=by funext; simp [r]
  simp [a,hr]
 rw [solo_mulVec,e,hg _ _ _ (hu i)]
 simp [r,b,hu]
lemma free (w:World σ F) [w.Good] {W} {B:FreqBox} (hB:B.μ≤W) (t)
  (i) {K:Type} [Fintype K] (p:K → l.Labels) (y:K → ι → ℝ)
  (hp:Function.Injective (fun j ↦ p j i)) (hy : ∀ j,0≤y j i)
  (hf : ∀ j i',i'≠i → y j i'=1) (hs : ∑ j,y j i<1):
  size (⨆ j,w.probe W (l.basis (p j)) (l.pick (y j)) B t) =
   ∑ j,size (w.probe W (l.basis (p j)) (l.pick (y j)) B t):=by
 simp only [w.size_probe (hl.moderate _) (hl.inj _) _ hB t]
 let M j:=(l.pick (y j)).take (l.solo i ((l.reel i).J (p j i)))
 have hm j:Moderate σ F (M j):=(hl.solo_mod i _).take _
 have he j:
   w.probe W (l.basis (p j)) (l.pick (y j)) B t=w.send W (M j) B t:=by
  change _=w.probe W _ _ B t
  have hw:=B.μ_pos.le.trans hB
  rw [hl.one_axis w hw _ i (hf j),w.probe_keep hw (hl.solo_mod i _),
   l.keep_solo i _ (hf j)]
 simp only [he]
 exact w.size_joint_send M hm (hl.stack_surj i _ y hp hy hs) hB t
end Good
end Loom
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2
open CAT Raw
variable {I:Type} [Nonempty I] {P:Places} {G:I → Rig}
 {A B:piRig G} {l:Ultrafilter I}
namespace Raw
lemma sits_test {X : ∀ i,Raw (G i)} {p:(piAmbient l X).Region} (m:Test A):
  Sits (m.eval p.raw) (fun i => (m.map (piEval G i)).eval (X i)):=by
 induction m with
 | zero => exact sits_zero
 | shift _ _ h => exact h.shift _
 | act _ _ h => exact h.act _
 | blk _ _ _ h k => exact h.blk k _
 | ten _ _ h k => exact (h.ten k).congr (.of_forall fun i => ((X i).act_refl _).symm)
namespace Sits
variable {S : ∀ i,HeightSystem P (G i)}
 {a b:(HeightSystem.ul l S).gen.pt A} {x y}
 (h:Sits a x)
include h
lemma J_lim {v} {c:((HeightSystem.ul l S).loc v).pt A} {z} (k:Sits c z):
  Tendsto (fun i => ((S i).solar _ v).J (x i) (z i)) l
   (𝓝 (((HeightSystem.ul l S).solar A v).J a c)):=by
 refine tendsto_order.mpr ⟨fun u hu => ?_,fun u hu => ?_⟩
 · have e:=mt (((HeightSystem.ul l S).solar A v).J_le a c (dist 0 c^2/2)) hu.not_ge
   push Not at e
   obtain ⟨t,ht,e⟩:=e
   filter_upwards [((tendsto_const_nhds.add (((sits_zero.dist_lim k).pow 2).div_const 2)).eventually_lt
    (((h.scale t).R v).pair_lim k) e)] with i hi
   exact lt_of_mul_lt_mul_left
    (lt_of_add_lt_add_right (hi.trans_le (((S i).solar _ v).pair_le_J ht (x i) (z i)))) ht
 · have e:=mt (((HeightSystem.ul l S).solar A v).le_J a c 0) hu.not_ge
   push Not at e
   obtain ⟨t,ht,e⟩:=e
   rw [add_zero] at e
   filter_upwards [(((h.scale t).R v).pair_lim k).eventually (gt_mem_nhds e)] with i hi
   exact lt_of_mul_lt_mul_left
    ((((S i).solar _ v).J_le_pair ht (x i) (z i)).trans_lt hi) ht
lemma defect_lim (k:Sits b y) (v):
  Tendsto (fun i => ((S i).solar _ v).defect (x i) (y i)) l
   (𝓝 (((HeightSystem.ul l S).solar A v).defect a b)):=
 (h.J_lim (k.R v)).sub (h.pair_lim k)
lemma Q_lim (k:Sits b y) (u):
  Tendsto (fun i => (S i).Q u (x i) (y i)) l (𝓝 ((HeightSystem.ul l S).Q u a b)):=
 tendsto_finsetSum _ fun v _ => (h.defect_lim k v).const_mul _
lemma Jsum_lim (u) {d : ∀ v,((HeightSystem.ul l S).loc v).pt A}
  {z : ∀ i v,((S i).loc v).pt (A i)} (k : ∀ v,Sits (d v) (fun i => z i v)):
  Tendsto (fun i => Jsum P.weight ((S i).solar _) u (z i) (x i)) l
   (𝓝 (Jsum P.weight ((HeightSystem.ul l S).solar A) u d a)):=
 tendsto_finsetSum _ fun v _ => (h.J_lim (k v)).const_mul _
end Sits
end Raw
namespace HSystem
namespace ul
abbrev sys (l:Ultrafilter I) (T : ∀ i,HSystem P (G i)):=
 HeightSystem.ul l (fun i => (T i).toSystem)
variable {T : ∀ i,HSystem P (G i)}
def bounds (a:(sys l T).gen.pt A) (r:ℝ):Prop:=
 ∃ x,Sits a x ∧ ∀ᶠ i in (l:Filter I),(T i).h (x i) ≤ ↑r
lemma feasible:(sys l T).Admissible bounds where
 test m:=⟨_,sits_test m, .of_forall fun i => by simp⟩
 ten ha hb:=by
  obtain ⟨_,h,h'⟩:=ha
  obtain ⟨_,k,k'⟩:=hb
  refine ⟨_,h.ten k, ?_⟩
  filter_upwards [h',k'] with i hi ki
  rw [h_ten,WithTop.coe_add]
  exact add_le_add hi ki
 bound ha u m:=by
  obtain ⟨_,h,h'⟩:=ha
  apply le_of_tendsto (h.Q_lim (sits_test m) u)
  exact h'.mono fun i hi => (T i).admissible.bound hi _ _
lemma exists_maximal (l:Ultrafilter I) (T : ∀ i,HSystem P (G i)):
  ∃ h,(sys l T).Maximal h ∧
   ∀ {A} {a:(sys l T).gen.pt A} {r:ℝ},bounds a r → h a ≤ ↑r:=
 feasible.exists_maximal
end ul
abbrev ul (l:Ultrafilter I) (T : ∀ i,HSystem P (G i)):HSystem P (piRig G) where
 toSystem:=ul.sys l T
 h:=(ul.exists_maximal l T).choose
 maximal:=(ul.exists_maximal l T).choose_spec.1
lemma obeys_ul {T : ∀ i,HSystem P (G i)} {L:Law}
  (h : ∀ᶠ i in (l:Filter I),(T i).gen.Obeys L):(ul l T).gen.Obeys L:=
 HeightSystem.obeys_ul h
end HSystem
namespace Raw.Sits
variable {T : ∀ i,HSystem P (G i)}
 {a:(HSystem.ul l T).gen.pt A} {x} (h:Sits a x)
include h
lemma h_le {r:WithTop ℝ}
  (k : ∀ᶠ i in (l:Filter I),(T i).h (x i)≤r):
  (HSystem.ul l T).h a≤r:=by
 cases r
 · exact le_top
 · exact (HSystem.ul.exists_maximal l T).choose_spec.2 ⟨_,h,k⟩
lemma h_lower {r:WithTop ℝ}
  (k:r<(HSystem.ul l T).h a):
  ∀ᶠ i in (l:Filter I),r<(T i).h (x i):=by
 apply Ultrafilter.frequently_iff_eventually.mp
 intro e
 exact k.not_ge (h.h_le (e.mono fun _ => not_lt.mp))
lemma h_le_of_tendsto {z:I → WithTop ℝ} {r}
  (k:Tendsto z l (𝓝 r)) (g : ∀ᶠ i in (l:Filter I),(T i).h (x i)≤z i):
  (HSystem.ul l T).h a≤r:=
 Cost.lower fun _ hk => ge_of_tendsto k
  (((h.h_lower hk).and g).mono fun _ p => p.1.le.trans p.2)
lemma h_lim:
  ∃ r,(HSystem.ul l T).h a≤r∧Tendsto (fun i => (T i).h (x i)) l (𝓝 r):=by
 obtain ⟨r,_,hr⟩:=isCompact_iff_ultrafilter_le_nhds.mp
  (isCompact_Icc (a:=0) (b:=⊤)) (l.map (fun i => (T i).h (x i)))
  (le_principal_iff.mpr (show ∀ᶠ i in (l:Filter I),(T i).h (x i)∈Set.Icc 0 ⊤ from
   .of_forall fun i => ⟨(T i).h_nonneg _,le_top⟩))
 exact ⟨r,h.h_le_of_tendsto (z:=fun i => (T i).h (x i)) hr (.of_forall fun _ => le_rfl),hr⟩
lemma aug_lim (u)
  {d : ∀ v,((HSystem.ul l T).loc v).pt A}
  {z : ∀ i v,((T i).loc v).pt (A i)} (k : ∀ v,Sits (d v) (fun i => z i v)):
  ∃ r,aug P.weight ((HSystem.ul l T).solar A) (HSystem.ul l T).h u d a≤r ∧
   Tendsto (fun i => aug P.weight ((T i).solar _) (T i).h u (z i) (x i)) l (𝓝 r):=by
 obtain ⟨_,hr,lim⟩:=h.h_lim
 exact ⟨_,add_le_add_left hr _,
  lim.add ((WithTop.continuous_coe.tendsto _).comp (h.Jsum_lim u k).neg)⟩
end Raw.Sits
variable {H:Rig} {D E:H} {c:ℝ}
namespace Raw
variable (l) {Y:Raw H} {X : ∀ i,Raw (G i)}
 {F : ∀ i,H ⥤ G i} [∀ i,(F i).Additive] [∀ i,(F i).Braided]
 (hc : ∀ i D,cnt ((F i).obj D)=cnt D)
 (f : ∀ i,Y.Embedding (X i) (F i) c)
def Lands (p:(piAmbient l X).Region):Prop:=
 ∀ {D} (x:Y.pt D),piMk l X (A:=(piLift F hc).obj D) (fun i => (f i).map x)∈p.set _
variable {p:(piAmbient l X).Region}
def land (k:Lands l hc f p) (x:Y.pt D):p.raw.pt ((piLift F hc).obj D):=
 ⟨_,k x⟩
variable {l hc f}
lemma sits_land (k:Lands l hc f p) (x:Y.pt D):
  Sits (land l hc f k x) (fun i => (f i).map x):=
 sits_mk ⟨c*dist 0 x, .of_forall fun i =>
  (dist_comm ..).trans_le ((f i).norm_map x).le⟩ _
def landEmb (k:Lands l hc f p):Y.Embedding p.raw (piLift F hc) c where
 pos:=(f (Classical.arbitrary _)).pos
 map:=land l hc f k
 dist_map x y:=tendsto_nhds_unique_of_eventuallyEq
  ((sits_land k x).dist_lim (sits_land k y)) tendsto_const_nhds
  (.of_forall fun i => (f i).dist_map x y)
 map_zero D:=(sits_land k 0).eq sits_zero (.of_forall fun i => (f i).map_zero D)
 map_sup x y:=(sits_land k _).eq ((sits_land k x).sup (sits_land k y))
  (.of_forall fun i => (f i).map_sup x y)
 map_inf x y:=(sits_land k _).eq ((sits_land k x).inf (sits_land k y))
  (.of_forall fun i => (f i).map_inf x y)
 map_shift t x:=(sits_land k _).eq ((sits_land k x).shift _)
  (.of_forall fun i => (f i).map_shift t x)
 map_act e x:=(sits_land k _).eq ((sits_land k x).act _)
  (.of_forall fun i => (f i).map_act e x)
 map_ten x y:=(sits_land k _).eq (((sits_land k x).ten (sits_land k y)).act _)
  (.of_forall fun i => (f i).map_ten x y)
 map_blk s x y:=(sits_land k _).eq ((sits_land k x).blk (sits_land k y) _)
  (.of_forall fun i => (f i).map_blk s x y)
variable (l hc f)
lemma lands_univ:Lands l hc f (univRegion _):=fun _ => trivial
lemma lands_tight [Y.AllTight]:Lands l hc f (tightRegion _):=by
 intro D x
 let g:=landEmb (lands_univ l hc f)
 have h:=(g.near_map 0 x).mpr (near _ _)
 rw [g.map_zero] at h
 have h':=(Region.near_val 0 (g.map x)).mpr h
 exact h'
lemma sits_landEmb {p:(piAmbient l X).Region} (k:Lands l hc f p) (x:Y.pt D):
  Sits ((landEmb k).map x) (fun i => (f i).map x):=sits_land k x
end Raw
namespace HeightSystem
variable (l) {T:HeightSystem P H} {S : ∀ i,HeightSystem P (G i)}
 (f : ∀ i,T.Embedding (S i) c)
abbrev ulEmb:T.Embedding (ul l S) c where
 F:=piLift (fun i => (f i).F) (fun i => (f i).cnt_obj)
 cnt_obj D:=cnt_piObj _ _ (fun i => (f i).cnt_obj D)
 gen:=landEmb (lands_tight l _ (fun i => (f i).gen))
 loc v:=landEmb (lands_univ l _ (fun i => (f i).loc v))
 map_R v _ x:=(sits_landEmb l _ _ _ (T.R v x)).eq
  ((sits_landEmb l _ _ _ x).R v) (.of_forall fun i => (f i).map_R v x)
lemma sits_gen (x:T.gen.pt D):
  Sits ((ulEmb l f).gen.map x) (fun i => (f i).gen.map x):=
 sits_landEmb l _ _ (lands_tight l _ _) x
end HeightSystem
namespace HSystem
variable (l) {T:HSystem P H} {S : ∀ i,HSystem P (G i)}
 (f : ∀ i,T.Embedding (S i) c)
abbrev ulEmb:T.Embedding (ul l S) c where
 toEmbedding:=HeightSystem.ulEmb l (fun i => (f i).toEmbedding)
 h_le x:=(HeightSystem.sits_gen l (fun i => (f i).toEmbedding) x).h_le
  (.of_forall fun i => (f i).h_le x)
lemma sits_gen (x:T.gen.pt D):
  Sits ((ulEmb l f).gen.map x) (fun i => (f i).gen.map x):=
 HeightSystem.sits_gen l (fun i => (f i).toEmbedding) x
abbrev ulDiag (T:HSystem P H):T.Embedding (ul l (fun _ => T)) 1:=
 ulEmb l (fun _ => .refl T)
lemma sits_diag_gen (x:T.gen.pt D):
  Sits ((ulDiag l T).gen.map x) (fun _ => x):=
 sits_gen l (fun _ => .refl T) x
end HSystem
end BSD.H2
end CurveBSD
end
end
namespace CurveBSD.BSD.H2.Ornament
variable {P:Places}
structure Persistence (q : ∀ {G:Rig},HSystem P G → Prop):Prop where
 dense {G:Rig} {S:HSystem P G}:q S → q S.dense
 ul {I:Type} [Nonempty I] {G:I → Rig} {S : ∀ i,HSystem P (G i)}
  (l:Ultrafilter I):(∀ i,q (S i)) → q (HSystem.ul l S)
end Ornament
section
variable {P:Places}
def Ornament.Persists (q : ∀ {G:Rig},HSystem P G → Prop):Prop:=by
 exact Ornament.Persistence q
section
structure Ornament (P:Places) where
 mark : ∀ {G:Rig},HSystem P G → Prop
 embed {G H:Rig} {S:HSystem P G} {T:HSystem P H} {c:ℝ}
  (f:S.Embedding T c):mark S → mark T
 persists:Ornament.Persists mark
 theory:Set Law
def Ornament.On (o:Ornament P) {G:Rig} (S:HSystem P G):Prop:=
 o.mark S ∧ ∀ L∈o.theory,S.gen.Obeys L
end
end
namespace Ornament
section
lemma persists_iff {P:Places} {q : ∀ {G:Rig},HSystem P G → Prop}:
  Persists q ↔ Persistence q:=by
 rfl
end
section
variable {P:Places} {o:Ornament P}
lemma persistence (o:Ornament P):Persistence o.mark:=
 persists_iff.mp o.persists
lemma On.dense {G:Rig} {S:HSystem P G} (h:o.On S):o.On S.dense:=
 ⟨o.persistence.dense h.1,fun L hL => S.denseEmb.gen.obeys (h.2 L hL)⟩
lemma On.ul {I:Type} [Nonempty I] {G:I → Rig} {S : ∀ i,HSystem P (G i)}
  (l:Ultrafilter I) (h : ∀ i,o.On (S i)):
  o.On (HSystem.ul l S):=
 ⟨o.persistence.ul l (fun i => (h i).1),
  fun L hL => HSystem.obeys_ul (.of_forall fun i => (h i).2 L hL)⟩
end
end CurveBSD.BSD.H2.Ornament
noncomputable section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open Filter Topology
open scoped Classical
lemma sum_bound {ι A:Type*} [AddCommMonoid A]
  (v:A → ℝ) (z:v 0=0) {K:ℝ} (K1:1≤K)
  (add : ∀ x y,v (x+y)≤K * max (v x) (v y))
  (x:ι → A) (s:Finset ι) {M:ℝ} (M0:0≤M)
  (h : ∀ i∈s,v (x i)≤M):v (∑ i∈s,x i)≤K ^ s.card*M:=by
 induction s using Finset.induction_on with
 | empty => simpa [z]
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
   refine (add _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (zero_le_one.trans K1))
   · exact (h i (by simp)).trans (le_mul_of_one_le_left M0 (one_le_pow₀ K1))
   · exact ih (fun j hj => h j (by simp [hj]))
variable {d:Type} [Fintype d]
lemma one_le_tagCost (s:Finset (Point d)):1≤tagCost s:=
 Real.one_le_rpow (by norm_num) (zero_le_one.trans (le_max_left ..))
lemma Geometric.bound {p:SVal d} (h:Geometric p)
  {I} [Fintype I] (F:Format (Point d) I) (a:I → ℚ)
  (s:Finset (Point d)) (hs:F.On s):
  p F a≤tagCost s^Fintype.card I:=by
 let b (i j:I):=a i*if i=j then 1 else 0
 have e:a = ∑ i,b i:=by ext; simp [b]
 rw [e, ← mul_one (_^_)]
 refine sum_bound (p F) (h.zero _) (one_le_tagCost _) (h.add _ F hs) b _ zero_le_one
  (fun i _ => h.toScalar.sep_le ?_)
 exact .mul (.const _) (.eq_test (G:=F) _ _ (fun _ => F.refl _ _) (fun h => h))
variable {ι:Type*}
lemma tendsto_of_bound (l:Ultrafilter ι) {f:ι → ℝ} {M:ℝ}
  (h : ∀ᶠ i in l,0≤f i∧f i≤M):
  Tendsto f l (𝓝 (limUnder l f)):=by
 apply tendsto_nhds_limUnder
 obtain ⟨x, -, hx⟩:=isCompact_Icc.ultrafilter_le_nhds (s:=Set.Icc 0 M)
  (l.map f) (le_principal_iff.mpr h)
 exact ⟨x,hx⟩
lemma tendsto_combine {l:Filter ι} (w:ℝ)
  {J:Type} [Fintype J] [Nonempty J] {f:J → ι → ℝ} {a:J → ℝ}
  (h : ∀ j,Tendsto (f j) l (𝓝 (a j))):
  Tendsto (fun i => combine w (fun j => f j i)) l (𝓝 (combine w a)):=by
 by_cases hw:0<w
 · simp only [combine,ite_eq_left hw]
   apply Tendsto.rpow_const _ (Or.inr hw.le)
   exact tendsto_finsetSum _ (fun j _ => (h j).rpow_const (Or.inr (by positivity)))
 · simp only [combine,ite_eq_right hw]
   exact Tendsto.finset_sup'_nhds_apply _ (fun j _ => h j)
lemma scalar_limit (l:Ultrafilter ι) (p:ι → SVal d)
  (h : ∀ i,Geometric (p i)):
  ∃ q:SVal d,Geometric q ∧
   ∀ {I} (F:Format (Point d) I) (a:I → ℚ),
    Tendsto (fun i => p i F a) l (𝓝 (q F a)):=by
 let q:SVal d:=fun _ F a => limUnder l (fun i => p i F a)
 have t {I} (F:Format (Point d) I) (a):Tendsto (fun i => p i F a) l (𝓝 (q F a)):=by
  have:=F.finite
  let:=Fintype.ofFinite I
  exact tendsto_of_bound l (Eventually.of_forall fun i =>
   ⟨(h i).toScalar.nonneg _ _,(h i).bound F a F.finite_support.toFinset fun _ hx =>
    (Set.Finite.mem_toFinset _).mpr hx⟩)
 obtain ⟨i,_⟩:=(eventually_true (l:Filter ι)).exists
 refine ⟨q, ?_,t⟩
 exact {
  zero F:=tendsto_nhds_unique_of_eventuallyEq (t _ _) tendsto_const_nhds
   (Eventually.of_forall fun j => (h j).zero F)
  one_le F a ha:=le_of_tendsto_of_tendsto' tendsto_const_nhds (t _ _)
   (fun j => (h j).one_le F a ha)
  mul F G a b:=tendsto_nhds_unique_of_eventuallyEq (t _ _) ((t _ _).mul (t _ _))
   (Eventually.of_forall fun j => (h j).mul F G a b)
  restrict F G a K hk:=le_of_tendsto_of_tendsto' (t _ _) (t _ _)
   (fun j => (h j).restrict F G a K hk)
  diag n _ _:=tendsto_nhds_unique_of_eventuallyEq (t _ _) tendsto_const_nhds
   (Eventually.of_forall fun j => (h j).diag n)
  add s _ F hf u v:=le_of_tendsto_of_tendsto' (t _ _)
   (tendsto_const_nhds.mul ((t _ _).max (t _ _))) (fun j => (h j).add s F hf u v)
  width_nonneg:=(h i).width_nonneg
  width_pair:=(h i).width_pair
  homogeneity P r hr _ F u:=tendsto_nhds_unique_of_eventuallyEq (t _ _)
   ((t _ _).rpow_const (Or.inr hr.le))
   (Eventually.of_forall fun j => (h j).homogeneity P r hr F u)
  page_law P s hs _ _ _ _ _ A:=tendsto_nhds_unique_of_eventuallyEq (t _ _)
   (tendsto_combine _ (fun j => t _ _))
   (Eventually.of_forall fun j => (h j).page_law P s hs A)
 }
open CategoryTheory CategoryTheory Limits SharedCat
variable {C:ι → Type*} [∀ i,Category* (C i)] [∀ i,Abelian (C i)]
 [∀ i,Length (C i)] [∀ i,Linear ℚ (C i)]
omit [Fintype d] in
lemma Safe.ul {U:Ultra C} [Linear ℚ U.Bdd] [Linear ℚ U.UL]
  {w:ι → ℝ} (hc:U.ScaledBy w)
  {p:SVal d} (hp:Scalar p) (pi:ι → SVal d)
  (t : ∀ {I} (F:Format (Point d) I) (a:I → ℚ),
   Tendsto (fun i => pi i F a) U.u (𝓝 (p F a)))
  (X:U.UL) (h : ∀ᶠ i in U.u,Safe (pi i) (X.rep i)):
  Safe p X:=by
 let lim (i:ι):PreservesFiniteLimits (U.Bounded.ι ⋙ Pi.eval C i):=
  comp_preservesFiniteLimits _ _
 let colim (i:ι):PreservesFiniteColimits (U.Bounded.ι ⋙ Pi.eval C i):=
  comp_preservesFiniteColimits _ _
 exact Safe.of_limit U.Q (fun i => U.Bounded.ι ⋙ Pi.eval C i) U.u
  U.Q_subobjectSurjective w (hc.mono fun _ hi => hi.1)
  (fun A => hc.tendsto_len (U.Q.obj A)) pi hp t X.family h
lemma Gaussian.ul {U:Ultra C} [Linear ℚ U.Bdd] [Linear ℚ U.UL]
  {w:ι → ℝ} (hc:U.ScaledBy w)
  (h : ∀ i,Gaussian (C i)):Gaussian U.UL:=by
 intro d _ _
 choose pi hp hr hs using fun i => h i d
 obtain ⟨q,hq,t⟩:=scalar_limit U.u pi hp
 obtain ⟨r,hR,tr⟩:=scalar_limit U.u _ hr
 have:r=reversed q:=by
  funext I F a
  exact tendsto_nhds_unique (tr F a) (t _ a)
 subst r
 exact ⟨q,hq,hR,fun X => Safe.ul hc hq.toScalar pi t X (Eventually.of_forall fun i => hs i _)⟩
lemma Gaussian.ul_std (u:Ultrafilter ι)
  [Linear ℚ (Ultra.std C u).Bdd] [Linear ℚ (Ultra.std C u).UL]
  (h : ∀ i,Gaussian (C i)):Gaussian (Ultra.std C u).UL:=
 ul Ultra.std_scaledBy h
end CurveBSD.BSD.P2.Gauss
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary
open H SharedCat Filter
namespace Transport
variable {u:Ultrafilter ℕ}
variable {X:ℕ → Type*}
  [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:Type*} [CompleteLattice Y] [MetricSpace Y]
  [LengthLattice Y] [CompleteSpace Y]
variable (tr:Transport u X Y)
def Pair (x : ∀ n,X n) (y:Y):=
 ∃ f,tr.Rec f ∧
  (∀ᶠ n in u,f n≤0∧(f n).level 0=x n) ∧
  (tr.bar f).level 0=tr.cut x ∧
  (tr.send f).level 0=y
variable (L : ∀ n,LocTests (X n))
structure Priced (x : ∀ n,X n) (y:Y):Prop where
 pair:tr.Pair x y
 cost : ∃ c, ∀ᶠ n in u,(L n).costLe (x n) c
structure TwinTest {Z:Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
  (L:LocTests Z) (v:Sector) (f z:Score Z):Prop where
 bounds:Score.const (-1)≤f∧f≤0∧Score.const (-1)≤z∧z≤0
 sizes (r):size (f.level r)=size (z.level r)
 split:f.Split
 cost (r):L.costLe (f.level r) 0
 le {r s} (hr:0≤r) (hrs:r<s) (hs:s≤1):
  L.le v (s-r) (f.level (-r)) (z.level (-s))
def Receives:=
 ∀ (v) {f z},tr.Rec z → (∀ᶠ n in u,TwinTest (L n) v (f n) (z n)) → tr.Rec f
variable {A:Arith} [Shifts A]
structure Realized (T:A.C) where
 neutral:Neutral T
 R:Y → Cut T → Prop
 pick:Y → Cut T
 clone : ∃ d:Clone.Desk (Gauss.TensorCat.of A.G),
  d.Covers (A.η.obj T) (fun U => ∃ y,R y U)
 rank:RoomLink R
 top:R ⊤ ⊤
 picked {x y}:tr.Priced L x y → R y (pick y)
 cost {x y c}
  (h:tr.Pair x y)
  (hc : ∀ᶠ n in u,(L n).costLe (x n) c):
  (cutTests T).costLe (pick y) c
 span (v) {k a b K S B}
  (hk:tr.Priced L k K) (ha:tr.Priced L a S) (hb:tr.Priced L b B)
  (h : ∀ᶠ n in u,a n≤k n∧b n≤k n∧(L n).span v (k n) (a n) (b n)):
  (cutTests T).span v (pick K) (pick S) (pick B)
 le (v) {x y} (hx:tr.Priced L x y)
  {k K} (hk:tr.Priced L k K)
  {z} (hr:tr.Rec z)
  (h : ∀ᶠ n in u,x n≤k n∧z n≤0 ∧
   ∀ t:ℝ,0<t → (L n).le v t (x n) ((z n).level (-t)⊓k n))
  {d} (hd:0<d)
  {b} (hb:tr.Priced L b ((tr.send z).level (-d)⊓K)):
  (cutTests T).le v d (pick y) (pick ((tr.send z).level (-d)⊓K))
end Transport
end CurveBSD.BSD.P2.Primary
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter
namespace Canvas
variable {C:Canvas} {ι:Type} [Fintype ι] [DecidableEq ι] {P:ι → Pencil}
 [∀ i,(P i).IsArith] {a:ι → ℚ} {p:Pole} {I:Index} {x:Lists I (Box P a)}
omit [Fintype ι] [DecidableEq ι] [∀ i,(P i).IsArith] in
private lemma leaf_jet_iff {i:ι} {b:(P i).Point}
  (hx:BB (C.scale ι) C.F p x) (t:ℝ):
  C.leaf P a p I (.jet i b) t x ↔
   ∀ᶠ r in pairs (C.scale ι) I,
    Vanish P (degrees P a r.n) i b (rows t r.n) (delta x r):=by
 constructor
 · rintro ⟨y,he,-,hy⟩
   have hh:=pairs_tendsto (C.scale ι) I
   filter_upwards [(cost_sub_zero_iff_pairs ..).mp he,hh.eventually hy] with r he hy
   rw [he]; exact (hy _).sub (hy _)
 · intro h
   obtain ⟨g,hg,hg'⟩:=pairs_center h
   exact ⟨center g x,cost_sub_center hg x,hx.sub (hx.reindex g),hg'⟩
omit [∀ i,(P i).IsArith] in
private lemma in_const (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x) (t c:ℝ):
  In (C.read P a p I x) ((Score.const c).level t) ↔ t≤c∨Count.cost (C.scale ι) x=0:=by
 rw [Score.level_const]
 split
 · simp [*]
 · rw [in_bot,roomRead_eq_zero hp hx]; simp [*]
lemma in_mark (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x)
  {m:Marker P} (hm:m.AtLevel C.F) (t:ℝ):
  In (C.read P a p I x) ((C.mark P a p m).level t) ↔ C.leaf P a p I m t x:=by
 cases m with
 | jet =>
   rw [mark,leaf_jet_iff hx]
   exact in_jetScore hp hm hx t
 | pin d =>
   rw [mark,leaf]
   split
   · rename_i hd
     have hd':d.Valid C.F:=⟨hd.1,hm hd⟩
     rw [pinScore_level hp hd' hd.2]
     exact in_roomCut hp (hp.sub (hd'.smul _)) (depress_le p hd.2.le t) hx
   · rename_i hd
     rw [pinScore_eq_zero hd]
     exact in_const hp hx _ 0
lemma in_eval (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x)
  {e:Term (Marker P)} (he : ∀ m∈e.vars,m.AtLevel C.F) (t:ℝ):
  In (C.read P a p I x) ((e.eval (C.mark P a p)).level t) ↔ C.level P a p I e t x:=by
 classical
 induction e generalizing x t with
 | atom =>
   rw [Term.eval,level]
   exact in_mark hp hx (he _ (by simp)) _
 | const =>
   rw [Term.eval,level]
   exact in_const hp hx _ _
 | shift e c ih =>
   rw [Term.vars_shift] at he
   rw [Term.eval,level,Score.level_shift]
   exact ih hx he _
 | scale e c ih =>
   rw [Term.vars_scale] at he
   rw [Term.eval,level]
   split
   · rename_i hc
     rw [Score.level_scale _ hc]
     exact ih hx he _
   · rename_i hc
     rw [Score.scale_of_nonpos _ (le_of_not_gt hc)]
     exact in_const hp hx _ 0
 | inf e f ih ih' =>
   rw [Term.vars_inf] at he
   rw [Term.eval,level,Score.level_inf,in_inf]
   exact and_congr (ih hx (fun _ h => he _ (Finset.mem_union_left _ h)) _)
    (ih' hx (fun _ h => he _ (Finset.mem_union_right _ h)) _)
 | add e f ih ih' =>
   rw [Term.vars_add] at he
   rw [Term.eval,level,Score.level_add]
   simp only [in_iInf]
   refine forall_congr' fun r => forall_congr' fun s => imp_congr_right fun _ => ?_
   have h₁ : ∀ m∈e.vars,m.AtLevel C.F:=fun _ h => he _ (Finset.mem_union_left _ h)
   have h₂ : ∀ m∈f.vars,m.AtLevel C.F:=fun _ h => he _ (Finset.mem_union_right _ h)
   rw [in_sup]
   constructor
   · rintro ⟨y,z,hy',hz',e⟩
     obtain ⟨y,hy,rfl⟩:=roomRead_surj hp y
     obtain ⟨z,hz,rfl⟩:=roomRead_surj hp z
     exact ⟨y,z,(roomRead_eq hp (hy.add hz) hx).mp ((roomRead_add hp hy hz).trans e),
      hy,hz,(ih hy h₁ r).mp hy',(ih' hz h₂ s).mp hz'⟩
   · rintro ⟨y,z,he,hy,hz,hy',hz'⟩
     exact ⟨_,_,(ih hy h₁ r).mpr hy',(ih' hz h₂ s).mpr hz',
      (roomRead_add hp hy hz).symm.trans ((roomRead_eq hp (hy.add hz) hx).mpr he)⟩
section
omit [∀ i,(P i).IsArith]
lemma charge_read (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x):
  Reduced.charge (C.read P a p I x)=Count.cost (C.scale ι) x:=
 charge_roomRead hp hx
lemma read_surj (hp:p.Valid C.F) (z:(C.obj P a p).Test I):
  ∃ x:Lists I (Box P a),BB (C.scale ι) C.F p x∧C.read P a p I x=z:=
 roomRead_surj hp z
lemma read_eq (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x)
  {y:Lists I (Box P a)} (hy:BB (C.scale ι) C.F p y):
  C.read P a p I x=C.read P a p I y ↔ Count.cost (C.scale ι) (x-y)=0:=
 roomRead_eq hp hx hy
lemma read_add (hp:p.Valid C.F) (hx:BB (C.scale ι) C.F p x)
  {y:Lists I (Box P a)} (hy:BB (C.scale ι) C.F p y):
  C.read P a p I (x+y)=C.read P a p I x+C.read P a p I y:=
 roomRead_add hp hx hy
end
lemma levelLength_eq (hp:p.Valid C.F)
  {e:Term (Marker P)} (he : ∀ m∈e.vars,m.AtLevel C.F) (t:ℝ):
  C.levelLength P a p e t=size ((e.eval (C.mark P a p)).level t):=by
 unfold levelLength
 refine (congrArg ENNReal.toReal (le_antisymm ?_ ?_)).trans
  (ENNReal.toReal_ofReal (size_nonneg _))
 · refine iSup_le fun I => iSup_le fun x => iSup_le fun hx => iSup_le fun hx' => ?_
   exact (charge_read hp hx).ge.trans ((in_eval hp hx he _).mpr hx').charge_le
 · obtain ⟨I,x,hx',hc⟩:=exists_charge ((e.eval (C.mark P a p)).level t)
   obtain ⟨x,hx,rfl⟩:=read_surj hp x
   exact le_iSup_of_le I (le_iSup_of_le x (le_iSup_of_le hx
    (le_iSup_of_le ((in_eval hp hx he _).mp hx')
     (hc.ge.trans (charge_read hp hx).le))))
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil} {F:Level}
open Finset Real Primary
variable {S:Finset P.Point}
namespace Mirror
variable (m:P.Mirror F S)
lemma far_upper (good : ∀ᶠ v in outside,P.Sound v)
  (x:P.Point) {ε:ℝ} (he:0<ε):
  ∀ᶠ a in m.far,(P.crop a.E a.y x).width≤(1+ε)*P.ht a.y:=by
 obtain ⟨n,hn⟩:=exists_nat_gt ((P.supplyCost+1:ℝ)/ε)
 have np:(0:ℝ)<n:=lt_trans (by positivity) hn
 obtain ⟨i,s,hi,hs,ne,h⟩:=P.supply (Finsupp.single x n)
 obtain ⟨C,_,hc⟩:=P.nVal_bdd hs
 filter_upwards [m.far_E (exclude (good.and (outside.primitive hs ne))),
  m.far_point (hs.freq ne),m.far_height (fun E ↦ log C*(wall E).width)]
  with a ha hy hh
 have le:(n:ℝ)•P.crop a.E a.y x+P.nLog a.y i s≤log C•wall a.E:=by
  rintro (v|z)
  · rw [Pole.add_apply,Pole.smul_apply,Pole.smul_apply,crop_inl,wall_inl]
    split
    · rw [mul_zero,zero_add,mul_one,P.nLog_inl v _ _ hy]
      exact log_le_log (v.abs.pos (mt (P.nVal_eq_zero ..).mp hy)) (hc _ _)
    obtain ⟨snd,ps⟩:=ha v ‹_›
    rw [mul_zero,snd.log_value ps hy, ← sub_eq_add_neg,sub_nonpos]
    have hnx : n ≤ s.zeros x := Finsupp.single_le_iff.mp h
    have hx:x∈s.zeros.support:=
     Finsupp.mem_support_iff.mpr (((show 0<n by exact_mod_cast np).trans_le hnx).ne')
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnx : (n:ℝ) ≤ s.zeros x)
     (P.contact_nonneg ..)).trans (single_le_sum (fun z _ ↦
      mul_nonneg (Nat.cast_nonneg (s.zeros z)) (P.contact_nonneg v z a.y)) hx)
  · simp [crop_pin _ _ _ z,P.nLog_pin _ _ _ z,wall_pin _ z]
 have up:=Pole.width_le_width le
 rw [Pole.width_add,Pole.width_smul,P.nLog_width,Pole.width_smul] at up
 have coef:1+(i:ℝ)*P.deg≤n*(1+ε):=by
  rw [Finsupp.sum_single_index rfl] at hi
  have:(i:ℝ)*P.deg≤n+P.supplyCost:=by exact_mod_cast hi
  linarith only [this,(div_lt_iff₀ he).mp hn]
 apply le_of_mul_le_mul_left _ np
 linarith only [up,hh,mul_le_mul_of_nonneg_right coef (P.ht_nonneg' a.y)]
def roots (u):=(m.form u).zeros.support
lemma mem_roots (u y):y∈m.roots u ↔ P.uVal y (m.form u)=0:=by
 rw [roots,(m.at_form _).mem_zeros (m.ne _),P.order_ne_zero_iff]
variable (full:P.IsFull) (hf:P.AtLevel F) {g:GQ}
include full hf
lemma swing_root (hg:F.res g=1) {u y} (hy:y∈m.roots u):
  P.swing g y∈m.roots (g u):=by
 rw [mem_roots,form,map_sub,map_smul,smul_eq_mul] at hy ⊢
 have a:=full.moves hf hg y
 rw [a.val hg m.sF,a.val hg (m.tF hf), ← map_mul, ← map_sub,hy,map_zero]
lemma swing_simple (hg:F.res g=1) {u} (h:P.Simple P.very (m.form u)):
  P.Simple P.very (m.form (g u)):=by
 refine (m.at_form _).simple (m.ne _) (h.card.ge.trans ?_)
 exact card_le_card_of_injOn (P.swing g) (fun _ hy ↦ m.swing_root full hf hg hy)
  (full.swing_inj hf hg).injOn
omit full hf in
private lemma fixed (hg:F.res g=1) {a:Qbar} (ha:a∈F.toIntermediateField):
  g a=a:=(F.coe_res g ⟨_,ha⟩).symm.trans (by rw [hg];rfl)
lemma can_shift : ∃ k∈F.toIntermediateField,m.ShiftOK k:=by
 have good (x):
   ∀ᶠ n:ℕ in cofinite, ∀ g:GQ,F.res g≠1 →
    P.Simple P.very (m.form (g (m.z x-n*F.spark)+n*F.spark)):=by
  have seed (c d:Qbar) (ne:d≠F.spark):
    ∀ᶠ n:ℕ in cofinite,P.Simple P.very (m.form (c+n*(F.spark-d))):=by
   have inj:Function.Injective (fun n:ℕ ↦ c+n*(F.spark-d)):=
    fun _ _ h ↦ Nat.cast_injective
     (mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel h))
   exact inj.tendsto_cofinite.eventually (m.simple full)
  let conj (c:Qbar):=Set.range (fun g:GQ ↦ g c)
  have all : ∀ᶠ n:ℕ in cofinite, ∀ c∈conj (m.z x), ∀ d∈conj F.spark \ {F.spark},
    P.Simple P.very (m.form (c+n*(F.spark-d))):=by
   refine (finite_conjugates _).eventually_all.mpr fun c _ ↦
    ((finite_conjugates _).sdiff).eventually_all.mpr fun d hd ↦ seed c d hd.2
  filter_upwards [all] with n hn g ne
  have ng:g F.spark≠F.spark:=by
   intro e
   exact ne ((F.spark_res g 1 e).trans (map_one _))
  rw [map_sub,map_mul,map_natCast,sub_add, ← mul_sub]
  convert hn _ ⟨g,rfl⟩ _ ⟨⟨g,rfl⟩,ng⟩ using 3
  ring
 obtain ⟨n,hn⟩:=(S.finite_toSet.eventually_all.mpr (fun x _ ↦ good x)).exists
 have km:(n:Qbar)*F.spark∈F.toIntermediateField:=
  mul_mem (natCast_mem ..) F.spark_mem
 refine ⟨_,km,fun x hx g ↦ ?_⟩
 by_cases hg:F.res g=1
 · rw [map_sub,fixed hg km,sub_add_cancel]
   exact m.swing_simple full hf hg (m.simple_z hx)
 exact hn x hx g hg
lemma swing_root_same (hg:F.res g=1) {u y} (hy:y∈m.roots u)
  (hu:u∈F.toIntermediateField):P.swing g y∈m.roots u:=by
 simpa only [fixed hg hu] using m.swing_root full hf hg hy
lemma root_degree {u y} (hy:y∈m.roots u) (hu:u∈F.toIntermediateField):
  (P.stamp y).degree≤F.degree*(P.very*P.deg):=
 (degree_stamp (m.roots u) (fun _ hg ↦
  ⟨_,m.swing_root_same full hf hg hy hu,full.moves hf hg y⟩)).trans
  (Nat.mul_le_mul_left _ ((m.at_form _).zeros_card_le (m.ne u)))
lemma root_unram {u y} (hy:y∈m.roots u) (hu:u∈F.toIntermediateField)
  {L:Level} {p:Nat.Primes} (lu:L.Unram p) (hf':F.Unram p)
  (hs : ∀ v:AbsPlace,v.base = .finite (ratPlace p) → P.Spread v P.very (m.form u)):
  ((P.stamp y).hull L).Unram p:=by
 intro g hg
 have e:=hf'.res_eq_one hg
 refine (P.stamp y).fix_hull L g (lu.res_eq_one hg) (fun b ↦ ?_)
 have eb:F.res (b⁻¹*g*b)=1:=by simp [e]
 have n:=full.moves hf eb y
 obtain ⟨v,hv,h⟩:=n.near_inertia full hg b
 have a:=(hs v hv).uniq hy (m.swing_root_same full hf eb hy hu) h
 rw [← a] at n
 exact n.fix_stamp
end Mirror
private def Flare (P:Pencil) (E:Level) (U:Set Nat.Primes) (ε:ℝ) (x y:P.Point):=
 ∃ d:Pole,d.AtLevel E∧d.IsPin ∧ |d.width-P.ht y| ≤ ε*P.ht y ∧
  ∀ v:AbsPlace,d (.inl v)≠0 →
   d (.inl v)=P.contact v x y ∧
   (∀ w:AbsPlace,w.base=v.base → P.Sound w) ∧
   ∃ p∈U,v.base = .finite (ratPlace p)∧E.Unram p
structure Signal (P:Pencil) (x y:P.Point) {E:Level} (w:FPlace E) (j:ℕ):Prop where
 all (v:AbsPlace) (hv:v.base = .finite (ratPlace w.p)):P.Sound v
 contact (v:AbsPlace) (hv:v.res E = .finite w):P.contact v x y=j*logPeriod w.p
variable {E:Level} {x y:P.Point} {w:FPlace E} {j:ℕ}
lemma origin_of_res {v:AbsPlace} (hv:v.res E = .finite w):
  v.base = .finite (ratPlace w.p):=by
 have e:v.base=(v.res E).below ℚ:=by simp
 rw [e,hv,Place.below_finite,w.below_rat]
lemma Signal.turn (h:P.Signal x y w j) (f:P.IsFull)
  {g:GQ} {x' y'} (mx:P.Moves g x x') (my:P.Moves g y y'):
  P.Signal x' y' (E.res g•w) j:=by
 constructor
 · rw [FPlace.p_smul]
   exact h.all
 · intro v hv
   let u:=g⁻¹•v
   change v.res E=(E.res g)•Place.finite w at hv
   have e:u.res E = .finite w:=by simp [u,hv]
   rw [FPlace.p_smul,show v=g•u from (smul_inv_smul g v).symm,
    mx.contact my f (h.all _ (origin_of_res e)).metric.nonarch,h.contact u e]
structure Broadcast (P:Pencil) (x y:P.Point) (U:Set Nat.Primes)
  (ε:ℝ) (F:Level) where
 T:Finset (FPlace F)
 j:FPlace F → ℕ
 total : |(∑ v∈T,F.mass (.finite v)*(j v*logPeriod v.p))-P.ht y| ≤ ε*P.ht y
 info (v) (hv:v∈T):
  0<j v∧v.p∈U∧F.Unram v.p∧P.Signal x y v (j v)
private lemma as_rat {u:Place F} {p:Nat.Primes}
  (h:u.below ℚ = .finite (ratPlace p)) : ∃ v,u = .finite v∧v.p=p:=by
 cases u with
 | finite v =>
    rw [Place.below_finite,v.below_rat] at h
    exact ⟨v,rfl,Place.finite.inj h⟩
 | infinite w => rw [Place.below_infinite] at h; cases h
private lemma Flare.broadcast {ε} {U} (h:P.Flare F U ε x y) (f:P.IsFull)
  (hx:P.Based x F) (hy:P.Based y F):
  Nonempty (P.Broadcast x y U ε F):=by
 obtain ⟨d,t,pin,width,a⟩:=h
 let T:=(d.downFinsupp F).support.preimage Place.finite
  (fun _ _ _ _ eq ↦ Place.finite.inj eq)
 have mem (v):v∈T ↔ d.down F (.finite v)≠0:=by
  unfold T
  erw [Finset.mem_preimage,Finsupp.mem_support_iff,d.downFinsupp_apply]
 have info (v) (hv:v∈T) : ∃ j:ℕ,d.down F (.finite v)=j*logPeriod v.p ∧
   0<j∧v.p∈U∧F.Unram v.p∧P.Signal x y v j:=by
  obtain ⟨b,r⟩:=AbsPlace.surjective_res F (.finite v)
  have db:d.down F (.finite v)=d (.inl b):=by rw [← r,t.down_res]
  obtain ⟨c,s,p,u,e₀,n⟩:=a b (db ▸ (mem v).mp hv)
  have:v.p=p:=Place.finite.inj ((origin_of_res r).symm.trans e₀)
  subst p
  obtain ⟨k,pos,ck⟩:=f.contact_multiple hx hy (s b rfl).metric.nonarch
   (by rw [← c, ← db]; exact (mem v).mp hv) r n
  refine ⟨k,by rw [db,c,ck],pos,u,n,?_,?_⟩
  · rw [← e₀]; exact s
  · intro z hz
    have eq:P.contact z x y=P.contact b x y:=
     (hx.depth hy).place (hz.trans r.symm)
    rw [eq,ck]
 choose! k eq ok using info
 refine ⟨⟨T,k,?_,ok⟩⟩
 have sum : ∑ v∈T,F.mass (.finite v)*(k v*logPeriod v.p)=d.width:=by
  have rhs:=t.width_pin
  rw [pin.pin_eq] at rhs
  rw [rhs,finsum_eq_sum_of_support_subset (s:=(d.downFinsupp F).support)]
  · apply sum_bij (fun v _ ↦ Place.finite v)
    · intro _ hv; exact mem_preimage.mp hv
    · exact fun _ _ _ _ ↦ Place.finite.inj
    · intro u hu
      obtain ⟨b,rfl⟩:=AbsPlace.surjective_res F u
      have hn:d (.inl b)≠0:=by simpa [t.down_res] using hu
      obtain ⟨_,_,p,_,e,_⟩:=a b hn
      obtain ⟨v,hv,_⟩:=as_rat (u:=b.res F) (by simpa using e)
      exact ⟨v,mem_preimage.mpr (hv ▸ hu),hv.symm⟩
    · intro v hv
      rw [eq v hv,mul_comm]
  · intro v hv
    simp only [mem_coe,Finsupp.mem_support_iff,d.downFinsupp_apply]
    exact left_ne_zero_of_mul hv
 rwa [sum]
def HighSupply (P:Pencil) (D:ℕ):Prop:=
 ∀ (L:Level) (S:Finset P.Point),(∀ x∈S,P.Based x L) →
  ∀ U∈(cofinite:Filter Nat.Primes), ∀ ε:ℝ,0<ε → ∀ H:ℝ,
  ∃ y:P.Point,H≤P.ht y∧(P.stamp y).degree≤D ∧
   ∀ x∈S,Nonempty (P.Broadcast x y U ε ((P.stamp y).hull L))
private lemma ban {r:Nat.Primes → Prop} (h : ∀ᶠ p in cofinite,r p):
  ∀ᶠ E:Ban in atTop, ∀ v:Place ℚ,v∉E →
   ∃ p,v = .finite (ratPlace p)∧r p:=by
 have t:=eventually_cofinite.mp h
 filter_upwards [eventually_ge_atTop (insert (.infinite ratInf)
  (t.toFinset.image (fun p ↦ Place.finite (ratPlace p))))] with E he v hv
 cases v with
 | finite p =>
    refine ⟨p,rfl,by_contra fun n ↦ hv (he ?_)⟩
    exact mem_insert_of_mem (mem_image_of_mem _ (t.mem_toFinset.mpr n))
 | infinite _ =>
    exact False.elim (hv (he (mem_insert_self ..)))
lemma IsFull.high_supply [P.IsArith] (h:P.IsFull) : ∃ D,P.HighSupply D:=by
 obtain ⟨F,f⟩:=P.eventually_atLevel.exists
 let d:=F.degree*(P.very*P.deg)
 refine ⟨d,fun L S hS U hU ε he H ↦ ?_⟩
 obtain ⟨m⟩:=h.mirror F S
 obtain ⟨k,hk,hs⟩:=m.can_shift h f
 have hu : ∀ᶠ p in cofinite,p∈U∧F.Unram p∧L.Unram p:=
  (eventually_mem_set.mpr hU).and (F.eventually_unram.and L.eventually_unram)
 obtain ⟨a,rat,zero,high,avoid,sp,w⟩:=m.far_exists k <|
  m.far_val.and <|
  (m.far_height (fun _ ↦ H)).and <| (m.far_E (ban hu)).and <|
  (m.far_spread h.sound hs).and <|
  S.finite_toSet.eventually_all.mpr (fun x hx ↦
   (m.far_width h.sound hx he).and (m.far_upper h.sound x he))
 have ground:a.u∈F.toIntermediateField:=by
  obtain ⟨q,e⟩:=rat
  rw [e]
  exact add_mem (F.toIntermediateField.algebraMap_mem _) hk
 have hy:=(m.mem_roots ..).mpr zero
 have deg:(P.stamp a.y).degree≤d:=m.root_degree h f hy ground
 let E:=(P.stamp a.y).hull L
 have le:L≤E:=Sticker.le_hull ..
 have be:=P.based_stamp a.y L
 refine ⟨a.y,high,deg,fun x hx ↦ ?_⟩
 refine Flare.broadcast ?_ h ((hS x hx).mono le) be
 refine ⟨P.crop a.E a.y x,?_,crop_pin _ _ _,?_,?_⟩
 · have dm:=((hS x hx).mono le).depth be
   have wall_level:(wall a.E).AtLevel E:=Pole.AtLevel.sum fun _ _ ↦ Pole.atLevel_atBase ..
   exact dm.sub (wall_level.mul dm)
 · rw [abs_le]
   constructor <;> linarith only [(w x hx).1,(w x hx).2]
 intro v hn
 have out:v.base∉a.E:=fun e ↦ hn (by rw [crop_inl,ite_eq_left e])
 obtain ⟨p,base,pu,fu,lu⟩:=avoid v.base out
 have hs' (w) (e:w.base=v.base):=sp x hx v w rat hn e.symm
 refine ⟨by rw [crop_inl,ite_eq_right out],fun w e ↦ (hs' w e).1,p,pu,base,?_⟩
 exact m.root_unram h f hy ground lu fu (fun w e ↦ (hs' w (e.trans base.symm)).2)
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter
namespace BSD.H.Model
open H2 P2 Count
variable {σ:Scale} {A B C:CountCat σ}
def tag (A:CountCat σ):=Label.of σ A A.bounded
def enc (A:CountCat σ) (n):A n ≃+ tag A n:=H2.Letter.equiv _
lemma rate_tag (A:CountCat σ):(tag A).rate=A.weight.toReal:=
 congrArg ENNReal.toReal (rate_congr (Eventually.of_forall fun n => Nat.card_congr (enc A n).symm.toEquiv))
def asTag (A B:CountCat σ) (f : ∀ n,A n → B n):Label.Map (tag A) (tag B):=
 fun n x => enc B n (f n ((enc A n).symm x))
lemma asTag_aa {f : ∀ n,A n → B n} (h:AlmostAdd σ f):AlmostAdd σ (asTag A B f):=by
 let d (n) (x:A n×A n):=f n (x.1+x.2)-(f n x.1+f n x.2)
 have h':=cost_reindex_le σ (fun n x => enc B n (d n x)) (fun n =>
  Prod.map (enc A n).symm (enc A n).symm)
 refine le_antisymm ?_ zero_le
 have he:=(h'.trans (cost_map_le σ d _)).trans (show cost σ d=0 from h).le
 simpa only [d,asTag,map_add,map_sub,Prod.map_fst,Prod.map_snd] using! he
open CountCat
def entered (u:A ⟶ B):(tag A).lab ⟶ (tag B).lab:=
 Lab.byRep _ _ (asTag A B (exists_rep u).choose)
lemma entered_rep {u:A ⟶ B} {f} (h:Rep u f):
  Lab.Rep (entered u) (asTag A B f):=by
 let g:=(exists_rep u).choose
 have hg:Rep u g:=(exists_rep u).choose_spec
 apply (Lab.rep_byRep (asTag_aa hg.almostAdd)).congr
 have e:cost σ (g-f)=0:=(hg.eq_iff h).mp rfl
 have h':=cost_reindex_le σ (fun n x => enc B n ((g-f) n x)) (fun n => (enc A n).symm)
 refine le_antisymm ?_ zero_le
 have he:=(h'.trans (cost_map_le σ (g-f) _)).trans e.le
 simpa only [Pi.sub_apply,map_sub] using! he
def CC (σ:Scale):CountCat σ ⥤ Lab σ where
 obj A:=(tag A).lab
 map:=entered
 map_id A:=(entered_rep Rep.id).ext .id fun n x => (enc A n).apply_symm_apply x
 map_comp u v:=by
  obtain ⟨f,h⟩:=exists_rep u
  obtain ⟨g,k⟩:=exists_rep v
  refine (entered_rep (h.comp k)).ext ((entered_rep h).comp (entered_rep k)) ?_
  simp [asTag]
lemma CC_rep {u:A ⟶ B} {f} (h:Rep u f):
  Lab.Rep ((CC σ).map u) (asTag A B f):=entered_rep h
instance CC_additive (σ:Scale):(CC σ).Additive where
 map_add {A B} u v:=by
  obtain ⟨f,h⟩:=exists_rep u
  obtain ⟨g,k⟩:=exists_rep v
  refine (CC_rep (h.add k)).ext ((CC_rep h).add (CC_rep k)) ?_
  exact fun n x => map_add (enc B n) (f n _) (g n _)
end BSD.H.Model
end CurveBSD
end
namespace CurveBSD.BSD.P7.Energy
open P2 SharedCat MeasureTheory
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (P:Plane X)
lemma cylY_isMap:Score.IsMap P.cylY:=by
 refine Score.IsMap.of_continuous (OrderHomClass.mono _) ?_ (map_bot _) (map_top _)
 refine Isometry.continuous (Isometry.of_dist_eq fun x y => ?_)
 simp only [LengthLattice.dist_eq, ← map_sup, ← map_inf,P.cylY_size]
def raise (f:Score P.Y):Score P.Z:=f.map P.cylY (cylY_isMap P)
@[simp] lemma raise_level (f:Score P.Y) (t):(raise P f).level t=P.cylY (f.level t):=rfl
@[simp] lemma raise_law (f:Score P.Y):(raise P f).law=f.law:=by
 apply Score.ext_real_Ici
 simp [Score.law_Ici]
lemma raise_l2 {f:Score P.Y} (hf:f.L2):(raise P f).L2:=by
 rwa [Score.L2,raise_law]
@[simp] lemma raise_zero:raise P 0=0:=by simp [raise]
@[simp] lemma raise_scale (f:Score P.Y) (c):
  raise P (f.scale c)=(raise P f).scale c:=by simp [raise]
variable {I:Type} [Fintype I]
def deficit (K:I → X):ℝ:=
 (∑ i,codim (K i))-1+2*size (Finset.univ.inf K)
structure Mosaic where
 play {I:Type} [Fintype I] (h:ℝ) (K:I → X) (f:I → Score P.Y):Score P.Z
 levels {I:Type} [Fintype I] (h) (K:I → X) (f) (t):
  (play h K f).level t =
   if t≤h then Finset.univ.inf (fun i => P.block (K i) ((f i).level t)) else ⊥
 trace {I:Type} [Fintype I] {h} (hh:0≤h) (K:I → X)
  {f:I → Score P.Y} (hf : ∀ i,Box h (f i)):
  |(play h K f).trace - ∑ i,codim (K i)*(f i).trace| ≤ h*deficit K
 inner {I:Type} [Fintype I] {h} (hh:0≤h) (K:I → X)
  {f g:I → Score P.Y} (hf : ∀ i,Box h (f i)) (hg : ∀ i,Box h (g i)):
  |(play h K f).inner (play h K g) - ∑ i,codim (K i)*(f i).inner (g i)| ≤
   3*h^2*deficit K
 conserve {I:Type} [Fintype I] {h} (hh:0≤h) (K:I → X)
  {R D:Score P.Y} (hr:R.L2) (hd:D.L2)
  (hlo:R.shift (-h)≤D) (hhi:D≤R.shift h)
  {f:I → Score P.Y} (hf : ∀ i,Box h (f i)) (he : ∀ i,R+f i=D) (U:P.Z):
  (raise P R).deg U+(play h K f).deg U≤(raise P D).deg U+2*h*deficit K
namespace Mosaic
variable {P} (m:Mosaic P) {h:ℝ} {K:I → X} {f:I → Score P.Y}
lemma box (hh:0≤h) (K:I → X) (hf : ∀ i,Box h (f i)):
  Box h (m.play h K f) where
 lo:=by
  rw [Score.const_le_iff,levels,ite_eq_left (neg_le_self hh)]
  simp [Score.level_top_of_le (hf _).lo le_rfl]
 hi:=by
  intro t
  rw [levels,Score.level_const]
  split <;> simp
lemma levels_eq (hk:Finset.univ.inf K=⊥) (hf : ∀ i,Box h (f i)) (t):
  (m.play h K f).level t=Finset.univ.inf fun i => P.block (K i) ((f i).level t):=by
 rcases le_or_gt t h with ht | ht
 · rw [m.levels,ite_eq_left ht]
 · rw [m.levels,ite_eq_right ht.not_ge]
   simp_rw [Score.level_bot_of_lt (hf _).hi ht]
   rw [← P.block_finset_inf_left,hk]
   simp
lemma play_const (hk:Finset.univ.inf K=⊥) {g:Score P.Y} (hg:Box h g):
  m.play h K (fun _ => g)=raise P g:=by
 apply Score.ext; intro t
 rw [m.levels_eq hk (fun _ => hg), ← P.block_finset_inf_left,hk,
  P.block_bot_left,raise_level]
end Mosaic
end CurveBSD.BSD.P7.Energy
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
namespace BSD.P7.Energy
open P2 SharedCat MeasureTheory CategoryTheory CategoryTheory Limits
open CurveBSD.CategoryTheory.Subobject (pull push pull_mono pull_iInf pull_top push_pull)
variable {C:Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
 {X Y:C} (A:X ⟶ Y)
def back (h:ℝ) (f:Score (Subobject Y)):Score (Subobject X) where
 level t:=if t≤h then pull A (f.level t) else ⊥
 left t:=by
  rcases le_or_gt t h with ht | ht
  · rw [ite_eq_left ht,f.left t,pull_iInf]
    refine iInf_congr fun s => ?_
    rw [pull_iInf]
    exact iInf_congr fun hs => (ite_eq_left (hs.le.trans ht)).symm
  · obtain ⟨s,hs,hs'⟩:=exists_between ht
    rw [ite_eq_right ht.not_ge]
    exact (bot_unique (iInf₂_le_of_le s hs' (ite_eq_right hs.not_ge).le)).symm
 separates:=bot_unique (iInf_le_of_le (h+1) (ite_eq_right (by linarith)).le)
 exhaustive:=by
  apply top_unique
  rw [← pull_top A, ← f.exhaustive,pull_iSup_directed A f.antitone.directed_le]
  refine iSup_mono' fun t => ⟨min t h, ?_⟩
  rw [ite_eq_left (min_le_right ..)]
  exact pull_mono _ (f.antitone (min_le_left ..))
lemma back_level (h f t):
  (back A h f).level t=if t≤h then pull A (f.level t) else ⊥:=rfl
variable {h:ℝ} (hh:0≤h) {f g:Score (Subobject Y)} (hf:Box h f)
include hh hf in
lemma back_box:Box h (back A h f) where
 lo:=by
  rw [Score.const_le_iff,back_level,ite_eq_left (neg_le_self hh),
   Score.level_top_of_le hf.lo le_rfl,pull_top]
 hi:=by intro t; rw [back_level,Score.level_const]; split <;> simp
omit [Length.Complete C] in
lemma layer_pull (S:Subobject Y) (U:Subobject X):
  size (pull A S⊓U)=size (S⊓push A U)+size (U⊓kernelSubobject A):=by
 rw [inf_comm _ U,inf_comm S]
 have he:=dirDist_push A U S
 unfold dirDist at he
 linarith only [he,size_inf_add_size_push A U]
lemma deg_return {g:Score (Subobject X)} (hf:f.L1) (hg:g.L1)
  (he : ∀ t,pull A (f.level t)=kernelSubobject A⊔g.level t) (U):
  f.deg (push A U)=g.deg (U⊔kernelSubobject A)-g.deg (kernelSubobject A):=by
 rw [Score.deg_layer hf,Score.deg_layer hg,Score.deg_layer hg,
  ← integral_sub (hg.integrable_deg_layer _) (hg.integrable_deg_layer _)]
 congr 1
 ext t
 let K:=kernelSubobject A
 have sz:size (push A U)=size (U⊔K)-size K:=by
  linarith only [size_inf_add_size_push A U,size_inf_add_size_sup U K]
 have hdir:dirDist (push A U) (f.level t) =
   dirDist (U⊔K) (g.level t)-dirDist K (g.level t):=by
  rw [dirDist_push,he,dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,
   dirDist_eq_size_sup_sub,sup_assoc]
  unfold K
  ring
 rw [inf_comm (f.level t),inf_comm (g.level t),inf_comm (g.level t)]
 unfold dirDist at hdir
 split <;> linarith only [hdir,sz]
private lemma offset {L:Type*} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L] (K U:L) {R D:Score L} {a:ℝ}
  (hr:R.L1) (hd:D.L1) (hlo:R.shift (-h)≤D) (hhi:D≤R.shift h)
  (ha:R.deg (U⊔K)-R.deg K+a≤D.deg (U⊔K)-D.deg K):
  R.deg U+(a+h*size (U⊓K))≤D.deg U+2*h*size K:=by
 have h₁:=Score.deg_mono (hr.shift _) hd hlo K
 have h₂:=Score.deg_delta_mono hd (hr.shift _) hhi (show U≤U⊔K from le_sup_left)
 simp only [Score.deg_shift hr] at h₁ h₂
 linarith only [ha,h₁,h₂,congrArg (h * ·) (size_inf_add_size_sup U K)]
def defect:=size (kernelSubobject A)+codim (imageSubobject A)
omit [Length.Complete C] in
lemma defect_eq:
  defect A=codim (⊥:Subobject Y)-codim (⊥:Subobject X) +
   2*size (kernelSubobject A):=by
 have:=size_inf_add_size_push A ⊤
 rw [CategoryTheory.Subobject.push_top,top_inf_eq] at this
 simp only [defect,codim,size_bot]
 linarith
include hh hf
lemma back_deg (U):
  (back A h f).deg U=f.deg (push A U)+h*size (U⊓kernelSubobject A):=by
 have hb:=back_box A hh hf
 have bh:=neg_le_self hh
 have he:
   (∫ t in -h..h,size ((back A h f).level t⊓U)) =
    ∫ t in -h..h,size (f.level t⊓push A U)+size (U⊓kernelSubobject A):=by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le bh] at ht
  rw [back_level,ite_eq_left ht.2,layer_pull]
 have m:Antitone fun t => size (f.level t⊓push A U):=
  fun _ _ ht => size_mono (inf_le_inf (f.antitone ht) le_rfl)
 rw [Score.deg_interval bh hb.lo hb.hi,Score.deg_interval bh hf.lo hf.hi,
  he,intervalIntegral.integral_add m.intervalIntegrable intervalIntegrable_const,
  intervalIntegral.integral_const,smul_eq_mul, ← size_inf_add_size_push A U]
 ring
lemma back_deg_error (S):
  |(back A h f).deg (pull A S)-f.deg S| ≤ h*defect A:=by
 rw [defect,mul_add]
 apply (abs_sub_le _ (f.deg (push A (pull A S))) _).trans
 apply add_le_add
 · rw [back_deg A hh hf,add_sub_cancel_left,abs_of_nonneg
    (mul_nonneg hh (size_nonneg _))]
   exact mul_le_mul_of_nonneg_left (size_mono inf_le_right) hh
 · rw [push_pull,abs_sub_comm]
   apply (Score.deg_delta_abs hf.l2.l1 hf.lo hf.hi inf_le_right).trans
   apply mul_le_mul_of_nonneg_left _ hh
   have:=codim_inf_le (imageSubobject A) S
   unfold codim at *
   linarith
lemma back_trace:
  |(back A h f).trace-f.trace| ≤ h*defect A:=by
 simpa using back_deg_error A hh hf ⊤
lemma back_inner (hg:Box h g):
  |(back A h f).inner (back A h g)-f.inner g| ≤ 3*h^2*defect A:=by
 have fb:=back_box A hh hf
 have gb:=back_box A hh hg
 have bh:=neg_le_self hh
 rw [Score.inner_interval fb.l2 bh gb.lo gb.hi,Score.inner_interval hf.l2 bh hg.lo hg.hi, add_sub_add_comm, ← mul_sub]

 apply (abs_add_le ..).trans
 rw [show 3*h^2*defect A=h*(h*defect A)+(h*defect A) * |h - -h| by
  rw [abs_of_nonneg (sub_nonneg.mpr bh)]
  ring]
 apply add_le_add
 · rw [abs_mul,abs_neg,abs_of_nonneg hh]
   exact mul_le_mul_of_nonneg_left (back_trace A hh hf) hh
 · rw [← intervalIntegral.integral_sub
    (fb.l2.intervalIntegrable_deg bh gb.lo gb.hi)
    (hf.l2.intervalIntegrable_deg bh hg.lo hg.hi), ← Real.norm_eq_abs]
   refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
   rw [Set.uIoc_of_le bh] at ht
   rw [Real.norm_eq_abs,back_level,ite_eq_left ht.2]
   exact back_deg_error A hh hf _
end BSD.P7.Energy
namespace BSD.P7.Energy
open P2 SharedCat MeasureTheory
open scoped NNReal
variable (Y Z:Type*) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
 [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
variable (I:Type) [Fintype I]
structure Stack where
 sum:BoundedLatticeHom (I → Y) Z
 mass:I → ℝ≥0
 size_sum (y):size (sum y) = ∑ i,(mass i:ℝ)*size (y i)
namespace Stack
variable {Y Z I} (S:Stack Y Z I)
lemma dist_sum (x y):dist (S.sum x) (S.sum y) = ∑ i,(S.mass i:ℝ)*dist (x i) (y i):=by
 simp [LengthLattice.dist_eq, ← map_sup, ← map_inf,size_sum,mul_sub,
  Finset.sum_sub_distrib]
lemma continuous:Continuous S.sum:=by
 apply continuous_iff_continuousAt.mpr
 intro x
 rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
 have h:Continuous (fun y:I → Y => dist (S.sum y) (S.sum x)):=by
  simp_rw [dist_sum]
  fun_prop
 simpa using h.tendsto x
variable [CompleteSpace Y] [CompleteSpace Z]
def out (f:I → Score Y):Score Z:=
 .ofValid (fun t => S.sum (fun i => (f i).level t)) (by
  apply Score.valid_of_limits
  · intro t s h
    exact OrderHomClass.mono S.sum fun i => (f i).antitone h
  · intro a
    exact (S.continuous.tendsto _).comp
     (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_left a)
  · rw [← map_top S.sum]
    exact (S.continuous.tendsto _).comp
     (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_atBot)
  · rw [← map_bot S.sum]
    exact (S.continuous.tendsto _).comp
     (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_atTop))
lemma level (f t):(S.out f).level t=S.sum (fun i => (f i).level t):=rfl
lemma out_add (f g):S.out f+S.out g=S.out (fun i => f i+g i):=by
 rw [Score.add_eq_iff']
 intro a b
 simp only [level, ← map_sup, ← map_inf]
 exact ⟨OrderHomClass.mono S.sum fun i => Score.inf_le_level_add le_rfl,
  OrderHomClass.mono S.sum fun i => Score.level_add_le_sup le_rfl⟩
private lemma real_sum {Ω:Type*} [MeasurableSpace Ω] (μ:I → Measure Ω)
  [∀ i,IsFiniteMeasure (μ i)] (s):
  (∑ i,μ i).real s = ∑ i,(μ i).real s:=by
 simp [Measure.real,Measure.finsetSum_apply,ENNReal.toReal_sum]
lemma law (f):(S.out f).law = ∑ i,S.mass i•(f i).law:=by
 apply Score.ext_real_Ici
 simp [level,size_sum,real_sum]
lemma pair (f g):(S.out f).pair (S.out g) = ∑ i,S.mass i•(f i).pair (g i):=by
 apply Score.ext_real_rect
 intro a b
 simp only [real_sum,measureReal_nnreal_smul_apply,Score.pair_rect,level, ← map_inf,
  size_sum,Pi.inf_apply]
variable {f g:I → Score Y}
lemma box {h} (hf : ∀ i,Box h (f i)):Box h (S.out f) where
 lo:=by
  rw [Score.const_le_iff,level]
  simp_rw [Score.level_top_of_le (hf _).lo le_rfl]
  exact map_top _
 hi:=by
  intro t
  rw [Score.level_const]
  split
  · exact le_top
  · rename_i ht
    rw [level]
    simp_rw [Score.level_bot_of_lt (hf _).hi (not_le.mp ht)]
    exact (map_bot S.sum).le
lemma l1 (hf : ∀ i,(f i).L1):(S.out f).L1:=by
 rw [Score.L1,S.law,integrable_finsetSum_measure]
 exact fun i _ => Integrable.smul_measure_nnreal (hf i)
lemma trace (hf : ∀ i,(f i).L1):
  (S.out f).trace = ∑ i,(S.mass i:ℝ)*(f i).trace:=by
 rw [Score.trace,law,integral_finsetSum_measure]
 · simp [Score.trace,integral_smul_nnreal_measure,NNReal.smul_def]
 exact fun i _ => Integrable.smul_measure_nnreal (hf i)
lemma inner (hf : ∀ i,(f i).L2) (hg : ∀ i,(g i).L2):
  (S.out f).inner (S.out g) = ∑ i,(S.mass i:ℝ)*(f i).inner (g i):=by
 rw [Score.inner,pair,integral_finsetSum_measure]
 · simp [Score.inner,integral_smul_nnreal_measure,NNReal.smul_def]
 exact fun i _ => ((hf i).integrable_mul (hg i)).smul_measure_nnreal
end Stack
end BSD.P7.Energy
namespace BSD.P7.Energy
open P2 SharedCat CategoryTheory CategoryTheory MonoidalCategory
variable {C:Type*} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
abbrev tensorPlane {X Y:C} (hx:size (⊤:Subobject X)=1) (hy:len Y=1):
  Plane (Subobject X) where
 Y:=Subobject Y
 Z:=Subobject (X ⊗ Y)
 topX:=hx
 topY:=by simpa
 topZ:=by simp [len_tensor_obj,hy]; simpa using hx
 cylX:=
  { toFun a:=a.tensor ⊤
    map_bot':=by simp
    map_top':=by simp
    map_sup' _ _:=Subobject.sup_tensor ..
    map_inf' _ _:=Subobject.inf_tensor .. }
 cylY:=
  { toFun b:=Subobject.tensor ⊤ b
    map_bot':=by simp
    map_top':=by simp
    map_sup' _ _:=Subobject.tensor_sup ..
    map_inf' _ _:=Subobject.tensor_inf .. }
 independent x y:=by
  change size (x.tensor ⊤⊓Subobject.tensor ⊤ y)=_
  rw [← Subobject.tensor_eq_inf,size_tensor]
 rich := .sub _ _
lemma perm_block {X Y:C}
  (hx:size (⊤:Subobject X)=1) (hy:len Y=1)
  (e:Y ≅ Y) (x:Subobject X) (y:Subobject Y):
  (Subobject.pushOrderIso (X ◁ e.hom)) ((tensorPlane hx hy).block x y) =
   (tensorPlane hx hy).block x (Subobject.pushOrderIso e.hom y):=by
 change Subobject.push (X ◁ e.hom) (x.tensor ⊤⊔Subobject.tensor ⊤ y)=_
 have he:Subobject.push e.hom ⊤=⊤:=map_top (Subobject.pushOrderIso e.hom)
 rw [Subobject.push_sup,Subobject.push_tensor_whiskerLeft,Subobject.push_tensor_whiskerLeft,
  he]
 rfl
namespace Output
open Limits
open CurveBSD.CategoryTheory.Subobject
variable {X:C} (Y:C)
variable {I:Type} [Fintype I] (K:I → Subobject X)
abbrev target := ⨁ (fun i => (K i).quot ⊗ Y)
def blockMap:X ⊗ Y ⟶ target Y K:=
 biproduct.lift (fun i => (K i).proj ⊗ₘ 𝟙 Y)
def latticeMap:BoundedLatticeHom (I → Subobject Y) (Subobject (target Y K)) where
 toFun f:=directSum (fun i => Subobject.tensor ⊤ (f i))
 map_bot':=by simp
 map_top':=by simp
 map_sup' _ _:=by simp only [Pi.sup_apply,tensor_sup,directSum_sup]
 map_inf' _ _:=by simp only [Pi.inf_apply,tensor_inf,directSum_inf]
def stack:Stack (Subobject Y) (Subobject (target Y K)) I where
 sum:=latticeMap Y K
 mass i:=⟨codim (K i),codim_nonneg _⟩
 size_sum y:=by
  change size (directSum _) = ∑ i,codim (K i)*size (y i)
  simp only [size_directSum,size_tensor,size_top,len_quot,codim]
variable {Y} (hx:size (⊤:Subobject X)=1) (hy:len Y=1)
lemma pull_sum (y):
  pull (blockMap Y K) ((stack Y K).sum y)=Finset.univ.inf (fun i => (tensorPlane hx hy).block (K i) (y i)):=by
 change pull _ (directSum _)=_
 have ker (T:Subobject X):kernelSubobject T.proj=T:=by rw [← pull_bot,pull_proj_bot]
 simp_rw [blockMap,pull_lift_directSum,pull_tensor,tensorHom_id,kernel_whiskerRight,ker,
  pull_top,pull_id]
 rfl
lemma pull_constant (y):
  pull (blockMap Y K) ((stack Y K).sum fun _ => y)=(tensorPlane hx hy).block (Finset.univ.inf K) y:=by
 rw [pull_sum K hx hy,(tensorPlane hx hy).block_finset_inf_left]
lemma kernel_eq:kernelSubobject (blockMap Y K)=(tensorPlane hx hy).cylX (Finset.univ.inf K):=by
 rw [← pull_bot, ← map_bot (stack Y K).sum]
 exact (pull_constant K hx hy ⊥).trans ((tensorPlane hx hy).block_bot_right _)
include hx hy
lemma defect_arrow:defect (blockMap Y K)=deficit K:=by
 rw [defect_eq,codim_bot,codim_bot,kernel_eq K hx hy,(tensorPlane hx hy).cylX_size,deficit,
  ← map_top (stack Y K).sum,(stack Y K).size_sum,(tensorPlane hx hy).topZ]
 congr 2
 apply Finset.sum_congr rfl
 intros
 simp [stack,hy]
 rfl
lemma deg_constant {f:Score (Subobject Y)} (hf:f.L2) (U):
  ((stack Y K).out fun _ => f).deg (push (blockMap Y K) U) =
   (raise (tensorPlane hx hy) f).deg (U⊔kernelSubobject (blockMap Y K))-(raise (tensorPlane hx hy) f).deg (kernelSubobject (blockMap Y K)):=by
 refine deg_return (blockMap Y K) ((stack Y K).l1 fun _ => hf.l1) (raise_l2 (tensorPlane hx hy) hf).l1 (fun t => ?_) U
 rw [(stack Y K).level,pull_constant K hx hy,kernel_eq K hx hy]
 rfl
def play (h) (f):=back (blockMap Y K) h ((stack Y K).out f)
lemma levels (h) (f:I → Score (Subobject Y)) (t):
  (play K h f).level t =
   if t≤h then Finset.univ.inf (fun i => (tensorPlane hx hy).block (K i) ((f i).level t)) else ⊥:=by
 rw [play,back_level,(stack Y K).level,pull_sum K hx hy]
variable {h:ℝ} (hh:0≤h) {f g:I → Score (Subobject Y)} (hf : ∀ i,Box h (f i))
include hh hf
lemma trace:
  |(play K h f).trace - ∑ i,codim (K i)*(f i).trace| ≤ h*deficit K:=by
 have h:=back_trace (blockMap Y K) hh ((stack Y K).box hf)
 rw [(stack Y K).trace (fun i => (hf i).l2.l1),defect_arrow K hx hy] at h
 exact h
lemma inner (hg : ∀ i,Box h (g i)):
  |(play K h f).inner (play K h g) - ∑ i,codim (K i)*(f i).inner (g i)| ≤
   3*h^2*deficit K:=by
 have h:=back_inner (blockMap Y K) hh ((stack Y K).box hf) ((stack Y K).box hg)
 rw [(stack Y K).inner (fun i => (hf i).l2) (fun i => (hg i).l2),defect_arrow K hx hy] at h
 exact h
lemma conserve {R D:Score (Subobject Y)} (hr:R.L2) (hd:D.L2)
  (hlo:R.shift (-h)≤D) (hhi:D≤R.shift h) (he : ∀ i,R+f i=D) (U):
  (raise (tensorPlane hx hy) R).deg U+(play K h f).deg U≤(raise (tensorPlane hx hy) D).deg U+2*h*deficit K:=by
 have hK:size (kernelSubobject (blockMap Y K))≤deficit K:=by
  rw [← defect_arrow K hx hy]; exact le_add_of_nonneg_right (codim_nonneg _)
 apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK (by positivity)))
 rw [play,back_deg (blockMap Y K) hh ((stack Y K).box hf)]
 apply offset _ _ (raise_l2 (tensorPlane hx hy) hr).l1 (raise_l2 (tensorPlane hx hy) hd).l1
  (fun t => OrderHomClass.mono (tensorPlane hx hy).cylY (hlo t)) (fun t => OrderHomClass.mono (tensorPlane hx hy).cylY (hhi t))
 rw [← deg_constant K hx hy hr, ← deg_constant K hx hy hd]
 apply (Score.deg_add ((stack Y K).l1 fun _ => hr.l1) ((stack Y K).box hf).l2.l1 _).trans_eq
 rw [(stack Y K).out_add]
 simp_rw [he]
end Output
def tensorMosaic {X Y:C} (hx:size (⊤:Subobject X)=1) (hy:len Y=1):
  Mosaic (tensorPlane hx hy) where
 play h K:=Output.play K h
 levels h K:=Output.levels K hx hy h
 trace hh K _ hf:=Output.trace K hx hy hh hf
 inner hh K _ _ hf hg:=Output.inner K hx hy hh hf hg
 conserve hh K _ _ hr hd hlo hhi _ hf:=Output.conserve K hx hy hh hf hr hd hlo hhi
end BSD.P7.Energy
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Filter Topology
namespace BSD.H.Model
open P2 P2.Count
variable {σ:Scale}
open Primary NumberField
variable {c d:Coords σ}
def width (σ:Scale) (u:ℝ):Radix σ:=
 .standard σ (u•Pole.H).width
@[simp] lemma width_eq (u:ℝ):(width σ u).width=u⁺ := by
 change (u•Pole.H).width⁺ = _
 rw [Pole.width_smul,Pole.width_H,mul_one]
def asQbar (F:Level):𝓞 F →+* Qbar:=
 F.toIntermediateField.val.toRingHom.comp (algebraMap _ F)
def IntegralRep (F:Level) (M:Mat c d) (f:Mat c d (𝓞 F)):Prop:=
 ∀ᶠ n in σ.f, ∀ i j,asQbar F (f n i j)=M n i j
lemma asQbar_injective (F):Function.Injective (asQbar F):=
 fun _ _ e => Subtype.ext (Subtype.ext e)
open CountCat
private lemma stride_valid (F:Level) (u:ℝ):(u•Pole.H).Valid F:=
 ⟨(fun z => by rw [Pole.smul_apply,Pole.isPin_H z,mul_zero]),(Pole.atLevel_H F).smul _⟩
private lemma decode_agrees (F:Level) (k:ℕ) (u:ℝ) (z:P2.Count.Word F k u):
  Count.decode F k u z=asQbar F (readLetter F (modulus k u) z):=by
 change (F.toIntermediateField.val _)=(F.toIntermediateField.val _)
 congr 1
 unfold readLetter coef
 rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply]
 simp only [Count.basis,NumberField.integralBasis_apply,Nat.cast_smul_eq_nsmul,map_sum,map_nsmul]
private lemma lift_agrees (F:Level) (u:ℝ) (n) (z:wire F c u n) (i):
  roomLift c F (u•Pole.H) n z i =
   asQbar F (unpack F c (width σ u) n z i):=by
 rw [roomLift_uniform _ _ _ (by rw [Pole.width_smul,Pole.width_H,mul_one])]
 exact decode_agrees ..
private lemma feed_cost {F:Level} {u v:ℝ} {M:Mat c d} (h:Allowed σ F (v-u) M)
  {r} (hr:Rep (feed F u v M) r):
  cost σ (fun n z =>
   (M n).mulVec (roomLift c F (u•Pole.H) n z)-roomLift d F (v•Pole.H) n (r n z))=0:=by
 have hb:MatBound σ F (v•Pole.H-u•Pole.H) M:=
  sub_smul v u Pole.H ▸ h.bound
 let I:=(wire F c u).index
 have hx:=roomDecode_bound (stride_valid F u) (c:=c) (I:=I) (fun _ => id)
 refine (roomRead_test (stride_valid F v) (hb.run hx) r).mp ?_
 rw [← roomMap_read (stride_valid F u) (stride_valid F v) hb hx,
  roomRead_decode (stride_valid F u)]
 exact hr
abbrev wireDigit (F:Level) (c:Coords σ) (u:ℝ) (p:Nat.Primes) (x:ℝ):
  wire F c u ⟶ digits F c p x:=digit F c (width σ u) p x
lemma feed_digit {F:Level} {u v:ℝ} {M:Mat c d} (h:Allowed σ F (v-u) M)
  {f:Mat c d (𝓞 F)} (hf:IntegralRep F M f)
  (p:Nat.Primes) (x:ℝ):
  feed F u v M ≫ wireDigit F d v p x =
   wireDigit F c u p x ≫ ofAdd _ (digits F d p x)
    (dMap F c F d p le_rfl (fun n => (f n).mulVecLin.toAddMonoidHom)):=by
 obtain ⟨r,hr⟩:=exists_rep (feed F u v M)
 refine digit_natural (M:=width σ u) (N:=width σ v) hr _ ?_ p le_rfl
 change cost σ (fun n (z:wire F c u n) =>
  unpack F d (width σ v) n (r n z)-(f n).mulVec (unpack F c (width σ u) n z))=0
 refine le_antisymm ((cost_le_of_fibers ?_).trans (feed_cost h hr).le) zero_le
 filter_upwards [hf] with n hf z z' he
 funext i
 apply asQbar_injective F
 simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,map_sub,map_sum,map_mul,hf, ← lift_agrees]
 simpa only [Pi.sub_apply,neg_sub] using! congrArg (fun a => -a i) he
end BSD.H.Model
end CurveBSD
end
end
