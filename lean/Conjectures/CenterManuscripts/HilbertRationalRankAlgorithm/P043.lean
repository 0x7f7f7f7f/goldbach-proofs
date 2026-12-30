import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P015
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P041
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P042
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
namespace Lat
variable {L K P Q:T.Lat}
def trim (h:L≤P) (k:K≤Q):(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) (P.window Q)) :=
  T.id.win h k
@[simp] theorem trim_cls (h:L≤P) (k:K≤Q) (x) :
    trim h k (L.cls K x)=P.cls Q ⟨_,h x.property⟩ :=
  T.id.win_cls h k x
lemma trim_inj (h:L≤P) (k:K≤Q) (e:L⊓Q≤K) :
    Function.Injective (trim h k):=by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [Obj.Hom.mem_ker,Cut.mem_bot,trim_cls,cls_eq_zero,cls_eq_zero]
  exact fun hx=>e ⟨x.property,hx⟩
lemma trim_surj (h:L≤P) (k:K≤Q) (e:P≤L⊔Q) :
    Function.Surjective (trim h k):=by
  intro z
  obtain ⟨x,rfl⟩:=P.cls_surj Q z
  obtain ⟨y,hy,w,hw,he⟩:=mem_sup.mp (e x.property)
  refine ⟨L.cls K ⟨y,hy⟩, ?_⟩
  rw [trim_cls,cls_eq_cls]
  change y - x.val∈Q
  rw [← he]
  simpa using Q.neg_mem hw
lemma vol_eq (h:L≤P) (k:K≤Q) (i:L⊓Q≤K) (s:P≤L⊔Q) :
    (L.window K).vol=(P.window Q).vol :=
  Obj.Hom.vol_eq ⟨trim_inj h k i,trim_surj h k s⟩
lemma vol_add (h:K≤P) (k:P≤L) :
    (L.window P).vol+(P.window K).vol=(L.window K).vol:=by
  let f:=trim (le_refl L) h
  let g:=trim k (le_refl K)
  have hf:f.range = ⊤ :=
    Obj.Hom.range_eq_top.mpr (trim_surj _ _ le_sup_left)
  have hg:Function.Injective g:=trim_inj _ _ inf_le_right
  have ker:f.ker=g.range:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
    rw [Obj.Hom.mem_range,Obj.Hom.mem_ker]
    constructor
    · obtain ⟨x,rfl⟩:=L.cls_surj K z
      rw [show f=_ from rfl,trim_cls,cls_eq_zero]
      exact fun hx=>⟨P.cls K ⟨_,hx⟩,trim_cls ..⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩:=P.cls_surj K w
      simp only [g,f,trim_cls,cls_eq_zero]
      exact x.property
  have len:=Obj.Hom.len_map_of_injective hg ⊤
  rw [Obj.Hom.map_top,Obj.len_top] at len
  simpa only [Obj.Hom.map_top,hf,top_inf_eq,ker,len,Obj.len_top] using f.rank ⊤
lemma vol_zero (h:L≤K):(L.window K).vol=0:=by
  have e:(⊤ : (L.window K).Cut) ≤ ⊥ := by
    intro z _
    obtain ⟨x,rfl⟩:=L.cls_surj K z
    exact (L.cls_eq_zero K x).mpr (h x.property)
  rw [Obj.vol,le_bot_iff.mp e,Cut.len_bot]
lemma idx_of_le (h:K≤L) :
    L.idx K=(L.window K).vol/M.unit:=by rw [idx,vol_zero h,sub_zero]
lemma idx_via (h:P≤L) (k:P≤K) :
    L.idx K=L.idx P - K.idx P:=by
  have hl:=vol_add (le_inf h k) inf_le_left
  have hk:=vol_add (le_inf h k) inf_le_right
  rw [vol_eq (le_refl L) inf_le_right le_rfl le_sup_left] at hl
  rw [vol_eq (le_refl K) inf_le_left (le_of_eq (inf_comm ..)) le_sup_left] at hk
  rw [idx_of_le h,idx_of_le k,idx, ← hl, ← hk, ← sub_div,add_sub_add_right_eq_sub]
lemma idx_eq (L K:T.Lat):L.idx K=len L - len K:=by
  let P:=(L⊓K)⊓0
  have lp:P≤L:=inf_le_left.trans inf_le_left
  have kp:P≤K:=inf_le_left.trans inf_le_right
  have zp:P≤0:=inf_le_right
  change _=L.idx 0 - K.idx 0
  rw [idx_via lp kp,idx_via lp zp,idx_via kp zp,sub_sub_sub_cancel_right]
lemma gap_eq_vol' (L K:T.Lat) :
    len L - len (L⊓K)=(L.window K).vol/M.unit:=by
  rw [← idx_eq,idx_of_le inf_le_left,vol_eq le_rfl inf_le_right le_rfl le_sup_left]
instance:ValLat T.Lat where
  len_mono:=fun _ _ h=>by
    rw [← sub_nonneg, ← idx_eq,idx_of_le h]
    exact div_nonneg (vol_nonneg _) M.pos.le
  len_val L K:=by
    have e:=gap_eq_vol' L K
    rw [vol_eq (show L≤L⊔K from le_sup_left) le_rfl inf_le_right le_rfl,
        ← idx_of_le le_sup_right,idx_eq] at e
    linarith
lemma vol_window (L K:T.Lat) :
    (L.window K).vol=M.unit*gap L K:=by
  rw [gap,gap_eq_vol',mul_div_cancel₀ _ M.pos.ne']
instance [H.Strict]:Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict T.Lat where
  strictMono_len:=by
    intro L K lt
    by_contra! h
    have e:=idx_of_le lt.le
    rw [idx_eq,le_antisymm h (len_mono lt.le),sub_self] at e
    have ez:=(div_eq_zero_iff.mp e.symm).resolve_right M.pos.ne'
    have ee:(⊤ : (K.window L).Cut) = ⊥ := by
      by_contra he
      have p:=strictMono_len (lt_top_iff_ne_top.mpr (Ne.symm he))
      rw [Obj.len_top,Cut.len_bot,ez] at p
      exact lt_irrefl _ p
    apply lt.not_ge
    intro x hx
    have hx':K.cls L ⟨x,hx⟩∈(⊥ : (K.window L).Cut) :=
      ee ▸ Cut.mem_top
    exact (K.cls_eq_zero L _).mp hx'
end OAI.NumberTheory.RFS.Tower.Lat
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
lemma linear_of_monotone (f:ℝ →+ ℝ) (h:Monotone f) (x):f x=f 1*x:=by
  have h0:0≤f 1:=by simpa using h (show (0:ℝ)≤1 from zero_le_one)
  have bound (x):f x≤f 1*x:=by
    by_contra! k
    obtain ⟨n,hn⟩:=exists_nat_gt (f 1/(f x - f 1*x))
    rw [div_lt_iff₀ (by linarith)] at hn
    have e:n•x ≤ ⌈(n:ℝ)*x⌉ • (1:ℝ):=by
      simpa using (Int.le_ceil ((n:ℝ)*x))
    have a:=h e
    rw [map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul] at a
    have b:=mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((n:ℝ)*x)).le h0
    linarith
  exact le_antisymm (bound x) (by simpa using bound (-x))
namespace Lat
@[simp] theorem down_zero (L:T.Lat):L.down 0=L:=by apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro qx;simp [mem_down]
lemma down_down (L:T.Lat) (s t) :
    (L.down s).down t=L.down (s+t):=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  simp only [mem_down]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [roll_roll];exact ⟨y,hy,rfl⟩
  · rintro ⟨_,hy,rfl⟩
    exact ⟨_,⟨_,hy,rfl⟩,roll_roll ..⟩
lemma down_le (L:T.Lat) {s} (hs:0 ≤ s):L.down s≤L:=by
  intro x hx
  obtain ⟨_,hy,rfl⟩:=mem_down.mp hx
  exact L.rolls hs hy
lemma down_anti (L:T.Lat):Antitone L.down :=
  fun a _ h=>by simpa [down_down] using (L.down a).down_le (sub_nonneg.mpr h)
lemma down_mono (s):Monotone (fun L:T.Lat=>L.down s):=by
  intro L K h x hx
  obtain ⟨_,hy,rfl⟩:=mem_down.mp hx
  exact roll_mem_down.mpr (h hy)
@[simp] theorem idx_down (L K:T.Lat) (s) :
    (L.down s).idx (K.down s)=L.idx K:=by simp [idx]
lemma tail_down (s t):(T.tail s).down t=T.tail (s+t):=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  obtain ⟨x,rfl⟩:=(T.roll t).surjective x
  simp
lemma tail_zero:T.tail 0=0:=rfl
private lemma len0:len (0:T.Lat)=0:=by
  change (0:T.Lat).idx 0=0
  rw [idx_eq,sub_self]
private lemma tail_rate (a) : -len (T.tail a)=T.rank*a:=by
  let f:ℝ →+ ℝ:={
    toFun:=fun a => -len (T.tail a)
    map_zero':=by rw [tail_zero,len0,neg_zero]
    map_add':=fun x y=>by
      have e:=idx_down (T.tail x) (T.tail 0) y
      rw [tail_down,tail_down,zero_add,idx_eq,idx_eq,tail_zero,len0] at e
      linarith }
  have m:Monotone f:=fun _ _ h=>neg_le_neg (len_mono (show T.tail _≤T.tail _ from T.anti h))
  have e:f 1=T.rank:=by
    have k:T.tail 1≤T.tail 0:=T.anti zero_le_one
    have h:=idx_of_le k
    rw [idx_eq,(T.tailIso ..).vol_eq,tail_zero,len0,zero_sub] at h
    exact h
  change f a=_
  rw [linear_of_monotone f m a,e]
lemma len_down (L:T.Lat) (s) :
    len (L.down s)=len L - T.rank*s:=by
  have e:=idx_down L (T.tail 0) s
  rw [idx_eq,idx_eq,tail_down,zero_add,tail_zero,len0] at e
  linarith [tail_rate (T:=T) s]
lemma shift_def (L:T.Lat) (s):shift L s=L.down (-s):=rfl
@[simp] theorem rate_eq:rate T.Lat=T.rank:=rfl
instance:ShiftLat T.Lat where
  rate_nonneg:=T.rank_nonneg
  shift_zero L:=by simp [shift_def]
  shift_shift L s t:=by simp [shift_def,down_down,add_comm]
  len_zero:=by change (0:T.Lat).idx 0=0;rw [idx_eq,sub_self]
  len_shift L s:=by simp [shift_def,len_down]
  shift_mono _:=down_mono _
  monotone_shift L _ _ h:=L.down_anti (neg_le_neg h)
lemma anchor_def (s):anchor s=T.tail (-s):=by
  simpa using! tail_down (T:=T) 0 (-s)
lemma capped (L:T.Lat):Capped L:=by
  obtain ⟨a,ha⟩:=L.lower
  obtain ⟨b,hb⟩:=L.upper
  refine ⟨-a,-b,?_,?_⟩ <;> rw [anchor_def,neg_neg]
  · exact ha
  · exact hb
lemma vol_down (L:T.Lat) {s} (hs:0 ≤ s) :
    (L.window (L.down s)).vol=M.unit*(T.rank*s):=by
  rw [vol_window,gap,inf_eq_right.mpr (L.down_le hs),len_down,sub_sub_cancel]
end Lat
lemma tail_anti:Antitone T.tail:=fun _ _ h=>T.anti h
lemma vol_bar {a b} (h:a≤b) :
    (T.bar a b).vol=M.unit*(T.rank*(b-a)):=by
  simpa only [Lat.tail_down,add_sub_cancel,(T.tailIso a b).vol_eq]
    using (T.tail a).vol_down (sub_nonneg.mpr h)
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion}
structure Bars (M:H.Motion) where
  bar:ℝ→ℝ→H.Obj
  trim {a b c d} (ha:c≤a) (hb:d≤b):(OAI.NumberTheory.RFS.Stage.Obj.Hom (bar a b) (bar c d))
  trim_self {a b} (x:bar a b):trim le_rfl le_rfl x=x
  inj {a b c} (h:c≤a):Function.Injective (trim h (le_refl b))
  surj {a b d} (h:d≤b):Function.Surjective (trim (le_refl a) h)
  exact {a b c} (h:a≤b) (k:b≤c) :
    (trim h (le_refl c)).range=(trim (le_refl a) k).ker
  shift (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s):bar a b→bar c d
  semi_shift (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_zero {a b c d} (ha:c≤a+0) (hb:d≤b+0) (x:bar a b) :
    shift 0 ha hb x=trim (by simpa using ha) (by simpa using hb) x
  shift_shift (s t) {a b c d e f} (ha:c≤a+s) (hb:d≤b+s)
      (hc:e≤c+t) (hd:f≤d+t) (x:bar a b) :
    shift t hc hd (shift s ha hb x) =
      shift (s+t) (by linarith) (by linarith) x
structure Frame (T:Tower M) where
  lat:ℝ→T.Lat
  anti:Antitone lat
  down (a s):(lat a).down s=lat (a+s)
  pane (a b):(lat a).Pane (lat b)
  trim {a b c d} (ha:c≤a) (hb:d≤b):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((pane a b).obj) ((pane c d).obj))
  trim_q {a b c d} (ha:c≤a) (hb:d≤b) (x) :
    trim ha hb ((pane a b).q x)=(pane c d).q ⟨_,anti ha x.property⟩
  shift (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) :
    (pane a b).obj→(pane c d).obj
  semi_shift (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_q (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) (x) :
    shift s ha hb ((pane a b).q x)=(pane c d).q
      ⟨T.roll s x.val,anti ha (by
        rw [← down]
        exact Lat.roll_mem_down.mpr x.property)⟩
variable {T:Tower M}
variable {a b c d e f s t:ℝ}
namespace Bars
variable (B:Bars M)
lemma shift_congr (ha:c≤a+s) (hb:d≤b+s) (h:s=t) :
    B.shift s ha hb=B.shift t (h ▸ ha) (h ▸ hb):=by subst s;rfl
lemma trim_eq (ha:c≤a) (hb:d≤b) (x) :
    B.trim ha hb x=B.shift 0 (by simpa using ha) (by simpa using hb) x:=(B.shift_zero _ _ x).symm
lemma trim_shift (s) (ha:c≤a+s) (hb:d≤b+s)
    (hc:e≤c) (hd:f≤d) (x) :
    B.trim hc hd (B.shift s ha hb x)=B.shift s (hc.trans ha) (hd.trans hb) x:=by
  rw [trim_eq,shift_shift,B.shift_congr _ _ (add_zero _)]
lemma shift_trim (s) (ha:c≤a) (hb:d≤b)
    (hc:e≤c+s) (hd:f≤d+s) (x) :
    B.shift s hc hd (B.trim ha hb x)=B.shift s (by linarith) (by linarith) x:=by
  rw [trim_eq,shift_shift,B.shift_congr _ _ (zero_add _)]
lemma trim_trim (ha:c≤a) (hb:d≤b) (hc:e≤c) (hd:f≤d) (x) :
    B.trim hc hd (B.trim ha hb x)=B.trim (hc.trans ha) (hd.trans hb) x:=by
  rw [trim_eq,shift_trim,shift_zero]
lemma zero (h:b≤a) (x:B.bar a b):x=0:=by
  obtain ⟨x,rfl⟩:=B.surj h x
  have hx:x∈(B.trim le_rfl le_rfl).ker:=by
    rw [← B.exact le_rfl le_rfl,Obj.Hom.mem_range]
    exact ⟨x,B.trim_self x⟩
  rw [Obj.Hom.mem_ker,B.trim_self] at hx
  rw [hx,map_zero]
@[simp] theorem shift_add (s) (ha:c≤a+s) (hb:d≤b+s) (x y) :
    B.shift s ha hb (x+y)=B.shift s ha hb x+B.shift s ha hb y :=
  map_add (⟨_,Motion.as_src.mp (B.semi_shift s ha hb)⟩:(OAI.NumberTheory.RFS.Stage.Obj.Hom _ _)) x y
end Bars
namespace Frame
variable (F:Frame T)
lemma roll_mem (s) {x:T} (hx:x∈F.lat a):T.roll s x∈F.lat (a+s):=by
  rw [← F.down,Lat.roll_mem_down]
  exact hx
abbrev bars:Bars M where
  bar a b:=(F.pane a b).obj
  trim:=F.trim
  trim_self {a b} x:=by
    obtain ⟨x,rfl⟩:=(F.pane a b).surj x
    exact F.trim_q le_rfl le_rfl x
  inj {a b c} h:=by
    rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
    intro x
    obtain ⟨x,rfl⟩:=(F.pane a b).surj x
    rw [Obj.Hom.mem_ker,trim_q,Lat.Pane.ker,Cut.mem_bot,Lat.Pane.ker]
    exact fun h↦h
  surj {a b d} h x:=by
    obtain ⟨x,rfl⟩:=(F.pane a d).surj x
    exact ⟨_,F.trim_q le_rfl h x⟩
  exact {a b c} h k:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
    rw [Obj.Hom.mem_range,Obj.Hom.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩:=(F.pane b c).surj x
      rw [trim_q,trim_q,Lat.Pane.ker]
      exact x.property
    · obtain ⟨x,rfl⟩:=(F.pane a c).surj z
      rw [trim_q,Lat.Pane.ker]
      exact fun hx↦⟨_,F.trim_q h le_rfl ⟨_,hx⟩⟩
  shift:=F.shift
  semi_shift:=F.semi_shift
  shift_zero {a b c d} ha hb x:=by
    obtain ⟨x,rfl⟩:=(F.pane a b).surj x
    rw [F.shift_q,F.trim_q];simp only [roll_zero]
  shift_shift s t {a b c d e f} ha hb hc hd x:=by
    obtain ⟨x,rfl⟩:=(F.pane a b).surj x
    simp only [shift_q,roll_roll]
end Frame
abbrev frame (T:Tower M):T.Frame where
  lat:=T.tail
  anti:=T.tail_anti
  down:=Lat.tail_down
  pane:=T.tailPane
  trim:=T.trim
  trim_q ha hb x:=T.trim_see ha hb x
  shift s _ _ _ _ ha hb x:=T.trim ha hb (T.slide s _ _ x)
  semi_shift s _ _ _ _ ha hb:=(T.semi_slide s _ _).post (T.trim ha hb).isHom
  shift_q s _ _ _ _ ha hb x:=by
    change T.trim _ _ (T.slide _ _ _ (T.see _ _ x))=_
    erw [slide_see,trim_see]
    rfl
abbrev bars (T:Tower M):Bars M:=T.frame.bars
@[simp] theorem bars_shift_see (s) (ha:c≤a+s) (hb:d≤b+s) (x) :
    T.bars.shift s ha hb (T.see a b x) =
      T.see c d ⟨_,T.anti ha (T.roll_mem s x.property)⟩ :=
  T.frame.shift_q s ha hb x
namespace Lat
variable {L K P Q:T.Lat}
def shiftWin (s:ℝ) (ha:L.down s≤P) (hb:K.down s≤Q)
    (x:L.window K):P.window Q :=
  trim ha hb (L.rollWin K s x)
lemma semi_shiftWin (s) (ha:L.down s≤P) (hb:K.down s≤Q) :
    M.Semi s _ _ (shiftWin s ha hb) :=
  (L.semi_rollWin K s).post (trim ha hb).isHom
@[simp] theorem shiftWin_cls (s) (ha:L.down s≤P) (hb:K.down s≤Q) (x) :
    shiftWin s ha hb (L.cls K x)=P.cls Q ⟨_,ha (roll_mem_down.mpr x.property)⟩:=by
  rw [shiftWin,rollWin_cls,trim_cls]
lemma shiftWin_zero (ha:L.down 0≤P) (hb:K.down 0≤Q) (x) :
    shiftWin 0 ha hb x=trim (by simpa using ha) (by simpa using hb) x:=by
  obtain ⟨x,rfl⟩:=L.cls_surj K x
  simp
variable (L:T.Lat)
lemma down_down_le (h:c≤a+s):(L.down a).down s≤L.down c:=by
  rw [down_down];exact L.down_anti h
abbrev frame:Frame T where
  lat:=L.down
  anti:=L.down_anti
  down:=L.down_down
  pane a b:=(L.down a).pane (L.down b)
  trim ha hb:=trim (L.down_anti ha) (L.down_anti hb)
  trim_q _ _ x:=trim_cls _ _ x
  shift s _ _ _ _ ha hb:=shiftWin s (L.down_down_le ha) (L.down_down_le hb)
  semi_shift _ _ _ _ _ _ _:=semi_shiftWin _ _ _
  shift_q _ _ _ _ _ _ _ _:=shiftWin_cls _ _ _ _
abbrev bars:Bars M:=L.frame.bars
end OAI.NumberTheory.RFS.Tower.Lat
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {H:Stage} {M:H.Motion} {T:Tower M}
namespace Lat
@[simp] theorem idx_self (L:T.Lat):L.idx L=0:=by rw [idx_eq,sub_self]
lemma idx_add (L K N:T.Lat):L.idx K+K.idx N=L.idx N:=by
  simp only [idx_eq,sub_add_sub_cancel]
lemma idx_comm (L K:T.Lat):L.idx K = -K.idx L:=by rw [idx_eq,idx_eq,neg_sub]
end Lat
namespace Sub
variable (U:T.Sub)
def inclWin (L K:T.Lat) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom ((U.subLat L).window (U.subLat K)) (L.window K)) :=
  U.incl.win (fun _ h=>h) (fun _ h=>h)
@[simp] theorem inclWin_cls (L K) (x) :
    U.inclWin L K ((U.subLat L).cls (U.subLat K) x) =
      L.cls K ⟨U.incl x,x.property⟩ :=
  U.incl.win_cls _ _ x
lemma inclWin_injective (L K):Function.Injective (U.inclWin L K):=by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩:=(U.subLat L).cls_surj (U.subLat K) z
  rw [Obj.Hom.mem_ker,Obj.Cut.mem_bot,inclWin_cls,Lat.cls_eq_zero,Lat.cls_eq_zero];exact fun h=>h
lemma range_inclWin (L K):(U.inclWin L K).range=U.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_range,mem_cut]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩:=(U.subLat L).cls_surj (U.subLat K) z
    rw [inclWin_cls]
    exact ⟨_,x.val.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,U.inclWin_cls L K ⟨⟨x,hx⟩,x.property⟩⟩
lemma len_cut (L K) :
    len (U.cut L K)=((U.subLat L).window (U.subLat K)).vol:=by
  rw [← range_inclWin, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (U.inclWin_injective ..),len_top]
lemma idx_subLat (L K):(U.subLat L).idx (U.subLat K)=U.idx L K:=by
  rw [Lat.idx,idx,len_cut,len_cut]
lemma idx_add (L K N):U.idx L K+U.idx K N=U.idx L N:=by
  simp only [← idx_subLat,Lat.idx_add]
@[simp] theorem idx_self (L):U.idx L L=0:=by rw [← idx_subLat,Lat.idx_self]
lemma idx_comm (L K):U.idx L K = -U.idx K L:=by
  rw [← idx_subLat, ← idx_subLat,Lat.idx_comm]
lemma subLat_mono:Monotone U.subLat :=
  fun _ _ h _ hx=>h hx
lemma idx_of_le {L K} (h:K≤L):U.idx L K=len (U.cut L K)/M.unit:=by
  rw [← idx_subLat,Lat.idx_of_le (U.subLat_mono h),len_cut]
lemma idx_nonneg {L K} (h:K≤L):0≤U.idx L K:=by
  rw [idx_of_le U h]
  exact div_nonneg (Cut.len_nonneg _) M.pos.le
lemma idx_anti_right (N) {L K} (h:K≤L):U.idx N L≤U.idx N K:=by
  rw [← U.idx_add N L K]
  exact le_add_of_nonneg_right (U.idx_nonneg h)
lemma cut_mono {U V:T.Sub} (h:U≤V) (L K):U.cut L K≤V.cut L K:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  exact mem_cut.mpr ⟨x,h hx,rfl⟩
lemma idx_mono {U V:T.Sub} (h:U≤V) {L K} (hk:K≤L) :
    U.idx L K≤V.idx L K:=by
  rw [idx_of_le U hk,idx_of_le V hk]
  exact div_le_div_of_nonneg_right (len_mono (cut_mono h L K)) M.pos.le
lemma idx_le_gap (L K):U.idx L K≤gap L K:=by
  have h:=sub_le_self (len (U.cut L K)) (U.cut K L).len_nonneg
  rw [idx,div_le_iff₀ M.pos,mul_comm, ← Lat.vol_window]
  exact h.trans (U.cut L K).len_le_vol
lemma rank_nonneg:0≤U.rank:=U.sub.rank_nonneg
lemma subLat_down (L:T.Lat) (s):U.subLat (L.down s)=(U.subLat L).down s:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  obtain ⟨x,rfl⟩:=(U.sub.roll s).surjective x
  rw [mem_subLat,Hom.map_roll,Lat.roll_mem_down,Lat.roll_mem_down,mem_subLat]
lemma idx_down (L:T.Lat) (s):U.idx L (L.down s)=U.rank*s:=by
  rw [← idx_subLat,subLat_down,Lat.idx_eq,Lat.len_down,sub_sub_cancel,rank]
lemma len_cut_down (L:T.Lat) {s} (hs:0 ≤ s) :
    len (U.cut L (L.down s))=M.unit*(U.rank*s):=by
  rw [← U.idx_down L s,U.idx_of_le (L.down_le hs),mul_div_cancel₀ _ M.pos.ne']
lemma len_piece {a b} (hab:a≤b) :
    len (U.piece a b)=M.unit*(U.rank*(b-a)):=by
  rw [rank, ← vol_bar hab]
  exact (Cut.vol_sub _).symm
lemma rank_eq_idx (L:T.Lat):U.rank=U.idx L (L.down 1):=by rw [idx_down,mul_one]
lemma rank_mono:Monotone (rank (T:=T)):=by
  intro U V h
  rw [U.rank_eq_idx 0,V.rank_eq_idx 0]
  exact idx_mono h (Lat.down_le 0 zero_le_one)
lemma eq_of_rank [H.Strict] {U V:T.Sub} (h:U≤V) (hr:V.rank≤U.rank) :
    U=V:=by
  have e:U.rank=V.rank:=le_antisymm (rank_mono h) hr
  apply le_antisymm h
  intro x hx
  apply U.closed
  intro b
  obtain ⟨a,hxa⟩:=T.cover x
  have le:U.piece a (max a b)≤V.piece a (max a b):=by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=mem_piece.mp hz
    exact mem_piece.mpr ⟨y,h hy,rfl⟩
  have he:=eq_of_len_eq le (by rw [U.len_piece (le_max_left ..),
    V.len_piece (le_max_left ..),e])
  have hm:T.see a (max a b) ⟨x,hxa⟩∈U.piece a (max a b):=he.symm ▸
    mem_piece.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩:=mem_piece.mp hm
  exact ⟨y,hy,T.anti (le_max_right ..) ((T.see_eq_see ..).mp hy'.symm)⟩
@[simp] theorem cut_top (L K:T.Lat):(⊤ : T.Sub).cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  exact mem_cut.mpr ⟨x,trivial,rfl⟩
@[simp] theorem cut_bot (L K:T.Lat):(⊥ : T.Sub).cut L K = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  rw [Cut.mem_bot,Lat.cls_eq_zero,mem_bot.mp hx]
  exact K.zero_mem
@[simp] theorem idx_top (L K:T.Lat):(⊤ : T.Sub).idx L K=L.idx K:=by
  rw [idx,Lat.idx,cut_top,cut_top,len_top,len_top]
@[simp] theorem idx_bot (L K:T.Lat):(⊥ : T.Sub).idx L K=0:=by
  simp [idx]
@[simp] theorem rank_top:(⊤ : T.Sub).rank=T.rank:=by
  rw [rank_eq_idx _ 0,idx_top,Lat.idx_eq,Lat.len_down,mul_one,sub_sub_cancel]
@[simp] theorem rank_bot:(⊥ : T.Sub).rank=0:=by rw [rank_eq_idx _ 0,idx_bot]
lemma inclWin_cut {V} (h:V≤U) (L K) :
    (U.inclWin L K).map ((U.subSub V h).cut (U.subLat L) (U.subLat K))=V.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_map,mem_cut]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
    rw [inclWin_cls]
    exact ⟨⟨U.incl x,x.property⟩,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_, ?_,U.inclWin_cls L K ⟨⟨x,h hx⟩,x.property⟩⟩
    exact mem_cut.mpr ⟨⟨⟨x,h hx⟩,x.property⟩,hx,rfl⟩
lemma len_cut_subSub {V} (h:V≤U) (L K) :
    len ((U.subSub V h).cut (U.subLat L) (U.subLat K))=len (V.cut L K):=by
  rw [← U.inclWin_cut h,Obj.Hom.len_map_of_injective (U.inclWin_injective ..)]
lemma idx_subSub {V} (h:V≤U) (L K) :
    (U.subSub V h).idx (U.subLat L) (U.subLat K)=V.idx L K:=by
  rw [idx,idx,len_cut_subSub,len_cut_subSub]
lemma sends_proj (L):U.proj.Sends L (U.quotLat L) :=
  fun _ hx=>U.mem_quotLat.mpr ⟨_,hx,rfl⟩
def projWin (L K):=U.proj.win (U.sends_proj L) (U.sends_proj K)
@[simp] theorem projWin_cls (L K) (x) :
    U.projWin L K (L.cls K x) =
      (U.quotLat L).cls (U.quotLat K) ⟨U.proj x,U.sends_proj L x.property⟩ :=
  U.proj.win_cls _ _ x
lemma ker_projWin {L K} (h:K≤L):(U.projWin L K).ker=U.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_ker,mem_cut]
  constructor
  · obtain ⟨x,rfl⟩:=L.cls_surj K z
    rw [projWin_cls,Lat.cls_eq_zero]
    intro hx
    obtain ⟨y,hy,e⟩:=U.mem_quotLat.mp hx
    refine ⟨⟨x.val-y,L.sub_mem x.property (h hy)⟩,(U.qeq ..).mp e.symm, ?_⟩
    rw [Lat.cls_eq_cls]
    simpa using K.neg_mem hy
  · rintro ⟨x,hx,rfl⟩
    rw [projWin_cls,Lat.cls_eq_zero]
    change U.proj x∈_
    rw [(U.proj_eq_zero _).mpr hx]
    exact Lat.zero_mem _
lemma quotient_cut {V} (h:U≤V) (L K) :
    (U.quotSub V h).cut (U.quotLat L) (U.quotLat K)=(U.projWin L K).map (V.cut L K):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_map,mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hV,rfl⟩
    obtain ⟨y,hy,rfl⟩:=U.mem_quotLat.mp hx
    refine ⟨_, ?_,U.projWin_cls L K ⟨y,hy⟩⟩
    exact mem_cut.mpr ⟨_,U.proj_mem_quotSub.mp hV,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
    rw [projWin_cls]
    exact ⟨_,U.proj_mem_quotSub.mpr hx,rfl⟩
lemma len_cut_quotSub {V} (h:U≤V) {L K} (hk:K≤L) :
    len ((U.quotSub V h).cut (U.quotLat L) (U.quotLat K)) =
      len (V.cut L K) - len (U.cut L K):=by
  rw [quotient_cut,Obj.Hom.len_map,U.ker_projWin hk,gap_of_ge (cut_mono h ..)]
lemma quotLat_mono:Monotone U.quotLat :=
  fun _ _ h=>AddSubgroup.map_mono h
lemma quotLat_down (L:T.Lat) (s):U.quotLat (L.down s)=(U.quotLat L).down s:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  rw [U.mem_quotLat,Lat.mem_down]
  simp only [Lat.mem_down,U.mem_quotLat]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(U.proj.map_roll ..).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,U.proj.map_roll ..⟩
lemma idx_quotSub {V} (h:U≤V) (L K) :
    (U.quotSub V h).idx (U.quotLat L) (U.quotLat K)=V.idx L K - U.idx L K:=by
  have step {L K} (hk:K≤L) :
      (U.quotSub V h).idx (U.quotLat L) (U.quotLat K)=V.idx L K - U.idx L K:=by
    rw [idx_of_le _ (U.quotLat_mono hk),U.len_cut_quotSub h hk,
      V.idx_of_le hk,U.idx_of_le hk,sub_div]
  rw [← idx_add _ _ (U.quotLat (L⊓K)),step inf_le_left,idx_comm (U.quotSub ..),
    step inf_le_right,V.idx_comm K,U.idx_comm K,
    ← V.idx_add L (L⊓K) K, ← U.idx_add L (L⊓K) K]
  ring
lemma rank_quotSub {V} (h:U≤V) :
    (U.quotSub V h).rank=V.rank - U.rank:=by
  rw [V.rank_eq_idx 0,U.rank_eq_idx 0,rank_eq_idx _ (U.quotLat 0),
    ← quotLat_down,idx_quotSub]
@[simp] theorem quotSub_top:U.quotSub ⊤ le_top = ⊤ := by
  apply OAI.NumberTheory.RFS.Tower.Sub.ext;intro x;obtain ⟨x,rfl⟩:=U.proj_surjective x
  exact ⟨fun _=>mem_top _,fun _=>U.proj_mem_quotSub.mpr (mem_top _)⟩
lemma rank_quot:U.quot.rank=T.rank - U.rank:=by
  simpa using U.rank_quotSub le_top
end Sub
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter
namespace OAI.NumberTheory.RFS.Tower
open Stage Stage.Obj
variable {H:Stage} {M:H.Motion} {T:Tower M}
variable {L K R:T.Lat} {a b c d:ℝ}
namespace Lat
lemma ev_down_le (L K:T.Lat):∀ᶠ s in atTop,L.down s≤K:=by
  obtain ⟨a,ha⟩:∃ a,L≤T.tail a:=L.upper
  obtain ⟨b,hb⟩:∃ b,T.tail b≤K:=K.lower
  filter_upwards [eventually_ge_atTop (b-a)] with s hs
  refine (down_mono s ha).trans ?_
  beta_reduce
  rw [tail_down]
  exact (tail_anti (by linarith:b≤a+s)).trans hb
lemma ev_le_down (L K:T.Lat):∀ᶠ s in atBot,L≤K.down s:=by
  obtain ⟨a,h⟩:=(ev_down_le L K).exists
  filter_upwards [eventually_le_atBot (-a)] with s hs
  exact le_trans (by simpa [down_down] using down_mono (-a) h) (K.down_anti hs)
lemma ev_mem_down (L:T.Lat) (x:T):∀ᶠ s in atBot,x∈L.down s :=
  let ⟨a,h⟩:=T.cover x
  ((T.tail a).ev_le_down L).mono fun _ k=>k h
lemma sep_down (L:T.Lat) {x:T} (h:∀ b,x∈L.down b):x=0 :=
  T.sep x fun a=>let ⟨b,hb⟩:=(L.ev_down_le (T.tail a)).exists;hb (h b)
end Lat
structure Rigid (T:Tower M) where
  sg:AddSubgroup T
  adm:T.Adm (· ∈ sg)
  closed (x):(∀ a, ∃ y∈sg,x-y∈T.suf a)→x∈sg
def Sub.rigid (U:T.Sub):T.Rigid :=
  ⟨_,U.adm,U.closed⟩
def Lat.rigid (L:T.Lat):T.Rigid :=
  ⟨_,L.adm,fun x h=>by
    obtain ⟨a,ha⟩:=L.lower
    obtain ⟨y,hy,ex⟩:=h a
    simpa using L.sg.add_mem (ha ex) hy⟩
namespace Rigid
variable {U V:T.Rigid}
lemma sg_injective:Function.Injective (sg:T.Rigid→_):=by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl;rfl
def cut (U:T.Rigid) (L K:T.Lat):(L.window K).Cut :=
  (U.adm.isCut L K).cut
lemma mem_cut {z} :
    z∈U.cut L K ↔ ∃ x:L.sg,x.val∈U.sg∧L.cls K x=z := .rfl
lemma cls_mem (x:L.sg) (hx:x.val∈U.sg) :
    L.cls K x∈U.cut L K:=mem_cut.mpr ⟨_,hx,rfl⟩
lemma cut_mono (h:U.sg≤V.sg) (L K:T.Lat) :
    U.cut L K≤V.cut L K:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  exact cls_mem _ (h hx)
lemma mem_of_cuts (x:L.sg) (R:T.Lat)
    (h:∀ᶠ b in atTop,L.cls (R.down b) x∈U.cut L (R.down b)) :
    x.val∈U.sg:=by
  refine U.closed _ fun a => ?_
  obtain ⟨b,hb,k⟩:=(h.and (R.ev_down_le (T.tail a))).exists
  obtain ⟨y,hy,e⟩:=mem_cut.mp hb
  exact ⟨_,hy,k ((L.cls_eq_cls ..).mp e.symm)⟩
lemma le_of_cuts (R:T.Lat) (h:∀ a b,
    U.cut (R.down a) (R.down b)≤V.cut (R.down a) (R.down b)) :
    U.sg≤V.sg:=by
  intro x hx
  obtain ⟨a,ha⟩:=(R.ev_mem_down x).exists
  exact mem_of_cuts ⟨x,ha⟩ R (Eventually.of_forall fun b=>h a b (cls_mem _ hx))
lemma cut_right (U:T.Rigid) (h:K≤R) :
    (Lat.trim (le_refl L) h).map (U.cut L K)=U.cut L R:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩:=mem_cut.mp hw
    rw [Lat.trim_cls]
    exact cls_mem _ hx
  · intro hz
    obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
    exact ⟨_,cls_mem x hx,Lat.trim_cls ..⟩
lemma cut_left' (U:T.Rigid) (hle:K≤L∨L≤K) (h:L≤R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K)=U.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rcases hle with k|k
  · rw [Obj.Hom.mem_comap,Lat.trim_cls]
    constructor
    · intro hz
      obtain ⟨y,hy,e⟩:=mem_cut.mp hz
      have d:y.val - x.val∈K:=(R.cls_eq_cls ..).mp e
      have yl:y.val∈L:=by simpa using L.add_mem (k d) x.property
      exact mem_cut.mpr ⟨⟨_,yl⟩,hy,(L.cls_eq_cls ..).mpr d⟩
    · intro hz
      obtain ⟨y,hy,e⟩:=mem_cut.mp hz
      exact mem_cut.mpr ⟨⟨_,h y.property⟩,hy,(R.cls_eq_cls ..).mpr ((L.cls_eq_cls ..).mp e)⟩
  · rw [(L.cls_eq_zero ..).mpr (k x.property)]
    exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)
lemma cut_left (U:T.Rigid) (hle:K≤L) (h:L≤R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K)=U.cut L K :=
  U.cut_left' (.inl hle) h
end Rigid
lemma Lat.complete_of_small {K:ℕ→T.Lat} (h:Antitone K)
    (hs:∀ n,K n≤T.tail n) (x:ℕ→T)
    (hx:∀ n,x (n+1) - x n∈K n) :
    ∃ y, ∀ n,y - x n∈K n:=by
  obtain ⟨y,hy⟩:=T.complete x fun n=>hs n (hx n)
  refine ⟨y,fun n => ?_⟩
  have approx (m:ℕ) (hm:n ≤ m):x m - x n∈K n:=by
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ m hm ih=>simpa using (K n).add_mem (h hm (hx m)) ih
  obtain ⟨d,hd⟩:=(K n).lower
  let m:=max n ⌈d⌉₊
  have dm:d ≤ m:=(Nat.le_ceil d).trans (by exact_mod_cast le_max_right n ⌈d⌉₊)
  have i:y - x m∈K n:=hd (T.anti dm (hy m))
  simpa using (K n).add_mem i (approx m (le_max_left ..))
structure Profile (R:T.Lat) where
  C (a b:ℝ):((R.down a).window (R.down b)).Cut
  right (a:ℝ) {b d:ℝ} (h:d≤b) :
    (Lat.trim le_rfl (R.down_anti h)).map (C a b)=C a d
  left {a c:ℝ} (h:c≤a) (b:ℝ) :
    (Lat.trim (R.down_anti h) le_rfl).comap (C c b)=C a b
def Rigid.profile (U:T.Rigid) (R:T.Lat):Profile R where
  C _ _:=U.cut _ _
  right _ _ _ h:=U.cut_right (R.down_anti h)
  left {a _} h b:=U.cut_left' ((le_total a b).imp (fun h=>R.down_anti h) (fun h=>R.down_anti h)) (R.down_anti h)
namespace Profile
variable (P:Profile R)
def Good (x:T):Prop :=
  ∀ a (hx:x∈R.down a), ∀ b,(R.down a).cls (R.down b) ⟨x,hx⟩∈P.C a b
lemma agree (x:T) (ha:x∈R.down a) (hc:x∈R.down c) (b:ℝ) :
    (R.down a).cls (R.down b) ⟨x,ha⟩∈P.C a b ↔
    (R.down c).cls (R.down b) ⟨x,hc⟩∈P.C c b:=by
  rcases le_total a c with h|h <;> rw [← P.left h,Obj.Hom.mem_comap,Lat.trim_cls]
lemma good_of_one (x:T) (hx:x∈R.down a)
    (h:∀ b,(R.down a).cls (R.down b) ⟨x,hx⟩∈P.C a b):P.Good x :=
  fun _ k b=>(P.agree x hx k b).mp (h b)
def sg:AddSubgroup T:={
  carrier:=Set.ofPred P.Good
  zero_mem' a _ b:=show (R.down a).cls (R.down b) 0∈_ from by simp
  , add_mem':=by
    intro x y hx hy
    obtain ⟨a,ha,k⟩:=((R.ev_mem_down x).and (R.ev_mem_down y)).exists
    apply P.good_of_one _ ((R.down a).add_mem ha k)
    intro b
    change (R.down a).cls (R.down b) ((⟨x,ha⟩:(R.down a).sg)+⟨y,k⟩)∈_
    rw [map_add]
    exact Cut.add_mem _ (hx _ ha b) (hy _ k b)
  neg_mem':=by
    intro x hx
    obtain ⟨a,ha⟩:=(R.ev_mem_down x).exists
    apply P.good_of_one _ ((R.down a).neg_mem ha)
    intro b
    change (R.down a).cls (R.down b) (- (⟨x,ha⟩:(R.down a).sg))∈_
    rw [map_neg]
    exact Cut.neg_mem _ (hx _ ha b)
}
private lemma seq {X:ℕ→Type*} (r:∀ n,X n→X (n+1)→Prop)
    (h:∀ n x, ∃ y,r n x y) (x:X 0) :
    ∃ z:∀ n,X n,z 0=x ∧ ∀ n,r n (z n) (z (n+1)):=by
  choose f hf using h
  exact ⟨Nat.rec x f,rfl,fun _=>hf _ _⟩
lemma lift {z} (hz:z∈P.C a b) :
    ∃ x:(R.down a).sg,P.Good x∧(R.down a).cls (R.down b) x=z:=by
  obtain ⟨s,hsa,hsb,hsmall⟩:=((eventually_ge_atTop a).and
    ((eventually_ge_atTop b).and (R.ev_down_le (T.tail 0)))).exists
  let t (n:ℕ):=s+n
  let K (n:ℕ):=R.down (t n)
  have tm:Monotone t:=fun _ _ h=>add_le_add_right (by exact_mod_cast h) _
  have k (n):K n≤T.tail n:=by
    simpa [K,t,Lat.down_down,Lat.tail_down] using Lat.down_mono (n:ℝ) hsmall
  let L:=R.down a
  have link (n:ℕ) (d:ℝ) (h:d≤t n) {w} (hw:w∈P.C a d) :
      ∃ y:{ y:L.sg // L.cls (K n) y∈P.C a (t n) },L.cls (R.down d) y.val=w:=by
    rw [← P.right a h,Obj.Hom.mem_map] at hw
    obtain ⟨v,hv,rfl⟩:=hw
    obtain ⟨y,rfl⟩:=L.cls_surj _ v
    exact ⟨⟨y,hv⟩,(Lat.trim_cls le_rfl (R.down_anti h) y).symm⟩
  obtain ⟨x,hx⟩:=link 0 b (by simpa [t]) hz
  let X (n:ℕ):={ y:L.sg // L.cls (K n) y∈P.C a (t n) }
  obtain ⟨p,p0,step⟩:=seq (fun n (u:X n) (v:X (n+1)) =>
      L.cls (K n) v.val=L.cls (K n) u.val)
    (fun n u=>link (n+1) _ (tm n.le_succ) u.property) x
  obtain ⟨y,hy⟩:=Lat.complete_of_small (R.down_anti.comp_monotone tm) k
    (fun n=>(p n).val.val) (fun n=>(L.cls_eq_cls ..).mp (step n))
  have yl:y∈L:=by
    have h:=R.down_anti (show a≤t 0 by simpa [t]) (hy 0)
    simpa using L.add_mem h (p 0).val.property
  refine ⟨⟨_,yl⟩,P.good_of_one _ yl (fun d => ?_), ?_⟩
  · obtain ⟨n,hn⟩:=exists_nat_gt (d-s)
    have he:L.cls (K n) ⟨_,yl⟩∈P.C a (t n):=by
      rw [(L.cls_eq_cls _ _ (p n).val).mpr (hy n)]
      exact (p n).property
    rw [← P.right a (by dsimp [t];linarith:d≤t n),Obj.Hom.mem_map]
    exact ⟨_,he,Lat.trim_cls ..⟩
  · rw [← hx, ← p0]
    exact (L.cls_eq_cls ..).mpr (R.down_anti (show b≤t 0 by simpa [t]) (hy 0))
lemma adm:T.Adm P.Good:=by
  intro c d
  let L:=T.tail c
  let K:=T.tail d
  obtain ⟨a,ha⟩:=(L.ev_le_down R).exists
  obtain ⟨b,hb,hb'⟩:=((R.ev_down_le L).and (R.ev_down_le K)).exists
  let U:=(Lat.trim ha (le_refl (R.down b))).comap (P.C a b)
  let f:=T.tailIso c d
  let g:=f.hom.comp (Lat.trim (le_refl L) hb')
  have e (x:L.sg):g (L.cls (R.down b) x)=T.see c d x:=by
    rw [show g=_ from rfl,Obj.Hom.comp_apply,Lat.trim_cls]
    exact T.tailIso_cls _ _ x
  refine (g.map U).isCut.congr fun z => ?_
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,rfl⟩:=L.cls_surj _ v
    rw [show U=_ from rfl,Obj.Hom.mem_comap,Lat.trim_cls] at hv
    obtain ⟨y,hy,eq⟩:=P.lift hv
    have dxy:y.val - x.val∈R.down b:=((R.down a).cls_eq_cls ..).mp eq
    have yl:y.val∈L:=by simpa using L.add_mem (hb dxy) x.property
    rw [e]
    exact ⟨⟨_,yl⟩,hy,(T.see_eq_see ..).mpr (hb' dxy)⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_, ?_,e x⟩
    erw [show U=_ from rfl,Obj.Hom.mem_comap,Lat.trim_cls]
    exact hx _ _ _
def realize:T.Rigid where
  sg:=P.sg
  adm:=P.adm
  closed x h a ha b:=by
    obtain ⟨d,hd⟩:=(R.down a⊓R.down b).lower
    obtain ⟨y,hy,k⟩:=h d
    have yl:y∈R.down a:=by simpa using (R.down a).sub_mem ha (hd k).1
    rw [((R.down a).cls_eq_cls _ _ ⟨_,yl⟩).mpr (hd k).2]
    exact hy _ _ _
@[simp] theorem realize_cut (a b:ℝ) :
    P.realize.cut (R.down a) (R.down b)=P.C a b:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Rigid.mem_cut]
  exact ⟨by rintro ⟨x,hx,rfl⟩;exact hx _ _ _,P.lift⟩
end Profile
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC
open Stage Stage.Obj Tower
variable {V:Type} {H:V→Stage}
structure Skin (C:Stage) (motion:∀ v,(H v).Motion) where
  obj:C.Obj
  loc:∀ v,Tower (motion v)
  red (v):obj.Cut→(loc v).Sub
  red_mono (v):Monotone (red v)
structure Contour (C:Stage) (motion:∀ v,(H v).Motion) extends
    skin:Skin C motion where
  base (v):(loc v).Lat
variable {C:Stage} {motion:∀ v,(H v).Motion}
variable {ι:Type}
namespace Skin
variable (F:Skin C motion)
abbrev Bases:=∀ v,(F.loc v).Lat
abbrev subBases (R:∀ v,(F.loc v).Sub) (L:F.Bases) :
    ∀ v,(R v).sub.Lat:=fun v=>(R v).subLat (L v)
abbrev subWith (U:F.obj.Cut) (R:∀ v,(F.loc v).Sub) (h:∀ v,R v=F.red v U) :
    Skin C motion where
  obj:=U.sub
  loc v:=(R v).sub
  red v X:=(R v).subSub (F.red v (U.incl.map X))
    (by rw [h];exact F.red_mono v (by simpa using U.incl.map_mono (le_top (a:=X))))
  red_mono v _ _ hl _ hx:=F.red_mono v (U.incl.map_mono hl) hx
abbrev sub (U:F.obj.Cut):=F.subWith U _ (fun _=>rfl)
abbrev quot (U:F.obj.Cut):Skin C motion where
  obj:=U.quot
  loc v:=(F.red v U).quot
  red v X:=(F.red v U).quotSub (F.red v (U.proj.comap X))
    (F.red_mono v (by simpa using U.proj.comap_mono (bot_le (a:=X))))
  red_mono v _ _ hl :=
    AddSubgroup.map_mono (F.red_mono v (U.proj.comap_mono hl))
abbrev spanSub (D N:F.obj.Cut) (h:D≤N) (v):((F.quot D).loc v).Sub :=
  (F.red v D).quotSub (F.red v N) (F.red_mono v h)
lemma spanSub_eq (D N:F.obj.Cut) (h:D≤N) (v) :
    F.spanSub D N h v=(F.quot D).red v (D.proj.map N):=by
  simp only [quot,spanSub,Obj.Hom.comap_map,Cut.ker_proj]
  simp [h]
abbrev interval (D N:F.obj.Cut) (h:D≤N):Skin C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)
abbrev quotBases (U:F.obj.Cut) (L:F.Bases):(F.quot U).Bases :=
  fun v=>(F.red v U).quotLat (L v)
end Skin
namespace Contour
variable (F:Contour C motion)
abbrev reset (L:F.Bases):Contour C motion:=⟨F.skin,L⟩
abbrev subWith (U:F.obj.Cut) (R:∀ v,(F.loc v).Sub) (h:∀ v,R v=F.red v U) :
    Contour C motion :=
  ⟨F.skin.subWith U R h,F.subBases R F.base⟩
abbrev sub (U:F.obj.Cut):=F.subWith U _ (fun _=>rfl)
abbrev quot (U:F.obj.Cut):Contour C motion :=
  ⟨F.skin.quot U,F.quotBases U F.base⟩
abbrev interval (D N:F.obj.Cut) (h:D≤N):Contour C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)
abbrev bar (v) (d):=(F.base v).window ((F.base v).down d)
def trace (v) (d) (U:F.obj.Cut):(F.bar v d).Cut :=
  (F.red v U).cut _ _
structure Iso (G:Contour C motion) where
  cold:(OAI.NumberTheory.RFS.Stage.Obj.Iso F.obj G.obj)
  hot v:(OAI.NumberTheory.RFS.Tower.Iso (F.loc v) (G.loc v))
  red (v) (U) (x) :
    (hot v).hom x∈G.red v (cold.hom.map U)↔x∈F.red v U
  base (v) (x):(hot v).hom x∈G.base v↔x∈F.base v
end Contour
end OAI.NumberTheory.RFS.WC
end
noncomputable section
open Filter
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower.Bars
variable {H:Stage} {M:H.Motion}
section
structure Witness (B:Bars M) where
  α:Type 1
  [group:AddCommGroup α]
  suf:ℝ→AddSubgroup α
  run:ℝ→α →+ α
  anti:Antitone suf
  cover (x):∃ a,x∈suf a
  sep (x):(∀ a,x∈suf a)→x=0
  complete (x:ℕ→α):(∀ n:ℕ,x (n+1) - x n∈suf n) →
    ∃ y, ∀ n:ℕ,y - x n∈suf n
  run_zero (x):run 0 x=x
  run_add (s t x):run (s+t) x=run t (run s x)
  run_mem (s) {x a}:x∈suf a → run s x∈suf (a+s)
  see (a b):suf a →+ B.bar a b
  surj (a b):Function.Surjective (see a b)
  see_eq_zero {a b} (x):see a b x=0↔x.val∈suf b
  trim {a b c d} (ha:c≤a) (hb:d≤b) (x) :
    B.trim ha hb (see a b x)=see c d ⟨_,anti ha x.property⟩
  shift (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) (x) :
    B.shift s ha hb (see a b x)=see c d ⟨_,anti ha (run_mem s x.property)⟩
end
variable (B:Bars M) {a b c d e f s t:ℝ}
def trans (b:ℝ) (a c:ℝᵒᵈ) (h:a≤c) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom (B.bar a.ofDual b) (B.bar c.ofDual b)) :=
  B.trim h le_rfl
local instance (b:ℝ) :
    DirectedSystem (fun a:ℝᵒᵈ↦(B.bar a.ofDual b).α) (fun _ _ h↦B.trans b _ _ h) where
  map_self _ x:=B.trim_self x
  map_map _ _ _ _ _ x:=B.trim_trim _ _ _ _ x
def Cap (b:ℝ):=DirectLimit (fun a:ℝᵒᵈ↦(B.bar a.ofDual b).α) (B.trans b)
local instance (b:ℝ):AddCommGroup (B.Cap b):=by unfold Cap;infer_instance
def incl (a b:ℝ):B.bar a b →+ B.Cap b where
  toFun x := ⟦⟨a,x⟩⟧
  map_zero':=(DirectLimit.zero_def _).symm
  map_add' x y:=(DirectLimit.add_def
    (f:=B.trans b) (G:=fun a:ℝᵒᵈ↦B.bar a.ofDual b) a x y).symm
lemma rep:∀ z:B.Cap b, ∃ a x,B.incl a b x=z :=
  DirectLimit.induction _ (fun a x↦⟨a,x,rfl⟩)
lemma incl_inj:Function.Injective (B.incl a b):=by
  intro x y e
  obtain ⟨c,h,_,e⟩:=Quotient.exact e
  exact B.inj h e
lemma incl_trim (h:c≤a) (x) :
    B.incl c b (B.trim h le_rfl x)=B.incl a b x :=
  Quotient.sound ⟨c,le_rfl,h,B.trim_self _⟩
def send (s:ℝ) (hb:d≤b+s):B.Cap b →+ B.Cap d :=
  let g (a:ℝᵒᵈ):B.bar a.ofDual b →+ B.Cap d :=
    (B.incl _ _).comp {
      toFun:=B.shift s le_rfl hb
      map_zero':=by
        have h:=B.shift_add s (le_refl (a.ofDual+s)) hb 0 0
        simpa using h
      map_add':=B.shift_add _ _ _
    }
  have conn (a c:ℝᵒᵈ) (h:a≤c) (x) :
      g a x=g c (B.trans b a c h x):=by
    change B.incl _ _ (B.shift _ _ _ _) =
      B.incl _ _ (B.shift _ _ _ (B.trim _ _ x))
    have k:c.ofDual+s≤a.ofDual+s:=by gcongr;exact h
    erw [← B.incl_trim k,trim_shift,shift_trim]
  { toFun:=DirectLimit.lift (B.trans b) (fun i↦g i) conn
    map_zero':=DirectLimit.lift_zero g conn
    map_add':=DirectLimit.lift_add g conn }
lemma send_incl (s:ℝ) (ha:c≤a+s) (hb:d≤b+s) (x) :
    B.send s hb (B.incl a b x)=B.incl c d (B.shift s ha hb x):=by
  change B.incl _ _ (B.shift s le_rfl hb x)=_
  rw [← B.incl_trim ha,trim_shift]
lemma send_congr (hb:d≤b+s) (h:s=t) :
    B.send s hb=B.send t (h ▸ hb):=by subst t;rfl
lemma send_send (s t:ℝ) (hb:d≤b+s) (hd:f≤d+t) (z) :
    B.send t hd (B.send s hb z)=B.send (s+t) (by linarith) z:=by
  obtain ⟨a,x,rfl⟩:=B.rep z
  rw [B.send_incl s le_rfl,B.send_incl t le_rfl,shift_shift, ← send_incl]
def proj (h:d≤b):B.Cap b →+ B.Cap d :=
  B.send 0 (by simpa using h)
lemma proj_send (s:ℝ) (hb:d≤b+s) (hd:f≤d) (z) :
    B.proj hd (B.send s hb z)=B.send s (hd.trans hb) z:=by
  rw [proj,send_send,B.send_congr _ (add_zero _)]
lemma send_proj (s:ℝ) (hb:d≤b) (hd:f≤d+s) (z) :
    B.send s hd (B.proj hb z)=B.send s (by linarith) z:=by
  rw [proj,send_send,B.send_congr _ (zero_add _)]
lemma proj_proj (hb:d≤b) (hd:f≤d) (z) :
    B.proj hd (B.proj hb z)=B.proj (hd.trans hb) z :=
  B.proj_send _ _ _ _
lemma proj_incl (ha:c≤a) (hb:d≤b) (x) :
    B.proj hb (B.incl a b x)=B.incl c d (B.trim ha hb x):=by
  rw [proj,B.send_incl 0 (show c≤a+0 by simpa using ha),shift_zero]
lemma proj_self (z:B.Cap b):B.proj le_rfl z=z:=by
  obtain ⟨a,x,rfl⟩:=B.rep z
  rw [B.proj_incl le_rfl,trim_self]
lemma proj_surj (h:d≤b):Function.Surjective (B.proj h):=by
  intro z
  obtain ⟨a,x,rfl⟩:=B.rep z
  obtain ⟨y,rfl⟩:=B.surj h x
  exact ⟨_,B.proj_incl le_rfl h y⟩
lemma proj_zero (h:d≤b) (z) :
    B.proj h z=0 ↔ ∃ x,B.incl d b x=z:=by
  constructor
  · obtain ⟨a,x,rfl⟩:=B.rep z
    rcases le_total d a with k | k
    · exact fun _↦⟨_,B.incl_trim k x⟩
    · rw [B.proj_incl le_rfl, ← map_zero (B.incl a d),B.incl_inj.eq_iff,
        ← Obj.Hom.mem_ker, ← B.exact k h,Obj.Hom.mem_range]
      rintro ⟨y,rfl⟩
      exact ⟨y,(B.incl_trim k y).symm⟩
  · rintro ⟨x,rfl⟩
    rw [B.proj_incl le_rfl,B.zero le_rfl (B.trim le_rfl h x),map_zero]
def whole:AddSubgroup (∀ b,B.Cap b):={
  carrier:={x | ∀ ⦃b d⦄ (h:d≤b),B.proj h (x b)=x d}
  zero_mem':=fun _ _ _↦map_zero _
  , add_mem':=by intro x y hx hy b d h;simp [hx h,hy h]
  neg_mem':=by intro x hx b d h;simp [hx h]
}
def get (b):B.whole →+ B.Cap b where
  toFun x:=x.val b
  map_zero':=rfl
  map_add' _ _:=rfl
lemma proj_get (h:d≤b) (x):B.proj h (B.get b x)=B.get d x:=x.property h
lemma ext {x y:B.whole} (h:∀ b,B.get b x=B.get b y):x=y :=
  Subtype.ext (funext h)
lemma of_seq {r:ℕ→ℝ} (hr:Monotone r) (cof:∀ b, ∃ n,b≤r n)
    (z:∀ n,B.Cap (r n)) (step:∀ n,B.proj (hr (Nat.le_succ n)) (z (n+1))=z n) :
    ∃ x, ∀ n,B.get (r n) x=z n:=by
  have agree {i j} (h:i≤j) {b} (hb:b≤r i) :
      B.proj hb (z i)=B.proj (hb.trans (hr h)) (z j):=by
    induction j,h using Nat.le_induction with
    | base=>rfl
    | succ j h ih=>exact ih.trans (by rw [← step j,proj_proj])
  choose m hm using cof
  let x b:=B.proj (hm b) (z _)
  have ex {b} {i} (h:b≤r i):x b=B.proj h (z i):=by
    rcases le_total (m b) i with k | k
    · exact agree k (hm b)
    · exact (agree k h).symm
  have hx:x∈B.whole:=by
    intro b d h
    rw [ex (hm b),proj_proj,ex (h.trans (hm b))]
  exact ⟨⟨x,hx⟩,fun _↦(ex le_rfl).trans (B.proj_self _)⟩
lemma get_surj (b:ℝ):Function.Surjective (B.get b):=by
  intro v
  let r (n:ℕ):=b+n
  have hr:Monotone r:=by intro i j h;dsimp [r];gcongr
  have cof (a):∃ n,a≤r n:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (a-b)
    exact ⟨n,by dsimp [r];linarith⟩
  obtain ⟨w,hw⟩:=B.proj_surj (show b≤r 0 by simp [r]) v
  choose f hf using fun n z↦B.proj_surj (hr (Nat.le_succ n)) z
  let z:∀ n,B.Cap (r n):=Nat.rec w f
  obtain ⟨x,hx⟩:=B.of_seq hr cof z (fun n↦hf n (z n))
  refine ⟨x, ?_⟩
  rw [← hw,show w=z 0 from rfl, ← hx,proj_get]
def run (s:ℝ):B.whole →+ B.whole where
  toFun x:=⟨fun b↦B.send s (sub_add_cancel b s).ge (B.get (b-s) x),by
    intro b d h
    dsimp only
    rw [proj_send, ← B.proj_get (show d-s≤b-s by gcongr),send_proj]⟩
  map_zero':=Subtype.ext (funext fun b↦by simp)
  map_add' x y:=Subtype.ext (funext fun b↦by simp)
lemma send_get (s:ℝ) (h:d≤b+s) (x) :
    B.send s h (B.get b x)=B.get d (B.run s x):=by
  change _=B.send s _ (B.get (d-s) x)
  rw [← B.proj_get (show d-s≤b by linarith),send_proj]
def suf (a:ℝ):AddSubgroup B.whole:=(B.get a).ker
lemma mem_suf {x}:x∈B.suf a↔B.get a x=0 := .rfl
lemma anti:Antitone B.suf:=by
  intro a b h x hx
  rw [mem_suf, ← B.proj_get h,B.mem_suf.mp hx,map_zero]
lemma range_incl {x} (hx:x∈B.suf a):∃ z,B.incl a b z=B.get b x:=by
  rcases le_total a b with h | h
  · rw [← B.proj_zero h,proj_get]
    exact hx
  · exact ⟨0,by rw [map_zero,B.mem_suf.mp (B.anti h hx)]⟩
lemma see_ex (a b):∃ g:B.suf a →+ B.bar a b, ∀ x,B.incl a b (g x)=B.get b x:=by
  choose g hg using fun x:B.suf a↦B.range_incl (b:=b) x.property
  exact ⟨⟨⟨g,B.incl_inj (by simp [hg])⟩,fun _ _↦B.incl_inj (by simp [hg])⟩,hg⟩
lemma hasWitness:Nonempty B.Witness:=by
  choose see he using B.see_ex
  refine ⟨⟨B.whole,B.suf,B.run,B.anti, ?_, ?_, ?_, ?_, ?_, ?_,see, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨a,z,e⟩:=B.rep (B.get 0 x)
    refine ⟨min a 0, ?_⟩
    rw [mem_suf, ← B.proj_get (min_le_right a 0), ← e,proj_zero]
    exact ⟨_,B.incl_trim (min_le_left ..) z⟩
  · intro x hx
    exact B.ext (fun b↦by rw [map_zero];exact hx b)
  · intro x hx
    simp only [mem_suf,map_sub,sub_eq_zero] at hx ⊢
    apply B.of_seq (r:=fun n↦n) (fun _ _ h↦Nat.cast_le.mpr h)
      (fun b↦⟨_,Nat.le_ceil b⟩) (fun n↦B.get n (x n))
    intro n
    rw [proj_get,hx]
  · intro x
    apply B.ext
    intro b
    rw [← B.send_get 0 (add_zero b).ge]
    exact B.proj_self _
  · intro s t x
    apply B.ext
    intro b
    rw [← B.send_get t (sub_add_cancel b t).ge,
      ← B.send_get s (sub_add_cancel _ s).ge,send_send,send_get]
  · intro s x a hx
    rw [mem_suf, ← B.send_get s le_rfl,B.mem_suf.mp hx,map_zero]
  · intro a b z
    rcases le_total a b with h | h
    · obtain ⟨x,hx⟩:=B.get_surj b (B.incl a b z)
      have hy:x∈B.suf a:=by
        rw [mem_suf, ← B.proj_get h,hx,proj_zero]
        exact ⟨_,rfl⟩
      exact ⟨⟨x,hy⟩,B.incl_inj ((he ..).trans hx)⟩
    · exact ⟨0,by rw [map_zero,B.zero h z]⟩
  · intro a b x
    rw [← B.incl_inj.eq_iff,he,map_zero,mem_suf]
  · intro a b c d ha hb x
    apply B.incl_inj
    rw [← proj_incl,he,he,proj_get]
  · intro s a b c d ha hb x
    apply B.incl_inj
    rw [← send_incl,he,he,send_get]
section
def witness:B.Witness:=Classical.choice B.hasWitness
abbrev tower:Tower M where
  __:=B.witness
  bar:=B.bar
  trim_ex ha hb:=⟨_,B.witness.trim ha hb⟩
  slide_ex s _ _:=⟨_,B.semi_shift .., B.witness.shift s le_rfl le_rfl⟩
@[simp] theorem tower_trim (ha:c≤a) (hb:d≤b) :
    B.tower.trim ha hb=B.trim ha hb:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro x
  obtain ⟨x,rfl⟩:=B.tower.surj a b x
  exact (B.tower.trim_see ha hb x).trans (B.witness.trim ha hb x).symm
@[simp] theorem tower_shift (s:ℝ) (ha:c≤a+s) (hb:d≤b+s) :
    B.tower.bars.shift s ha hb=B.shift s ha hb:=by
  funext x
  obtain ⟨x,rfl⟩:=B.tower.surj a b x
  exact (B.tower.bars_shift_see s ha hb x).trans (B.witness.shift s ha hb x).symm
@[simp] theorem tower_slide (s a b:ℝ) :
    B.tower.slide s a b=B.shift s le_rfl le_rfl:=by
  funext x
  obtain ⟨x,rfl⟩:=B.tower.surj a b x
  exact (B.tower.slide_see s x).trans (B.witness.shift s le_rfl le_rfl x).symm
end
end OAI.NumberTheory.RFS.Tower.Bars
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Tower
variable {H:Stage} {M:H.Motion} {T:Tower M}
lemma Reads.adm_zero {X:H.Obj} {R} (h:T.Reads X R) :
    T.Adm (fun x↦R x 0):=fun a b ↦
  (Adm.top.project ((h.arg 0).and (Reads.see a b)) a).congr fun _ ↦
    ⟨fun ⟨x,_,hx,_,e⟩↦⟨x,hx,e⟩,
     fun ⟨x,hx,e⟩↦⟨x,trivial,hx,x.property,e⟩⟩
namespace Lat
variable {L K P Q:T.Lat}
def Stable (U:(L.window K).Cut):Prop :=
  ∀ ⦃s⦄ (hs:0 ≤ s), ∀ ⦃x⦄, x∈U→shiftWin s (L.down_le hs) (K.down_le hs) x∈U
lemma stable_cut (P L K:T.Lat):Stable (P.cut L K):=by
  intro s hs z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  rw [shiftWin_cls]
  exact mem_cut.mpr ⟨_,P.rolls hs hx,rfl⟩
lemma cut_mono (h:P≤Q) (L K):P.cut L K≤Q.cut L K:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  exact mem_cut.mpr ⟨_,h hx,rfl⟩
lemma cls_mem_cut_of_inf (h:L⊓K≤P) (x) :
    L.cls K x∈P.cut L K↔x.val∈P:=by
  rw [mem_cut]
  refine ⟨?_,fun hx↦⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have h':x.val - y.val∈P :=
    h ⟨L.sub_mem x.property y.property,(L.cls_eq_cls ..).mp e.symm⟩
  simpa using P.add_mem h' hy
lemma cls_mem_cut (h:K≤P) (x) :
    L.cls K x∈P.cut L K↔x.val∈P :=
  cls_mem_cut_of_inf (inf_le_right.trans h) _
lemma ker_trim (h:L≤P) (k:K≤Q):(trim h k).ker=Q.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [cls_mem_cut k,Obj.Hom.mem_ker,trim_cls,cls_eq_zero]
lemma range_trim (h:P≤L) (K):(trim h (le_refl K)).range=P.cut L K:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_range,mem_cut]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩:=P.cls_surj K y
    rw [trim_cls]
    exact ⟨_,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,trim_cls h le_rfl ⟨_,hx⟩⟩
@[simp] theorem inf_cut (L P K:T.Lat):(L⊓P).cut L K=P.cut L K:=by
  refine le_antisymm (cut_mono inf_le_right _ _) ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_cut.mp hz
  exact mem_cut.mpr ⟨_,⟨x.property,hx⟩,rfl⟩
lemma len_cut (P L K:T.Lat):len (P.cut L K)=M.unit*gap (L⊓P) K:=by
  rw [← inf_cut, ← range_trim inf_le_left, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (trim_inj _ _ inf_le_right),Obj.len_top,vol_window]
lemma len_cut_of_le (h:K≤P) (k:P≤L) :
    len (P.cut L K)=M.unit*(len P - len K):=by
  rw [len_cut,inf_eq_right.mpr k,gap,inf_eq_right.mpr h]
variable {U V:(L.window K).Cut}
lemma adm_cls_mem (U:(L.window K).Cut) :
    T.Adm (fun x↦∃ h,L.cls K ⟨x,h⟩∈U) :=
  ((L.reads_cls K).post U.proj).adm_zero.congr fun _ ↦
    ⟨by rintro ⟨_,⟨_,rfl⟩,e⟩;exact ⟨_,(U.proj_eq_zero _).mp e⟩,
     fun ⟨h,hx⟩↦⟨_,⟨h,rfl⟩,(U.proj_eq_zero _).mpr hx⟩⟩
namespace Stable
def pull (h:Stable U):T.Lat where
  sg:={
    carrier:={x | ∃ hx,L.cls K ⟨x,hx⟩∈U}
    zero_mem':=⟨L.zero_mem,by change L.cls K 0∈U;simp⟩,add_mem':=by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      refine ⟨L.add_mem hx hy, ?_⟩
      change L.cls K (⟨x,hx⟩+⟨y,hy⟩)∈U
      rw [map_add]
      exact U.sg.add_mem hx' hy'
    neg_mem':=by
      rintro x ⟨hx,hx'⟩
      refine ⟨L.neg_mem hx, ?_⟩
      change L.cls K (-⟨x,hx⟩)∈U
      rw [map_neg]
      exact U.sg.neg_mem hx'
  }
  adm:=adm_cls_mem U
  rolls:=by
    rintro s hs x ⟨hx,hx'⟩
    have g:=h hs hx'
    rw [shiftWin_cls] at g
    exact ⟨L.rolls hs hx,g⟩
  upper:=by
    obtain ⟨a,ha⟩:=L.upper
    exact ⟨a,fun _ ⟨hx,_⟩↦ha hx⟩
  lower:=by
    obtain ⟨a,ha⟩:=(L⊓K).lower
    refine ⟨a,fun x hx↦⟨(ha hx).1, ?_⟩⟩
    rw [(L.cls_eq_zero _ _).mpr (ha hx).2]
    exact U.sg.zero_mem
variable (h:Stable U)
lemma mem_pull {x}:x∈h.pull ↔ ∃ hx,L.cls K ⟨x,hx⟩∈U := .rfl
@[simp] theorem val_mem_pull (x:L.sg):x.val∈h.pull↔L.cls K x∈U :=
  ⟨fun ⟨_,hx⟩↦hx,fun hx↦⟨x.property,hx⟩⟩
lemma pull_le:h.pull≤L:=fun _ ⟨hx,_⟩↦hx
lemma inf_le_pull:L⊓K≤h.pull:=by
  rintro x ⟨hx,hx'⟩
  refine h.mem_pull.mpr ⟨hx, ?_⟩
  rw [(L.cls_eq_zero _ _).mpr hx']
  exact U.sg.zero_mem
lemma le_pull (k:K≤L):K≤h.pull :=
  (le_inf k le_rfl).trans h.inf_le_pull
@[simp] theorem cut_pull:h.pull.cut L K=U:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [cls_mem_cut_of_inf h.inf_le_pull,val_mem_pull]
lemma len_pull (k:K≤L):len h.pull=len K+len U/M.unit:=by
  rw [← congrArg len h.cut_pull,len_cut_of_le (h.le_pull k) h.pull_le,
    mul_div_cancel_left₀ _ M.pos.ne',add_sub_cancel]
end Stable
end OAI.NumberTheory.RFS.Tower.Lat
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower
variable {H:Stage} {M:H.Motion}
variable {T S R:Tower M} {L K:T.Lat} {A B:S.Lat} {P Q:R.Lat}
namespace Hom
variable {f g:(OAI.NumberTheory.RFS.Tower.Hom T S)}
open Classical in
def peek (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (L K:T.Lat) (A B:S.Lat):(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) (A.window B)) :=
  if h:f.Sends L A∧f.Sends K B then f.win h.1 h.2 else 0
lemma peek_eq (h:f.Sends L A) (k:f.Sends K B) :
    f.peek L K A B=f.win h k:=dite_eq_left ⟨h,k⟩
lemma peek_cls (h:f.Sends L A) (k:f.Sends K B) (x) :
    f.peek L K A B (L.cls K x)=A.cls B ⟨_,h x.property⟩:=by
  rw [peek_eq h k,win_cls]
lemma comp_peek {g:(OAI.NumberTheory.RFS.Tower.Hom S R)} (h:f.Sends L A) (k:f.Sends K B)
    (p:g.Sends A P) (q:g.Sends B Q) :
    (g.comp f).peek L K P Q=(g.peek A B P Q).comp (f.peek L K A B):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [Obj.Hom.comp_apply,peek_cls h k,peek_cls p q]
  exact peek_cls (f:=g.comp f) (L:=L) (K:=K) (A:=P) (B:=Q) (fun _ hx=>p (h hx)) (fun _ hx=>q (k hx)) _
lemma add_peek (h:f.Sends L A) (k:f.Sends K B)
    (p:g.Sends L A) (q:g.Sends K B) :
    (f+g).peek L K A B=f.peek L K A B+g.peek L K A B:=by
  have u:(f+g).Sends L A:=fun _ hx=>A.add_mem (h hx) (p hx)
  have v:(f+g).Sends K B:=fun _ hx=>B.add_mem (k hx) (q hx)
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [peek_cls u v,Obj.Hom.add_apply,peek_cls h k,peek_cls p q, ← map_add]
  rfl
end Hom
namespace Lat
variable {A B C D:T.Lat}
open Classical in
def peekShift (t:ℝ) (L K A B:T.Lat):L.window K→A.window B :=
  if h:L.down t≤A∧K.down t≤B then shiftWin t h.1 h.2 else 0
lemma semi_peekShift (t:ℝ) (L K A B:T.Lat) :
    M.Semi t _ _ (peekShift t L K A B):=by
  unfold peekShift
  split
  · exact semi_shiftWin ..
  · exact Motion.as_src.mpr (show IsHom _ _ _ from
      (0:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((M.twist _ _)) _)).isHom)
lemma peekShift_eq (t:ℝ) (h:L.down t≤A) (k:K.down t≤B) :
    peekShift t L K A B=shiftWin t h k:=dite_eq_left ⟨h,k⟩
abbrev peek (L K A B:T.Lat):(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) (A.window B)) :=
  T.id.peek L K A B
lemma peek_eq (h:L≤A) (k:K≤B) :
    peek L K A B=trim h k:=Hom.peek_eq (f:=T.id) h k
lemma peekShift_zero (h:L≤A) (k:K≤B) (x) :
    peekShift 0 L K A B x=peek L K A B x:=by
  rw [peekShift_eq 0 (by simpa using h) (by simpa using k),shiftWin_zero,peek_eq h k]
@[simp] theorem peek_id (L K:T.Lat):peek L K L K=(L.window K).id:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  rw [peek_eq le_rfl le_rfl,trim_cls,Obj.id_apply]
lemma peek_comp (h:L≤A) (k:K≤B) (p:A≤C) (q:B≤D) :
    (peek A B C D).comp (peek L K A B)=peek L K C D :=
  (Hom.comp_peek (f:=T.id) (g:=T.id) h k p q).symm
end Lat
namespace Hom
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)}
lemma peek_square {C D:T.Lat} {P Q:S.Lat}
    (h:f.Sends L A) (k:f.Sends K B)
    (p:f.Sends C P) (q:f.Sends D Q)
    (t:ℝ) (u:L.down t≤C) (v:K.down t≤D)
    (a:A.down t≤P) (b:B.down t≤Q) (x) :
    Lat.peekShift t A B P Q (f.peek L K A B x) =
      f.peek C D P Q (Lat.peekShift t L K C D x):=by
  obtain ⟨y,rfl⟩:=L.cls_surj K x
  rw [Lat.peekShift_eq t u v,Lat.peekShift_eq t a b,
    peek_cls h k,Lat.shiftWin_cls,Lat.shiftWin_cls,peek_cls p q]
  exact congrArg (P.cls Q) (Subtype.ext (f.map_roll _ _).symm)
lemma peek_square' {C D:T.Lat} {P Q:S.Lat}
    (h:f.Sends L A) (k:f.Sends K B)
    (p:f.Sends C P) (q:f.Sends D Q)
    (u:L≤C) (v:K≤D) (a:A≤P) (b:B≤Q) :
    (Lat.peek A B P Q).comp (f.peek L K A B) =
      (f.peek C D P Q).comp (Lat.peek L K C D):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
  rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply, ← Lat.peekShift_zero a b, ← Lat.peekShift_zero u v]
  exact peek_square h k p q _ (by simpa) (by simpa) (by simpa) (by simpa) _
end Hom
namespace Lat
variable {A B C D:T.Lat}
lemma shift_square {P Q:T.Lat} (h:L≤A) (k:K≤B)
    (p:C≤P) (q:D≤Q)
    (t:ℝ) (u:L.down t≤C) (v:K.down t≤D)
    (a:A.down t≤P) (b:B.down t≤Q) (x) :
    peekShift t A B P Q (peek L K A B x)=peek C D P Q (peekShift t L K C D x) :=
  Hom.peek_square (f:=T.id) h k p q t u v a b x
end Lat
end Tower
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Obj Filter
variable {H:Stage} {M:H.Motion} {T S R:Tower M}
namespace Hom
def restrict (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (V:S.Sub) (h:∀ x,f x∈V):(OAI.NumberTheory.RFS.Tower.Hom T V.sub) where
  toAdd:=f.toAdd.codRestrict V.sg h
  rolls s x:=Subtype.ext (f.map_roll s x)
  safe:=by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩:=hb
    have hr:g.range≤V.piece c d:=by
      intro y hy
      obtain ⟨x,rfl⟩:=Obj.Hom.mem_range.mp hy
      obtain ⟨x,rfl⟩:=T.surj a b x
      obtain ⟨_,he⟩:=hg x
      exact Sub.mem_piece.mpr ⟨_,h x,he.symm⟩
    refine ⟨g.restrict _ hr,fun x => ?_⟩
    obtain ⟨hx,he⟩:=hg x
    exact ⟨hx,Subtype.ext he⟩
@[simp] theorem incl_restrict (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (V:S.Sub) (h:∀ x,f x∈V) (x) :
    V.incl (f.restrict V h x)=f x:=rfl
def descend (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (U:T.Sub) (h:∀ x∈U,f x=0):(OAI.NumberTheory.RFS.Tower.Hom U.quot S) where
  toAdd:=QuotientAddGroup.lift U.sg f.toAdd (fun _ hx=>h _ hx)
  rolls s x:=by
    obtain ⟨x,rfl⟩:=U.proj_surjective x
    exact f.map_roll s x
  safe:=by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩:=hb
    have hk:U.piece a b≤g.ker:=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=Sub.mem_piece.mp hy
      obtain ⟨_,he⟩:=hg x
      rw [Obj.Hom.mem_ker,he,S.see_eq_zero]
      change f x∈_
      rw [h _ hx]
      exact (S.suf d).zero_mem
    refine ⟨g.descend _ hk,fun x => ?_⟩
    obtain ⟨x,rfl⟩:=U.qmap_surj x
    obtain ⟨hx,he⟩:=hg x
    refine ⟨hx, ?_⟩
    change g.descend _ hk (U.qsee a b (U.qmap a x))=_
    rw [U.qsee_qmap,Obj.Hom.descend_proj]
    exact he
@[simp] theorem descend_proj (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (U:T.Sub) (h:∀ x∈U,f x=0) (x) :
    f.descend U h (U.proj x)=f x:=rfl
variable (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (U:T.Sub) (V:S.Sub) (h:f.Carries U V)
include h
def subMap:(OAI.NumberTheory.RFS.Tower.Hom U.sub V.sub) :=
  (f.comp U.incl).restrict V fun x=>h x.property
@[simp] theorem incl_subMap (x):V.incl (f.subMap U V h x)=f (U.incl x):=rfl
def quotMap:(OAI.NumberTheory.RFS.Tower.Hom U.quot V.quot) :=
  (V.proj.comp f).descend U fun _ hx=>(V.proj_eq_zero _).mpr (h hx)
@[simp] theorem quotMap_proj (x):f.quotMap U V h (U.proj x)=V.proj (f x):=rfl
variable {f U V}
lemma Sends.subMap {L K} (hs:f.Sends L K) :
    (f.subMap U V h).Sends (U.subLat L) (V.subLat K):=fun _ hx=>hs hx
lemma Sends.quotMap {L K} (hs:f.Sends L K) :
    (f.quotMap U V h).Sends (U.quotLat L) (V.quotLat K):=by
  intro x hx
  obtain ⟨x,hx',rfl⟩:=U.mem_quotLat.mp hx
  exact V.mem_quotLat.mpr ⟨_,hs hx',rfl⟩
lemma Carries.subMap {U' V'} (hs:f.Carries U' V') (u:U'≤U) (v:V'≤V) :
    (f.subMap U V h).Carries (U.subSub U' u) (V.subSub V' v) :=
  fun _ hx=>hs hx
lemma Carries.quotMap {U' V'} (hs:f.Carries U' V') (u:U≤U') (v:V≤V') :
    (f.quotMap U V h).Carries (U.quotSub U' u) (V.quotSub V' v):=by
  intro x hx
  obtain ⟨x,rfl⟩:=U.proj_surjective x
  rw [quotMap_proj,Sub.proj_mem_quotSub]
  exact hs (U.proj_mem_quotSub.mp hx)
end Hom
namespace Sub
lemma quotSub_mono (U:T.Sub) {V W} (v:U≤V) (w:U≤W) (h:V≤W) :
    U.quotSub V v≤U.quotSub W w :=
  AddSubgroup.map_mono h
variable (D N:T.Sub) (h:D≤N)
abbrev interval:Tower M:=(D.quotSub N h).sub
def intervalLat (L:T.Lat):(D.interval N h).Lat :=
  (D.quotSub N h).subLat (D.quotLat L)
def intervalSub (U:T.Sub) (hd:D≤U) (hn:U≤N):(D.interval N h).Sub :=
  (D.quotSub N h).subSub (D.quotSub U hd) (D.quotSub_mono _ _ hn)
lemma intervalLat_mono:Monotone (D.intervalLat N h) :=
  (D.quotSub N h).subLat_mono.comp D.quotLat_mono
lemma intervalLat_down (L:T.Lat) (s) :
    D.intervalLat N h (L.down s)=(D.intervalLat N h L).down s:=by
  rw [intervalLat,quotLat_down,subLat_down];rfl
def cls:(OAI.NumberTheory.RFS.Tower.Hom N.sub (D.interval N h)) :=
  D.proj.subMap N (D.quotSub N h) (fun _ hx=>D.proj_mem_quotSub.mpr hx)
@[simp] theorem incl_cls (x) :
    (D.quotSub N h).incl (D.cls N h x)=D.proj (N.incl x):=rfl
@[simp] theorem cls_eq_zero (x):D.cls N h x=0↔N.incl x∈D:=by
  rw [Subtype.ext_iff];exact D.proj_eq_zero _
lemma cls_surjective:Function.Surjective (D.cls N h):=by
  intro y
  obtain ⟨x,hx⟩:=D.proj_surjective y.val
  have hxN:x∈N:=(D.proj_mem_quotSub (h:=h)).mp (hx.symm ▸ y.property)
  exact ⟨⟨x,hxN⟩,Subtype.ext hx⟩
@[simp] theorem cls_mem_intervalSub {U hd hn} (x) :
    D.cls N h x∈D.intervalSub N h U hd hn↔N.incl x∈U :=
  D.proj_mem_quotSub (h:=hd)
variable (U:T.Sub) (hd:D≤U) (hn:U≤N)
lemma idx_intervalSub (L K) :
    (D.intervalSub N h U hd hn).idx (D.intervalLat N h L) (D.intervalLat N h K) =
    U.idx L K - D.idx L K:=by
  rw [intervalSub,intervalLat,intervalLat,idx_subSub,idx_quotSub]
end Sub
namespace Hom
variable (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (D N:T.Sub) (h:D≤N) (E P:S.Sub) (k:E≤P)
  (hd:f.Carries D E) (hn:f.Carries N P)
def intervalMap:(OAI.NumberTheory.RFS.Tower.Hom (D.interval N h) (E.interval P k)) :=
  (f.quotMap _ _ hd).subMap _ _ (hd.quotMap hn h k)
@[simp] theorem intervalMap_cls (x) :
    f.intervalMap D N h E P k hd hn (D.cls N h x)=E.cls P k (f.subMap N P hn x):=rfl
variable {f D N E P}
lemma Sends.intervalMap {L K} (hs:f.Sends L K) :
    (f.intervalMap D N h E P k hd hn).Sends (D.intervalLat N h L) (E.intervalLat P k K) :=
  (hs.quotMap hd).subMap _
lemma Carries.intervalMap {U V} (hs:f.Carries U V) {hu:D≤U} {hu':U≤N}
    {hv:E≤V} {hv':V≤P} :
    (f.intervalMap D N h E P k hd hn).Carries (D.intervalSub N h U hu hu')
      (E.intervalSub P k V hv hv') :=
  (hd.quotMap hn h k).subMap (hd.quotMap hs hu hv) _ _
end Hom
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Obj Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {H:Stage} {M:H.Motion} {T S R:Tower M}
namespace Hom
lemma sends_tail (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (L:T.Lat):∃ b,f.Sends L (S.tail b):=by
  obtain ⟨a,ha⟩:=L.upper
  obtain ⟨b,hb⟩:=(f.safe a).exists
  obtain ⟨_,_,h⟩:=(hb b).exists
  exact ⟨b,fun x hx=>(h ⟨x,ha hx⟩).choose⟩
lemma sends_of_tail (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (K:S.Lat):∃ a,f.Sends (T.tail a) K:=by
  obtain ⟨b,hb⟩:=f.sends_tail (T.tail 0)
  obtain ⟨c,hc⟩:=K.lower
  have h:=hb.down (c-b)
  rw [Lat.tail_down,Lat.tail_down,add_sub_cancel] at h
  exact ⟨_,fun _ hx=>hc (h hx)⟩
end Hom
namespace Iso
variable (e:(OAI.NumberTheory.RFS.Tower.Iso T S))
lemma bijective:Function.Bijective e:=e.toEquiv.bijective
@[simp] theorem hom_apply (x):e.hom x=e x:=rfl
@[simp] theorem inv_apply (x):e.inv x=e.symm x:=rfl
@[simp] theorem refl_apply (x:T):refl T x=x:=rfl
@[simp] theorem trans_apply (f:(OAI.NumberTheory.RFS.Tower.Iso S R)) (x):e.trans f x=f (e x):=rfl
@[simp] theorem symm_symm:e.symm.symm=e:=rfl
@[simp] theorem map_roll (s x):e (T.roll s x)=S.roll s (e x):=e.hom.map_roll s x
lemma adm {P} (h:T.Adm P):S.Adm (fun x=>P (e.symm x)):=by
  intro a b
  obtain ⟨c,hc⟩:=e.inv.sends_tail (S.tail a)
  refine (h.project ((Reads.see a b).pre e.hom.safe) c).congr ?_
  intro y
  constructor
  · rintro ⟨x,hx,h',rfl⟩
    refine ⟨_,?_,rfl⟩
    change P (e.symm (e x))
    rwa [symm_apply_apply]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨e.symm x,hc x.property⟩,hx,?_⟩
    change ∃ h,S.see a b ⟨e (e.symm x),h⟩=_
    rw [apply_symm_apply]
    exact ⟨x.property,rfl⟩
def lat (L:T.Lat):S.Lat where
  sg:=L.sg.comap e.inv.toAdd
  adm:=e.adm L.adm
  lower:=e.inv.sends_of_tail L
  upper:=by
    obtain ⟨b,hb⟩:=e.hom.sends_tail L
    refine ⟨b,fun y hy => ?_⟩
    rw [← e.apply_symm_apply y]
    exact hb hy
  rolls:=by
    intro s hs y hy
    change e.symm (S.roll s y)∈L
    rw [map_roll]
    exact L.rolls hs hy
def sub (U:T.Sub):S.Sub where
  sg:=U.sg.comap e.inv.toAdd
  adm:=e.adm U.adm
  closed:=by
    intro x hx
    apply U.closed (e.symm x)
    intro a
    obtain ⟨b,hb⟩:=e.inv.sends_of_tail (T.tail a)
    obtain ⟨y,hy,hxy⟩:=hx b
    exact ⟨e.symm y,hy,by rw [← map_sub];exact hb hxy⟩
  rolls:=by
    intro s y hy
    change e.symm (S.roll s y)∈U
    rw [map_roll]
    exact U.rolls s hy
lemma mem_lat (L x):x∈e.lat L↔e.symm x∈L:=Iff.rfl
@[simp] theorem apply_mem_lat (L x):e x∈e.lat L↔x∈L:=by simp [mem_lat]
@[simp] theorem lat_refl (L:T.Lat):(refl T).lat L=L:=by apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro qx;rfl
@[simp] theorem lat_symm_lat (L):e.symm.lat (e.lat L)=L:=by apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro qx;simp [mem_lat]
@[simp] theorem lat_lat_symm (L):e.lat (e.symm.lat L)=L:=e.symm.lat_symm_lat _
lemma lat_mono:Monotone e.lat:=fun _ _ h _ hx=>h hx
lemma mem_sub (L x):x∈e.sub L↔e.symm x∈L:=Iff.rfl
@[simp] theorem apply_mem_sub (L x):e x∈e.sub L↔x∈L:=by simp [mem_sub]
@[simp] theorem sub_refl (L:T.Sub):(refl T).sub L=L:=by apply OAI.NumberTheory.RFS.Tower.Sub.ext;intro qx;rfl
@[simp] theorem sub_symm_sub (L):e.symm.sub (e.sub L)=L:=by apply OAI.NumberTheory.RFS.Tower.Sub.ext;intro qx;simp [mem_sub]
@[simp] theorem sub_sub_symm (L):e.sub (e.symm.sub L)=L:=e.symm.sub_symm_sub _
lemma sub_mono:Monotone e.sub:=fun _ _ h _ hx=>h hx
lemma lat_le {L K}:e.lat L≤K↔e.hom.Sends L K:=by
  constructor
  · exact fun h _ hx=>h ((e.apply_mem_lat ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩:=e.bijective.2 y
    rw [apply_mem_lat]
    exact fun hx=>h hx
lemma sub_le {U V}:e.sub U≤V↔e.hom.Carries U V:=by
  constructor
  · exact fun h _ hx=>h ((e.apply_mem_sub ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩:=e.bijective.2 y
    rw [apply_mem_sub]
    exact fun hx=>h hx
lemma lat_down (L:T.Lat) (s):e.lat (L.down s)=(e.lat L).down s:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  obtain ⟨x,rfl⟩:=(S.roll s).surjective x
  simp [mem_lat]
lemma sends (L):e.hom.Sends L (e.lat L):=e.lat_le.mp le_rfl
lemma carries (U):e.hom.Carries U (e.sub U):=e.sub_le.mp le_rfl
lemma sub_eq {U V} (h:e.hom.Carries U V) (k:e.inv.Carries V U):e.sub U=V :=
  le_antisymm (e.sub_le.mpr h) k
lemma lat_eq {L K} (h:e.hom.Sends L K) (k:e.inv.Sends K L):e.lat L=K :=
  le_antisymm (e.lat_le.mpr h) k
lemma cut_sub (U L K) :
    (e.sub U).cut (e.lat L) (e.lat K) =
      (e.hom.win (e.sends L) (e.sends K)).map (U.cut L K):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [Obj.Hom.mem_map,Sub.mem_cut]
  constructor
  · rintro ⟨⟨y,hy⟩,hyU,rfl⟩
    obtain ⟨x,rfl⟩:=e.bijective.2 y
    refine ⟨L.cls K ⟨x,(e.apply_mem_lat ..).mp hy⟩,
      Sub.mem_cut.mpr ⟨_,(e.apply_mem_sub U x).mp hyU,rfl⟩,?_⟩
    rw [Tower.Hom.win_cls];rfl
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩:=Sub.mem_cut.mp hz
    rw [Tower.Hom.win_cls]
    exact ⟨_,(e.apply_mem_sub U x).mpr hx,rfl⟩
lemma win_injective (L K) :
    Function.Injective (e.hom.win (e.sends L) (e.sends K)):=by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  simp
lemma len_cut_sub (U L K) :
    len ((e.sub U).cut (e.lat L) (e.lat K))=len (U.cut L K):=by
  rw [cut_sub,Obj.Hom.len_map_of_injective (e.win_injective L K)]
lemma idx_sub (U L K):(e.sub U).idx (e.lat L) (e.lat K)=U.idx L K:=by
  rw [Sub.idx,Sub.idx,len_cut_sub,len_cut_sub]
lemma rank_sub (U):(e.sub U).rank=U.rank:=by
  rw [U.rank_eq_idx 0,Sub.rank_eq_idx _ (e.lat 0), ← e.lat_down,idx_sub]
@[simp] theorem sub_top:e.sub ⊤ = ⊤ := by apply OAI.NumberTheory.RFS.Tower.Sub.ext;intro qx;rfl
lemma idx_lat (L K):(e.lat L).idx (e.lat K)=L.idx K:=by
  simpa using e.idx_sub ⊤ L K
include e in
lemma rank_eq:T.rank=S.rank:=by
  simpa using (e.rank_sub ⊤).symm
end Iso
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {H:Stage} {M:H.Motion} {T:Tower M}
namespace Sub
lemma adm_part (U:T.Sub) (L K:T.Lat) :
    T.Adm (· ∈ L.sg⊓U.sg⊔K.sg):=by
  have h:T.Adm (· ∈ L.sg⊓U.sg):=by
    rw [inf_comm]
    exact U.adm.inter L.adm L.lower.choose_spec
  obtain ⟨a,ha⟩:=(L.prod K).upper
  refine ((h.prod K.adm).image a (fun _ hp=>ha ⟨hp.1.1,hp.2⟩)
    (T.fst T+T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_,hp,e⟩=>⟨_,hp.1,_,hp.2,e⟩,
    fun ⟨y,h,_,k,e⟩=>⟨(y,_),⟨h,k⟩,e⟩⟩
def part (U:T.Sub) (L K:T.Lat):T.Lat where
  sg:=L.sg⊓U.sg⊔K.sg
  adm:=U.adm_part L K
  rolls:=by
    intro s h x k
    obtain ⟨_,hy,_,hz,rfl⟩:=AddSubgroup.mem_sup.mp k
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨L.rolls h hy.1,U.rolls s hy.2⟩,_,K.rolls h hz,rfl⟩
  lower:=let ⟨a,h⟩:=K.lower;⟨a,h.trans le_sup_right⟩
  upper:=let ⟨a,h,k⟩:=(L.upper_ev.and K.upper_ev).exists;
           ⟨a,sup_le (le_trans inf_le_left h) k⟩
variable {U V W:T.Sub} {L K:T.Lat}
@[simp] theorem sg_part (U:T.Sub) (L K) :
    (U.part L K).sg=L.sg⊓U.sg⊔K.sg:=rfl
lemma mem_part {x:T} :
    x∈U.part L K ↔ ∃ y,(y∈L∧y∈U) ∧ ∃ z∈K,y+z=x :=
  AddSubgroup.mem_sup
lemma mem_part_of_mem {x:T} (hl:x∈L) (hu:x∈U):x∈U.part L K :=
  mem_part.mpr ⟨_,⟨hl,hu⟩,_,K.zero_mem,add_zero _⟩
lemma le_part (U:T.Sub) (L K):K≤U.part L K :=
  Lat.sg_le_sg.mp le_sup_right
lemma part_le (U:T.Sub) (h:K≤L):U.part L K≤L :=
  Lat.sg_le_sg.mp (sup_le inf_le_left h)
lemma part_mono {L' K':T.Lat} (h:U≤V) (hl:L≤L') (hk:K≤K') :
    U.part L K≤V.part L' K' :=
  Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf hl h) hk)
lemma part_down (U:T.Sub) (L K:T.Lat) (s:ℝ) :
    U.part (L.down s) (K.down s)=(U.part L K).down s:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
  obtain ⟨x,rfl⟩:=(T.roll s).surjective x
  rw [Lat.roll_mem_down,mem_part,mem_part,(T.roll s).surjective.exists]
  simp_rw [(T.roll s).surjective.exists (p:=fun z=>z∈K.down s∧_)]
  simp [← map_add]
lemma subLat_part (hu:W≤U) (h:K≤L) :
    W.subLat (U.part L K)=W.subLat L :=
  le_antisymm (W.subLat_mono (U.part_le h))
    (fun x hl=>mem_part_of_mem hl (hu x.property))
lemma idx_part_zero (hu:W≤U) (h:K≤L):W.idx L (U.part L K)=0:=by
  rw [← idx_subLat,subLat_part hu h,Lat.idx_self]
lemma cut_part_top (hu:U≤V) (L K):V.cut (U.part L K) K = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨x,hx⟩,rfl⟩:=(U.part L K).cls_surj K x
  obtain ⟨y,⟨hl,hy⟩,z,hz,rfl⟩:=mem_part.mp hx
  refine mem_cut.mpr ⟨⟨y,mem_part_of_mem hl hy⟩,hu hy, ?_⟩
  rw [eq_comm,Lat.cls_eq_cls]
  simpa
lemma idx_part_gain (hu:U≤V) (h:K≤L) :
    V.idx (U.part L K) K=U.idx L K:=by
  rw [← U.idx_add L (U.part L K),idx_part_zero le_rfl h,zero_add,
    idx_of_le _ (le_part ..),idx_of_le _ (le_part ..),cut_part_top hu,cut_part_top le_rfl]
lemma idx_part (hu:U≤V) (h:K≤L) :
    V.idx L (U.part L K)=V.idx L K - U.idx L K:=by
  rw [← idx_part_gain hu h,eq_sub_iff_add_eq,idx_add]
lemma idx_part_le (hu:W≤U) (hv:W≤V) (h:K≤L) :
    V.idx L (U.part L K)≤V.idx L K - W.idx L K:=by
  rw [← idx_part hv h]
  exact V.idx_anti_right _ (part_mono hu le_rfl le_rfl)
def move (U:T.Sub) (d:ℝ) (L:T.Lat):T.Lat:=U.part L (L.down d)
variable {d:ℝ}
lemma mem_move {x:T} :
    x∈U.move d L ↔ ∃ y,(y∈L∧y∈U) ∧ ∃ z∈L.down d,y+z=x :=
  mem_part
lemma mem_move_of_mem {x:T} (hl:x∈L) (hu:x∈U):x∈U.move d L :=
  mem_part_of_mem hl hu
lemma down_le_move (U:T.Sub) (d) (L:T.Lat):L.down d≤U.move d L :=
  le_part ..
lemma move_le (U:T.Sub) (hd:0≤d) (L):U.move d L≤L :=
  part_le _ (L.down_le hd)
lemma move_mono (hu:U≤V) (d) (hl:L≤K):U.move d L≤V.move d K :=
  part_mono hu hl (Lat.down_mono d hl)
lemma move_down (U:T.Sub) (d) (L:T.Lat) (s) :
    U.move d (L.down s)=(U.move d L).down s:=by
  rw [move,move, ← part_down,Lat.down_down,Lat.down_down,add_comm]
lemma idx_move (hu:U≤V) (hd:0≤d) (L:T.Lat) :
    V.idx L (U.move d L)=(V.rank - U.rank)*d:=by
  rw [move,idx_part hu (L.down_le hd),idx_down,idx_down,sub_mul]
lemma idx_move_le (hu:W≤U) (hv:W≤V) (hd:0≤d) (L:T.Lat) :
    V.idx L (U.move d L)≤(V.rank - W.rank)*d:=by
  rw [← idx_move hv hd L]
  exact V.idx_anti_right _ (move_mono hu _ le_rfl)
end Sub
namespace Hom
variable {S:Tower M} {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {U:T.Sub} {V:S.Sub}
  {L K:T.Lat} {L' K':S.Lat}
lemma Carries.part (h:f.Carries U V) (hl:f.Sends L L') (hk:f.Sends K K') :
    f.Sends (U.part L K) (V.part L' K'):=by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩:=Sub.mem_part.mp hx
  exact Sub.mem_part.mpr ⟨_,⟨hl hy.1,h hy.2⟩,_,hk hz,(map_add f ..).symm⟩
lemma Carries.move (h:f.Carries U V) (d) (hl:f.Sends L L') :
    f.Sends (U.move d L) (V.move d L') :=
  h.part hl (hl.down d)
end Hom
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
structure Challenge (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) where
  X:T.Sub
  Y:S.Sub
  U:T.Sub
  V:S.Sub
  left:U≤X
  right:Y≤V
  stop:f.Carries U Y
  pass:f.Carries X V
  balance:X.rank+Y.rank=U.rank+V.rank
namespace Challenge
structure Endpt (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) where
  src:T.Lat
  dst:S.Lat
  sends:f.Sends src dst
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} (C:Challenge f) (a b:Endpt f)
namespace Endpt
instance:Preorder (Endpt f) := .lift (fun a=>(a.src,a.dst))
def down (t:ℝ):Endpt f:=⟨_,_,a.sends.down t⟩
def map:(OAI.NumberTheory.RFS.Stage.Obj.Hom (a.src.window b.src) (a.dst.window b.dst)) :=
  f.win a.sends b.sends
lemma map_le {U V} (h:f.Carries U V) :
    (a.map b).map (U.cut a.src b.src)≤V.cut a.dst b.dst:=by
  apply Obj.Hom.map_le.mpr
  intro _ hz
  obtain ⟨x,hx,rfl⟩:=Tower.Sub.mem_cut.mp hz
  rw [map,Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h hx,rfl⟩
lemma trim_map {a b a' b':Endpt f} (h:a≤a') (k:b≤b') :
    (Lat.trim h.2 k.2).comp (a.map b)=(a'.map b').comp (Lat.trim h.1 k.1):=by
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩:=a.src.cls_surj b.src z
  simp [map]
end Endpt
def stopCut :=
  C.X.cut a.src b.src⊓(a.map b).comap (C.Y.cut a.dst b.dst)
def passCut :=
  (a.map b).map (C.X.cut a.src b.src)⊔C.Y.cut a.dst b.dst
lemma le_stopCut:C.U.cut a.src b.src≤C.stopCut a b :=
  le_inf (Tower.Sub.cut_mono C.left ..)
    (((a.map b).gc _ _).mp (a.map_le b C.stop))
lemma passCut_le:C.passCut a b≤C.V.cut a.dst b.dst :=
  sup_le (a.map_le b C.pass) (Tower.Sub.cut_mono C.right ..)
def loss:ℝ :=
  len (C.V.cut a.dst b.dst) - len (C.passCut a b)
def excess:ℝ :=
  len (C.stopCut a b) - len (C.U.cut a.src b.src)
lemma loss_nonneg:0≤C.loss a b :=
  sub_nonneg.mpr (len_mono (C.passCut_le a b))
lemma loss_le {b b':Endpt f} (h:b≤b') :
    C.loss a b'≤C.loss a b:=by
  have e:(Lat.trim (le_refl a.dst) h.2).map (C.passCut a b)=C.passCut a b':=by
    rw [passCut,passCut,Obj.Hom.map_sup, ← Obj.Hom.comp_map,
      Endpt.trim_map (le_refl a) h,Obj.Hom.comp_map]
    exact congrArg₂ (· ⊔ ·) (congrArg _ (C.X.rigid.cut_right h.1)) (C.Y.rigid.cut_right h.2)
  have e':(Lat.trim (le_refl a.dst) h.2).map (C.V.cut a.dst b.dst) =
      C.V.cut a.dst b'.dst :=
    C.V.rigid.cut_right h.2
  rw [loss,loss, ← gap_of_ge (C.passCut_le _ _), ← gap_of_ge (C.passCut_le _ _),
    ← e, ← e']
  exact Obj.Hom.gap_map_le_map ..
lemma excess_le {a a' b:Endpt f} (k:b≤a) (h:a≤a') :
    C.excess a b≤C.excess a' b:=by
  have e:(Lat.trim h.1 (le_refl b.src)).comap (C.stopCut a' b)=C.stopCut a b:=by
    rw [stopCut,stopCut,Obj.Hom.comap_inf, ← Obj.Hom.comp_comap,
      ← Endpt.trim_map h (le_refl b),Obj.Hom.comp_comap]
    exact congrArg₂ (· ⊓ ·) (C.X.rigid.cut_left k.1 h.1)
      (congrArg _ (C.Y.rigid.cut_left k.2 h.2))
  have e':(Lat.trim h.1 (le_refl b.src)).comap (C.U.cut a'.src b.src) =
      C.U.cut a.src b.src :=
    C.U.rigid.cut_left k.1 h.1
  rw [excess,excess, ← gap_of_ge (C.le_stopCut _ _), ← gap_of_ge (C.le_stopCut _ _),
    ← e, ← e']
  exact Obj.Hom.gap_comap_le_comap ..
def charge:ℝ :=
  C.X.idx a.src b.src+C.Y.idx a.dst b.dst -
    C.U.idx a.src b.src - C.V.idx a.dst b.dst
lemma charge_add (c):C.charge a b+C.charge b c=C.charge a c:=by
  unfold charge
  rw [← C.X.idx_add a.src b.src c.src, ← C.Y.idx_add a.dst b.dst c.dst,
    ← C.U.idx_add a.src b.src c.src, ← C.V.idx_add a.dst b.dst c.dst]
  ring
lemma charge_down (d):C.charge a (a.down d)=0:=by
  simp only [charge,Endpt.down,Tower.Sub.idx_down]
  rw [← add_mul,C.balance]
  ring
lemma excess_eq (m:M.unit=1) {a b:Endpt f} (h:b≤a) :
    C.excess a b=C.loss a b+C.charge a b:=by
  obtain ⟨h₁,h₂⟩:b.src≤a.src∧b.dst≤a.dst:=h
  simp only [excess,loss,stopCut,passCut,charge,
    Tower.Sub.idx_of_le _ h₁,Tower.Sub.idx_of_le _ h₂,m,div_one]
  linarith [(a.map b).len_grade (C.X.cut a.src b.src) (C.Y.cut a.dst b.dst)]
end Challenge
end Tower
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {H:Stage} {u:ℝ} {hu:0<u} {T:Tower (H.trivialMotion u hu)}
structure BaseProfile (R:T.Lat) where
  C (d:ℝ):(R.window (R.down d)).Cut
  slope:ℝ
  len_C {d} (hd:0≤d):len (C d)=d*slope
  right {a b} (h:a≤b):(Lat.trim le_rfl (R.down_anti h)).map (C b)=C a
  suffix_mem {d s} (hd:0≤d) (hs:0 ≤ s) (x:R.sg)
      (hx:R.cls (R.down d) x∈C d) :
    R.cls (R.down (d+s)) ⟨T.roll s x,R.rolls hs x.property⟩∈C (d+s)
namespace BaseProfile
variable {R:T.Lat} (P:BaseProfile R) {a b c:ℝ}
private lemma shift_le (R:T.Lat) (a b:ℝ):(R.down (b-a)).down a≤R.down b:=by
  rw [Lat.down_down,sub_add_cancel]
private def shift (R:T.Lat) (a b:ℝ) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom (R.window (R.down (b-a))) ((R.down a).window (R.down b))) :=
  ⟨_,Lat.semi_shiftWin a (le_refl (R.down a)) (shift_le R a b)⟩
private lemma shift_inj:Function.Injective (shift R a b):=by
  unfold shift
  exact (Lat.trim_inj (le_refl (R.down a)) (shift_le R a b)
    (by rw [Lat.down_down,sub_add_cancel];exact inf_le_right)).comp
    (R.rollWin (R.down (b-a)) a).injective
private lemma shift_cls (x:R.sg) :
    shift R a b (R.cls (R.down (b-a)) x) =
      (R.down a).cls (R.down b) ⟨T.roll a x,Lat.roll_mem_down.mpr x.property⟩ :=
  Lat.shiftWin_cls a le_rfl (shift_le R a b) x
private def image (a b):=(shift R a b).map (P.C (b-a))
private lemma len_image (h:a≤b):len (P.image a b)=(b-a)*P.slope:=by
  rw [image,Obj.Hom.len_map_of_injective shift_inj,P.len_C (sub_nonneg.mpr h)]
private lemma roll_mem (x:R.sg) :
    (R.down a).cls (R.down b) ⟨T.roll a x,Lat.roll_mem_down.mpr x.property⟩∈P.image a b ↔
      R.cls (R.down (b-a)) x∈P.C (b-a):=by
  rw [← shift_cls,image,← Obj.Hom.mem_comap,Obj.Hom.comap_map_of_injective shift_inj]
private lemma right_image (a:ℝ) (h:c≤b) :
    (Lat.trim le_rfl (R.down_anti h)).map (P.image a b)=P.image a c:=by
  rw [image,image, ← P.right (sub_le_sub_right h a), ← Obj.Hom.comp_map, ← Obj.Hom.comp_map]
  congr 1
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩:=R.cls_surj _ z
  rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,shift_cls,Lat.trim_cls,Lat.trim_cls,shift_cls]
private lemma left_le (h:c≤a) (hab:a≤b) :
    P.image a b≤(Lat.trim (R.down_anti h) le_rfl).comap (P.image c b):=by
  intro z hz
  obtain ⟨y,hy,rfl⟩:=Obj.Hom.mem_map.mp hz
  obtain ⟨x,rfl⟩:=R.cls_surj _ y
  rw [Obj.Hom.mem_comap,shift_cls,Lat.trim_cls]
  have hs:=sub_nonneg.mpr h
  have e:=P.suffix_mem (sub_nonneg.mpr hab) hs x hy
  rw [show b-a+(a-c)=b-c by ring] at e
  have k:=(P.roll_mem (a:=c) (b:=b) ⟨T.roll (a-c) x,R.rolls hs x.property⟩).mpr e
  convert k using 1
  congr 2
  dsimp
  rw [roll_roll,sub_add_cancel]
variable [H.Full]
private lemma left_image (h:c≤a) (b) :
    (Lat.trim (R.down_anti h) le_rfl).comap (P.image c b)=P.image a b:=by
  rcases le_total b a with e|hab
  · apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
    obtain ⟨x,rfl⟩:=(R.down a).cls_surj _ z
    rw [(Lat.cls_eq_zero ..).mpr (R.down_anti e x.property)]
    exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)
  symm
  have le:=P.left_le h hab
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  let f:=Lat.trim (R.down_anti h) (le_refl (R.down b))
  let g:=Lat.trim (le_refl (R.down c)) (R.down_anti hab)
  have fg:f.range≤g.ker:=by
    intro z hz
    obtain ⟨y,rfl⟩:=Obj.Hom.mem_range.mp hz
    obtain ⟨x,rfl⟩:=(R.down a).cls_surj _ y
    unfold f g
    rw [Obj.Hom.mem_ker,Lat.trim_cls,Lat.trim_cls,Lat.cls_eq_zero]
    exact x.property
  rw [← Obj.Hom.len_map_of_injective (f:=f) (Lat.trim_inj _ _ inf_le_right) (f.comap _),
    Obj.Hom.map_comap,inf_comm]
  refine (len_mono (inf_le_inf_left _ fg)).trans ?_
  have e:=g.rank (P.image c b)
  unfold g at e
  rw [P.right_image _ hab,P.len_image h,P.len_image (h.trans hab)] at e
  rw [P.len_image hab]
  unfold g
  linarith
private def profile:Profile R where
  C:=P.image
  right a _ _ h:=P.right_image a h
  left:=P.left_image
private lemma good_roll (x:R.sg) (a) :
    P.profile.Good (T.roll a x) ↔ ∀ d,R.cls (R.down d) x∈P.C d:=by
  constructor
  · intro h d
    have k:=(P.roll_mem x).mp (h a (Lat.roll_mem_down.mpr x.property) (d+a))
    rwa [add_sub_cancel_right] at k
  · intro h
    exact Profile.good_of_one _ _ (Lat.roll_mem_down.mpr x.property) fun b =>
      (P.roll_mem x).mpr (h _)
private lemma good_stable (s:ℝ) {z} (h:P.profile.Good z) :
    P.profile.Good (T.roll s z):=by
  obtain ⟨a,ha⟩:=(R.ev_mem_down z).exists
  obtain ⟨x,rfl⟩:=(T.roll a).surjective z
  rw [roll_roll]
  let y:R.sg:=⟨x,Lat.roll_mem_down.mp ha⟩
  exact (P.good_roll y _).mpr ((P.good_roll y a).mp h)
lemma exists_sub:∃ U:T.Sub, ∀ d,U.cut R (R.down d)=P.C d:=by
  let G:=P.profile.realize
  let U:T.Sub:=⟨G.sg,G.adm,G.closed,fun s _ h=>P.good_stable s h⟩
  refine ⟨U,fun d => ?_⟩
  change G.cut _ _=_
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  obtain ⟨x,rfl⟩:=R.cls_surj _ z
  have e:=P.roll_mem (a:=0) (b:=d) x
  rw [show P.image 0 d=G.cut (R.down 0) (R.down d) from
    (P.profile.realize_cut ..).symm,sub_zero] at e
  have e':∀ (h:(x.val:T)∈R.down 0),(R.down 0).cls (R.down d) ⟨_,h⟩ ∈
      G.cut (R.down 0) (R.down d)↔R.cls (R.down d) x∈P.C d:=fun _=>by simpa using e
  rw [Lat.down_zero] at e'
  exact e' x.property
end BaseProfile
end OAI.NumberTheory.RFS.Tower
end
noncomputable section
open Filter
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
variable {a b c d:ℝ}
lemma Lat.Pane.q_eq {L K:T.Lat} (P:L.Pane K) (x y) :
    P.q x=P.q y↔x.val - y.val∈K:=by
  rw [← sub_eq_zero, ← map_sub,P.ker]
  rfl
namespace Frame
variable (F:T.Frame)
lemma ev_le (L:T.Lat):∀ᶠ a in atBot,L≤F.lat a:=by
  simpa only [down,zero_add] using L.ev_le_down (F.lat 0)
lemma ev_small (L:T.Lat):∀ᶠ a in atTop,F.lat a≤L:=by
  simpa only [down,zero_add] using (F.lat 0).ev_down_le L
lemma ev_mem (x:T):∀ᶠ a in atBot,x∈F.lat a:=by
  simpa only [down,zero_add] using (F.lat 0).ev_mem_down x
lemma sep {x:T} (h:∀ a,x∈F.lat a):x=0 :=
  (F.lat 0).sep_down (fun a↦by rw [down];exact h _)
lemma ext_of_mem {x y:T} (hx:x∈F.lat a) (hy:y∈F.lat a)
    (h:∀ b,(F.pane a b).q ⟨x,hx⟩=(F.pane a b).q ⟨y,hy⟩) :
    x=y :=
  sub_eq_zero.mp (F.sep fun b↦((F.pane a b).q_eq ..).mp (h b))
lemma reconstruct (z:∀ b,(F.pane a b).obj)
    (h:∀ {b d} (hb:d≤b),F.trim le_rfl hb (z b)=z d) :
    ∃ x, ∀ b,(F.pane a b).q x=z b:=by
  choose x hx using fun b↦(F.pane a b).surj (z b)
  have eq {b d} (hb:d≤b):(x b).val - (x d).val∈F.lat d:=by
    apply ((F.pane a d).q_eq (x b) (x d)).mp
    rw [hx d, ← h hb, ← hx b,trim_q]
  obtain ⟨s,hs⟩:=(F.ev_small (T.tail 0)).exists
  let t (n:ℕ):=s+n
  have mt:Monotone t:=fun _ _ h↦by dsimp [t];gcongr
  obtain ⟨y,hy⟩:=Lat.complete_of_small (F.anti.comp_monotone mt)
    (fun n↦by simpa [down,Lat.tail_down,t] using Lat.down_mono (n:ℝ) hs)
    (fun n↦(x (t n)).val)
    (fun n↦eq (mt n.le_succ))
  have close (b):y - (x b).val∈F.lat b:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (b - s)
    have bn:b≤t n:=by dsimp [t];linarith
    simpa using (F.lat b).add_mem (F.anti bn (hy n)) (eq bn)
  have ya:y∈F.lat a:=by
    simpa using (F.lat a).add_mem (close a) (x a).property
  refine ⟨⟨y,ya⟩,fun b ↦ ?_⟩
  rw [← hx b,Lat.Pane.q_eq]
  exact close b
lemma safe_of_panes (G:S.Frame) (f:T→S)
    (h:∀ a b, ∃ g:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((F.pane a b).obj) ((G.pane a b).obj)), ∀ x,
      ∃ hx,g ((F.pane a b).q x)=(G.pane a b).q ⟨f x.val,hx⟩) :
    Safe T S f:=by
  intro i
  obtain ⟨a,ha⟩:=(F.ev_le (T.tail i)).exists
  filter_upwards [(G.lat a).upper_ev] with j hj l
  obtain ⟨b,hb⟩:=(G.ev_small (S.tail l)).exists
  filter_upwards [(F.lat b).lower_ev] with k hk
  obtain ⟨u,hu⟩:=(T.tailPane i k).map_ex (F.pane a b) T.id ha hk
  obtain ⟨v,hv⟩:=(G.pane a b).map_ex (S.tailPane j l) S.id hj hb
  obtain ⟨g,hg⟩:=h a b
  refine ⟨v.comp (g.comp u),fun x ↦ ?_⟩
  obtain ⟨hx,e⟩:=hg ⟨T.id x.val,ha x.property⟩
  refine ⟨hj hx, ?_⟩
  change v (g (u ((T.tailPane i k).q x)))=_
  erw [hu,e,hv]
  rfl
lemma liftHom (G:S.Frame)
    (g:∀ a b,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((F.pane a b).obj) ((G.pane a b).obj)))
    (comm:∀ (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) (x),
      g c d (F.shift s ha hb x)=G.shift s ha hb (g a b x)) :
    ∃ f:(OAI.NumberTheory.RFS.Tower.Hom T S), ∃ h:∀ a,f.Sends (F.lat a) (G.lat a), ∀ a b x,
      g a b ((F.pane a b).q x)=(G.pane a b).q ⟨_,h a x.property⟩:=by
  have trim {a b c d} (ha:c≤a) (hb:d≤b) (x) :
      g c d (F.trim ha hb x)=G.trim ha hb (g a b x):=by
    change g c d (F.bars.trim ha hb x)=G.bars.trim ha hb _
    rw [Bars.trim_eq,G.bars.trim_eq]
    exact comm 0 _ _ x
  choose p hp using fun a x↦G.reconstruct (fun b↦g a b ((F.pane a b).q x))
    (by intro b d hb;rw [← trim,trim_q])
  have eq {a c} (h:c≤a) (x:(F.lat a).sg) :
      (p a x).val=(p c ⟨_,F.anti h x.property⟩).val:=by
    apply G.ext_of_mem (G.anti h (p a x).property) (p c _).property
    intro b
    change _=(G.pane c b).q (p c _)
    rw [← G.trim_q h le_rfl (p a x),hp,hp, ← trim,trim_q]
  choose depth hd using fun x↦(F.ev_mem x).exists
  let f (x:T):=(p (depth x) ⟨x,hd x⟩).val
  have rep (a) (x:(F.lat a).sg):f x.val=(p a x).val:=by
    rcases le_total a (depth x.val) with h | h
    · exact eq h _
    · exact (eq h x).symm
  have sends (a) {x} (hx:x∈F.lat a):f x∈G.lat a:=by
    have e:f x=_:=rep a ⟨x,hx⟩
    rw [e]
    exact (p a _).property
  have sq (a b) (x) :
      g a b ((F.pane a b).q x)=(G.pane a b).q ⟨_,sends a x.property⟩:=by
    rw [← hp]
    exact congrArg _ (Subtype.ext (rep a x).symm)
  have add (x y):f (x+y)=f x+f y:=by
    obtain ⟨a,hx,hy⟩:=((F.ev_mem x).and (F.ev_mem y)).exists
    apply G.ext_of_mem (sends a ((F.lat a).add_mem hx hy))
      ((G.lat a).add_mem (sends a hx) (sends a hy))
    intro b
    refine (sq a b (⟨x,hx⟩+⟨y,hy⟩)).symm.trans ?_
    rw [map_add,map_add,sq,sq, ← map_add]
    rfl
  have zero:f 0=0:=by simpa using add 0 0
  have roll (s x):f (T.roll s x)=S.roll s (f x):=by
    obtain ⟨a,hx⟩:=(F.ev_mem x).exists
    apply G.ext_of_mem (sends _ (F.roll_mem s hx)) (G.roll_mem s (sends _ hx))
    intro d
    have ha:=le_refl (a+s)
    have hb:=le_of_eq (sub_add_cancel d s).symm
    rw [← sq _ _ ⟨_,F.roll_mem s hx⟩, ← F.shift_q s ha hb ⟨_,hx⟩,comm,sq,shift_q]
  have safe:=F.safe_of_panes G f (fun a b↦⟨g a b,fun x↦⟨_,sq a b x⟩⟩)
  exact ⟨⟨⟨⟨f,zero⟩,add⟩,roll,safe⟩,fun a _ hx↦sends a hx,sq⟩
end Frame
lemma liftHom (T S:Tower M) (g:∀ a b,(OAI.NumberTheory.RFS.Stage.Obj.Hom (T.bar a b) (S.bar a b)))
    (comm:∀ (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) (x),
      g c d (T.bars.shift s ha hb x)=S.bars.shift s ha hb (g a b x)) :
    ∃ f:(OAI.NumberTheory.RFS.Tower.Hom T S), ∃ h:∀ a,f.Sends (T.tail a) (S.tail a), ∀ a b x,
      g a b (T.see a b x)=S.see a b ⟨_,h a x.property⟩ :=
  T.frame.liftHom S.frame g comm
namespace Lat
lemma liftHom (L:T.Lat) (K:S.Lat)
    (g:∀ a b,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((L.down a).window (L.down b)) ((K.down a).window (K.down b))))
    (comm:∀ (s) {a b c d} (ha:c≤a+s) (hb:d≤b+s) (x),
      g c d (shiftWin s (L.down_down_le ha) (L.down_down_le hb) x) =
        shiftWin s (K.down_down_le ha) (K.down_down_le hb) (g a b x)) :
    ∃ f:(OAI.NumberTheory.RFS.Tower.Hom T S), ∃ h:f.Sends L K, ∀ a b,
      f.win (h.down a) (h.down b)=g a b:=by
  obtain ⟨f,hf,sq⟩:=L.frame.liftHom K.frame g comm
  change ∀ a,f.Sends (L.down a) (K.down a) at hf
  have h:f.Sends L K:=by simpa using hf 0
  refine ⟨f,h,fun a b↦Obj.Hom.ext fun z ↦ ?_⟩
  obtain ⟨x,rfl⟩:=(L.down a).cls_surj (L.down b) z
  rw [Hom.win_cls]
  exact (sq a b x).symm
end OAI.NumberTheory.RFS.Tower.Lat
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {V:Type}
namespace WC
variable {C:Stage} {H:V→Stage} {motion:∀ v,(H v).Motion}
structure Ink (Label:Contour C motion→Type 2) (obj:C.Obj)
    (loc:∀ v,Tower (motion v)) (base:∀ v,(loc v).Lat) where
  red (v):obj.Cut→(loc v).Sub
  mono (v):Monotone (red v)
  label:Label ⟨⟨obj,loc,red,mono⟩,base⟩
end WC
open WC in
structure WC (wt:V→ℝ) where
  pos (v):0<wt v
  C:Stage
  H:V→Stage
  motion:∀ v,(H v).Motion
  unit (v):(motion v).unit=1
  cFull:C.Full
  cBounded:C.Bounded
  hFull (v):(H v).Full
  hBounded (v):(H v).Bounded
  Label:Contour C motion→Type 2
  d {F}:Label F→F.obj.Cut→WithBot ℝ
  prodLabel {F G}:Label F→Label G →
    Ink Label ((OAI.NumberTheory.RFS.Stage.Obj.prod F.obj G.obj)) (fun v=>(OAI.NumberTheory.RFS.Tower.prod (F.loc v) (G.loc v)))
      (fun v=>(F.base v).prod (G.base v))
  piLabel {ι:Type} [Finite ι] {F:ι → Contour C motion}:(∀ i,Label (F i)) →
    Ink Label (C.pi fun i=>(F i).obj) (fun v=>Tower.pi fun i=>(F i).loc v)
      (fun v=>Tower.Lat.pi fun i=>(F i).base v)
  subLabel {F} (a:Label F) (U):d a U ≠ ⊥ → Label (F.sub U)
  quotLabel {F} (a:Label F) (U):d a U ≠ ⊥ → Label (F.quot U)
namespace WC
instance rinst73999198:rankInstanceType (@cFull) := @cFull
instance rinst1d98a5c5:rankInstanceType (@cBounded) := @cBounded
instance rinst6a87ca2b:rankInstanceType (@hFull) := @hFull
instance rinst5899e3a0:rankInstanceType (@hBounded) := @hBounded
variable {wt:V→ℝ} (W:WC wt)
abbrev Face:=Contour W.C W.motion
structure Coat (F:W.Face) where
  origin:F.Bases
  near:∀ᶠ v in cofinite,F.base v=origin v
  label:W.Label (F.reset origin)
structure Bundle extends face:Contour W.C W.motion where
  coat:W.Coat face
variable {W}
abbrev Coat.bundle {F} (c:W.Coat F):W.Bundle:=⟨F,c⟩
def subWithLabel {F} (a:W.Label F) (U)
    (R:∀ v,(F.loc v).Sub) (h:∀ v,R v=F.red v U)
    (hg:W.d a U ≠ ⊥):W.Label (F.subWith U R h):=by
  obtain rfl:=funext h
  exact W.subLabel a U hg
namespace Bundle
variable (A B:W.Bundle)
def deg (U:A.obj.Cut):WithBot ℝ :=
  W.d A.coat.label U +
    ↑(∑ᶠ v,wt v*(A.red v U).idx (A.base v) (A.coat.origin v))
def Good (U:A.obj.Cut):Prop:=A.deg U ≠ ⊥
def price (U:A.obj.Cut):ℝ:=(A.deg U).unbotD 0
def mass:ℝ:=A.price ⊤
def Neutral (U:A.obj.Cut):Prop:=A.deg U=0
structure Semistable:Prop where
  top:A.Neutral ⊤
  le (U):A.deg U≤0
lemma good_iff (U):A.Good U↔W.d A.coat.label U ≠ ⊥ := by
  simp [Good,deg]
lemma Good.price {A:W.Bundle} {U} (h:A.Good U):A.deg U = ↑(A.price U):=by
  unfold Good at h
  unfold Bundle.price
  generalize A.deg U=x at *
  lift x to ℝ using h
  rfl
lemma price_eq {U} {r:ℝ} (h:A.deg U = ↑r):A.price U=r:=by
  rw [price,h]
  rfl
abbrev modify (L:A.Bases) (h:∀ᶠ v in cofinite,L v=A.base v):W.Bundle :=
  ⟨A.face.reset L,A.coat.origin,(h.and A.coat.near).mono (fun _ k=>k.1.trans k.2),A.coat.label⟩
abbrev prod:W.Bundle :=
  let z:=W.prodLabel A.coat.label B.coat.label
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v=>(A.base v).prod (B.base v)⟩,
   _,by
     filter_upwards [A.coat.near,B.coat.near] using fun _ h k=>congrArg₂ Tower.Lat.prod h k,
   z.label⟩
abbrev pi {ι:Type} [Finite ι] (A:ι→W.Bundle):W.Bundle :=
  let z:=W.piLabel (fun i=>(A i).coat.label)
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v=>Tower.Lat.pi fun i=>(A i).base v⟩,
   _,by
     filter_upwards [eventually_all.mpr fun i=>(A i).coat.near]
     exact fun _ h=>congrArg Tower.Lat.pi (funext h),
   z.label⟩
abbrev subWith (U:A.obj.Cut) (R:∀ v,(A.loc v).Sub)
    (h:∀ v,R v=A.red v U) (hg:A.Good U):W.Bundle :=
  ⟨A.face.subWith U R h,
   _,A.coat.near.mono (fun v=>congrArg (R v).subLat),
   subWithLabel A.coat.label U R h ((A.good_iff U).mp hg)⟩
abbrev sub (U:A.obj.Cut) (hg:A.Good U):W.Bundle :=
  A.subWith U _ (fun _=>rfl) hg
abbrev quot (U:A.obj.Cut) (hg:A.Good U):W.Bundle :=
  ⟨A.face.quot U,_,A.coat.near.mono (fun v=>congrArg (A.red v U).quotLat),
   W.quotLabel A.coat.label U ((A.good_iff U).mp hg)⟩
@[simp] theorem good_modify {L h} {U:A.obj.Cut} :
    (A.modify L h).Good U↔A.Good U:=by
  rw [good_iff,good_iff]
def Fee (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)) (k:ℝ):Prop :=
  A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k
abbrev Integral (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)):Prop:=A.Fee B f 0
def Rational (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)):Prop:=∃ k,A.Fee B f k
def Sync (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)) (v) (g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))):Prop :=
  ∀ x y,(x,y)∈(A.prod B).red v f.graph↔g x=y
structure Spec (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)) (v) (g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))):Prop where
  sync:A.Sync B f v g
  sends:g.Sends (A.base v) (B.base v)
def hot (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)) (v):(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v)):=by
  classical
  exact if h:∃ g,A.Sync B f v g then h.choose else 0
variable {A B} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {v:V} {g g':(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
lemma Sync.unique (h:A.Sync B f v g) (k:A.Sync B f v g'):g=g' :=
  Tower.Hom.ext fun _=>(h _ _).mp ((k _ _).mpr rfl)
lemma Sync.hot (h:A.Sync B f v g):A.hot B f v=g:=by
  have e:∃ g,A.Sync B f v g:=⟨_,h⟩
  rw [Bundle.hot,dite_eq_left e]
  exact e.choose_spec.unique h
lemma Spec.unique (h:A.Spec B f v g) (k:A.Spec B f v g'):g=g' :=
  h.sync.unique k.sync
lemma Spec.hot (h:A.Spec B f v g):A.hot B f v=g :=
  h.sync.hot
variable (A B)
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
abbrev TowerFam (M:∀ i,(C i).Motion):=∀ i,Tower (M i)
namespace TowerFam
abbrev Subs (X:TowerFam M):=∀ i,(X i).Sub
abbrev Lats (X:TowerFam M):=∀ i,(X i).Lat
abbrev Arrow (X Y:TowerFam M):=∀ i,(OAI.NumberTheory.RFS.Tower.Hom (X i) (Y i))
variable {X Y:TowerFam M}
namespace Lats
abbrev down (L:X.Lats) (t:ℝ):X.Lats:=fun i=>(L i).down t
abbrev window (L K:X.Lats):ObFam C:=fun i=>(L i).window (K i)
def Near (s:ScoreScale I) (L K:X.Lats):Prop :=
  (∃ a, ∀ᶠ i in s.filter,L i≤(K i).down a) ∧
    (∃ b, ∀ᶠ i in s.filter,(K i).down b≤L i)
abbrev peek (L K A B:X.Lats):(L.window K).Arrow (A.window B) :=
  fun _=>Lat.peek _ _ _ _
end Lats
namespace Arrow
abbrev peek (f:X.Arrow Y) (L K:X.Lats) (A B:Y.Lats):(L.window K).Arrow (A.window B) :=
  fun i=>(f i).peek _ _ _ _
end Arrow
end TowerFam
abbrev ScoreScale.FitsTower (s:ScoreScale I) (X:TowerFam M) :=
  s.Bound fun i=>(M i).unit*(X i).rank
namespace StagePortal.Swing
def Resonant (S:P.Swing M N) {X:TowerFam M} {x:Tower N}
    {L K A B:X.Lats} {L' K' A' B':x.Lat}
    (l:P.Link (L.window K) (L'.window K'))
    (m:P.Link (A.window B) (A'.window B')) (t:ℝ):Prop :=
  ∀ z,S.mapSemi l m t (fun _=>Lat.peekShift t _ _ _ _) (fun _=>Lat.semi_peekShift ..) z
    = Lat.peekShift t _ _ _ _ z
structure TLink (S:P.Swing M N) (X:TowerFam M) (x:Tower N) where
  root:X.Lats
  Join:X.Lats→x.Lat→Prop
  domain (L):(∃ L',Join L L')↔L.Near s root
  mono {L L' A A'}:Join L L'→Join A A' →
    (∀ᶠ i in s.filter,L i≤A i)→L'≤A'
  slide {L L'}:Join L L' → ∀ t,Join (L.down t) (L'.down t)
  sub:X.Subs→x.Sub
  window {L L' K K'}:Join L L'→Join K K' →
    P.Link (L.window K) (L'.window K')
  window_cut_lat {L L' K K' A A'} (h:Join L L') (k:Join K K') (ha:Join A A') :
    (window h k).cut (fun i=>(A i).cut _ _)=A'.cut _ _
  window_cut_sub {L L' K K'} (h:Join L L') (k:Join K K') (U:X.Subs) :
    (window h k).cut (fun i=>(U i).cut _ _)=(sub U).cut _ _
  resonant {L L' K K' A A' B B'} (h:Join L L') (k:Join K K')
    (ha:Join A A') (hb:Join B B') (t:ℝ)
    (p:∀ᶠ i in s.filter,(L i).down t≤A i)
    (q:∀ᶠ i in s.filter,(K i).down t≤B i) :
    S.Resonant (window h k) (window ha hb) t
namespace TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
def Bound (l:S.TLink X x) (L:X.Lats):Prop:=L.Near s l.root
open Classical in
def lat (l:S.TLink X x) (L:X.Lats):x.Lat :=
  if h:l.Bound L then ((l.domain L).mpr h).choose else 0
def Bounded (l:S.TLink X x) (m:S.TLink Y y) (f:X.Arrow Y):Prop :=
  ∃ t, ∀ᶠ i in s.filter,(f i).Sends (l.root i) ((m.root i).down t)
structure Maps (l:S.TLink X x) (m:S.TLink Y y)
    (f:X.Arrow Y) (f':(OAI.NumberTheory.RFS.Tower.Hom x y)):Prop where
  bounded:l.Bounded m f
  sends {L L' A A'} (h:l.Join L L') (ha:m.Join A A')
    (p:∀ᶠ i in s.filter,(f i).Sends (L i) (A i)) :
    f'.Sends L' A'
  peek {L L' K K' A A' B B'} (h:l.Join L L') (k:l.Join K K')
    (ha:m.Join A A') (hb:m.Join B B')
    (p:∀ᶠ i in s.filter,(f i).Sends (L i) (A i))
    (q:∀ᶠ i in s.filter,(f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (f.peek L K A B)=f'.peek L' K' A' B'
def map (l:S.TLink X x) (m:S.TLink Y y) (f:X.Arrow Y):(OAI.NumberTheory.RFS.Tower.Hom x y) :=
  Classical.epsilon (l.Maps m f)
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Kite
open Filter Analytic
variable (k:Kite) {D u v:ℝ}
def lag (K:Type) [Field K] [NumberField K] (D:ℝ) :=
  (3*D+rdLog K+20)*log (3*k.base.L/k.r)
lemma lag_pos (d:1≤D):1≤k.lag K D:=by
  unfold lag
  (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);apply one_le_mul_of_one_le_of_one_le (by linarith [rdLog_nonneg K]);(apply Real.le_log_iff_exp_le (by positivity) |>.mpr;apply Real.exp_one_lt_three.le.trans;rw [le_div_iff₀ r];linarith))
lemma affordable (d:1≤D):12*log (3/k.base.p)≤k.lag K D:=by
  have i:log (3/k.base.p)≤log (3*k.base.L/k.r):=by (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);have p:=(Protocols.price k.base).1;apply Real.log_le_log (by positivity);rw [div_le_div_iff₀ p r];linarith [mul_le_mul_of_nonneg_right l p.le])
  have j:0≤log (3*k.base.L/k.r):=by (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);apply Real.log_nonneg;rw [le_div_iff₀ r];linarith)
  unfold lag;linarith [mul_nonneg (rdLog_nonneg K) j,mul_nonneg (zero_le_one.trans d) j]
lemma widening (lo:0≤u) (mid:u<v) (hi:v≤2) :
    Gap (k.wing u) (k.wing v) (k.r*(v-u)):=by
  obtain ⟨l,r⟩:=k.gap lo mid.le hi
  exact ⟨rfl,rfl,rfl,by exact mul_pos (spread k).1 (sub_pos.mpr mid),by (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);linarith [mul_le_mul_of_nonneg_left (show v-u≤2 by linarith) r.le]),l.le,r.le,
    by linarith [(k.increase lo mid.le hi).2]⟩
lemma budget (d:1≤D) (lo:0≤u) (mid:u<v) (hi:v≤2) :
    delay (k.wing u) D (k.r*(v-u))+rdLog K+20≤k.lag K D*log (8/(v-u)):=by
  rw [delay,k.L,lag]
  have a:1≤log (8/(v-u)):=by (have r:=sub_pos.mpr mid;(apply Real.le_log_iff_exp_le (by positivity) |>.mpr;apply Real.exp_one_lt_three.le.trans;rw [le_div_iff₀ r];linarith))
  have b:1≤log (3*k.base.L/k.r):=by (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);(apply Real.le_log_iff_exp_le (by positivity) |>.mpr;apply Real.exp_one_lt_three.le.trans;rw [le_div_iff₀ r];linarith))
  have i:log (2*k.base.L/(k.r*(v-u)))≤log (3*k.base.L/k.r)+log (8/(v-u)):=by
    (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);have z:=sub_pos.mpr mid;rw [← Real.log_mul (by positivity) (by positivity)];apply Real.log_le_log (by positivity);field_simp;linarith)
  generalize log (3*k.base.L/k.r)=x,log (8/(v-u))=y at *
  have j:x+y≤2*x*y:=by nlinarith
  have n:1≤x*y:=by linarith
  linarith [mul_le_mul_of_nonneg_left (i.trans j) (zero_le_one.trans d),mul_le_mul_of_nonneg_left n (rdLog_nonneg K),mul_nonneg (zero_le_one.trans d) (zero_le_one.trans n)]
lemma seed [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Gaussian P] [Harvest P]
    [Destruction P] {ι:K →+* F} (gate:Encoder.SeedGate P ι D) (d:1≤D) :
    LP.Seed (k.region P ι) (k.starting K) (k.lag K D):=by
  have h:Tendsto (fun w:ℝ=>w/k.base.L) atTop atTop :=
    tendsto_id.atTop_div_const (by exact (zero_lt_one.trans_le ((mL k.base).1.trans (Lm k.base))))
  filter_upwards [Wing.bounds P ι k.base.m,h.eventually (Wing.bounds P ι 1),
    h.eventually (k.low P ι),h.eventually (broad K)] with w high low start big
  refine ⟨fun v=>(k.wing v).low.lot P ι (w/k.base.L), ?_,?_,?_⟩
  · exact ⟨w/k.base.L,fun u _=>⟨high (k.wing u) rfl,(k.wing u).zero P ι w⟩⟩
  · intro v hv
    obtain ⟨l,mem,x,e⟩:=start v hv
    exact ⟨low _ rfl,l,mem,x,e.trans (k.affordable d)⟩
  · intro u hu v hv
    exact (k.widening hu.1 hv.1 hv.2).exchange gate d
      (k.budget d hu.1 hv.1 hv.2) (by (have r:=(spread k).1;have h:=(spread k).2.1;have t:=(spread k).2.2;have l:=(mL k.base).1.trans (Lm k.base);linarith [mul_le_mul_of_nonneg_right (show 12*k.r≤1 by linarith) (sub_nonneg.mpr hv.1.le)])) big w (by rw [k.L];exact (mul_div_cancel₀ w (show (k.base.L:ℝ)≠0 from (zero_lt_one.trans_le ((mL k.base).1.trans (Lm k.base))).ne')).symm)
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
section
section
namespace OAI.NumberTheory.RankCircuits
open NSA
section
noncomputable section
namespace NSA.Scale
variable {g:Scale}
lemma mean_value {a b:g.R} (hab:a≤b) (f:g.R → g.R) (hf:Legal f)
    (h:∀ x,a<x→x≤b → ∀ δ,0<δ →
      ∃ y,a≤y∧y<x∧f x≤f y+δ*(x-y)):f b≤f a:=by
  rcases hab.eq_or_lt with e|e
  · rw [e]
  by_contra! g₁
  let δ:=(f b - f a)/(b-a)/4
  have pos:0<δ:=by positivity
  let v x:=f x - 2*δ*x
  have vb:v a<v b:=by (unfold v;have a₁:4*δ*(b-a)=f b-f a:=(by unfold δ;field_simp);linarith)
  obtain ⟨x,hx,kx,w⟩:=Legal.max_interval (f:=v) (by unfold v;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (legal_sub w1) (Plot.app (hf w1) w4)) (Plot.app (Plot.app (legal_mul w1) (legal_auto _ w1)) w4)))))) hab
  have ux:v a<v x:=vb.trans_le (w b hab le_rfl)
  have px:=lt_of_le_of_ne hx (fun eq=>ux.ne (congrArg v eq))
  obtain ⟨y,hy,p,q⟩:=h x px kx δ pos
  have:v y≤v x:=w y hy (p.le.trans kx)
  unfold v at this
  nlinarith
lemma mean_value_sq {a b:g.R} (hab:a≤b) (f:g.R → g.R) (hf:Legal f)
    (c:g.R) (h:∀ x y,a≤x→x≤y→y≤b→f y≤f x+c*(y-x)^2) :
    f b≤f a:=by
  refine mean_value hab f hf ?_
  intro y e k δ d
  let x:=max a (y-δ/(|c|+1))
  have u:a≤x:=le_max_left ..
  have v:x<y:=max_lt e (by (field_simp;linarith ))
  have z:y-x≤δ/(|c|+1):=by linarith [le_max_right a (y-δ/(|c|+1))]
  refine ⟨x,u,v,(h _ _ u v.le k).trans ?_⟩
  have r:=(le_div_iff₀' (by positivity)).mp z
  have s:c*(y-x)≤δ:=by linarith [mul_le_mul_of_nonneg_right (le_abs_self c) (sub_nonneg.mpr v.le)]
  nlinarith
end NSA.Scale
namespace Arena.Pt
variable {g:Scale} {A:Arena g} {V:A.Obj} (X Y:V.Pt)
lemma tail_sq_lower (a b:g.R) :
    X.tail Y a^2+2*(b-a)*X.owe Y a≤X.tail Y b^2:=by
  let j:=X.joint Y
  refine j.stat_le (j.stat_add (j.stat_tail a j.rep_X j.rep_Y)
    (j.stat_mul _ (j.stat_owe a j.rep_X j.rep_Y))) (j.stat_tail b j.rep_X j.rep_Y) (j.of_all ?_)
  intro x y
  let z:=x-y+a
  let w:=x-y+b
  change max z 0^2+2*(b-a)*max z 0 ≤ max w 0^2
  have e:b-a=w-z:=by ring
  rw [e]
  (rw [max_def z 0];split <;> nlinarith [sq_nonneg (max w 0-z),le_max_left w 0])
lemma tail_sq_upper (a b:g.R) :
    X.tail Y b^2≤X.tail Y a^2+2*(b-a)*X.owe Y a+(b-a)^2*V.mass:=by
  let j:=X.joint Y
  refine j.stat_le (j.stat_tail b j.rep_X j.rep_Y)
    (j.stat_add (j.stat_add (j.stat_tail a j.rep_X j.rep_Y)
    (j.stat_mul _ (j.stat_owe a j.rep_X j.rep_Y))) (j.stat_mul _ j.stat_mass)) (j.of_all ?_)
  intro x y
  let z:=x-y+a
  let w:=x-y+b
  change max w 0^2 ≤ max z 0^2+2*(b-a)*max z 0+(b-a)^2*1
  have e:b-a=w-z:=by ring
  rw [e]
  (simp only [max_def] at *; split_ifs at * <;> nlinarith [w-z+max z 0])
variable {B:Arena g} {U:B.Obj} (Z W:U.Pt)
lemma tail_change_le {a b:g.R} (hab:a≤b)
    (h:∀ t,a≤t→t≤b→X.owe Y t≤Z.owe W t) :
    X.tail Y b^2 - X.tail Y a^2≤Z.tail W b^2 - Z.tail W a^2:=by
  have:=Scale.mean_value_sq hab (fun t=>X.tail Y t^2 - Z.tail W t^2)
    (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Scale.legal_pow _ w1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail w1) (legal_auto V w1)) (legal_auto X w1)) (legal_auto Y w1)) w4))) (Plot.app (Scale.legal_pow _ w1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail w1) (legal_auto U w1)) (legal_auto Z w1)) (legal_auto W w1)) w4))))))) V.mass (by
      intro x y p q r
      nlinarith [q,h x p (q.trans r),X.tail_sq_upper Y x y,Z.tail_sq_lower W x y])
  linarith
lemma tail_le_of_owe_le (b:g.R) (h:∀ t,t≤b→X.owe Y t≤Z.owe W t) :
    X.tail Y b≤Z.tail W b:=by
  obtain ⟨r,_,hr⟩:=X.exists_box
  obtain ⟨s,_,hs⟩:=Y.exists_box
  let a:=min b (-r-s)
  have u:=tail_change_le X Y Z W (show a≤b from min_le_left ..)
    (fun _ _ e=>h _ e)
  have e:X.tail Y a=0:=hr.tail_zero hs (by grind)
  rw [e] at u
  (apply le_of_sq_le_sq _ (Z.tail_nonneg W b);linarith [sq_nonneg (Z.tail W a)])
lemma d_le_of_owe_le
    (h:∀ t,t≤0→X.owe Y t≤Z.owe W t)
    (k:∀ t,t≤0→Y.owe X t≤W.owe Z t) :
    X.d Y≤Z.d W:=by
  have u:=X.tail_sum Y 0
  have v:=Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at u v
  (apply le_of_sq_le_sq _ (Z.d_nonneg W);linarith [pow_le_pow_left₀ (X.tail_nonneg Y 0) (tail_le_of_owe_le X Y Z W 0 h) 2,pow_le_pow_left₀ (Y.tail_nonneg X 0) (tail_le_of_owe_le Y X W Z 0 k) 2])
end Arena.Pt
end
end
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
structure Atlas (k₀:StationField) (p:Nat.Primes) (n:ℕ) (b:ℝ) where
  g:Mesh p
  J:ℤ
  window:b≤rho p J
  P (v:FinEmb k₀.K p):WPrism v J
  fine:g.err≤Real.exp (-n)
  tiny (v):(P v).μ≤Real.exp (-n)
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
instance [PrismAPI]:Nonempty (Atlas k₀ p n b):=by
  have pos:=Real.exp_pos (-n)
  obtain ⟨g,hg⟩:=Mesh.fine p pos
  obtain ⟨J,hJ⟩:=rho_high p b
  choose P h using fun v:FinEmb k₀.K p=>PrismAPI.fine v J _ pos
  exact ⟨⟨g,J,hJ,P,hg,fun v=>(h v).le⟩⟩
def k (_A:Atlas k₀ p n b) := ⌈b^2*n/ell p⌉₊
structure Chip where
  v:FinEmb k₀.K p
  i:A.g.Tile
namespace Chip
variable {A} (c:A.Chip)
abbrev P:=A.P c.v
abbrev cell:=A.g.cell c.i
def beat:=A.g.depth c.P (b/4*n) c.i
def D:c.P.Pane:=⟨A.k,8*c.beat⟩
lemma fits:c.cell.b*(2*b*n)≤c.D.d*c.P.μ:=by
  simp only [D,Nat.cast_mul,Nat.cast_ofNat,beat]
  linarith [A.g.depth_fit c.P (b/4*n) c.i]
end Chip
def scanner (v) {S} (E:Spectrum.Frame S):Scanner A.g (A.P v) S where
  E:=E
  k:=A.k
  d i:=(⟨v,i⟩:A.Chip).D.d
lemma fits (v) {S} (E:Spectrum.Frame S):(A.scanner v E).Fits (2*b*n) :=
  fun i=>(⟨v,i⟩:A.Chip).fits
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def atlases:=(readType ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (z.toSettings.9)) (z.toSettings.6)))
def maps:z.atlases:=(Prog.read ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(x:Nat.Primes)→Atlas ρ.1.1.2 x ρ.1.2 ρ.2) (fun ρ x=>Classical.ofNonempty) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (z.toSettings.9)) (z.toSettings.6)) _ (zc (fun w0=>(zx (z.toAmbient.1) (zs (StationField)) (fun w1 w2=>(zx (z.toSettings.9) (zs (ℕ)) (fun w3 w4=>(zx (z.toSettings.6) (zs (ℝ)) (fun w5 w6=>(zb (zg (zm (zm (zm zk w2) w4) w6) (zt (zm (zm (zm zk w2) w4) w6)))))))))))))
def platesOf (p:HPrime):=(readType ((_:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ)×ℝ) (fun ρ=>Atlas ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (p)) (z.toSettings.9)) (z.toSettings.6)))
def atlas (p:HPrime):z.platesOf p:=(Prog.read ((_:(ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2))×Nat.Primes) (fun ρ=>Atlas ρ.1.1.1.1.2 ρ.2 ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (z.toSettings.9)) (z.toSettings.6)) (z.maps)) (p)) _ (zc (fun w0=>(zx (z.toAmbient.1) (zs (StationField)) (fun w1 w2=>(zx (z.toSettings.9) (zs (ℕ)) (fun w3 w4=>(zx (z.toSettings.6) (zs (ℝ)) (fun w5 w6=>(zd (z.maps) (zt (zm (zm (zm zk w2) w4) w6)) (fun w7 w8 w9=>(zx (p) (zs (Nat.Primes)) (fun w10 w11=>(zb (zg (zm (zm (zm (zm (zm zk (w2.reidx w7)) (w4.reidx w7)) (w6.reidx w7)) w9) w11) (zt (zm (zm (zm (zm zk (w2.reidx w7)) w11) (w4.reidx w7)) (w6.reidx w7))))))))))))))))))
def chip (p:HPrime):=(readType ((ρ:(_:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ=>(ρ.2 ρ.1.1.1.2).Chip) (push _ (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (p)) (z.toSettings.9)) (z.toSettings.6)) (z.maps)))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
structure Trial (P:Setup F S) (ι:K →+* F) (N:Type) [Fintype N] where
  a:p.Raw P ι N
  β:Type
  y:Desk P β
  prev:β→a.alphabet
  Y:β→N→𝓞 K
  Z:β→N→𝓞 K
  run:Encoder.Design.Runs (d:=p.d) ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C
    a.x a.msg a.reading y prev Y Z
def Works (P:Setup F S) (ι:K →+* F) :=
  p.d.Works P ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C
variable {p} {ι:K →+* F} [Fintype N]
lemma trial (av:p.Available P ι) (works:p.Works P ι)
    (div:p.period ∣ Fintype.card N):Nonempty (p.Trial P ι N):=by
  obtain ⟨a⟩:=av N div
  obtain ⟨β,y,r,Y,Z,h⟩:=works a.x a.msg a.reading a.inj_reading a.marked a.bound
  exact ⟨a,β,y,r,Y,Z,h⟩
namespace Trial
variable (s:p.Trial P ι N)
def msg:=s.a.msg ∘ s.prev
def read (i):=s.a.reading i ∘ s.prev
def center (i) (z) (l):=p.center i (s.msg z l)
def goal (i):=p.aim i ∘ s.msg
variable [Laws P]
lemma holds:Holds s.a.x s.y s.prev:=upgrade_holds s.run.upgrade
abbrev rig:Rig P (N→𝓞 K) p.I (N→𝓞 K) :=
  equip s.run.upgrade s.Y (p.refund ι s.a.msg) s.a.hum s.a.inj
lemma add (i):s.read i=s.center i+s.rig.sensor i:=rfl
lemma noise (i):p.Noise i (s.rig.sensor i):=(s.a.noise i).comp s.prev
lemma soft (h:p.soft=true) (i):p.Fits i (s.read i):=by
  refine (s.noise i).close ?_
  intro z l σ
  rw [s.add,Pi.add_apply,Pi.add_apply,add_sub_cancel_right]
  exact p.good.tiny h i σ _
lemma aim (i):p.Fits i (s.read i - s.goal i):=by
  refine (s.noise i).close ?_
  intro z l σ
  simp only [s.add,Pi.add_apply,Pi.sub_apply]
  rw [sub_right_comm,add_sub_cancel_right, ←neg_sub (s.goal i z l)]
  change ‖σ (- (↑(s.goal i z l - s.center i z l):K))‖ ≤ _
  rw [map_neg,norm_neg]
  exact (p.good.close i σ (s.msg z l)).trans
    (one_le_exp_iff.mpr (sub_nonneg.mpr ((p.good.hi i σ).trans (p.roomy i))))
section
variable [Spectrum.WAPI] [IsGalois ℚ K]
lemma marked (i):Mark ι (p.band i) 1 s.y (s.read i):=(s.a.marked i).holds s.holds
lemma gone (i) {z:Desk P γ} {f} (h:s.rig.Standby z f) :
    Mark ι (p.band i) 1 z (s.rig.sensor i ∘ f):=by
  have m:Mark ι (p.band i) 1 z (s.center i ∘ f) :=
    .blank (h.gone.comp (fun (m:N→p.M) l=>p.center i (m l)))
  have d:=((s.marked i).holds h.holds).sub m
  change Mark ι _ _ _ ((s.center i ∘ f+s.rig.sensor i ∘ f) - _) at d
  rwa [add_sub_cancel_left] at d
end
variable [Nonempty N]
lemma mail:p.t.eu K N*s.rig.y.H s.rig.mail≤p.cap:=by
  rw [cap,←p.emul (N:=N),←p.log_card]
  exact mul_le_mul_of_nonneg_left (H_cap s.y s.msg) (by exact (p.t.eu_pos (K:=K) N).le)
omit [Laws P] in
lemma entropy :
    p.cap + ∑ i,p.limit i≤p.t.eu K N*s.y.e+10*p.eps:=by
  have loss:=mul_le_mul_of_nonneg_left s.run.upgrade.loss (p.t.eu_pos (K:=K) N).le
  rw [p.emul,p.mass,mul_sub] at loss
  change _≤p.eps at loss
  linarith [s.a.entropy,loss]
lemma liquid :
    p.t.hu N*s.rig.y.liquid s.rig.ticket ≤
    p.θ*p.cap + ∑ i,(p.refCost i+p.price i*p.limit i)+100*p.C*p.eps :=
  (mul_le_mul_of_nonneg_left (s.run.upgrade.liquid (p.ticket ι s.a.msg))
    (by exact (p.t.hu_pos N).le)).trans s.a.liquid
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
structure Shape (k:Kite) (t:ℝ):Prop where
  large:10≤t
  left:k.base.high.a=exp t
  right:k.base.high.b=1.5*exp t
  width:k.r=exp (-4*t)
lemma Wing.Narrow.price_eq {w:Wing} (n:w.Narrow) :
    w.p=w.high.a*w.high.mu:=by
  have l:0<(w.L:ℝ):=by exact (zero_lt_one.trans_le ((mL w).1.trans (Lm w)))
  rw [p,n.high_a,Wing.high_mu]
  field_simp
lemma shape {t:ℝ} (ht:10≤t) {m:ℕ} (p:0 < m) (dy:∃ j:ℕ,m=2^j) :
    ∃ k:Kite,Shape k t∧k.base.m=m∧k.base.L=m:=by
  let b:Band:=⟨exp t,1.5*exp t,exp_pos _,by linarith [Real.exp_pos t]⟩
  have short:b.b≤(3/2)*b.a:=by unfold b;dsimp;norm_num
  obtain ⟨w,n,e,l,h⟩:=Wing.make b short p dy le_rfl (by omega)
  have price:w.p=1/3:=by
    rw [n.price_eq,h,Band.mu]
    dsimp [b]
    field_simp;ring
  exact ⟨⟨w,n.left,n.short,exp (-4*t),exp_pos _,by (have x:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤8+1) (Real.add_one_le_exp 8) 5;rw [← Real.exp_nat_mul] at x;rw [price,neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)];norm_num at x;linarith [Real.exp_le_exp.mpr (show 40≤4*t by linarith)])⟩,
    ⟨ht,congrArg Band.a h,congrArg Band.b h,rfl⟩,e,l⟩
namespace Shape
variable {k:Kite} {t:ℝ} (s:Shape k t)
include s
lemma scale:k.base.L*k.base.a=exp t:=by
  rw [←s.left,Wing.high_a,k.left]
lemma ends {u} (h:u∈Set.Icc (0:ℝ) 1) :
    |(k.wing u).high.a - exp t| ≤ exp (-2*t) ∧
    |(k.wing u).high.b - 1.5*exp t| ≤ exp (-2*t):=by
  have d:k.base.L*k.drift u≤exp (-2*t):=by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩,←mul_assoc,s.scale,s.width]
    (rw [← mul_assoc,← Real.exp_add];exact (mul_le_of_le_one_right (Real.exp_pos _).le h.2).trans (Real.exp_le_exp.mpr (by linarith [s.large])))
  constructor
  · rw [←s.left,Wing.high_a,Wing.high_a,Kite.L,(k.endpoints _).1]
    (simp only [abs_le,abs_lt] at *; constructor <;> nlinarith [d,(k.slow u).1])
  · rw [←s.right,Wing.high_b,Wing.high_b,Kite.L,(k.endpoints _).2]
    (simp only [abs_le,abs_lt] at *; constructor <;> nlinarith [d,(k.slow u).1])
lemma excess {u C} (x:Batch P K) (h:(k.wing u).cost x≤C*t) :
    x.excess (k.wing u).high k.base.m≤C*k.base.L^2*exp (-t)*t:=by
  rw [Wing.cost_eq,k.m,k.L,k.a] at h
  have a:0<k.base.a/k.base.L:=by exact div_pos k.base.scale.freq (zero_lt_one.trans_le ((mL k.base).1.trans (Lm k.base)))
  apply le_of_mul_le_mul_left _ a
  rw [div_mul_eq_mul_div]
  apply h.trans_eq
  conv_rhs=>rw [Real.exp_neg,←s.scale]
  have l:0<(k.base.L:ℝ):=by grind
  have p:0<k.base.a:=by exact k.base.scale.freq
  field_simp
lemma lag_bound {D A} (d:1≤D) (a:100*(D+rdLog K+20)≤A)
    (l:log k.base.L≤t) :
    k.lag K D≤A*t:=by
  have b:log (3*k.base.L/k.r)≤6*t:=by (have L:=(mL k.base).1.trans (Lm k.base);rw [s.width,Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_exp];linarith [s.large,Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)])
  unfold Kite.lag
  (have h:=rdLog_nonneg K;have p:=s.large;apply (mul_le_mul_of_nonneg_left b (by positivity:0≤3*D+rdLog K+20)).trans;rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end Shape
lemma Kite.starting_bound (k:Kite) :
    k.starting K≤rdLog K+30:=by
  have b:k.base.p*log (3/k.base.p)≤3:=by (have h:=(Protocols.price k.base).1;have y:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<3/k.base.p by positivity)) h.le;rw [mul_sub,mul_div_cancel₀ _ h.ne'] at y;linarith)
  have p:k.base.p+16*k.r≤2:=by linarith [(spread k).2]
  unfold starting
  linarith [mul_le_mul_of_nonneg_right p (rdLog_nonneg K)]
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
lemma refocus {I:Type} [Fintype I] (mail:α→A)
    (r s:I→α→B) {D:ℝ} {d:I→ℝ} (h:∀ i,d i≤D)
    (e:∀ i a b,mail a=mail b→s i a=s i b → r i a=r i b) :
    (Test.exact D mail + ∑ i,Test.exact (d i) (r i):Exact α) ≤
      Test.exact D mail + ∑ i,Test.exact (d i) (s i) :=
  Test.add_le.mpr ⟨Test.fst_le,Test.sum_le.mpr fun i hi=>Test.exact_le.mpr fun _ _ t =>
    e i _ _ (t.eq ((Test.exact_mono (h i)).trans Test.fst_le))
      (t.eq ((Test.le_sum (T:=fun j=>Test.exact (d j) (s j)) hi).trans Test.snd_le))⟩
namespace Plan
variable (p:Plan K)
def toll:=p.C+10
def readDepth (i):=p.toll - p.price i
def quote:=if p.soft then p.t.q+p.eps else p.toll
def charge (extra):=100*p.C*p.eps+p.eps+extra
lemma depth_le (i):p.readDepth i≤p.toll:=by unfold readDepth;exact sub_le_self _ (p.price_bound i).1.le
lemma safe (i):p.price i≤p.toll:=by unfold toll;linarith [p.price_bound i]
namespace Trial
variable {p} [Laws P] {ι:K →+* F} [Fintype N]
variable (s:p.Trial P ι N)
lemma shift (i a b) (m:s.msg a=s.msg b) :
    s.read i a=s.read i b↔s.rig.sensor i a=s.rig.sensor i b:=by
  have e:s.center i a=s.center i b:=by unfold center;rw [m]
  rw [s.add,Pi.add_apply,Pi.add_apply,e]
  exact add_right_inj _
lemma free (h:p.soft=true) :
    Encoder.Free s.rig.y (s.rig.test p.toll p.readDepth) s.rig.Y (p.toll - p.quote):=by
  rw [quote,ite_eq_left h]
  intro γ z f c u b
  apply s.run.free h z f c u
  refine le_trans (Test.pull_mono ?_ f) b
  rw [Encoder.Design.sends,Test.add_pull,Test.sum_pull]
  simp_rw [Test.exact_pull]
  exact refocus s.msg s.read s.rig.sensor p.depth_le fun i a b m=>(s.shift i a b m).mpr
variable [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K] (c:p.Comfortable P ι)
include c
lemma cold_estimate (h:p.soft=true) :
    p.t.eu K N*cold s.rig.y (s.rig.test p.toll p.readDepth) ≤
    p.toll*p.cap + ∑ i,p.readDepth i*p.limit i :=
  cold_cap (by unfold toll;linarith [p.abs]) (fun i=>sub_nonneg.mpr (p.safe i)) (by exact (p.t.eu_pos (K:=K) N).le)
    s.mail (fun i=>c.cap (s.soft h i) (s.marked i))
    (refocus s.msg s.rig.sensor s.read p.depth_le fun i a b m=>(s.shift i a b m).mp)
variable {extra:ℝ} (m:p.Margin P ι extra)
def bid:Bid s.rig (p.t.eu K N) (p.t.hu N) p.quote p.toll p.spread (10*p.eps)
    (p.charge extra) where
  M:=p.cap
  v:=p.limit
  θ:=p.θ
  p:=p.price
  r:=m.r
  units:=⟨by exact (p.t.eu_pos (K:=K) N),by exact (p.t.hu_pos N),by unfold toll;linarith [p.abs],by unfold spread;exact add_nonneg p.θ_pos.le p.eps_pos.1.le⟩
  postage:=p.postage_units
  spread:=by unfold spread;exact le_add_of_nonneg_right p.eps_pos.1.le
  prices:=p.safe
  mail:=s.mail
  sensors i _ _ f h:=c.cap ((s.noise i).comp f).fits (s.gone i h)
  entropy:=s.entropy
  liquid:=by
    apply s.liquid.trans
    have b:=m.cost
    rw [Finset.sum_sub_distrib] at b
    rw [charge,Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith
  free:=by
    by_cases h:p.soft=true
    · refine .inr ⟨?_,s.free h,s.cold_estimate c h⟩
      rw [quote,ite_eq_left h,toll]
      linarith [p.abs,p.eps_pos,(Protocols.rate p.t).2,(Protocols.price p.t).2.1]
    · exact .inl (ite_eq_right h)
lemma settled:(s.bid c m).Settled:=by
  intro i γ f t h
  have n:=(s.noise i).comp f
  have tag:=s.gone i h
  exact m.withdraw i tag n (c.cap n.fits tag) t.reveal
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
variable {G:Scale}
structure Curve {κC:HX.Sig G} (C:HX G κC) {κH:HX.Sig G} (H:HX G κH) (t:Roof G) where
  Bundle:C.Obj→(HPrime→H.Obj)→Type 1
  space:Space.{2}
  [law:∀ X X',Law (Bundle X X') space]
  mark' {X X'}:Bundle X X'→X.Sub→G.R
  red' {X X'}:Bundle X X'→(p:HPrime)→X.Sub→(X' p).Sub
  prod' {X Y X' Y'}:Bundle X X'→Bundle Y Y' →
    Bundle ((HX.Obj.prod X Y)) (fun p=>(HX.Obj.prod (X' p) (Y' p)))
  Arrow' {X Y X' Y'}:Bundle X X'→Bundle Y Y' →
    ((HX.Hom X Y))→(∀ p,(HX.Hom (X' p) (Y' p)))→Prop
  [allLegal:∀ X X',AllLegal (Bundle X X')]
  legal_hot' {X X'}:Bundle X X'→Legal X'
  legal_mark':Legal @mark'
  legal_red':Legal @red'
  legal_prod':Legal @prod'
  fertile:C.Wealth
  warm:H.Wealth
  reward_mark' {I:NSA.Obj.{3}} {X:I→C.Obj} {X':I→HPrime→H.Obj}
      {a:∀ i,Bundle (X i) (X' i)} {U:∀ i,(X i).Sub} :
    Petit X→Petit X'→Petit a→Richly U →
    Reward (fun i=>mark' (a i) (U i))
  rich_red' {I:NSA.Obj.{3}} {X:I→C.Obj} {X':I→HPrime→H.Obj}
      {a:∀ i,Bundle (X i) (X' i)} {p:I→HPrime} {U:∀ i,(X i).Sub} :
    Petit X→Petit X'→Petit a→Petit p→Richly U →
    Richly (fun i=>red' (a i) (p i) (U i))
instance rinst2fcb304b:rankInstanceType (@Curve.law) := @Curve.law
instance rinstbd908dce:rankInstanceType (@Curve.allLegal) := @Curve.allLegal
variable {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G}
section
variable {W:Curve C H t}
  {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
namespace Curve.Bundle
def mark (a:W.Bundle X X'):X.Sub→G.R:=W.mark' a
def red (a:W.Bundle X X'):(p:HPrime)→X.Sub→(X' p).Sub:=W.red' a
def prod (a:W.Bundle X X') (b:W.Bundle Y Y') :
    W.Bundle ((HX.Obj.prod X Y)) (fun p=>(HX.Obj.prod (X' p) (Y' p))):=W.prod' a b
def Arrow (a:W.Bundle X X') (b:W.Bundle Y Y') :
    ((HX.Hom X Y))→(∀ p,(HX.Hom (X' p) (Y' p)))→Prop:=W.Arrow' a b
lemma legal_hot (a:W.Bundle X X'):Legal X':=W.legal_hot' a
lemma legal_mark:Legal (@mark G _ C _ H t W):=W.legal_mark'
lemma legal_red:Legal (@red G _ C _ H t W):=W.legal_red'
lemma legal_prod:Legal (@prod G _ C _ H t W):=W.legal_prod'
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
  {a:∀ i,W.Bundle (A i) (B i)} {U:∀ i,(A i).Sub}
lemma reward_mark:Petit A→Petit B→Petit a→Richly U →
    Reward (fun i=>(a i).mark (U i)) :=
  W.reward_mark'
lemma rich_red {p:I→HPrime} :
    Petit A→Petit B→Petit a→Petit p→Richly U →
    Richly (fun i=>(a i).red (p i) (U i)) :=
  W.rich_red'
end Curve.Bundle
end
namespace Curve
class Sound (W:Curve C H t):Prop where
  mod_dim {X X'} (a:W.Bundle X X'):t.r.Mod X.dim
  mark_bot {X X'} (a:W.Bundle X X'):a.mark ⊥ = 0
  mark_top {X X'} (a:W.Bundle X X'):t.r.Mod (a.mark ⊤)
  mark_upper {X X'} (a:W.Bundle X X') (U:X.Sub) :
    t.r.Mod (max (a.mark U) 0)
  red_top {X X'} (a:W.Bundle X X') {p}:p∈t.primes→a.red p ⊤ = ⊤
  dim_red {X X'} (a:W.Bundle X X') {p}:p∈t.primes → ∀ U,
    (a.red p U).dim=G.res t.bar*U.dim
  red_mono {X X'} (a:W.Bundle X X') {p}:p∈t.primes→Monotone (a.red p)
  arrow_zero {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y') :
    a.Arrow b 0 (fun _=>0)
  arrow_add {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f g f' g'} :
    a.Arrow b f f'→a.Arrow b g g'→a.Arrow b (f+g) (fun p=>f' p+g' p)
  arrow_neg {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'} :
    a.Arrow b f f'→a.Arrow b (-f) (fun p => -(f' p))
  arrow_id {X X'} (a:W.Bundle X X') :
    a.Arrow a (Hom.id _) (fun _=>Hom.id _)
  arrow_comp {X Y Z X' Y' Z'} {a:W.Bundle X X'} {b:W.Bundle Y Y'}
      {c:W.Bundle Z Z'} {f g f' g'} :
    b.Arrow c g g'→a.Arrow b f f' →
    a.Arrow c (g.comp f) (fun p=>(g' p).comp (f' p))
  arrow_inl {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y') :
    a.Arrow ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)) (Hom.inl X Y) (fun _=>Hom.inl _ _)
  arrow_inr {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y') :
    b.Arrow ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)) (Hom.inr X Y) (fun _=>Hom.inr _ _)
  arrow_fst {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y') :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).Arrow a (Hom.fst X Y) (fun _=>Hom.fst _ _)
  arrow_snd {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y') :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).Arrow b (Hom.snd X Y) (fun _=>Hom.snd _ _)
  arrow_red {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ {p},p∈t.primes → ∀ U,
    (f' p).image (a.red p U)≤b.red p (f.image U)
namespace Bundle
export Sound (mod_dim mark_bot mark_top mark_upper red_top dim_red red_mono
  arrow_zero arrow_id arrow_inl arrow_inr arrow_fst arrow_snd)
namespace Arrow
alias add:=Sound.arrow_add
alias neg:=Sound.arrow_neg
alias comp:=Sound.arrow_comp
alias red:=Sound.arrow_red
end Arrow
end Bundle
end Curve
end OAI.NumberTheory.RankCircuits.Square
end
