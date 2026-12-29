import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D038
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D037
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gg47
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hh47
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq47
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth
open NSA.Pin21
variable (E:EC.Env)
abbrev Couple:=(Arr Legs (GridM E))
abbrev Cord:=(Arr Col (Couple E))
def CoupleAut:Obj:=obj (crE E) (fun q=>AddAut (Wire.Duo q.2))
instance:Zero (CoupleAut E):=⟨((by refine (im (crE E) (CoupleAut E)).pick ?_;exact fun q=>0))⟩
instance:Add (CoupleAut E):=⟨fun f g=>((by refine (im (ad (ad (crE E) f) g) (CoupleAut E)).pick ?_;exact fun q=>q.1.2+q.2))⟩
instance:Neg (CoupleAut E):=⟨fun f=>((by refine (im (ad (crE E) f) (CoupleAut E)).pick ?_;exact fun q=> -q.2))⟩
variable {E}
def caper (f:CoupleAut E) (x:Couple E):Couple E:=((by refine (im (ad (ad (crE E) f) x) (Couple E)).pick ?_;exact fun q=>q.1.2 q.2))
abbrev Tone (E:EC.Env):=EC.HGridAut (masterN E)
abbrev ToneEnd (E:EC.Env):=EC.HGridEnd (masterN E)
def plain (f:Tone E):CoupleAut E:=((by refine (im (ad (crE E) f) (CoupleAut E)).pick ?_;exact fun q=>Wire.plain q.2))
def inclineBy (g:ToneEnd E):CoupleAut E:=((by refine (im (ad (crE E) g) (CoupleAut E)).pick ?_;exact fun q=>Wire.inclineBy q.2))
set_option maxHeartbeats 260000 in
@[simp] lemma plain_h (f:Tone E) (x):caper (plain f) x 0=f (x 0):=by
 refine (ask (ad (ad (crE E) f) x) _).use ?_
 rintro ⟨⟨_,f⟩,x⟩
 rfl
set_option maxHeartbeats 260000 in
@[simp] lemma plain_v (f:Tone E) (x):caper (plain f) x 1=x 1:=by
 refine (ask (ad (ad (crE E) f) x) _).use ?_
 rintro ⟨⟨_,f⟩,x⟩
 rfl
set_option maxHeartbeats 260000 in
@[simp] lemma incline_h (g:ToneEnd E) (x):caper (inclineBy g) x 0=x 0:=by
 refine (ask (ad (ad (crE E) g) x) _).use ?_
 rintro ⟨⟨_,g⟩,x⟩
 rfl
set_option maxHeartbeats 260000 in
@[simp] lemma incline_v (g:ToneEnd E) (x):caper (inclineBy g) x 1=x 1-g (x 0):=by
 refine (ask (ad (ad (crE E) g) x) _).use ?_
 rintro ⟨⟨_,g⟩,x⟩
 rfl
set_option maxHeartbeats 260000 in
lemma plain_add (f g:Tone E):
  plain (f+g)=plain f+plain g:=by
 refine (ask (ad (ad (crE E) f) g) _).use ?_
 rintro ⟨⟨_,f⟩,g⟩
 exact Wire.plain_add ..
set_option maxHeartbeats 260000 in
lemma inclineBy_add (g k:ToneEnd E):
  inclineBy (g+k)=inclineBy g+inclineBy k:=by
 refine (ask (ad (ad (crE E) g) k) _).use ?_
 rintro ⟨⟨_,g⟩,k⟩
 exact Wire.inclineBy_add ..
set_option maxHeartbeats 260000 in
lemma inclineBy_plain (g:ToneEnd E) (f:Tone E):
  inclineBy g+plain f=plain f+inclineBy (EC.gridComp g (EC.gridEnd f)):=by
 refine (ask (ad (ad (crE E) g) f) _).use ?_
 rintro ⟨⟨_,g⟩,f⟩
 exact Wire.inclineBy_plain ..
set_option maxHeartbeats 260000 in
@[simp] lemma inclineBy_zero:inclineBy (0:ToneEnd E)=0:=by
 refine (ask (crE E) _).use ?_
 rintro _
 exact Wire.inclineBy_zero
private lemma du47:Val crR Duet (fun t=>StdDuet t.2):=(im crR Duet).val
private lemma row47:Val crR Row (fun t=>t.2.Row):=(im crR Row).val
private lemma col47:Val crR Col (fun t=>t.2.Col):=(im crR Col).val
private lemma mov47:Val crR Move (fun t=>t.2.Move):=(im crR Move).val
private lemma til47:Val crR Tile (fun t=>t.2.Tile):=(im crR Tile).val
private lemma reg47 (E:EC.Env):Val (crJ E) (Registry E) (fun t=>t.1.2.Registry t.2):=(im (crJ E) (Registry E)).val
private lemma cord47 (E:EC.Env):Val (crJ E) (Cord E) (fun t=>Wire.Cord t.1.2 t.2):=(im (crJ E) (Cord E)).val
private lemma aut47 (E:EC.Env):Val (crJ E) (CoupleAut E) (fun t=>AddAut (Wire.Duo t.2)):=(im (crJ E) (CoupleAut E)).val
private lemma ce47 (E:EC.Env):Val (crJ E) (Cell E) (fun t=>t.1.2.Cell t.2):=(im (crJ E) (Cell E)).val
private lemma pa47 (E:EC.Env):Val (crJ E) (Packet E) (fun t=>t.1.2.Packet t.2):=(im (crJ E) (Packet E)).val
private lemma pc47 (E:EC.Env):Val (crJ E) (HPerm (Cell E)) (fun t=>Equiv.Perm (t.1.2.Cell t.2)):=(im (crJ E) (HPerm (Cell E))).val
private lemma pp47 (E:EC.Env):Val (crJ E) (HPerm (Packet E)) (fun t=>Equiv.Perm (t.1.2.Packet t.2)):=(im (crJ E) (HPerm (Packet E))).val
variable (a:Duet)
def thread (v:Cord E):Registry E:=((by refine (im (ad (ad (crJ E) a ⟨_,prev (du47)⟩) v ⟨_,prev (cord47 E)⟩) (Registry E) ⟨_,prev (prev (reg47 E))⟩).pick ?_;exact fun q=>Wire.thread q.1.2 q.2))
def twirl (f:CoupleAut E) (ρ:Registry E):Registry E:=
 ((by refine (im (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) ρ ⟨_,prev (prev (reg47 E))⟩) (Registry E) ⟨_,prev (prev (prev (reg47 E)))⟩).pick ?_;exact fun q=>Wire.twirl q.1.1.2 q.1.2 q.2))
def block (ρ:Registry E):Cord E:=((by refine (im (ad (ad (crJ E) a ⟨_,prev (du47)⟩) ρ ⟨_,prev (reg47 E)⟩) (Cord E) ⟨_,prev (prev (cord47 E))⟩).pick ?_;exact fun q=>Wire.block q.1.2 q.2))
private def slot47 (d:Duet) (i:fixed (Fin 2)):Row:=by
 refine (im (ad (ad crR d) i) _).pick ?_
 rintro ⟨⟨⟨_,rk⟩,x⟩,j⟩
 exact StdDuet.slot (r:=rk) x j
private lemma two47 (i:fixed (Fin 2)):i=0∨ i=1:=by
 refine (ask (ad start i) _).use ?_
 rintro ⟨_,j⟩
 have u (k:Fin 2):k=0∨ k=1:=by fin_cases k<;> decide
 exact u j
set_option maxHeartbeats 185000 in
private lemma slot_eq47 (d:Duet) (i:fixed (Fin 2)):slot47 d i=duetRow d i:=by
 have h:(1:fixed (Fin 2))≠0:=fun e=>(by decide:(1:Fin 2)≠0) (std_inj.mp e)
 rcases two47 i with rfl|rfl
 · simp only [duetRow,if_true]
   refine (ask (ad crR d) _).use ?_
   rintro ⟨_,x⟩;rfl
 · simp only [duetRow,if_neg h]
   refine (ask (ad crR d) _).use ?_
   rintro ⟨_,x⟩;rfl
set_option maxHeartbeats 260000 in
lemma block_apply (ρ:Registry E) (j i):
  block a ρ j i=ρ (ipair (duetRow a i) j):=by
 rw [←slot_eq47]
 refine (ask (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) ρ ⟨_,prev (reg47 E)⟩) j ⟨_,prev (prev (prev (col47)))⟩) i ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨_,a⟩,ρ⟩,j⟩,i⟩
 rfl
def FlatOn (ρ:Registry E):Prop:=pred (ad (ad (crJ E) a ⟨_,prev (du47)⟩) ρ ⟨_,prev (reg47 E)⟩) (fun q=>Wire.block q.1.2 q.2=0)
set_option maxHeartbeats 260000 in
lemma flatOn_iff (ρ:Registry E):
   FlatOn a ρ↔ ∀ i j,ρ (ipair (duetRow a i) j)=0:=by
 have e:FlatOn a ρ↔ block a ρ=0:=by
   refine (ask (ad (ad (crJ E) a ⟨_,prev (du47)⟩) ρ ⟨_,prev (reg47 E)⟩) _).use ?_
   rintro ⟨⟨_,a⟩,ρ⟩;exact Iff.rfl
 rw [e]
 have w (j:Col) (i:Legs):(0:Cord E) j i=0:=by
   refine (ask (ad (ad (crJ E) j ⟨_,prev (col47)⟩) i ⟨_,constV⟩) _).use ?_
   intro t;rfl
 constructor
 · intro h i j
   rw [←block_apply,h,w]
 · intro h;apply arr_ext;intro j;apply arr_ext;intro i
   rw [block_apply,h,w]
set_option maxHeartbeats 260000 in
@[simp] lemma thread_at (v:Cord E) (i j):
  thread a v (ipair (duetRow a i) j)=v j i:=by
 rw [←slot_eq47]
 refine (ask (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) v ⟨_,prev (cord47 E)⟩) i ⟨_,constV⟩) j ⟨_,prev (prev (prev (prev (col47))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,v⟩,i⟩,j⟩
 exact Wire.thread_at (r:=rk) (u:=u) a v i j
set_option maxHeartbeats 260000 in
lemma thread_out (v:Cord E) (k) (hk: ∀ i,duetRow a i≠k) (j):
  thread a v (ipair k j)=0:=by
 have h0:=hk 0
 have h1:=hk 1
 rw [←slot_eq47] at h0 h1
 revert h1
 revert h0
 refine (ask (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) v ⟨_,prev (cord47 E)⟩) k ⟨_,prev (prev (prev (row47)))⟩) j ⟨_,prev (prev (prev (prev (col47))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,v⟩,k⟩,j⟩ h0 h1
 have hk:Wire.Outside a k:=by
  intro i
  fin_cases i
  · exact h0
  · exact h1
 exact Wire.thread_out (r:=rk) (u:=u) a v hk j
def castCord (f:CoupleAut E) (v:Cord E):Cord E:=((by refine (im (ad (ad (crJ E) f ⟨_,aut47 E⟩) v ⟨_,prev (cord47 E)⟩) (Cord E) ⟨_,prev (prev (cord47 E))⟩).pick ?_;exact fun q=>Wire.castCord q.1.2 q.2))
set_option maxHeartbeats 260000 in
lemma castCord_apply (f:CoupleAut E) (v) (j):
  castCord f v j=caper f (v j):=by
 refine (ask (ad (ad (ad (crJ E) f ⟨_,aut47 E⟩) v ⟨_,prev (cord47 E)⟩) j ⟨_,prev (prev (prev (col47)))⟩) _).use ?_
 rintro ⟨⟨⟨_,f⟩,v⟩,j⟩
 rfl
variable (f g:CoupleAut E) (ρ:Registry E)
set_option maxHeartbeats 260000 in
lemma twirl_at (i j):
  twirl a f ρ (ipair (duetRow a i) j)=caper f (block a ρ j) i:=by
 rw [←slot_eq47]
 refine (ask (ad (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) ρ ⟨_,prev (prev (reg47 E))⟩) i ⟨_,constV⟩) j ⟨_,prev (prev (prev (prev (prev (col47)))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,ρ⟩,i⟩,j⟩
 exact congrFun (congrFun (Wire.twirl_block (r:=rk) (u:=u) a f ρ) j) i
set_option maxHeartbeats 260000 in
lemma twirl_out (k) (hk: ∀ i,duetRow a i≠k) (j):
  twirl a f ρ (ipair k j)=ρ (ipair k j):=by
 have h0:=hk 0
 have h1:=hk 1
 rw [←slot_eq47] at h0 h1
 revert h1
 revert h0
 refine (ask (ad (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) ρ ⟨_,prev (prev (reg47 E))⟩) k ⟨_,prev (prev (prev (prev (row47))))⟩) j ⟨_,prev (prev (prev (prev (prev (col47)))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,ρ⟩,k⟩,j⟩ h0 h1
 have hk:Wire.Outside a k:=by
  intro i
  fin_cases i
  · exact h0
  · exact h1
 have hw:=congrFun (Wire.twirl_def (r:=rk) (u:=u) a f ρ) (k,j)
 exact hw.trans ((congrArg (ρ (k,j)+ ·) (Wire.thread_out (r:=rk) (u:=u) a _ hk j)).trans (add_zero _))
def spin:HPerm (Cell E):=((by refine (im (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) (HPerm (Cell E)) ⟨_,prev (prev (pc47 E))⟩).pick ?_;exact fun q=>Wire.spin q.1.2 q.2))
set_option maxHeartbeats 260000 in
lemma spin_add:spin a (f+g)=spin a f*spin a g:=by
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) g ⟨_,prev (prev (aut47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,g⟩
 exact Wire.spin_add (r:=rk) (u:=u) a f g
set_option maxHeartbeats 260000 in
@[simp] lemma spin_zero:spin a (0:CoupleAut E)=1:=by
 refine (ask (ad (crJ E) a ⟨_,prev (du47)⟩) _).use ?_
 rintro ⟨_,a⟩
 exact Wire.spin_zero a
set_option maxHeartbeats 260000 in
@[simp] lemma spin_neg:spin a (-f)=(spin a f)⁻¹:=by
 refine (ask (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) _).use ?_
 rintro ⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩
 exact Wire.spin_neg (r:=rk) (u:=u) a f
set_option maxHeartbeats 260000 in
lemma spin_shift:
  spin a f*cellShift ρ=cellShift (twirl a f ρ)*spin a f:=by
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) ρ ⟨_,prev (prev (reg47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,ρ⟩
 exact Wire.spin_shift (r:=rk) (u:=u) a f ρ
set_option maxHeartbeats 260000 in
lemma spin_thread (v):
  spin a f*cellShift (thread a v)=
   cellShift (thread a (castCord f v))*spin a f:=by
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) v ⟨_,prev (prev (cord47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,v⟩
 exact Wire.spin_thread (r:=rk) (u:=u) a f v
set_option maxHeartbeats 260000 in
lemma spin_flat (h:FlatOn a ρ):Commute (spin a f) (cellShift ρ):=by
 show _*_=_*_
 revert h
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) ρ ⟨_,prev (prev (reg47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,ρ⟩ h
 exact (Wire.spin_flat (r:=rk) (u:=u) a f ρ h).eq
set_option maxHeartbeats 260000 in
lemma spin_move (s:Move) (b):Commute (spin a f) (moveCell E s b):=by
 show _*_=_*_
 refine (ask (ad (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) s ⟨_,prev (prev (prev (mov47)))⟩) b ⟨_,prev (prev (prev (prev (til47))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,s⟩,b⟩
 exact (Wire.painted_spin (r:=rk) (u:=u) a (s.paint b) f).eq
variable (A:Tone E)
set_option maxHeartbeats 260000 in
lemma spin_plain_eq (b:Duet) (h:duetRow a 0=duetRow b 0):
  spin a (plain A)=spin b (plain A):=by
 rw [←slot_eq47,←slot_eq47] at h
 revert h
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) A) b ⟨_,prev (prev (prev (du47)))⟩) _).use ?_
 rintro ⟨⟨⟨_,a⟩,A⟩,b⟩ h
 exact Wire.spin_plain_eq a A b h
set_option maxHeartbeats 260000 in
lemma spin_plain_flat (h: ∀ j,ρ (ipair (duetRow a 0) j)=0):
  Commute (spin a (plain A)) (cellShift ρ):=by
 have hA:A 0=0:=by
  refine (ask (ad (crE E) A) _).use ?_
  rintro ⟨⟨_,u⟩,t⟩;exact map_zero t
 have hw:twirl a (plain A) ρ=ρ:=by
  apply arr_ext
  intro p
  obtain ⟨k,j,rfl⟩: ∃ k j,p=ipair k j:=⟨_,_,(ipair_eta p).symm⟩
  by_cases g:∃ i,duetRow a i=k
  · obtain ⟨i,rfl⟩:=g
    rw [twirl_at]
    rcases two47 i with rfl|rfl
    · rw [plain_h,block_apply,h,hA]
    · rw [plain_v,block_apply]
  · exact twirl_out a (plain A) ρ k (fun i e=>g ⟨i,e⟩) j
 show _*_=_*_
 rw [spin_shift,hw]
abbrev Note (E:EC.Env) (a:Duet):=(Arr Legs (Letter E (ifst a)))
def note (x:Packet E):Note E a:=((by refine (im (ad (ad (crJ E) a ⟨_,prev (du47)⟩) x ⟨_,prev (pa47 E)⟩) (Note E a)).pick ?_;exact fun q=>Wire.note q.1.2 q.2))
def playCell:HPerm (Packet E):=((by refine (im (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) (HPerm (Packet E)) ⟨_,prev (prev (pp47 E))⟩).pick ?_;exact fun q=>Wire.playNote q.1.2 q.2))
set_option maxHeartbeats 260000 in
lemma spin_obs (x):
  observe (spin a f x)=hearPod (playCell a f) (observe x):=by
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (du47)⟩) f ⟨_,prev (aut47 E)⟩) x ⟨_,prev (prev (ce47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,rk⟩,u⟩,a⟩,f⟩,x⟩
 exact Wire.spin_obs (r:=rk) (u:=u) a f x
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square
variable {E:Env} {z:Archive}
abbrev Dial (E:Env):=Console E (Actor E)
abbrev Belt (E:Env):=(Arr (fixed (Keys.Button E)) Pole)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private lemma duoS47:Val crR Duet (fun t=>StdDuet t.2):=(im crR Duet).val
private lemma rowS47:Val crR Row (fun t=>t.2.Row):=(im crR Row).val
private lemma poleS47:Val crR Pole (fun t=>t.2.Cols):=(im crR Pole).val
private lemma gammaS47 (E:Env):Val crR (Gamma E) (fun t=>Dot E→t.2.Cols):=(im crR (Gamma E)).val
private lemma beltS47 (E:Env):Val crR (Belt E) (fun t=>Keys.Button E→t.2.Cols):=(im crR (Belt E)).val
private lemma toneS47 (E:Env):Val (crJ E) (ToneSpace E) (fun t=>t.1.2.ToneSpace t.2):=(im (crJ E) (ToneSpace E)).val
private lemma dialS47 (E:Env):Val (crJ E) (console E (Actor E)) (fun t=>Keys.Action t.2 (t.1.2.Actor t.2)):=(im (crJ E) (console E (Actor E))).val
private lemma waveS47 (E:Env):Val (crJ E) (Wave E) (fun t=>Keys.Board t.2→t.2.K):=(im (crJ E) (Wave E)).val
private lemma padS47 (E:Env):Val (crJ E) (Arr (ToneSpace E) (KeysPad E)) (fun t=>t.1.2.ToneSpace t.2→Keys.Pad t.2):=(im (crJ E) (Arr (ToneSpace E) (KeysPad E))).val
private lemma noteS47 (E:Env):Val (crJ E) (Arr (ToneSpace E) (Sensor E)) (fun t=>t.1.2.ToneSpace t.2→Keys.Board t.2):=(im (crJ E) (Arr (ToneSpace E) (Sensor E))).val
private lemma dirS47 (E:Env):Val (crJ E) (Dir E) (fun _=>Dot E→ℤ):=(im (crJ E) (Dir E)).val
private lemma pickS47 (E:Env):Val (crJ E) (Pick E) (fun t=>Spectral.Test t.2):=(im (crJ E) (Pick E)).val
set_option maxHeartbeats 235000 in
def belt (Γ:Gamma E) (w:Pole:=0):Belt E:=
 (by refine (im (ad (ad crR Γ ⟨_,gammaS47 E⟩) w ⟨_,prev poleS47⟩) _ ⟨_,prev (prev (beltS47 E))⟩).pick ?_;exact fun q=>Sum.elim q.1.2 (fun _=>q.2))
set_option maxHeartbeats 235000 in
def reel (a:Duet) (Γ:Gamma E):Dial E:=
 (by refine (im (ad (ad (crJ E) a ⟨_,prev (duoS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) _ ⟨_,prev (prev (dialS47 E))⟩).pick ?_;exact fun q=>Keys.Reel.action (Loom.reel q.1.2 q.2))
set_option maxHeartbeats 235000 in
def strum (ρ:Row) (β:Belt E):Dial E:=
 (by refine (im (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) β ⟨_,prev (prev (beltS47 E))⟩) _ ⟨_,prev (prev (dialS47 E))⟩).pick ?_;exact fun q=>Loom.harp q.1.2 q.2)
set_option maxHeartbeats 235000 in
def notes (ρ:Row) (β:Belt E):(Arr (ToneSpace E) (Sensor E)):=
 (by refine (im (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) β ⟨_,prev (prev (beltS47 E))⟩) _ ⟨_,prev (prev (noteS47 E))⟩).pick ?_;exact fun q=>Loom.harpNotes q.1.2 q.2)
set_option maxHeartbeats 235000 in
theorem mat_strum (ρ:Row) (β:Belt E) (f:Wave E):
  (strum ρ β).mat f=play (icomp f (notes ρ β)):=by
 refine (ask (ad (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) β ⟨_,prev (prev (beltS47 E))⟩) f ⟨_,prev (prev (waveS47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,b⟩,f⟩
 exact (Loom.play_harp (r:=r) (u:=u) a b f).symm
abbrev PadLine (E:Env):=(Arr (KeysPad E) ((field E).K))
private lemma lineS47 (E:Env):Val (crJ E) (PadLine E) (fun t=>Keys.Pad t.2→t.2.K):=(im (crJ E) (PadLine E)).val
set_option maxHeartbeats 235000 in
def padWave (f:PadLine E):Wave E:=
 (by refine (im (ad (crE E) f) _).pick ?_;exact fun q=>Function.comp q.2 (Keys.pad q.1.2))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 235000 in
def padNotes (ρ:Row) (Γ:Gamma E):(Arr (ToneSpace E) (KeysPad E)):=
 (by refine (im (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) _ ⟨_,prev (prev (padS47 E))⟩).pick ?_;exact fun q=>Loom.readout q.1.2 q.2)
set_option maxHeartbeats 235000 in
theorem padNotes_apply (ρ) (Γ:Gamma E) (p i):
  padNotes ρ Γ p i=oneRow E ρ (Γ i) p:=by
 exact (ask (ad (ad (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) p ⟨_,prev (prev (toneS47 E))⟩) i ⟨_,constV⟩) _).use fun _=>rfl
def Displays (A:Dial E) (ρ:Row) (Γ:Gamma E):Prop:=
 ∀ f,A.mat (padWave f)=play (icomp f (padNotes ρ Γ))
set_option maxHeartbeats 235000 in
theorem displays_reel (a:Duet) (Γ:Gamma E):
  Displays (reel a Γ) (duetRow a 1) Γ:=by
 intro f
 have ne:(1:fixed (Fin 2))≠0:=by
  change std (1:Fin 2)≠std (0:Fin 2)
  rw [Ne,std_inj]
  decide
 rw [duetRow,if_neg ne,if_neg ne]
 refine (ask (ad (ad (ad (crJ E) a ⟨_,prev (duoS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) f ⟨_,prev (prev (lineS47 E))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,g⟩,f⟩
 exact (Loom.play_vertical_keys (r:=r) (u:=u) a g f).symm
set_option maxHeartbeats 235000 in
theorem displays_strum (ρ) (Γ:Gamma E) (w:Pole:=0):
  Displays (strum ρ (belt Γ w)) ρ Γ:=by
 intro f
 rw [mat_strum]
 exact (ask (ad (ad (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) w ⟨_,prev (prev (prev (poleS47)))⟩) f ⟨_,prev (prev (prev (lineS47 E)))⟩) _).use fun _=>rfl
set_option maxHeartbeats 235000 in
def padTest (c:(fixed ℕ)) (v:Dir E) (t:Pick E):PadLine E:=
 (by refine (im (ad (ad (ad (crE E) t) c) v) _).pick ?_;exact fun q=>fun p=>Spectral.Test.read q.1.1.2 (q.1.2• (∑ i,q.2 i• p i)))
set_option maxHeartbeats 235000 in
theorem test_pad (c) (v:Dir E) (t):
  test c v t=padWave (padTest c v t):=by
 exact (ask (ad (ad (ad (crE E) t) c) v) _).use fun _=>rfl
private lemma comm47 {r:Rack} {u:EC.Job E} (ρ:r.Row) (g:Dot E→ r.Cols)
  (c:ℕ) (v:Dot E→ℤ) (t:Spectral.Test u):
  (fun p:r.ToneSpace u=>t.read (c• (∑ i,v i• Loom.readout ρ g p i)))=
  (fun p:r.ToneSpace u=>t.read (c• Rack.oneRow ρ (∑ i,v i• g i) p)):=by
 funext p
 refine congrArg (Spectral.Test.read _) (congrArg (c• ·) ?_)
 simp only [Loom.readout,Rack.oneRow_apply,Finset.sum_apply,Pi.smul_apply,
  Finset.sum_smul,smul_eq_mul,mul_smul,Finset.smul_sum]
 rw [Finset.sum_comm]
set_option maxHeartbeats 235000 in
theorem padTest_notes (ρ) (Γ:Gamma E) (c v t):
  icomp (padTest c v t) (padNotes ρ Γ)=
   probeLine (c• oneRow E ρ (tracePole E Γ v)) t:=by
 refine (ask (ad (ad (ad (ad (ad (crJ E) ρ ⟨_,prev (rowS47)⟩) Γ ⟨_,prev (prev (gammaS47 E))⟩) c ⟨_,constV⟩) v ⟨_,prev (prev (prev (dirS47 E)))⟩) t ⟨_,prev (prev (prev (prev (pickS47 E))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,g⟩,c⟩,v⟩,t⟩
 exact comm47 (r:=r) (u:=u) a g c v t
variable {A:Dial E} {ρ:Row} {Γ:Gamma E}
theorem Displays.test_mat (h:Displays A ρ Γ) (c v t):
  A.mat (test c v t)=
   play (probeLine (c• oneRow E ρ (tracePole E Γ v)) t):=by
 rw [test_pad,h,padTest_notes]
theorem Displays.spool {A:Dial z.E} {Γ:Gamma z.E}
  (h:Displays A ρ Γ) (l c v t):
  (spool (z:=z) l A).vertical (iconst _ (test c v t))=
   sky (play (probeLine (c• oneRow z.E ρ (tracePole z.E Γ v)) t)):=by
 rw [spool_vertical,h.test_mat]
set_option synthInstance.maxSize 2048 in
def flame (a:Duet) (Γ:Gamma z.E):Torch z:=spool (ifst a) (reel a Γ)
theorem flame_vertical (a:Duet) (Γ:Gamma z.E) (c v t):
  (flame (z:=z) a Γ).vertical (iconst _ (test c v t))=
   sky (play (probeLine (c• oneRow z.E (duetRow a 1) (tracePole z.E Γ v)) t)):=
 (displays_reel _ _).spool ..
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open EC Igneous Harp Square NSA Growth ScaleSeq NumberField
def Hue (E:Env):Obj:=(Prog.readType _ (fun ρ=> NumberField.InfinitePlace (EC.Job.K ρ.2)) (Prog.push Unit (fun ρ=> EC.Job E) _ Prog.empty (Igneous.job E)))
variable {E:Env}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev ra34 (E:Env):=ad (ad sx rack) (job E)
private lemma axis34 (E:Env):Val (ra34 E) Axis (fun t=>t.1.2.Axis):=(im (ra34 E) Axis).val
private lemma grid34 (E:Env):Val (ra34 E) (GridM E) (fun t=>Grid t.2.d):=(im (ra34 E) (GridM E)).val
private lemma reg34 (E:Env):Val (ra34 E) (Registry E) (fun t=>t.1.2.Registry t.2):=(im (ra34 E) (Registry E)).val
private lemma hue34 (E:Env):Val (ra34 E) (Hue E) (fun t=>InfinitePlace t.2.K):=(im (ra34 E) (Hue E)).val
private lemma perm34 (E:Env):Val (ra34 E) (HPerm (Actor E)) (fun t=>Equiv.Perm (t.1.2.Actor t.2)):=
 (im (ra34 E) (HPerm (Actor E))).val
def shift (i:Axis) (z:GridM E):HPerm (Actor E):=by
 exact (im (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) z ⟨_,(prev (grid34 E))⟩) _ ⟨_,(prev (prev (perm34 E)))⟩).pick (fun t=>nudge t.1.2 t.2)
def ray (v:Hue E) (z:GridM E):(fixed ℝ):=by
 refine (im (ad (ad (ad sx (job E)) v) z) _).pick ?_
 rintro ⟨⟨⟨_,J⟩,v⟩,z⟩
 exact (J.d:ℝ)* ‖E.auto (J.arch v.embedding) z‖
abbrev Pixel (E:Env):=(ProdObj (Hue E) (Actor E))
abbrev Rule (E:Env):=(Arr (Hue E) (Arr (Actor E) (Actor E)))
abbrev glazeCap:=tiltBudget* Q 2000
private lemma rule34 (E:Env):Val (ra34 E) (Rule E)
 (fun t=>InfinitePlace t.2.K→t.1.2.Actor t.2→t.1.2.Actor t.2):=(im (ra34 E) (Rule E)).val
private lemma mat34 (E:Env):Val (ra34 E) (ActorMat E) (fun t=>t.1.2.Stage t.2):=(im (ra34 E) (ActorMat E)).val
private lemma field34 (E:Env):Val (ra34 E) (Arr (GridM E) (field E).K)
 (fun t=>Grid t.2.d→t.2.K):=(im (ra34 E) (Arr (GridM E) (field E).K)).val
def Spots (F:Rule E) (M:ActorMat E):Prop:=
 pred (ad (ad (ad (ad (ra34 E) pencilWidthN ⟨_,constV⟩) glazeCap ⟨_,constV⟩) F ⟨_,(prev (prev (rule34 E)))⟩) M ⟨_,(prev (prev (prev (mat34 E))))⟩) (by
  rintro ⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,n⟩,w⟩,F⟩,M⟩
  exact ∀ v:InfinitePlace J.K,Lantern w (1/(n:ℝ)) (-((n:ℝ)^2)/4)
   (fun a b=>F v a=F v b) (M.map v.embedding))
def Flash (r:Row) (t:(fixed ℝ)) (v:Hue E) (f:(Arr (Actor E) (Actor E))):Prop:=
 ∀ b ρ, ∃ (i:Col) (z:GridM E),
  (∀ a,ifst a= b→ ifst (isnd a)= ρ→ shift (ipair r i) z a= f a)∧
  price E r t i* ray v z^ 2≤ pencilWidth^ 16
def Frost (r:Row) (t:(fixed ℝ)) (M:ActorMat E):Prop:=
 ∃ F:Rule E,(∀ v,Flash r t v (F v))∧ Spots F M
variable (r:Row) (t:(fixed ℝ))
private def pip (i:Axis) (c:(fixed ℕ)) (f:(Arr (GridM E) ((field E).K))) (k:(fixed ℕ)):
  ActorMat E:=by
 exact (im (ad (ad (ad (ad (ra34 E) c ⟨_,constV⟩) i ⟨_,(prev (axis34 E))⟩) f ⟨_,(prev (prev (field34 E)))⟩) k ⟨_,constV⟩) _ ⟨_,(prev (prev (prev (prev (mat34 E)))))⟩).pick (fun t=>reed t.1.1.1.2 t.1.1.2 (fun p=>t.1.2 p^t.2))
private def Soft (f:(Arr (GridM E) ((field E).K))):Prop:=
 pred (ad (ad sx (job E)) f) (by
  rintro ⟨⟨_,J⟩,f⟩
  exact ∃ d:ℕ,d≤4∧ ∀ (m:ℕ) [NeZero m] (h:m∣J.d),
   E.T.Localizes d (fun p=>J.incl (f (Grid.inc h p))))
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
private lemma mult34 {x y t:Hy ℝ} (h:Grow (Q 1200) x t) (g:Bnd (Q 1200) y):
 Grow (Q 1200) (x*y) t:=by simpa only [mul_one] using h.mul g
private lemma pow34:1≤ (2:Hy ℝ)^tiltEnd:=by
 refine (ask (ad sx tiltEnd) _).use ?_
 rintro ⟨_,t⟩;exact one_le_pow₀ one_le_two
private lemma budget34:Grow (Q 1200) ((2:Hy ℝ)^tiltEnd) tiltBudget:=
 Grow.trans (bn (zero_le_one.trans pow34) tiltEnd_bounds.2)
  (mult34 (mult34 (Grow.refl _) (selfB _)) (bsmall B35.twice))
private lemma gap34 {x:Hy ℝ} (h:Grow (Q 1200) x tiltBudget):
  pinMuch 2 x (tiltBudget*Q 1300):=by
 have n:tiltBudget≠ 0:=by
  intro e;have g:=pow34.trans tiltEnd_bounds.2;rw [e,zero_mul,zero_mul] at g
  exact (not_le.mpr zero_lt_one) g
 intro e
 have g:=(Grow.trans (Grow.weaken e) h).mul (Grow.refl tiltBudget⁻¹)
 rw [mul_right_comm,mul_inv_cancel₀ n,one_mul] at g
 exact Q_gap (by decide:1200<1300) g
private lemma cap34:glazeCap≤ pencilWidth:=by
 let a:=Q 10000000
 have p:0<a:=Q_pos _
 have ⟨t,r⟩:=trop_hsqrt a⁻¹
 rw [max_eq_left (inv_pos.mpr p).le] at r
 have v:hsqrt a⁻¹≤1:=le_of_sq_le_sq (by rw [r,one_pow];exact inv_le_one_of_one_le₀ (qlow _)) zero_le_one
 have b:a⁻¹*Q 2000≤1:=(inv_mul_le_iff₀ p).mpr (by rw [mul_one];exact Q_strictMono.monotone (by decide))
 change pencilWidth*(a⁻¹*hsqrt a⁻¹)*Q 2000≤pencilWidth
 rw [mul_assoc,mul_right_comm a⁻¹]
 exact mul_le_of_le_one_right (Q_pos _).le ((mul_le_of_le_one_right
  (mul_nonneg (inv_pos.mpr p).le (Q_pos _).le) v).trans b)
set_option maxHeartbeats 600000 in
private lemma ice34 {E:Env} {k:Hy ℕ} (ks:(k:Hy ℝ)≤tiltBudget*Q 1200*2):
   1≤ Q 700∧ 2*hlog (master E)≤ Q 700∧ 0+(pebble E:Hy ℝ)≤ Q 700∧
   20*((k:Hy ℝ)+1)*(Q 700+Q 700)≤ glazeCap∧ 100≤ (pencilWidthN:Hy ℝ)∧
   std (2*(E.Cgeo:ℝ)^3)< (pencilWidthN:Hy ℝ)∧ (k:Hy ℝ)≤ pencilWidthN∧
   4*((k:Hy ℝ)+1)*(Q 700+Q 700)≤ (pencilWidthN:Hy ℝ)^2:=by
 rw [pencilWidthN_cast,zero_add,log_master,pebble_bound,depthN_cast]
 have a:=qB (by decide:200≤500)
 have g:=(Q_gap (by decide:500<700))
 have b:Bnd (Q 500) 2:=bsmall (selfB 2)
 have m:Grow (Q 1200) (k:Hy ℝ) tiltBudget:=
   Grow.trans (bn (trop_hnatCast _) ks) (mult34 (mult34 (Grow.refl _) (selfB _)) (bsmall B35.twice))
 have h:Grow (Q 1200) ((k:Hy ℝ)+1) tiltBudget:=
   m.add (Grow.trans (bn zero_le_one pow34) budget34)
 have y:=qB (by decide:700≤1200)
 have u:Bnd (Q 1200) 20:=by simpa using smallNat (Q 1200) 20
 have w:=gap34 (mult34 (show Grow (Q 1200) (20*((k:Hy ℝ)+1)) tiltBudget by
   rw [mul_comm];exact mult34 h u) (y.plus y))
 have p:0<tiltBudget:=by
   have t:0<tiltBudget*Q 1200*2:=zero_lt_one.trans_le (pow34.trans tiltEnd_bounds.2)
   exact pos_of_mul_pos_left (pos_of_mul_pos_left t zero_le_two) (Q_pos _).le
 have z:20*((k:Hy ℝ)+1)*(Q 700+Q 700)≤glazeCap:=by
   have r:=w.abs_lt
   rw [abs_of_pos (mul_pos p (Q_pos _))] at r
   exact (le_abs_self _).trans (r.le.trans (mul_le_mul_of_nonneg_left (Q_strictMono.monotone (by decide)) p.le))
 have h1:=z.trans cap34
 have h2:=trop_hnatCast k
 have h3:=qlow 700
 refine ⟨qlow _,((b.times ((a.power 8).times (bsmall (primeLog_size E).2))).drop (Q_pos _) g).le,
   (((a.power 8).power 100).drop (Q_pos _) g).le,z,?_,Bnd.drop (grow_std _) (Q_pos _) (Q_large _).2,?_,?_⟩
 · have q:Bnd 2 100:=by simpa using smallNat 2 100
   exact (q.drop (Q_pos _) (Q_large _).2).le
 · exact le_trans ((le_add_of_nonneg_right zero_le_one).trans ((le_mul_of_one_le_left
    (add_nonneg h2 zero_le_one) (show (1:Hy ℝ)≤20 by norm_num)).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (add_nonneg h2 zero_le_one))
     (h3.trans (le_add_of_nonneg_right (Q_pos _).le))))) h1
 · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num:(4:Hy ℝ)≤20)
    (add_nonneg h2 zero_le_one)) (add_nonneg (Q_pos _).le (Q_pos _).le)) ?_
   exact h1.trans (le_self_pow₀ (qlow _) (by decide))
private def aim34 (i:Axis) (c:Hy ℕ) (F:Rule E):Prop:=
 pred (ad (ad (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) c ⟨_,constV⟩) pencilWidthN ⟨_,constV⟩) F ⟨_,(prev (prev (prev (rule34 E))))⟩) (by
  rintro ⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,i⟩,c⟩,N⟩,F⟩
  exact ∀ v:InfinitePlace J.K,∀ ρ,∃ z:Grid J.d,(∀ a,a.2.1=ρ→nudge i z a=F v a)∧
   J.d* ‖E.auto (J.arch v.embedding) z‖≤c*(N:ℝ)^8)
private def hit34 (i:Axis) (F:Rule E) (v:Hue E) (ρ:Registry E) (z:GridM E):Prop:=
 pred (ad (ad (ad (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) F ⟨_,(prev (rule34 E))⟩) v ⟨_,(prev (prev (hue34 E)))⟩) ρ ⟨_,(prev (prev (prev (reg34 E))))⟩) z ⟨_,(prev (prev (prev (prev (grid34 E)))))⟩) (by
  rintro ⟨⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,i⟩,F⟩,v⟩,ρ⟩,z⟩
  exact ∀ a,a.2.1=ρ→nudge i z a=F v a)
private def bounds34 (E:Env) (k:Hy ℕ):Prop:=
 pred (ad (ad (ad (ad (ad sx (job E)) k) (Q 700)) pencilWidthN) glazeCap) (by
  rintro ⟨⟨⟨⟨⟨_,j⟩,k⟩,u⟩,N⟩,w⟩
  exact 1≤u∧ 2*Real.log j.d≤u∧ 0+((j.k^100:ℕ):ℝ)≤u∧
   20*((k:ℝ)+1)*(u+u)≤w∧ 100≤(N:ℝ)∧ 2*(E.Cgeo:ℝ)^3<N∧
   (k:ℝ)≤N∧ 4*((k:ℝ)+1)*(u+u)≤(N:ℝ)^2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 690000 in
private lemma toBounds34 (E:Env) {k:Hy ℕ} (ks:(k:Hy ℝ)≤tiltBudget*Q 1200*2):
  bounds34 E k:=by
 have h:=ice34 (E:=E) ks
 revert h
 exact (ask (ad (ad (ad (ad (ad sx (job E)) k) (Q 700)) pencilWidthN) glazeCap) _).use fun _ x=>x
private theorem fin34 {E:Env} {R:Igneous.Rack} {j:EC.Job E} (i:R.Axis)
  {c k N:ℕ} (f:Grid j.d→j.K) {u w:ℝ} (cd:c∣j.d)
  (soft:∃ d:ℕ,d≤4∧ ∀ (m:ℕ) [NeZero m] (h:m∣j.d),
    E.T.Localizes d (fun p=>j.incl (f (Grid.inc h p))))
  (cheap:∀ p,j.Ward (j.k^100) 0 (f p))
  (up:1≤u) (size:2*Real.log j.d≤u) (peb:0+((j.k^100:ℕ):ℝ)≤u)
  (cost:20*((k:ℝ)+1)*(u+u)≤w) (nlo:100≤(N:ℝ)) (gap:2*(E.Cgeo:ℝ)^3<N)
  (klo:(k:ℝ)≤N) (tiny:4*((k:ℝ)+1)*(u+u)≤(N:ℝ)^2):
  ∃ F:InfinitePlace j.K→R.Actor j→R.Actor j,
    (∀ v ρ,∃ z:Grid j.d,(∀ a,a.2.1=ρ→nudge i z a=F v a)∧
     j.d* ‖E.auto (j.arch v.embedding) z‖≤c*(N:ℝ)^8)∧
    ∀ v,Lantern w (1/(N:ℝ)) (-((N:ℝ)^2)/4) (fun a b=>F v a=F v b)
     ((reed c i (fun p=>f p^k)).map v.embedding):=by
 obtain ⟨m,e⟩:=cd
 rw [mul_comm] at e
 have h:m∣ j.d:=⟨c,e⟩
 have dp:=NeZero.pos j.d
 let:NeZero m:=⟨fun hm=> by rw [e,hm,zero_mul] at dp; exact lt_irrefl _ dp⟩
 have sm:(m:ℝ)^2≤ Real.exp u:=by
  apply le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd dp h)) _)
  exact (Real.log_le_iff_le_exp (by positivity)).mp (by rw [Real.log_pow]; exact size)
 obtain ⟨d,dlo,loc⟩:=soft
 choose F wit l using fun v:InfinitePlace j.K=>
  freeze_reed e h i f v.embedding (by exact_mod_cast nlo) gap (loc m h) dlo up sm
    (fun p=> ((cheap p).arch _).trans (Real.exp_le_exp.mpr peb)) k (by exact_mod_cast klo) tiny
 exact ⟨F,wit,fun v=> (l v).mono cost le_rfl le_rfl⟩
open NSA.ShelfModel Filter
private lemma see34 {Γ:Type*} {F:Γ→Prop} {e:Prog.Env Γ} {j:Stage} {s:Sample→Γ}
  (h:readProp _ F e) (w:Models j e s):∀ᶠ l in base j,F (s l):=
 (tr_readProp _ _ _ _ w).mp h
private lemma give34 {Γ:Type*} {F:Γ→Prop} {e:Prog.Env Γ} {j:Stage} {s:Sample→Γ}
  (w:Models j e s) (h:∀ l,F (s l)):readProp _ F e:=
 (tr_readProp _ _ _ _ w).mpr (Eventually.of_forall h)
set_option maxHeartbeats 470000 in
private lemma ward34 {j:Stage} {J:Sample→EC.Job E} {f:Arr (GridM E) (field E).K}
  {Y:∀l,Grid (J l).d→(J l).K} (hj:Rep j (job E) J) (hf:Rep j f Y)
  (h:∀ p,Ward E (pebble E) 0 (f p)):∀ᶠ l in base j,∀ p,(J l).Ward ((J l).k^100) 0 (Y l p):=by
 exact ((ask (ad (ad sx (job E)) f) (∀ p,Ward E (pebble E) 0 (f p))).val.get
  (s:=fun l=>⟨⟨(),J l⟩,Y l⟩) ⟨⟨rfl,hj⟩,hf⟩).mp h
open NSA.ShelfModel Filter
private lemma readVal34 {Γ:Type*} {C:Context Γ} {Y:Obj} {d:Image C Y} {p:∀t,d.ty t}
  {j:Stage} {s:Sample→Γ} (w:C.valid j s):Rep j (d.pick p) (fun l=>p (s l)):=by
 unfold Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound w)
private lemma readClaim34 {Γ:Type*} {C:Context Γ} {p:Γ→Prop}
  {j:Stage} {s:Sample→Γ} (w:C.valid j s):Tr j (Pin21.pred C p) (fun l=>p (s l)):=
 tr_readProp _ _ _ _ (C.sound w)
section
variable {j:Stage} {R:Sample→Igneous.Rack} {J:Sample→EC.Job E} {I:∀l,(R l).Axis}
 {i:Axis} {F:Rule E} {v:Hue E} {ρ:Registry E} {z:GridM E} {a:Actor E}
 {T:∀l,InfinitePlace (J l).K→(R l).Actor (J l)→(R l).Actor (J l)}
 {V:∀l,InfinitePlace (J l).K} {B:∀l,(R l).Registry (J l)} {Z:∀l,Grid (J l).d}
 {A:∀l,(R l).Actor (J l)}
set_option maxHeartbeats 420000 in
private lemma getShift34 (hr:Rep j rack R) (hj:Rep j (job E) J)
  (hi:Rep j i I) (hz:Rep j z Z):
  Rep j (shift i z) (fun l=>nudge (I l) (Z l)):=by
 have goal34:=readVal34 (C:=(ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) z ⟨_,(prev (grid34 E))⟩)) (d:=(im (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) z ⟨_,(prev (grid34 E))⟩) (HPerm (Actor E)) ⟨_,(prev (prev (perm34 E)))⟩)) (p:=(fun t=>nudge t.1.2 t.2)) (j:=j) (s:=fun l=>⟨⟨⟨⟨(),R l⟩,J l⟩,I l⟩,Z l⟩) ⟨⟨⟨⟨rfl,hr⟩,hj⟩,hi⟩,hz⟩
 exact goal34
set_option maxHeartbeats 460000 in
private lemma getHit34 (hr:Rep j rack R) (hj:Rep j (job E) J)
  (hi:Rep j i I) (hf:Rep j F T) (hv:Rep j v V) (hb:Rep j ρ B) (hz:Rep j z Z):
  Tr j (hit34 i F v ρ z)
    (fun l=>∀a:(R l).Actor (J l),a.2.1=B l→nudge (I l) (Z l) a=T l (V l) a):=by
 have goal34:=readClaim34 (C:=(ad (ad (ad (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) F ⟨_,(prev (rule34 E))⟩) v ⟨_,(prev (prev (hue34 E)))⟩) ρ ⟨_,(prev (prev (prev (reg34 E))))⟩) z ⟨_,(prev (prev (prev (prev (grid34 E)))))⟩)) (p:=(by
  rintro ⟨⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,i⟩,F⟩,v⟩,ρ⟩,z⟩
  exact ∀ a,a.2.1=ρ→nudge i z a=F v a)) (j:=j) (s:=fun l=>⟨⟨⟨⟨⟨⟨⟨(),R l⟩,J l⟩,I l⟩,T l⟩,V l⟩,B l⟩,Z l⟩)
  ⟨⟨⟨⟨⟨⟨⟨rfl,hr⟩,hj⟩,hi⟩,hf⟩,hv⟩,hb⟩,hz⟩
 exact goal34
set_option maxHeartbeats 630000 in
private lemma useHit34 (hr:Rep j rack R) (hj:Rep j (job E) J)
  (hi:Rep j i I) (hf:Rep j F T) (hv:Rep j v V) (hb:Rep j ρ B) (hz:Rep j z Z) (hx:Rep j a A)
  (h:hit34 i F v ρ z) (ha:ifst (isnd a)=ρ):shift i z a=F v a:=by
 let D:=ad (ad sx rack) (job E)
 have d:D.valid j (fun l=>⟨⟨(),R l⟩,J l⟩):=⟨⟨rfl,hr⟩,hj⟩
 have hB:Rep j (Registry E) (fun l=>(R l).Registry (J l)):=(im D (Registry E)).val.get d
 have hP:Rep j (Pod E) (fun l=>(R l).Pod (J l)):=(im D (Pod E)).val.get d
 have hT:Rep j Tile (fun l=>(R l).Tile):=(im D Tile).val.get d
 have hV:Rep j (Hue E) (fun l=>InfinitePlace (J l).K):=(im D (Hue E)).val.get d
 have hm:Rep j (Actor E) (fun l=>(R l).Actor (J l)):=rep_prod hT (rep_prod hB hP)
 have he:=((rep_ifst hB hP (rep_isnd hT (rep_prod hB hP) hx)).eq_iff hb).mp ha
 have hk:=(getHit34 hr hj hi hf hv hb hz).mp h
 have l:=rep_hevalEq hm hm (getShift34 hr hj hi hz) hx
 have r:=rep_ieval hm hm (rep_ieval hV (rep_arr hm hm) hf hv) hx
 refine (l.eq_iff r).mpr ?_
 filter_upwards [hk,he] with k u w
 exact u (A k) w
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private lemma apply34 (i:Axis) (F:Rule E) (v:Hue E) (ρ:Registry E) (z:GridM E)
  (h:hit34 i F v ρ z) (a:Actor E) (ha:ifst (isnd a)=ρ):shift i z a=F v a:=by
 let D:=ad (ad sx rack) (job E)
 let C:=ad (ad (ad (ad (ad D i) F) v) ρ) z
 obtain ⟨j,s,g⟩:=(ad C a).ok
 exact useHit34 g.1.1.1.1.1.1.1.2 g.1.1.1.1.1.1.2 g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2
  g.1.1.2 g.1.2 g.2 h ha
open NSA.ShelfModel Filter
section
variable {j:Stage} {R:Sample→Igneous.Rack} {J:Sample→EC.Job E} {I:∀l,(R l).Axis}
 {i:Axis} {F:Rule E} {v:Hue E} {ρ:Registry E} {z:GridM E} {a:Actor E}
 {T:∀l,InfinitePlace (J l).K→(R l).Actor (J l)→(R l).Actor (J l)}
 {V:∀l,InfinitePlace (J l).K} {B:∀l,(R l).Registry (J l)} {Z:∀l,Grid (J l).d}
 {A:∀l,(R l).Actor (J l)}
variable {c:Hy ℕ} {d N:Sample→ℕ}
set_option maxHeartbeats 440000 in
private lemma getAim34 (hr:Rep j rack R) (hj:Rep j (job E) J)
  (hi:Rep j i I) (hc:Rep j c d) (hn:Rep j pencilWidthN N) (hf:Rep j F T):
  Tr j (aim34 i c F) (fun l=>∀v:InfinitePlace (J l).K,∀ρ:(R l).Registry (J l),
    ∃z:Grid (J l).d,(∀a:(R l).Actor (J l),a.2.1=ρ→nudge (I l) z a=T l v a)∧
      (J l).d* ‖E.auto ((J l).arch v.embedding) z‖≤(d l:ℝ)*(N l:ℝ)^8):=by
 have goal34:=readClaim34 (C:=(ad (ad (ad (ad (ra34 E) i ⟨_,(axis34 E)⟩) c ⟨_,constV⟩) pencilWidthN ⟨_,constV⟩) F ⟨_,(prev (prev (prev (rule34 E))))⟩)) (p:=(by
  rintro ⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,i⟩,c⟩,N⟩,F⟩
  exact ∀ v:InfinitePlace J.K,∀ ρ,∃ z:Grid J.d,(∀ a,a.2.1=ρ→nudge i z a=F v a)∧
    J.d* ‖E.auto (J.arch v.embedding) z‖≤c*(N:ℝ)^8)) (j:=j) (s:=fun l=>⟨⟨⟨⟨⟨⟨(),R l⟩,J l⟩,I l⟩,d l⟩,N l⟩,T l⟩)
  ⟨⟨⟨⟨⟨⟨rfl,hr⟩,hj⟩,hi⟩,hc⟩,hn⟩,hf⟩
 exact goal34
set_option maxHeartbeats 370000 in
private lemma getRay34 (hj:Rep j (job E) J) (hv:Rep j v V) (hz:Rep j z Z)
  (hc:Rep j c d) (hn:Rep j pencilWidthN N):
  Tr j (ray v z≤ c*(pencilWidthN:Hy ℝ)^8)
   (fun l=>(J l).d* ‖E.auto ((J l).arch (V l).embedding) (Z l)‖≤(d l:ℝ)*(N l:ℝ)^8):=by
 exact (ask (ad (ad (ad (ad (ad sx (job E)) v) z) c) pencilWidthN)
  (ray v z≤ c*(pencilWidthN:Hy ℝ)^8)).val.get
  (s:=fun l=>⟨⟨⟨⟨⟨(),J l⟩,V l⟩,Z l⟩,d l⟩,N l⟩) ⟨⟨⟨⟨⟨rfl,hj⟩,hv⟩,hz⟩,hc⟩,hn⟩
set_option maxHeartbeats 540000 in
private lemma deliver34 (hr:Rep j rack R) (hj:Rep j (job E) J)
   (hi:Rep j i I) (hc:Rep j c d) (hn:Rep j pencilWidthN N) (hf:Rep j F T)
   (hv:Rep j v V) (hb:Rep j ρ B) (h:aim34 i c F):
   ∃ z,hit34 i F v ρ z∧ ray v z≤ c*(pencilWidthN:Hy ℝ)^8:=by
 obtain ⟨r,_,e⟩:=reindex_of_eventually ((getAim34 hr hj hi hc hn hf).mp h)
 choose Z y b using fun l=>e l (V (r l)) (B (r l))
 have hg:Rep j (GridM E) (fun l=>Grid (J l).d):=
   (im (ad sx (job E)) (GridM E)).val.get (s:=fun l=>⟨(),J l⟩) ⟨rfl,hj⟩
 obtain ⟨z,hz⟩:=(hg.reidx r).exists_represented Z
 refine ⟨z,?_,?_⟩
 · exact (getHit34 (hr.reidx r) (hj.reidx r) (hi.reidx r) (hf.reidx r)
    (hv.reidx r) (hb.reidx r) hz).mpr (Eventually.of_forall y)
 · exact (getRay34 (hj.reidx r) (hv.reidx r) hz (hc.reidx r) (hn.reidx r)).mpr
    (Eventually.of_forall b)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
private lemma find34 (i:Axis) (c:Hy ℕ) (F:Rule E) (h:aim34 i c F):
  ∀ v ρ, ∃ z,hit34 i F v ρ z∧
   ray v z≤ c* (pencilWidthN:Hy ℝ)^8:=by
 intro v ρ
 let D:=ad (ad (ad sx rack) (job E)) i
 let C:=ad (ad (ad D c) pencilWidthN) F
 obtain ⟨j,s,g⟩:=(ad (ad C v) ρ).ok
 exact deliver34 g.1.1.1.1.1.1.1.2 g.1.1.1.1.1.1.2 g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2
  g.1.1.2 g.1.2 g.2 h
open NSA.ShelfModel Filter
section
variable {j:Stage} {R:Sample→Igneous.Rack} {J:Sample→EC.Job E} {I:∀l,(R l).Axis}
 {i:Axis} {F:Rule E} {v:Hue E} {ρ:Registry E} {z:GridM E} {a:Actor E}
 {T:∀l,InfinitePlace (J l).K→(R l).Actor (J l)→(R l).Actor (J l)}
 {V:∀l,InfinitePlace (J l).K} {B:∀l,(R l).Registry (J l)} {Z:∀l,Grid (J l).d}
 {A:∀l,(R l).Actor (J l)}
variable {c:Hy ℕ} {d N:Sample→ℕ}
variable {k:Hy ℕ} {K:Sample→ℕ} {U W:Sample→ℝ} {f:Arr (GridM E) (field E).K}
 {Y:∀l,Grid (J l).d→(J l).K} {M:ActorMat E} {L:∀l,(R l).Stage (J l)}
private lemma getSoft34 (hj:Rep j (job E) J) (hf:Rep j f Y):
  Tr j (Soft f) (fun l=>∃ x:ℕ,x≤4∧ ∀ (m:ℕ) [NeZero m] (h:m∣(J l).d),
   E.T.Localizes x (fun p=>(J l).incl (Y l (Grid.inc h p)))):=by
 unfold Soft Pin21.pred
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.P743Read.model hj) hf)
private lemma getBounds34 (hj:Rep j (job E) J) (hk:Rep j k K)
  (hu:Rep j (Q 700) U) (hn:Rep j pencilWidthN N) (hw:Rep j glazeCap W):
  Tr j (bounds34 E k) (fun l=>1≤U l∧ 2*Real.log (J l).d≤U l∧ 0+(((J l).k^100:ℕ):ℝ)≤U l∧
   20*((K l:ℝ)+1)*(U l+U l)≤W l∧ 100≤(N l:ℝ)∧ 2*(E.Cgeo:ℝ)^3<N l∧
   (K l:ℝ)≤N l∧ 4*((K l:ℝ)+1)*(U l+U l)≤(N l:ℝ)^2):=by
 unfold bounds34 Pin21.pred
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (NSA.P743Read.model₂ hj hk) hu) hn) hw)
set_option maxHeartbeats 480000 in
private lemma getPip34 (hr:Rep j rack R) (hj:Rep j (job E) J) (hi:Rep j i I)
  (hc:Rep j c d) (hf:Rep j f Y) (hk:Rep j k K):
  Rep j (pip i c f k) (fun l=>reed (d l) (I l) (fun p=>Y l p^K l)):=by
 have goal34:=readVal34 (C:=(ad (ad (ad (ad (ra34 E) c ⟨_,constV⟩) i ⟨_,(prev (axis34 E))⟩) f ⟨_,(prev (prev (field34 E)))⟩) k ⟨_,constV⟩)) (d:=(im (ad (ad (ad (ad (ra34 E) c ⟨_,constV⟩) i ⟨_,(prev (axis34 E))⟩) f ⟨_,(prev (prev (field34 E)))⟩) k ⟨_,constV⟩) (ActorMat E) ⟨_,(prev (prev (prev (prev (mat34 E)))))⟩)) (p:=(fun t=>reed t.1.1.1.2 t.1.1.2 (fun p=>t.1.2 p^t.2))) (j:=j) (s:=fun l=>⟨⟨⟨⟨⟨⟨(),R l⟩,J l⟩,d l⟩,I l⟩,Y l⟩,K l⟩)
  ⟨⟨⟨⟨⟨⟨rfl,hr⟩,hj⟩,hc⟩,hi⟩,hf⟩,hk⟩
 exact goal34
set_option maxHeartbeats 400000 in
private lemma getSpots34 (hr:Rep j rack R) (hj:Rep j (job E) J)
  (hn:Rep j pencilWidthN N) (hw:Rep j glazeCap W) (hf:Rep j F T) (hm:Rep j M L):
  Tr j (Spots F M) (fun l=>∀v:InfinitePlace (J l).K,
    Lantern (W l) (1/(N l:ℝ)) (-((N l:ℝ)^2)/4)
    (fun a b=>T l v a=T l v b) ((L l).map v.embedding)):=by
 have goal34:=readClaim34 (C:=(ad (ad (ad (ad (ra34 E) pencilWidthN ⟨_,constV⟩) glazeCap ⟨_,constV⟩) F ⟨_,(prev (prev (rule34 E)))⟩) M ⟨_,(prev (prev (prev (mat34 E))))⟩)) (p:=(by
  rintro ⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,n⟩,w⟩,F⟩,M⟩
  exact ∀ v:InfinitePlace J.K,Lantern w (1/(n:ℝ)) (-((n:ℝ)^2)/4)
    (fun a b=>F v a=F v b) (M.map v.embedding))) (j:=j) (s:=fun l=>⟨⟨⟨⟨⟨⟨(),R l⟩,J l⟩,N l⟩,W l⟩,T l⟩,L l⟩)
  ⟨⟨⟨⟨⟨⟨rfl,hr⟩,hj⟩,hn⟩,hw⟩,hf⟩,hm⟩
 exact goal34
set_option maxHeartbeats 660000 in
private lemma assemble34 (hr:Rep j rack R) (hj:Rep j (job E) J)
   (hi:Rep j i I) (hc:Rep j c d) (hf:Rep j f Y) (hk:Rep j k K)
   (hu:Rep j (Q 700) U) (hn:Rep j pencilWidthN N) (hw:Rep j glazeCap W)
   (cd:(Prog.readProp _ (fun ρ=> ρ.1.2∣ (EC.Job.d ρ.2)) (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty c) (Igneous.job E))))
   (soft:Soft f) (cheap:∀ p,Ward E (pebble E) 0 (f p)) (hb:bounds34 E k):
   ∃ F:Rule E,aim34 i c F∧ Spots F (pip i c f k):=by
 have ha:=see34 cd (NSA.P743Read.model₂ hc hj)
 have hs:=(getSoft34 hj hf).mp soft
 have hq:=ward34 hj hf cheap
 have ht:=(getBounds34 hj hk hu hn hw).mp hb
 obtain ⟨r,_,h⟩:=reindex_of_eventually (ha.and (hs.and (hq.and ht)))
 have u (l:Sample):=fin34 (j:=J (r l)) (R:=R (r l)) (k:=K (r l))
   (u:=U (r l)) (w:=W (r l)) (N:=N (r l)) (I (r l)) (Y (r l)) (h l).1 (h l).2.1 (h l).2.2.1
   (h l).2.2.2.1 (h l).2.2.2.2.1 (h l).2.2.2.2.2.1 (h l).2.2.2.2.2.2.1
   (h l).2.2.2.2.2.2.2.1 (h l).2.2.2.2.2.2.2.2.1 (h l).2.2.2.2.2.2.2.2.2.1 (h l).2.2.2.2.2.2.2.2.2.2
 choose A y w using u
 have hd:Rep j (Rule E) (fun l=>InfinitePlace (J l).K→(R l).Actor (J l)→(R l).Actor (J l)):=
   (im (ad (ad sx rack) (job E)) (Rule E)).val.get (s:=fun l=>⟨⟨(),R l⟩,J l⟩) ⟨⟨rfl,hr⟩,hj⟩
 obtain ⟨F,hF⟩:=(hd.reidx r).exists_represented A
 refine ⟨F,?_,?_⟩
 · exact (getAim34 (hr.reidx r) (hj.reidx r) (hi.reidx r) (hc.reidx r)
    (hn.reidx r) hF).mpr (Eventually.of_forall y)
 · exact (getSpots34 (hr.reidx r) (hj.reidx r) (hn.reidx r) (hw.reidx r) hF
    ((getPip34 hr hj hi hc hf hk).reidx r)).mpr (Eventually.of_forall w)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
private theorem make34 (i:Axis) (c:(fixed ℕ)) (cd:(Prog.readProp _ (fun ρ=> ρ.1.2∣ (EC.Job.d ρ.2)) (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty c) (Igneous.job E))))
  (f:(Arr (GridM E) ((field E).K))) (soft:Soft f) (cheap: ∀ p,Ward E (pebble E) 0 (f p))
  (k:(fixed ℕ)) (hb:bounds34 E k):
  ∃ F:Rule E,aim34 i c F∧ Spots F (pip i c f k):=by
 let D:=ad (ad sx rack) (job E)
 let C:=ad (ad (ad (ad (ad (ad (ad D i) c) f) k) (Q 700)) pencilWidthN) glazeCap
 obtain ⟨j,s,g⟩:=C.ok
 exact assemble34 g.1.1.1.1.1.1.1.1.2 g.1.1.1.1.1.1.1.2 g.1.1.1.1.1.1.2 g.1.1.1.1.1.2
  g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2 cd soft cheap hb
private theorem freeze (i:Axis) (c:(fixed ℕ)) (cd:(Prog.readProp _ (fun ρ=> ρ.1.2∣ (EC.Job.d ρ.2)) (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty c) (Igneous.job E))))
  (f:(Arr (GridM E) ((field E).K))) (soft:Soft f) (cheap: ∀ p,Ward E (pebble E) 0 (f p))
  (k:(fixed ℕ)) (ks:(k:(fixed ℝ))≤ tiltBudget* Q 1200* 2):
  ∃ F:Rule E,(∀ v ρ, ∃ z,(∀ a,ifst (isnd a)= ρ→ shift i z a= F v a)∧
   ray v z≤ c* (pencilWidthN:(fixed ℝ))^8)∧
    Spots F (pip i c f k):=by
 obtain ⟨F,a,b⟩:=make34 i c cd f soft cheap k (toBounds34 E ks)
 refine ⟨F,?_,b⟩
 intro v ρ
 obtain ⟨z,u,w⟩:=find34 i c F a v ρ
 exact ⟨z,apply34 i F v ρ z u,w⟩
lemma ray_nn (v:Hue E) (z:GridM E):0≤ ray v z:=by
 refine (ask (ad (ad (ad sx (job E)) v) z) _).use ?_
 rintro ⟨⟨⟨_,j⟩,v⟩,z⟩
 exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
private theorem frost_pip (i:Col) (c:(fixed ℕ)) (cd:(Prog.readProp _ (fun ρ=> ρ.1.2∣ (EC.Job.d ρ.2)) (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty c) (Igneous.job E))))
  (cp:price E r t i* (c:(fixed ℝ))^2≤ 1)
  (f:(Arr (GridM E) ((field E).K))) (soft:Soft f) (cheap: ∀ p,Ward E (pebble E) 0 (f p))
  (k:(fixed ℕ)) (ks:(k:(fixed ℝ))≤ tiltBudget* Q 1200* 2):
  Frost r t (pip (ipair r i) c f k):=by
 obtain ⟨F,w,l⟩:=freeze (ipair r i) c cd f soft cheap k ks
 refine ⟨F,fun v _ ρ=> ?_,l⟩
 obtain ⟨z,e,b⟩:=w v ρ
 refine ⟨i,z,fun a _=> e a, ?_⟩
 rw [pencilWidthN_cast] at b
 refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ray_nn ..) b 2)
  (price_pos E r t i).le).trans ?_
 rw [mul_pow,←pow_mul,←mul_assoc]
 exact mul_le_of_le_one_left (pow_nonneg (Q_pos 1000000000).le _) cp
abbrev icon (a:Note E):ActorMat E:=play (noteLine a)
private theorem price_le (ht: |t| ≤ clockCap) (i:Col):price E r t i≤ 1:=by
 have u:=clock_bound ht
 have h:=((rootB E (rowLevel r)).times (boostB (rowBit r))).times
  ((uJ _ 6).down u.1.le u.2.1)
 have m:=master_pos E
 refine (div_le_self (rowPrice_pos ..).le (one_le_pow₀ (colScale_size i).1)).trans ?_
 unfold Igneous.rowPrice Igneous.rowRate
 rw [div_le_iff₀ (pow_pos m _),one_mul,sq]
 simp only [mul_assoc]
 exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using (h.drop m (master_size E).2.1).le) m.le
set_option maxHeartbeats 900000 in
private theorem frost_tilt (ht: |t| ≤ clockCap) (i:Col) (k:Check):
   Frost r t (icon (tiltNote (peg E r i) k)):=by
 have e:icon (tiltNote (peg E r i) k)= pip (ipair r i) 1 (dew E) (checkPower k):=by
   refine (ask (ad (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) r) i) k) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,n⟩,r⟩,i⟩,k⟩
   simp only [reed,one_smul]; rfl
 rw [e]
 refine frost_pip r t i _ (by refine (ask (ad sx (job E)) _).use ?_;exact fun _=>one_dvd _) ?_ _ ?_ (fun _=> dew_ward _)
   _ (checkPower_bound k)
 · simpa using price_le (E:=E) r t ht i
 refine (ask (ad sx (job E)) _).use ?_
 rintro ⟨_,J⟩
 exact ⟨2,by decide,fun m _ h=> Job.drop_localizes _ h⟩
set_option maxHeartbeats 900000 in
private theorem frost_probe (i:Col) (c:(fixed ℕ)) (cd:(Prog.readProp _ (fun ρ=> ρ.1.2∣ (EC.Job.d ρ.2)) (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty c) (Igneous.job E))))
   (cp:price E r t i* (c:(fixed ℝ))^2≤ 1) (s:Hy Bool):
   Frost r t (icon (probeNote (c• peg E r i) s)):=by
 have e:icon (probeNote (c• peg E r i) s)=
    pip (ipair r i) c (pickRead (basicPick E s)) 1:=by
   refine (ask (ad (ad (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) c) r) i) s) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨⟨_,R⟩,J⟩,n⟩,c⟩,r⟩,i⟩,s⟩
   simp only [reed,pow_one]; rfl
 rw [e]
 refine frost_pip r t i c cd cp _ ?_ ((basic_blue E s).ward) 1 ?_
 · refine (ask (ad (ad sx (job E)) s) _).use ?_
   rintro ⟨⟨_,J⟩,s⟩
   exact ⟨4,le_rfl,fun _ _ h=> Spectral.basic_localizes_read _ s h⟩
 simpa using (show (1:Hy ℝ)≤2^tiltEnd from by refine (ask (ad sx tiltEnd) _).use ?_;exact fun _=>one_le_pow₀ one_le_two).trans tiltEnd_bounds.2
set_option maxHeartbeats 900000 in
open Score in
theorem proxy_frost (ht: |t| ≤ clockCap):
   (Harp.proxy E r t).Uses (fun a=> Frost r t (icon a)):=by
 intro b
 refine Range.add (Range.scale _ _ (Range.sum _ _ fun i=> ?_))
   (Range.pen r (frost_tilt r t ht))
 unfold stem; rw [Stencil.axis_rod]
 refine Range.chord _ _ _ fun j e s=> frost_probe r t i _ ?_ ?_ s
 · refine (ask (ad (ad sx (job E)) j) _).use ?_
   rintro ⟨⟨_,J⟩,j⟩
   exact pow_dvd_pow _ (Nat.le_of_lt_succ j.isLt)
 rcases e with k|e
 · rw [k,octave_zero]; simpa using price_le (E:=E) r t ht i
 · refine le_trans ?_ (e.trans (min_le_right ..))
   unfold octaveRate
   rw [Stencil.axis_rate]
   exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
end OAI.NumberTheory.RankCircuits.Glaze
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
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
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
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmc, AlmostEq → pec, AlmostLE → plc
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gr5
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hm5
private abbrev r5:=OAI.NumberTheory.RankCircuits.NSA.fixed ℝ
private abbrev n5:=OAI.NumberTheory.RankCircuits.NSA.fixed ℕ
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station.HighProjection
variable {z:Station} {g:Scale} {s t H:Slot} {p:HPrime} {k:(n5)}
private theorem lowLogInv51 (p:HPrime) (g:Scale):g.Mod p.log⁻¹:=by
 apply B35.down (B35.twoMod g) (inv_pos.mpr p.log_pos).le
 rw [inv_le_iff_one_le_mul₀ p.log_pos]
 linarith only [p.log_bounds.1]
private theorem bracket (rd:HitReads s t g) (p:HPrime) (k:(n5))
   (m M price:(r5))
   (lo:(plc g.v (hitCost' s t p k*m) (t.b*price)))
   (hi:(plc g.v (t.a*price) (hitCost s t p k*M))):
   t.ShareBracket g m M (t.t/((p.num^k)*s.t)) (price/(s.t*p.log)):=by
 have inv:g.Mod (s.t*p.log)⁻¹:=by rw [mul_inv]; exact rd.2.1.mul (lowLogInv51 p g)
 have i0:0≤(s.t*p.log)⁻¹:=(inv_pos.mpr (mul_pos s.t_pos p.log_pos)).le
 have e:(s.t*p.log)⁻¹*hitCost s t p k=1+t.t/((p.num^k)*s.t):=by
   unfold hitCost
   field_simp [s.t_pos.ne',p.log_pos.ne']
 have e':(s.t*p.log)⁻¹*hitCost' s t p k=1-t.t/((p.num^k)*s.t):=by
   unfold hitCost'
   field_simp [s.t_pos.ne',p.log_pos.ne']
 refine ⟨(div_pos t.t_pos (mul_pos (zero_lt_one.trans_le (one_le_num_pow p k)) s.t_pos)).le,?_,?_⟩
 · rw [← e',mul_assoc,div_eq_inv_mul,mul_left_comm t.b]
   exact AlmostLE.mul_left_nonneg lo i0 inv
 · rw [← e,mul_assoc,div_eq_inv_mul,mul_left_comm t.a]
   exact AlmostLE.mul_left_nonneg hi i0 inv
variable {X:z.C.Obj} {Y Z:z.H.Obj}
variable {P:RadialView X} {v:z.mat→(hm5 X X)} {R:X.Sub→Y.Sub}
variable {θ:(r5)} {E:RadialView Y} {f:(n5)→(hm5 Y Y)} {q:(hm5 Y Z)}
variable (a:z.HighProjection s t p k E f q)
include a
theorem upper_dim (r:RadialModel z.B R H P E)
  {i:(n5)} (fare:(plc z.sharp.v (hitCost s t p k) (z.fare p i)))
  (U:X.Sub):
  (q.image (R U)).dim≤(R (P.spread t U)).leak (f i).range:=
 r.project_upper a.slice (a.upper fare) U
theorem lower_dim (r:RadialModel z.B R H P E)
  {i:(n5)} (fare:(plc z.sharp.v (z.fare p i) (hitCost' s t p k)))
  (U:X.Sub):
  (R (P.hard t U)).leak (f i).range≤(q.image (R U)).dim:=
 r.project_lower (a.lower fare) U
theorem quote (v':VLModel z H p θ P v R E f)
   (r:t.RadSub H)
   (gd:g≤z.d) (rd:HitReads s t g) (mp:g.Mod p.log)
   {U:X.Sub} (um:g.Mod U.dim.val) (st:ScalarStableFor z v g U):
   P.HighQuote g s t p k U (q.image (R U)).dim.val:=by
 have tm:g.Mod θ:=by
   apply B35.down _ v'.error.1 v'.error.2
   rw [← r.t];exact rd.2.2.1.mul mp
 have dm (V:X.Sub) (le:V.dim≤U.dim):g.Mod V.dim.val:=by
   exact B35.down um V.dim_nonneg le
 apply bracket rd
 · by_cases c:0≤hitCost' s t p k
   · have fare:=z.step_approx v'.has c
     have cm:g.Mod (hitCost' s t p k):=(rd.1.sub (VF.N36.inv (one_le_num_pow p k) rd.2.2.1)).mul mp
     have l:=(v'.fee_range (U:=P.hard t U) gd tm cm c fare r inf_le_right
      (dm _ (Obj.Sub.dim_mono inf_le_left)) (st.slice_inf v'.action gd t.a t.b)).1
     exact AlmostLE.trans l (AlmostLE.of_le (mul_le_mul_of_nonneg_left
      (a.lower_dim v'.toRadialModel (AlmostEq.le (z.step_sharp v'.has c)) U) t.b_pos.le))
   · apply AlmostLE.of_le
     exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge c) (Obj.Sub.dim_nonneg _))
      (mul_nonneg t.b_pos.le (Obj.Sub.dim_nonneg _))
 · have c:=(hitCost_pos s t p k).le
   have fare:=z.step_approx v'.has c
   have cm:g.Mod (hitCost s t p k):=(rd.1.add (VF.N36.inv (one_le_num_pow p k) rd.2.2.1)).mul mp
   have h:=(v'.fee_range (U:=P.spread t U) gd tm cm c fare r (Hom.image_le_range ..)
     (dm _ (Hom.dim_image_le ..)) (st.slice_image v'.action gd t.a t.b)).2
   refine AlmostLE.trans (AlmostLE.of_le ?_) h
   exact mul_le_mul_of_nonneg_left (a.upper_dim v'.toRadialModel (AlmostEq.le (AlmostEq.symm (z.step_sharp v'.has c))) U) t.a_pos.le
theorem roll_le (sh:VLShape z H p θ E f) (hot:E.On H.a H.b) (r:t.RadSub H):
  Y.rollIm (4*z.G.res (hitDepth s t p))≤q.ker:=by
 let i:=z.step p (hitCost s t p k)
 have fare:(pec z.sharp.v (z.fare p i) (hitCost s t p k)):=
  z.step_sharp sh.has (hitCost_pos ..).le
 have mi:z.d.Mod (z.fare p i):=B35.approx (Scale.Tiny.mono fare (z.dg35.trans z.sharp_ge)) a.pairing.cost_mod
 refine le_trans (Y.rollIm_anti ?_) ((sh.roll_le hot mi).trans (a.upper (AlmostEq.le (AlmostEq.symm fare))))
 have dG:z.d≤z.G:=z.dg35
 have hc:=a.pairing.cost_mod.mono dG
 have hd:=a.pairing.depth_mod.mono dG
 have he:z.G.res (z.fare p i)=z.G.res (hitCost s t p k):=by
  exact (Scale.res_eq_iff (mi.mono dG) hc).mpr (Scale.Tiny.mono fare z.sharp_ge)
 have ht:z.G.Mod θ:=(B35.down (sh.live.mod.2.2.mul sh.bounds.2.1) sh.error.1 sh.error.2).mono dG
 have ha:z.G.Mod H.a⁻¹:=sh.live.mod.2.1.mono dG
 have h4:z.G.Mod 4:=by rw [show (4:Hy ℝ)=2+2 by norm_num]; exact (B35.twoMod z.G).add (B35.twoMod z.G)
 rw [sh.live.inRange.hrate,he,← Scale.res_add hc ht,← Scale.res_mul (hc.add ht) ha,
  ← Scale.res_ofNat 4 (G:=z.G),← Scale.res_mul h4 hd,
  Scale.res_le_iff ((hc.add ht).mul ha) (h4.mul hd),← div_eq_mul_inv]
 exact AlmostLE.of_le (a.pairing.high_depth r sh.error.2)
theorem lip (v':VLModel z H p θ P v R E f)
  (r:t.RadSub H) (U V:X.Sub):
  (q.image (R U)).leak (q.image (R V))≤(4*z.G.res (hitDepth s t p))*U.leak V:=
 v'.leak_image (a.roll_le v'.toVLShape v'.hot r) (mul_nonneg (by norm_num) (B35.nonneg (a.pairing.depth_mod.mono z.dg35) (hitDepth_pos ..).le)) U V
end Station.HighProjection
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station} {g:Scale} {s t L:Slot} {p:HPrime} {k:(n5)}
private theorem lowLogInv51 (p:HPrime) (g:Scale):g.Mod p.log⁻¹:=by
 apply B35.down (B35.twoMod g) (inv_pos.mpr p.log_pos).le
 rw [inv_le_iff_one_le_mul₀ p.log_pos]
 linarith only [p.log_bounds.1]
private theorem depth51 (h:z.Pairing s t p k):z.d.Mod (hitDepth' s t p):=by
 rw [hitDepth',div_eq_mul_inv]
 have tb:=B35.down h.high.mod.2.1 (inv_pos.mpr t.b_pos).le (inv_anti₀ t.a_pos t.lt.le)
 exact ((h.high.mod.2.2.sub h.low.mod.2.2).mul ((z.log_mod p h.has).mono z.gaps_d.1.le)).mul tb
private theorem low_bracket (h:z.Pairing s t p k) (gd:g≤z.d) (rd:HitReads s t g)
   (m M price:z.G.R)
   (l:z.G.res (hitDepth' s t p)*m≤price)
   (u:price≤z.G.res (hitDepth s t p)*M):
   s.ShareBracket g m.val M.val (s.t/t.t) (price.val/(t.t*p.log/(p.num^k))):=by
 have nz:p.num^k≠0:=(h.align.pos).ne'
 let K:=t.t*p.log/(p.num^k)
 have a:1+s.t/t.t=s.a/K*hitDepth s t p:=by
   unfold K hitDepth
   rw [h.left]
   field_simp [nz,s.a_pos.ne',p.log_pos.ne',t.t_pos.ne']
 have b:1-s.t/t.t=s.b/K*hitDepth' s t p:=by
   unfold K hitDepth'
   rw [h.right]
   field_simp [nz,s.b_pos.ne',p.log_pos.ne',t.t_pos.ne']
 have md:z.G.Mod (hitDepth s t p)∧z.G.Mod (hitDepth' s t p)∧
     0<K∧z.G.Mod (s.a/K)∧z.G.Mod (s.b/K):=by
   have inv:g.Mod t.t⁻¹:=rd.2.2.2.1
   have pm:z.d.Mod (p.num^k):=by
     have u:=h.high.mod.1.mul h.low.mod.2.1
     rwa [h.left,mul_inv_cancel_right₀ s.a_pos.ne'] at u
   have ki:z.d.Mod K⁻¹:=by
     unfold K;rw [inv_div,div_eq_mul_inv,mul_inv]
     exact pm.mul ((inv.mono gd).mul (lowLogInv51 p z.d))
   have sb:=B35.down ((B35.twoMod z.d).mul h.low.mod.1) s.b_pos.le s.b_le
   refine ⟨h.depth_mod.mono z.dg35,(depth51 h).mono z.dg35,div_pos (mul_pos t.t_pos p.log_pos) h.align.pos,?_,?_⟩
   · rw [div_eq_mul_inv];exact (h.low.mod.1.mul ki).mono z.dg35
   · rw [div_eq_mul_inv];exact (sb.mul ki).mono z.dg35
 obtain ⟨du,dl,k0,ma,mb⟩:=md
 have lm:(plc z.G.v (hitDepth' s t p*m.val) price.val):=
   AlmostLE.trans (AlmostEq.le (AlmostEq.mul_right (Scale.res_approx dl) m.mod)) (AlmostLE.of_le l)
 have um:(plc z.G.v price.val (hitDepth s t p*M.val)):=
   AlmostLE.trans (AlmostLE.of_le u) (AlmostEq.le (AlmostEq.symm (AlmostEq.mul_right (Scale.res_approx du) M.mod)))
 have drop {x y:(r5)} (_e:(plc z.G.v x y)):(plc g.v x y):=Scale.Tiny.mono _e (gd.trans z.dg35)
 have rearrange (x:(r5)):x*(price.val/K)=x/K*price.val:=by ring
 refine ⟨(div_pos s.t_pos t.t_pos).le,?_,?_⟩
 · rw [b,mul_assoc,rearrange]
   exact drop (AlmostLE.mul_left_nonneg lm (div_nonneg s.b_pos.le k0.le) mb)
 · rw [a,mul_assoc,rearrange]
   exact drop (AlmostLE.mul_left_nonneg um (div_nonneg s.a_pos.le k0.le) ma)
namespace LowProjection
variable {X:z.C.Obj} {Y Z:z.H.Obj}
variable {E:RadialView Y} {q:(hm5 Y Z)} {P:RadialView X} {R:X.Sub→Y.Sub}
variable (a:z.LowProjection s t p k E q)
include a
theorem depth_nonneg:0≤z.G.res (hitDepth s t p):=by
 exact B35.nonneg (a.pairing.depth_mod.mono z.dg35) (hitDepth_pos ..).le
theorem lip (r:BarModel z.B R) (U V:X.Sub):
  (q.image (R U)).leak (q.image (R V))≤z.G.res (hitDepth s t p)*U.leak V:=
 r.leak_image a.upper a.depth_nonneg U V
variable (r:RadialModel z.B R L P E)
include r
theorem upper_dim (U:X.Sub):
  (q.image (R U)).dim≤z.G.res (hitDepth s t p)*(P.spread s U).dim:=
 (r.project_upper a.slice a.upper U).trans (r.leak_le le_rfl a.depth_nonneg _)
theorem lower_dim (U:X.Sub):
  z.G.res (hitDepth' s t p)*(P.hard s U).dim≤(q.image (R U)).dim:=
 (r.le_leak le_rfl (by
   have d:=depth51 a.pairing
   exact B35.res (d.mono z.dg35) (z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le))
    (B35.far d z.gaps_d.2 z.gaps.2.2.1).le) _).trans
  (r.project_lower a.lower U)
theorem quote (gd:g≤z.d) (rd:HitReads s t g) (U:X.Sub):
  P.LowQuote g s t p k U (q.image (R U)).dim.val:=
 low_bracket a.pairing gd rd _ _ _ (a.lower_dim r U) (a.upper_dim r U)
end LowProjection
end Station
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {z:Station} {g:Scale} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable {p:HPrime}
namespace HitSide.Eligible
private theorem terms51 (n:HitSide) (L H:Slot):
  (n.nar L H).ell≤ n.error L H∧ L.t/H.t≤ n.error L H∧
  H.t/(hitRatio L H*L.t)≤n.error L H:=by
 have u:=(le_div_iff₀ (n.wide L H).ell_pos).mpr
   (mul_le_of_le_one_right (n.nar L H).ell_pos.le (n.wide L H).ell_lt.le)
 have a:=div_pos (n.nar L H).ell_pos (n.wide L H).ell_pos
 have b:=div_pos L.t_pos H.t_pos
 have c:0<H.t/(hitRatio L H*L.t):=div_pos H.t_pos (mul_pos (div_pos H.a_pos L.a_pos) L.t_pos)
 have d:=div_nonneg (inv_nonneg.mpr (trop_hsqrt (hsqrt (hitRatio L H))).1) (n.nar L H).ell_pos.le
 unfold error
 exact ⟨by linarith,by linarith,by linarith⟩
theorem low_error (e:n.Eligible L H p):
  (Grow 2 ((n.low L H p).ell+(n.low L H p).t/(n.high L H p).t) (n.error L H)):=by
 rw [e.low_ell,(n.low_sub ..).t,(n.high_sub ..).t]
 obtain ⟨a,b,_⟩:=terms51 n L H
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   rwa [abs_of_pos (n.nar L H).ell_pos,abs_of_pos (n.error_pos L H)]
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   rwa [abs_of_pos (div_pos L.t_pos H.t_pos),abs_of_pos (n.error_pos L H)]
theorem high_error (e:n.Eligible L H p):
  (Grow 2 ((n.high L H p).ell+
   (n.high L H p).t/((p.num^(1:(n5)))*(n.low L H p).t)) (n.error L H)):=by
 rw [B35.powOne,e.high_ell,(n.low_sub ..).t,(n.high_sub ..).t]
 obtain ⟨a,_,b⟩:=terms51 n L H
 have r:0<hitRatio L H:=div_pos H.a_pos L.a_pos
 have p0:0<p.num:=(half_pos r).trans_le e.num.1
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   rwa [abs_of_pos (n.nar L H).ell_pos,abs_of_pos (n.error_pos L H)]
 · refine ⟨1,?_⟩
   rw [pow_one,abs_of_pos (div_pos H.t_pos (mul_pos p0 L.t_pos)),abs_of_pos (n.error_pos L H),
    abs_of_pos (show (0:Hy ℝ)<2 from zero_lt_two),max_self]
   calc
    _≤ H.t/(hitRatio L H/2*L.t):=div_le_div_of_nonneg_left H.t_pos.le
     (mul_pos (half_pos r) L.t_pos) (mul_le_mul_of_nonneg_right e.num.1 L.t_pos.le)
    _= 2*(H.t/(hitRatio L H*L.t)):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left b zero_le_two
end HitSide.Eligible
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {κC:HX.Sig z.G} {C:HX z.G κC} {X:C.Obj} {P:RadialView X} {U:X.Sub} {f:HPrime→z.G.R}
private theorem good51 {s:Slot} (hs:s.Good z.d):s.Good z.G:=
 ⟨Slot.later35 hs.1 z.dg35,hs.2.1.mono z.dg35,hs.2.2.mono z.dg35⟩
namespace LowRead
variable (a:z.LowRead g n L H S P U f)
include a
theorem on:P.On L.a L.b:=(Classical.choose_spec a.sized).toOn
theorem locked (p:HPrime):P.Locked g (n.low L H p) U:=by
 cases n
 · exact a.on.locked_full g U
 · exact (a.split rfl).locked _
theorem hit (hp:p∈S):
  (Grow 2 ((f p).val-n.dim L H p*P.hlShare (n.low L H p) L U) (n.dim L H p*n.error L H)):=by
 have e:=a.cross.hit hp
 obtain ⟨_,sz⟩:=a.sized
 have h:=(a.prices hp).hit (a.cross.pairing hp) a.cross.low (n.low_sub ..)
  sz a.gd (a.reads.hit e) (a.locked p)
 rw [← HitSide.dim] at h
 exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans h (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _) e.low_error)
theorem len_hit (hp:p∈S):
  (Grow 2 ((f p).val-n.dim L H p*P.lenShare (n.low L H p) U) (n.dim L H p*n.error L H)):=by
 have e:=a.cross.hit hp
 obtain ⟨_,sz⟩:=a.sized
 have h:=(a.prices hp).len_hit (a.cross.pairing hp) a.cross.low (n.low_sub ..)
  sz (a.reads.hit e) (a.locked p)
 rw [← HitSide.dim] at h
 exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans h (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _) e.low_error)
private theorem term (p:HPrime) (hp:p∈S):
  (Grow 2 ((f p).val-n.term L H (fun x=>(P.hlUp L U x).val) (H.muOn H.a) p) (n.dim L H p*n.error L H)):=by
 rw [n.term_low];exact a.hit hp
theorem mass:L.AsMass z.G (fun x=>(P.hlUp L U x).val) L.nu (n.error L H):=by
 obtain ⟨_,sz⟩:=a.sized
 exact sz.hl_mass (good51 (z:=z) a.cross.goodSlots.1) a.cross.low.warm.inRange U (n.error_pos L H)
  (a.cross.err_regular.2.mono z.dg35)
variable [z.G.Light S]
theorem total:
  (Grow 2 ((Scale.sumOn S f).val-(P.hl L U).val*H.mu) (hitVolume L H*n.error L H)):=by
 have h:=a.cross.sum_total a.mass
  ((H.stencil_mu (n.error_pos L H).le).asMass z.G) f a.term a.legal
 rwa [H.muOn_sub,H.muOn_full,← Scale.R.val_sub,a.on.hlUp_full] at h
theorem inside {l r} (c:(n.wide L H).Cell l r):
  (Grow 2 ((Scale.sumOn (n.inside L H S l r) f).val-
   ((P.hlUp L U (n.pick L.b r)).val-(P.hlUp L U (n.pick L.a l)).val)*
    H.muOn (n.pick l H.a) (n.pick r H.b)) (hitVolume L H*n.error L H)):=by
 have h:=a.cross.sum_inside a.mass
  ((H.stencil_mu (n.error_pos L H).le).asMass z.G) f a.term c a.legal
 rwa [H.muOn_sub] at h
end LowRead
namespace HighRead
variable (a:z.HighRead g n L H S P U f)
include a
theorem on:P.On H.a H.b:=(Classical.choose_spec a.sized).toOn
theorem locked (p:HPrime):P.Locked g (n.high L H p) U:=by
 cases n
 · exact (a.split rfl).locked _
 · exact a.on.locked_full g U
theorem hit (hp:p∈S):
  (Grow 2 ((f p).val-n.dim L H p*P.lenShare (n.high L H p) U) (n.dim L H p*n.error L H)):=by
 have e:=a.cross.hit hp
 obtain ⟨_,sz⟩:=a.sized
 have h:=(a.prices hp).hit (a.cross.pairing hp) a.cross.high (n.high_sub ..)
  sz (a.reads.hit e) (a.locked p)
 rw [← HitSide.dim] at h
 exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans h (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _) e.high_error)
private theorem term (p:HPrime) (hp:p∈S):
  (Grow 2 ((f p).val-n.term L H (L.nuOn L.a) (fun x=>(P.lenUp U x).val) p) (n.dim L H p*n.error L H)):=by
 rw [n.term_high];exact a.hit hp
theorem mass:H.AsMass z.G (fun x=>(P.lenUp U x).val) H.mu (n.error L H):=by
 obtain ⟨_,sz⟩:=a.sized
 exact sz.len_mass (good51 (z:=z) a.cross.goodSlots.2) U (n.error_pos L H)
  (a.cross.err_regular.2.mono z.dg35)
variable [z.G.Light S]
theorem total:
  (Grow 2 ((Scale.sumOn S f).val-L.nu*U.dim.val) (hitVolume L H*n.error L H)):=by
 have h:=a.cross.sum_total ((L.stencil_nu (n.error_pos L H).le).asMass z.G)
  a.mass f a.term a.legal
 rwa [L.nuOn_sub,L.nuOn_full,← Scale.R.val_sub,a.on.lenUp_full] at h
theorem inside {l r} (c:(n.wide L H).Cell l r):
  (Grow 2 ((Scale.sumOn (n.inside L H S l r) f).val-
   L.nuOn (n.pick L.a l) (n.pick L.b r)*
    ((P.lenUp U (n.pick r H.b)).val-(P.lenUp U (n.pick l H.a)).val)) (hitVolume L H*n.error L H)):=by
 have h:=a.cross.sum_inside ((L.stencil_nu (n.error_pos L H).le).asMass z.G)
  a.mass f a.term c a.legal
 rwa [L.nuOn_sub] at h
end HighRead
end Station
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S A:NSA.Obj.{0}} [HIdx S]
variable {z:G.R} {b:Board S V} {d:Dial S V} {Y:V.Flag}
variable {m:(n5)} {x:HP S (HFin m)} {k l:(Arr S (fixed ℤ))}
set_option synthInstance.maxSize 2048 in
def Slip (z:G.R) (d:Dial S V) (Y:V.Flag):Prop:=
 ∀ ⦃k l⦄,LoadsRaw k→LoadsRaw l→
  Mist z ((d k*d l)• Y) (d (k+l)• Y)
structure Skid (z:G.R) (b:Board S V) (d:Dial S V) (Y:V.Flag):Prop
  extends Linen b Y where
 limit:gr5 ((G.res (Q 1000000))) (z) (1)
 tuned:b.Tuned d
 slip:Slip z d Y
lemma Trio.skid {e y} (t:Trio b d e y)
  (hy:Linen b Y) (hz:gr5 ((G.res (Q 1000000))) (z) (1)) (s:Slip z e Y):
  Skid z b d Y:=by
 refine ⟨hy,hz,t.gun,fun k l hk hl=> ?_⟩
 rw [t.gun_mul hk hl,t.gun_eq (hk.add hl),mul_smul,mul_smul (y (k+l))]
 exact (s hk hl).smul _
namespace Skid
open ShelfModel Filter
variable (h:Skid z b d Y)
include h
lemma add (hk:Ready x k) (hl:Ready x l):
  Mist z ((b.move d x k*b.move d x l)• Y) (b.move d x (k+l)• Y):=by
 rw [h.tuned.move_pair hk hl,h.tuned.move_rev (hk.add hl),smul_add]
 simp only [mul_smul (b.wheel d x _)]
 exact (h.slip hk.loads.driven hl.loads.driven).smul _
lemma forward (hk:Ready x k) {n:(n5)}
  (hb: ∀ i,0≤k i∧k i≤n) (hn:pmc (Q 1000000) ((n:(r5))) (m)):
  Mist z (b.move d x k• Y) Y:=by
 have s:=(dust_mist h.toLoft
  (h.tuned.draft_short (Scale.Mod.mono (QS_cmp 1000000).2 h.le) hk hb hn)).mono h.limit
 rw [mul_smul,mul_smul] at s
 have e:=(h.toLinen.shift hk.vol hk.loads.raw hk.free).mono h.limit
 replace s:=(s.trans (e.smul _)).trans (h.slip hk.node_raw hk.loads.driven).symm
 replace s:=s.smul (d (drive• hpNode x))⁻¹
 simp only [← mul_smul,inv_mul_cancel_left] at s
 have u:Mist z (b.wheel d x (-k)• Y) (d (drive• k)• Y):=by
  rw [Board.wheel_eq,neg_neg,mul_assoc]
  exact s
 rw [h.fueled.wheel_neg d hk] at u
 rw [h.tuned.move_rev hk]
 simpa only [← mul_smul,mul_inv_cancel,one_smul] using u.symm.smul (b.wheel d x k)
variable [Nonempty S]
set_option maxHeartbeats 800000 in
lemma short (hk:Ready x k)
  (hb: ∀ i,pmc (Q 1000000) ((k i:(r5))) (m)):
  Mist z (b.move d x k• Y) Y:=by
 obtain ⟨i,n,eq,max⟩: ∃ i,∃ n:(n5),(n:(r5))= |(k i:(r5))| ∧ ∀ j,-(n:(fixed ℤ))≤k j∧k j≤n:=by
  classical
  obtain ⟨j,A,hs⟩:=exists_rep_hy S
  obtain ⟨r,f,hf⟩:=(rep_arr hs (rep_std _ ℤ)).exists_rep k
  have ht:=hs.reidx r
  obtain ⟨q,_,hp⟩:=reindex_of_eventually (((rep_finite ht).mp (inferInstance:HFinite S).out).and
    ((tr_nonempty _ _ ht).mp (inferInstance:Nonempty S)))
  have hu:=ht.reidx q
  have hm:∀ i,∃ a,∀ t,(f (q i) t).natAbs≤(f (q i) a).natAbs:=by
    intro i
    letI:=(hp i).1
    letI:=(hp i).2
    exact Finite.exists_max (fun a=>(f (q i) a).natAbs)
  choose a ha using hm
  obtain ⟨i,hi⟩:=hu.exists_represented a
  obtain ⟨n,hn⟩:=(rep_std q.stage ℕ).exists_represented (fun u=>(f (q u) (a u)).natAbs)
  refine ⟨i,n,?_,?_⟩
  · have v:=phint (α:=ℝ) (rep_ieval hu (rep_std _ ℤ) (hf.reidx q) hi)
    rw [abs_eq_max_neg]
    apply ((phnat (α:=ℝ) hn).eq_iff (pmax v (pn v))).mpr
    exact Eventually.of_forall fun t=>by rw [← abs_eq_max_neg];simp
  · intro t
    obtain ⟨r',b',hb'⟩:=hu.exists_rep t
    have v:=rep_ieval (hu.reidx r') (rep_std _ ℤ) ((hf.reidx q).reidx r') hb'
    have u:=phnat (α:=ℤ) (hn.reidx r')
    constructor
    · apply (ple (pn u) v).mpr
      exact Eventually.of_forall fun t=>by have:=ha (r' t) (b' t);omega
    · apply (ple v u).mpr
      exact Eventually.of_forall fun t=>by have:=ha (r' t) (b' t);omega
 have hn:pmc (Q 1000000) ((n:(r5))) (m):=by
  rw [eq]
  exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (abs_abs _).le) (hb i)
 have r:Ready x (iconst S (n:(fixed ℤ))):=
  .const hk.vol x (by
    rw [hintCast_hnatCast]
    exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt hn).le) hk.vol)
 have a:=h.forward r (by
   intro i
   rw [iconst_apply]
   exact ⟨by rw [← hnatCast_zero (α:=ℤ)];exact hnatCast_le.mpr (zero_le),le_rfl⟩) hn
 have b':=h.forward (hk.add r) (n:=n+n)
  (by
   intro j
   rw [Arr.add_apply,iconst_apply,hnatCast_add]
   exact ⟨neg_le_iff_add_nonneg.mp (max j).1,add_le_add_left (max j).2 _⟩)
  (by rw [hnatCast_add];exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add hn hn)
 apply (a.symm.smul _).trans
 rw [← mul_smul]
 exact (h.add hk r).trans b'
lemma near (hk:Ready x k) (hl:Ready x l)
  (hb: ∀ i,pmc (Q 1000000) ((k i:(r5))-l i) (m)):
  Mist z (b.move d x k• Y) (b.move d x l• Y):=by
 have r:=hl.neg.add hk
 have a:=h.add hl r
 rw [add_neg_cancel_left,mul_smul] at a
 refine a.symm.trans ((h.short r ?_).smul _)
 intro i
 rw [show ((-l+k) i:(r5))=k i-l i by rw [Arr.add_apply,Arr.neg_apply,hintCast_add,hintCast_neg];ring]
 exact hb i
lemma glide_approx_add {u v w:(Arr S (r5))}
  (hu:Ready x (tickMany u)) (hv:Ready x (tickMany v))
  (hw:Ready x (tickMany w))
  (hm:pmc (Q 1000000) (1) ((m:(r5))))
  (hc: ∀ i,pmc (Q 1000000) (u i+v i-w i) (m*tick)):
  Mist z ((b.glide d x u*b.glide d x v)• Y) (b.glide d x w• Y):=by
 refine (h.add hu hv).trans (h.near (hu.add hv) hw fun i=> ?_)
 rw [show (tickMany u+tickMany v) i=ticks (u i)+ticks (v i) by rw [Arr.add_apply,tickMany_apply,tickMany_apply],tickMany_apply]
 rw [hintCast_add]
 have a:pmc (Q 1000000) (((ticks (u i):(r5))+ticks (v i)-ticks (w i))*tick) (m*tick):=by
  have sm:pmc (Q 1000000) tick (m*tick):=by
   intro g
   apply hm
   obtain ⟨n,q⟩:=g
   rw [abs_mul] at q
   exact ⟨n,by rw [abs_one,mul_one];exact (mul_le_mul_iff_left₀ (abs_pos.mpr tick_pos.ne')).mp q⟩
  have e (x:Hy ℝ):pmc (Q 1000000) (ticks x*tick-x) (m*tick):=
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ((ticks_phase x).trans (le_abs_self _))) sm
  have neg:pmc (Q 1000000) (-(ticks (w i)*tick-w i)) (m*tick):=
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (abs_neg _).le) (e (w i))
  convert OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.add (hc i) (e (u i))) (e (v i))) neg using 1
  ring
 intro g
 exact a (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul g (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _))
end Skid
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
private abbrev gridAt (f:Frame):=Inv.Palette.g (Frame.toPalette f)
namespace Input
open ShelfModel Filter Transfer.Prog
variable (z:Input) {I:NSA.Obj.{0}}
theorem packs [sm:z.G.Small I] (w:I→z.Reg) (hw:Legal w:=by solve_by_elim [legal_auto]):
  (Prog.readProp _ (fun q=> ∃ x:Finite q.1.1.1.2,q.1.2=(Shape.pi q.2)) (zu (fun q=>q.1.1.2→Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) (zu (fun q=>Type) ze I) z.2) ((Input.many z w).1)) (opack (fun i=>(w i).1)))):=by
 classical
 obtain ⟨j,f,X,hf,hi⟩:=pair_rep_hy z.f I
 obtain ⟨r,W,v⟩:=(rep_arr hi (zt (zv hf):Rep j z.shapes (fun i=>Shape (gridAt (f i))))).exists_rep (z.skeleton w)
 have u:Rep r.stage (z.many w).val (fun i=>if _:Finite (X (r i)) then Shape.pi (W i) else Shape.empty (gridAt (f (r i)))):=by
   rw [z.many_base w hw]
   exact zr (zp (zp (zv (zi hf r)) (zi hi r)) v)
 refine (tr_readProp _ _ _ _ (zp (zp (zp (zv (zi hi r)) (zi hf r)) u) v)).mpr ?_
 filter_upwards [(rep_finite (zi hi r)).mp sm.finite.out] with i k
 exact ⟨k,dif_pos k⟩
private theorem toSmall [a:z.knobs.Ar I]:z.G.Small I:=a.size
set_option synthInstance.maxSize 2048 in
instance [z.G.Small I]:z.knobs.Ar I:=⟨inferInstance⟩
section
set_option synthInstance.maxSize 2048 in
local instance cabLaunchInst0377x1:(fun {t:Sort _} (_:t)=>t) (@toSmall):= @toSmall
private theorem wLid:Legal (@HX.Knobs.id z.knobs):=
 legal_fun fun P a ha=>
 plot_read _ _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a i).val from ha))
private theorem wLcomp:Legal (@HX.Knobs.Arr.comp z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun _ r b hb=>
 plot_fun fun _ s c hc=>
 plot_fun fun _ t x hx=>
 plot_fun fun P u y hy=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r (s (t (u i))))).val from ((((ha.reindex r).reindex s).reindex t).reindex u))) (show Plot fun i:P=>(b (s (t (u i)))).val from (((hb.reindex s).reindex t).reindex u))) (show Plot fun i:P=>(c (t (u i))).val from ((hc.reindex t).reindex u))) (hx.reindex u)) hy)
private theorem wLpair:Legal (@HX.Knobs.Arr.pair z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun _ r b hb=>
 plot_fun fun _ s c hc=>
 plot_fun fun _ t x hx=>
 plot_fun fun P u y hy=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(c (t (u i))).val from ((hc.reindex t).reindex u))) (show Plot fun i:P=>(a (r (s (t (u i))))).val from ((((ha.reindex r).reindex s).reindex t).reindex u))) (show Plot fun i:P=>(b (s (t (u i)))).val from (((hb.reindex s).reindex t).reindex u))) (hx.reindex u)) hy)
private theorem wLfst:Legal (@HX.Knobs.fst z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun P r b hb=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
private theorem wLsnd:Legal (@HX.Knobs.snd z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun P r b hb=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
private theorem wLinl:Legal (@HX.Knobs.inl z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun P r b hb=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
private theorem wLinr:Legal (@HX.Knobs.inr z.knobs):=
 legal_fun fun _ a ha=>
 plot_fun fun P r b hb=>
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (show Plot fun i:P=>(a (r i)).val from (ha.reindex r))) (show Plot fun i:P=>(b i).val from hb))
private theorem wLpi:Legal (fun I [z.knobs.Ar I]=> @HX.Knobs.pi z.knobs I):=
 legal_fun fun _ X hX=>plot_fun fun _ r a _=>
  ((z.legal_many.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))
private theorem wLtuple:Legal (fun A I [z.knobs.Ar I]=> @HX.Knobs.tuple z.knobs A I):=
 legal_fun fun _ A hA=>plot_fun fun _ s X hX=>plot_fun fun _ r a _=>
  (((z.legal_tuple.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))).app
   ((hA.reindex s).reindex r)
private theorem wLeval:Legal (fun I [z.knobs.Ar I]=> @HX.Knobs.eval z.knobs I):=
 legal_fun fun _ X hX=>plot_fun fun _ r a _=>
  ((z.legal_eval.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))
private theorem wLdiag:Legal (fun I [z.knobs.Ar I]=> @HX.Knobs.diag z.knobs I):=
 legal_fun fun _ X hX=>plot_fun fun _ r a _=>
  ((z.legal_diag.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))
private theorem wLsingle:Legal (fun I [z.knobs.Ar I]=> @HX.Knobs.single z.knobs I):=
 legal_fun fun _ X hX=>plot_fun fun _ r a _=>
  ((z.legal_single.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))
private theorem wLsubtotal:Legal (fun I [z.knobs.Ar I]=> @HX.Knobs.subtotal z.knobs I):=
 legal_fun fun _ X hX=>plot_fun fun _ r a _=>
  ((z.legal_subtotal.map hX).reindex r).app (plot_proof fun i=>toSmall z (a:=a i))
open HX.Knobs
section
variable {j:Stage} {F:Sample→Frame}
variable {A B C:∀ i,Shape (gridAt (F i))}
private theorem wSh (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (gridAt (F i))):=zt (zv h)
private theorem wTy (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=zt (zp (zp (zv h) u) v)
private theorem wPd (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (z.pair a b).val (fun i=>(A i).prod (B i)):=zr (zp (zp (zv h) u) v)
private theorem wId (a:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A):
 Rep j (@HX.Knobs.id z.knobs a) (fun i=>(LinearMap.id:Shape.Hom (A i) (A i))):=
  zr (zp (zv h) u)
private theorem wZero (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (0:z.Map a b) (fun i=>(0:Shape.Hom (A i) (B i))):=zr (zp (zp (zv h) u) v)
private theorem wAdd (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B)
 {f g:z.Map a b} {x y:∀ i,Shape.Hom (A i) (B i)} (p:Rep j f x) (q:Rep j g y):
 Rep j (f+g) (fun i=>x i+y i):=zr (zp (zp (zp (zp (zv h) u) v) p) q)
set_option maxHeartbeats 500000 in
private theorem wComp (a b c:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B)
 (w:Rep j c.val C) {g:z.Map b c} {f:z.Map a b}
 {x:∀ i,Shape.Hom (B i) (C i)} {y:∀ i,Shape.Hom (A i) (B i)}
 (p:Rep j g x) (q:Rep j f y):
 Rep j (@HX.Knobs.Arr.comp z.knobs a b c g f) (fun i=>(x i).comp (y i)):=
   zr (zp (zp (zp (zp (zp (zv h) u) v) w) p) q)
set_option maxHeartbeats 500000 in
private theorem wPair (a b c:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B)
 (w:Rep j c.val C) {f:z.Map c a} {g:z.Map c b}
 {x:∀ i,Shape.Hom (C i) (A i)} {y:∀ i,Shape.Hom (C i) (B i)}
 (p:Rep j f x) (q:Rep j g y):
 Rep j (@HX.Knobs.Arr.pair z.knobs a b c f g) (fun i=>(x i).prod (y i)):=
   zr (zp (zp (zp (zp (zp (zv h) w) u) v) p) q)
private theorem wfst (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (@HX.Knobs.fst z.knobs a b)
  (fun i=>LinearMap.fst (Gems.Grid.𝕜 (gridAt (F i))) (A i).Sig (B i).Sig):=
  zr (zp (zp (zv h) u) v)
private theorem wsnd (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (@HX.Knobs.snd z.knobs a b)
  (fun i=>LinearMap.snd (Gems.Grid.𝕜 (gridAt (F i))) (A i).Sig (B i).Sig):=
  zr (zp (zp (zv h) u) v)
private theorem winl (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (@HX.Knobs.inl z.knobs a b)
  (fun i=>LinearMap.inl (Gems.Grid.𝕜 (gridAt (F i))) (A i).Sig (B i).Sig):=
  zr (zp (zp (zv h) u) v)
private theorem winr (a b:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (v:Rep j b.val B):
 Rep j (@HX.Knobs.inr z.knobs a b)
  (fun i=>LinearMap.inr (Gems.Grid.𝕜 (gridAt (F i))) (A i).Sig (B i).Sig):=
  zr (zp (zp (zv h) u) v)
end
private theorem wfst_inl (a b:z.knobs.Wire):
  (fst a b).comp (inl ..)=HX.Knobs.id a:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 exact ((z.wComp a (z.pair a b) a H u w u (z.wfst a b H u v) (z.winl a b H u v)).eq_iff
   (z.wId a H u)).mpr (Eventually.of_forall fun _=>rfl)
private theorem wfst_inr (a b:z.knobs.Wire):
  (fst a b).comp (inr ..)=0:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 exact ((z.wComp b (z.pair a b) a H v w u (z.wfst a b H u v) (z.winr a b H u v)).eq_iff
   (z.wZero b a H v u)).mpr (Eventually.of_forall fun _=>rfl)
private theorem wsnd_inl (a b:z.knobs.Wire):
  (snd a b).comp (inl ..)=0:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 exact ((z.wComp a (z.pair a b) b H u w v (z.wsnd a b H u v) (z.winl a b H u v)).eq_iff
   (z.wZero a b H u v)).mpr (Eventually.of_forall fun _=>rfl)
private theorem wsnd_inr (a b:z.knobs.Wire):
  (snd a b).comp (inr ..)=HX.Knobs.id b:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 exact ((z.wComp b (z.pair a b) b H v w v (z.wsnd a b H u v) (z.winr a b H u v)).eq_iff
   (z.wId b H v)).mpr (Eventually.of_forall fun _=>rfl)
private theorem wsum_id (a b:z.knobs.Wire):
  (inl a b).comp (fst ..)+(inr a b).comp (snd ..)=HX.Knobs.id _:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 have p:=z.wComp (z.pair a b) a (z.pair a b) H w u w (z.winl a b H u v) (z.wfst a b H u v)
 have q:=z.wComp (z.pair a b) b (z.pair a b) H w v w (z.winr a b H u v) (z.wsnd a b H u v)
 apply ((z.wAdd _ _ H w w p q).eq_iff (z.wId _ H w)).mpr
 apply Eventually.of_forall
 intro i
 apply LinearMap.ext
 rintro ⟨x,y⟩
 simp
private theorem wfst_pair {a b c:z.knobs.Wire} (f:z.knobs.Arr c a) (g:z.knobs.Arr c b):
  (fst ..).comp (f.pair g)=f:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 obtain ⟨t,C,c'⟩:=(z.wSh H).exists_rep c.val
 have H:=zi H t
 have u:=zi u t
 have v:=zi v t
 obtain ⟨m,U,p⟩:=(z.wTy c a H c' u).exists_rep f
 obtain ⟨n,V,q⟩:=(zi (z.wTy c b H c' v) m).exists_rep g
 have H:=zi (zi H m) n
 have u:=zi (zi u m) n
 have v:=zi (zi v m) n
 have c':=zi (zi c' m) n
 have p:=zi p n
 have w:=z.wPd a b H u v
 have l:=z.wPair a b c H u v c' p q
 exact ((z.wComp c (z.pair a b) a H c' w u (z.wfst a b H u v) l).eq_iff p).mpr
   (Eventually.of_forall fun _=>rfl)
private theorem wsnd_pair {a b c:z.knobs.Wire} (f:z.knobs.Arr c a) (g:z.knobs.Arr c b):
  (snd ..).comp (f.pair g)=g:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,X,x⟩:=(z.wSh h).exists_rep a.val
 obtain ⟨s,Y,v⟩:=(z.wSh (zi h r)).exists_rep b.val
 have H:=zi (zi h r) s
 have u:=zi x s
 have w:=z.wPd a b H u v
 obtain ⟨t,C,c'⟩:=(z.wSh H).exists_rep c.val
 have H:=zi H t
 have u:=zi u t
 have v:=zi v t
 obtain ⟨m,U,p⟩:=(z.wTy c a H c' u).exists_rep f
 obtain ⟨n,V,q⟩:=(zi (z.wTy c b H c' v) m).exists_rep g
 have H:=zi (zi H m) n
 have u:=zi (zi u m) n
 have v:=zi (zi v m) n
 have c':=zi (zi c' m) n
 have p:=zi p n
 have w:=z.wPd a b H u v
 have l:=z.wPair a b c H u v c' p q
 exact ((z.wComp c (z.pair a b) b H c' w v (z.wsnd a b H u v) l).eq_iff q).mpr
   (Eventually.of_forall fun _=>rfl)
section
open Classical
variable {j:Stage} {F:Sample→Frame} {X:Sample→Type}
variable {A:∀ i,Shape (gridAt (F i))} {W:∀ i,X i→Shape (gridAt (F i))}
private theorem wK (a:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (t:Rep j I X):
 Rep j (z.skeleton fun _:I=>a) (fun i (_:X i)=>A i):=
 opack_rep I z.shapes (fun _=>a.val) X (fun i=>Shape (gridAt (F i))) (fun i (_:X i)=>A i) t (z.wSh h) (fun _ r _ _=>zi u r)
variable [∀ i,Finite (X i)]
private theorem wM [z.G.Small I] (w:I→z.Reg) (hw:Legal w) (h:Rep j z.f F) (t:Rep j I X)
  (s:Rep j (z.skeleton w) W):
  Rep j (z.many w).val (fun i=>Shape.pi (W i)):=by
 rw [z.many_base w hw]
 have u:Rep j (z.pi₀ (z.skeleton w)) (fun i=>if _:Finite (X i) then Shape.pi (W i) else Shape.empty (gridAt (F i))):=
   zr (zp (zp (zv h) t) s)
 have e:(fun i=>if _:Finite (X i) then Shape.pi (W i) else Shape.empty (gridAt (F i)))=
    (fun i=>Shape.pi (W i)):=by
   funext i
   exact dite_eq_left (inferInstance:Finite (X i))
 rw [e] at u
 exact u
private theorem wMany [z.G.Small I] (a:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (t:Rep j I X):
 Rep j (z.many fun _:I=>a).val (fun i=>Shape.pi fun _:X i=>A i):=
 z.wM _ (legal_fun fun p _ _=>legal_auto a p) h t (z.wK a h u t)
private theorem wAt [z.G.Small I] (w:I→z.Reg) (hw:Legal w) (h:Rep j z.f F) (t:Rep j I X)
  (s:Rep j (z.skeleton w) W) {i:I} {k:∀ n,X n} (p:Rep j i k):
  Rep j (w i).val (fun n=>W n (k n)):=by
 letI:=Scale.Small.testable z.G I
 rw [← z.skeleton_apply w hw i]
 exact rep_ieval t (z.wSh h) s p
set_option maxHeartbeats 500000 in
private theorem wEval [z.G.Small I] (w:I→z.Reg) (hw:Legal w) (h:Rep j z.f F) (t:Rep j I X)
  (s:Rep j (z.skeleton w) W) {i:I} {k:∀ n,X n} (p:Rep j i k):
  Rep j (z.eval w i) (fun n=>LinearMap.proj (R:=(gridAt (F n)).𝕜) (φ:=fun l=>(W n l).Sig) (k n)):=by
 have m:=z.wM w hw h t s
 have a:=z.wAt w hw h t s p
 have v:Rep j (z.eval w i) (fun n=>want (Shape.Hom (Shape.pi (W n)) (W n (k n))) (LinearMap.proj (R:=(gridAt (F n)).𝕜) (φ:=fun l=>(W n l).Sig) (k n))):=
   zr (zp (zp (zp (zp (zp (zv h) m) a) t) s) p)
 simpa only [want_self] using v
set_option maxHeartbeats 500000 in
private theorem wSingle [z.G.Small I] (w:I→z.Reg) (hw:Legal w) (h:Rep j z.f F) (t:Rep j I X)
  (s:Rep j (z.skeleton w) W) {i:I} {k:∀ n,X n} (p:Rep j i k):
  Rep j (z.single w i) (fun n=>LinearMap.single (gridAt (F n)).𝕜 (fun l=>(W n l).Sig) (k n)):=by
 have m:=z.wM w hw h t s
 have a:=z.wAt w hw h t s p
 have v:Rep j (z.single w i) (fun n=>want (Shape.Hom (W n (k n)) (Shape.pi (W n))) (LinearMap.single (gridAt (F n)).𝕜 (fun l=>(W n l).Sig) (k n))):=
   zr (zp (zp (zp (zp (zp (zv h) a) m) t) s) p)
 simpa only [want_self] using v
private theorem wDiag [z.G.Small I] (a:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (t:Rep j I X):
  Rep j (z.diag I a) (fun n=>LinearMap.pi (fun _:X n=>(LinearMap.id:Shape.Hom (A n) (A n)))):=by
 have m:=z.wMany a h u t
 have v:Rep j (z.diag I a) (fun n=>want (Shape.Hom (A n) (Shape.pi fun _:X n=>A n))
    (LinearMap.pi (fun _:X n=>(LinearMap.id:Shape.Hom (A n) (A n))))):=
   zr (zp (zp (zp (zv h) u) m) t)
 simpa only [want_self] using v
private theorem wSub [z.G.Small I] (a:z.Reg) (h:Rep j z.f F) (u:Rep j a.val A) (t:Rep j I X)
  {p:IPred I} {P:∀ i,X i→Prop} (l:Rep j p P):
  Rep j (z.subtotal a p) (fun n=>finsum fun i=>if P n i then
    LinearMap.proj (R:=(gridAt (F n)).𝕜) (φ:=fun _:X n=>(A n).Sig) i else 0):=by
 have m:=z.wMany a h u t
 have v:Rep j (z.subtotal a p) (fun n=>want (Shape.Hom (Shape.pi fun _:X n=>A n) (A n))
    (finsum fun i=>if P n i then LinearMap.proj (R:=(gridAt (F n)).𝕜) (φ:=fun _:X n=>(A n).Sig) i else 0)):=
   zr (zp (zp (zp (zp (zv h) m) u) t) l)
 simpa only [want_self] using v
set_option maxHeartbeats 500000 in
private theorem wTup [z.G.Small I] (a:z.Reg) (w:I→z.Reg) (hw:Legal w) (h:Rep j z.f F)
  (u:Rep j a.val A) (t:Rep j I X) (s:Rep j (z.skeleton w) W)
  (f:∀ i,z.Map a (w i)) {D:∀ n,X n→GermKit.D}
  (d:Rep j (opack fun i=>ibox (f i)) D):
  Rep j (z.tuple f) (fun n=>LinearMap.pi fun i=>want (Shape.Hom (A n) (W n i)) (D n i).val):=by
 have m:=z.wM w hw h t s
 have v:Rep j (z.tuple f) (fun n=>want (Shape.Hom (A n) (Shape.pi (W n)))
    (LinearMap.pi fun i=>want (Shape.Hom (A n) (W n i)) (D n i).val)):=
   zr (zp (zp (zp (zp (zp (zv h) u) m) t) s) d)
 simpa only [want_self] using v
end
private theorem weval_diag {I:NSA.Obj.{0}} [ai:z.knobs.Ar I] (a:z.knobs.Wire) (i:I):
  (HX.Knobs.eval (fun _=> a) i).comp (HX.Knobs.diag _ _)=HX.Knobs.id a:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,A,u⟩:=(z.wSh (zi h r)).exists_rep a.val
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have u:=zi u l
 letI: ∀ n,Finite (X (r (s (l n)))):=fun n=>fin (s (l n))
 have m:=z.wMany a H u T
 have hl:Legal (fun _:I=>a):=legal_fun fun p _ _=>legal_auto a p
 have e:=z.wEval _ hl H T (z.wK a H u T) v
 have d:=z.wDiag a H u T
 exact ((z.wComp a _ a H u m u e d).eq_iff (z.wId a H u)).mpr (Eventually.of_forall fun _=>rfl)
private theorem wsubtotal_empty {I:NSA.Obj.{0}} [ai:z.knobs.Ar I] {a:z.knobs.Wire}:
  HX.Knobs.subtotal (I:=I) a IPred.emptyP=0:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,A,u⟩:=(z.wSh (zi h r)).exists_rep a.val
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 letI: ∀ n,Finite (X (r (s n))):=fun n=>fin (s n)
 have m:=z.wMany a H u T
 apply ((z.wSub a H u T (IPred.rep_emptyP T)).eq_iff (z.wZero _ _ H m u)).mpr
 exact Eventually.of_forall fun n=>by simp
set_option maxHeartbeats 600000 in
private theorem wsubtotal_plus {I:NSA.Obj.{0}} [ai:z.knobs.Ar I] (a:z.knobs.Wire)
  {p:IPred I} {i:I} (hi:i∉p):
  HX.Knobs.subtotal a (IPred.plus i p)=HX.Knobs.eval (fun _=>a) i+HX.Knobs.subtotal a p:=by
 classical
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,A,u⟩:=(z.wSh (zi h r)).exists_rep a.val
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have u:=zi u l
 obtain ⟨k,P,d⟩:=(rep_arr T (rep_std _ Prop)).exists_rep p
 have H:=zi H k
 have T:=zi T k
 have u:=zi u k
 have v:=zi v k
 letI: ∀ n,Finite (X (r (s (l (k n))))):=fun n=>fin (s (l (k n)))
 have m:=z.wMany a H u T
 have hl:Legal (fun _:I=>a):=legal_fun fun p _ _=>legal_auto a p
 have e:=z.wEval _ hl H T (z.wK a H u T) v
 have q:=z.wSub a H u T (IPred.rep_plus T v d)
 have y:=z.wAdd _ _ H m u e (z.wSub a H u T d)
 apply (q.eq_iff y).mpr
 filter_upwards [(tr_not _ _ (rep_truth (rep_ieval T (rep_std _ Prop) d v))).mp hi] with n hn
 letI:=Fintype.ofFinite (X (r (s (l (k n)))))
 simp only [finsum_eq_sum_of_fintype]
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (L (k n)))]
 rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (L (k n)))]
 rw [ite_eq_left (Or.inl rfl),ite_eq_right hn,zero_add]
 congr 1
 refine Finset.sum_congr rfl fun j hj=> ?_
 simp [(Finset.mem_erase.mp hj).1]
private theorem wcodiag_single {I:NSA.Obj.{0}} [ai:z.knobs.Ar I] (a:z.knobs.Wire) (i:I):
  (codiag I a).comp (HX.Knobs.single (fun _=>a) i)=HX.Knobs.id a:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,A,u⟩:=(z.wSh (zi h r)).exists_rep a.val
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have u:=zi u l
 letI: ∀ n,Finite (X (r (s (l n)))):=fun n=>fin (s (l n))
 have m:=z.wMany a H u T
 have hl:Legal (fun _:I=>a):=legal_fun fun p _ _=>legal_auto a p
 have e:=z.wSingle _ hl H T (z.wK a H u T) v
 have d:=z.wSub a H u T (IPred.rep_fullP T)
 apply ((z.wComp a _ a H u m u d e).eq_iff (z.wId a H u)).mpr
 apply Eventually.of_forall
 intro n
 letI:=Fintype.ofFinite (X (r (s (l n))))
 ext
 simp [finsum_eq_sum_of_fintype]
private theorem weval_single_self {I:NSA.Obj.{0}} [ai:z.knobs.Ar I]
  {w:I→z.knobs.Wire} {i:I} (hw:Legal w):
  (HX.Knobs.eval w i).comp (HX.Knobs.single w i)=HX.Knobs.id _:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,W,q⟩:=(rep_arr (zi t r) (z.wSh (zi h r))).exists_rep (z.skeleton w)
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have q:=zi q l
 letI: ∀ n,Finite (X (r (s (l n)))):=fun n=>fin (s (l n))
 have m:=z.wM w hw H T q
 have a:=z.wAt w hw H T q v
 have e:=z.wEval w hw H T q v
 have d:=z.wSingle w hw H T q v
 apply ((z.wComp _ _ _ H a m a e d).eq_iff (z.wId _ H a)).mpr
 exact Eventually.of_forall fun n=>by ext;simp
private theorem weval_single_of_ne {I:NSA.Obj.{0}} [ai:z.knobs.Ar I]
  {w:I→z.knobs.Wire} {i j:I} (ne:j≠i) (hw:Legal w):
  (HX.Knobs.eval w j).comp (HX.Knobs.single w i)=0:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j0,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,W,q⟩:=(rep_arr (zi t r) (z.wSh (zi h r))).exists_rep (z.skeleton w)
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have q:=zi q l
 obtain ⟨k,M,p⟩:=T.exists_rep j
 have H:=zi H k
 have T:=zi T k
 have q:=zi q k
 have v:=zi v k
 letI: ∀ n,Finite (X (r (s (l (k n))))):=fun n=>fin (s (l (k n)))
 have m:=z.wM w hw H T q
 have a:=z.wAt w hw H T q v
 have b:=z.wAt w hw H T q p
 have e:=z.wEval w hw H T q p
 have d:=z.wSingle w hw H T q v
 apply ((z.wComp _ _ _ H a m b e d).eq_iff (z.wZero _ _ H a b)).mpr
 filter_upwards [(tr_not _ _ (p.eq_iff v)).mp ne] with n hn
 ext
 simp [hn]
private theorem wTupleAt {g:Grid} {J:Type} {A:Shape g} {W:J→Shape g} {i:J} {D:J→GermKit.D}
  {Y:Shape.Hom A (W i)} (h:D i=GermKit.D.mk _ Y):
  (LinearMap.proj (R:=g.𝕜) (φ:=fun l=>(W l).Sig) i).comp
    (LinearMap.pi fun l=>want (Shape.Hom A (W l)) (D l).val)=Y:=by
 change want (Shape.Hom A (W i)) (D i).val=Y
 rw [h]
 exact want_self _ Y
set_option maxHeartbeats 850000 in
private theorem weval_tuple {I:NSA.Obj.{0}} [ai:z.knobs.Ar I] {a:z.knobs.Wire}
  {w:I→z.knobs.Wire} {f:∀ i,z.knobs.Arr a (w i)} {i:I} (hw:Legal w) (hf:Legal f):
  (HX.Knobs.eval w i).comp (HX.Knobs.tuple f)=f i:=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,W,q⟩:=(rep_arr (zi t r) (z.wSh (zi h r))).exists_rep (z.skeleton w)
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨l,L,v⟩:=T.exists_rep i
 have H:=zi H l
 have T:=zi T l
 have q:=zi q l
 letI: ∀ n,Finite (X (r (s (l n)))):=fun n=>fin (s (l n))
 obtain ⟨o,A,u⟩:=(z.wSh H).exists_rep a.val
 obtain ⟨b,D,d⟩:=(rep_arr (zi T o) (rep_std _ GermKit.D)).exists_rep (opack fun i=>ibox (f i))
 have H:=zi (zi H o) b
 have T:=zi (zi T o) b
 have q:=zi (zi q o) b
 have v:=zi (zi v o) b
 have u:=zi u b
 have a':=z.wAt w hw H T q v
 obtain ⟨p,Y,y⟩:=(z.wTy a _ H u a').exists_rep (f i)
 have H:=zi H p
 have T:=zi T p
 have q:=zi q p
 have v:=zi v p
 have u:=zi u p
 have d:=zi d p
 have a':=zi a' p
 letI: ∀ n,Finite (X (r (s (l (o (b (p n))))))):=fun n=>fin (s (l (o (b (p n)))))
 letI:=Scale.Small.testable z.G I
 have he:=rep_ieval T (rep_std _ GermKit.D) d v
 have hf':Legal (fun i=>ibox (f i)):=hf.boxed
 rw [opack_apply hf' i] at he
 have hy:=rep_ibox (z.wTy a _ H u a') y
 have e:=z.wEval w hw H T q v
 have m:=z.wM w hw H T q
 have d':=z.wTup a w hw H u T q f d
 apply ((z.wComp a _ _ H u m a' e d').eq_iff y).mpr
 filter_upwards [(he.eq_iff hy).mp rfl] with n hn
 exact wTupleAt hn
set_option maxHeartbeats 1200000 in
private theorem wcomp_codiag {I:NSA.Obj.{0}} [ai:z.knobs.Ar I]
  {a b:z.knobs.Wire} (f:z.knobs.Arr a b):
  f.comp (codiag I a)=(codiag I b).comp (block (fun _=>f)):=by
 have sm:z.G.Small I:=ai.size
 obtain ⟨j,F,X,h,t⟩:=pair_rep_hy z.f I
 obtain ⟨r,_,fin⟩:=reindex_of_eventually ((rep_finite t).mp sm.finite.out)
 obtain ⟨s,A,u⟩:=(z.wSh (zi h r)).exists_rep a.val
 have H:=zi (zi h r) s
 have T:=zi (zi t r) s
 obtain ⟨k,B,v⟩:=(z.wSh H).exists_rep b.val
 have H:=zi H k
 have T:=zi T k
 have u:=zi u k
 obtain ⟨l,Y,y⟩:=(z.wTy a b H u v).exists_rep f
 have H:=zi H l
 have T:=zi T l
 have u:=zi u l
 have v:=zi v l
 letI: ∀ n,Finite (X (r (s (k (l n))))):=fun n=>fin (s (k (l n)))
 have hla:Legal (fun _:I=>a):=legal_fun fun p _ _=>legal_auto a p
 have hlb:Legal (fun _:I=>b):=legal_fun fun p _ _=>legal_auto b p
 have ma:=z.wMany a H u T
 have mb:=z.wMany b H v T
 have ka:=z.wK a H u T
 have kb:=z.wK b H v T
 have sa:=z.wSub a H u T (IPred.rep_fullP T)
 have sb:=z.wSub b H v T (IPred.rep_fullP T)
 let Z:=z.many (fun _:I=>a)
 let g:=fun i:I=>f.comp (HX.Knobs.eval (fun _=>a) i)
 let D:=fun n (i:X (r (s (k (l n)))))=>GermKit.D.mk
    (Shape.Hom (Shape.pi fun _:X (r (s (k (l n))))=>A (k (l n))) (B (l n)))
    ((Y n).comp (LinearMap.proj (R:=(gridAt (F (r (s (k (l n)))))).𝕜)
     (φ:=fun _:X (r (s (k (l n))))=>(A (k (l n))).Sig) i))
 have d:Rep l.stage (opack fun i=>ibox (g i)) D:=by
   refine opack_rep _ _ _ _ _ _ T (rep_std _ GermKit.D) ?_
   intro i p U hp
   letI: ∀ n,Finite (X (r (s (k (l (p n)))))):=fun n=>fin (s (k (l (p n))))
   have e:=z.wEval _ hla (zi H p) (zi T p) (zi ka p) hp
   exact rep_ibox (zi (z.wTy Z b H ma v) p)
    (z.wComp Z a b (zi H p) (zi ma p) (zi u p) (zi v p) (zi y p) e)
 have tup:=z.wTup Z _ hlb H ma T kb g d
 have left:=z.wComp Z a b H ma u v y sa
 have right:=z.wComp Z _ b H ma mb v sb tup
 apply (left.eq_iff right).mpr
 apply Eventually.of_forall
 intro n
 letI:=Fintype.ofFinite (X (r (s (k (l n)))))
 apply LinearMap.ext
 intro x
 simp [D,finsum_eq_sum_of_fintype]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
instance:z.knobs.Coherent where
 legal_zero:=z.legal_zero
 legal_hadd:=z.legal_add
 legal_neg:=z.legal_neg
 legal_hsub:=z.legal_sub
 legal_prod:=z.legal_pair
 legal_id:=z.wLid
 legal_comp:=z.wLcomp
 legal_pair:=z.wLpair
 legal_fst:=z.wLfst
 legal_snd:=z.wLsnd
 legal_inl:=z.wLinl
 legal_inr:=z.wLinr
 legal_pi:=z.wLpi
 legal_tuple:=z.wLtuple
 legal_eval:=z.wLeval
 legal_diag:=z.wLdiag
 legal_single:=z.wLsingle
 legal_subtotal:=z.wLsubtotal
 fst_inl:=z.wfst_inl
 fst_inr:=z.wfst_inr
 snd_inl:=z.wsnd_inl
 snd_inr:=z.wsnd_inr
 sum_id:=z.wsum_id
 fst_pair:=z.wfst_pair
 snd_pair:=z.wsnd_pair
 eval_diag:=z.weval_diag
 subtotal_empty:=z.wsubtotal_empty
 subtotal_plus:=z.wsubtotal_plus
 eval_single_self:=z.weval_single_self
 eval_single_of_ne:=z.weval_single_of_ne
 codiag_single:=z.wcodiag_single
 eval_tuple:=z.weval_tuple
 comp_codiag:=z.wcomp_codiag
end
abbrev sig:HX.Sig z.G where
 toKnobs:=z.knobs
 arity:=inferInstance
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
variable {g:Grid} {C:Catalog g} {a b:Shape g}
set_option synthInstance.maxSize 2048 in
def Projects (x:Bundle C a) (y:Bundle C b) (f:a.Hom b):Prop:=
 ∃ i:y.l.I ↪ x.l.I,
  ∃ h: ∀ j,x.l.slot (i j)=y.l.slot j,
   ∀ v j,cast (congrArg (fun k=>(C.shape k).Sig) (h j)) (x.coords v (i j))=
    y.coords (f v) j
variable (F:Frame)
namespace Frame
set_option synthInstance.maxSize 2048 in
def normOre {a:Shape F.g} (x:Bundle F.C a):=
 x.l.total (fun k=>F.rate (.key k))
set_option synthInstance.maxSize 2048 in
def feeOre {a:Shape F.g} (x:Bundle F.C a):=
 x.l.total (fun k=>F.cost (.key k))
set_option synthInstance.maxSize 2048 in
def feeMap {a b:Shape F.g} (x:Bundle F.C a) (f:a.Hom b):Oracle.Reader:=
 F.reader.fresh ⟨x.ctx,none,0,Flow.Test.exact 1 (fun z i=>f (z i))⟩
end Frame
namespace Input
open ShelfModel Filter
variable (z:Input)
def Ore (a:z.Reg):NSA.Obj.{1}:=
 (Prog.readType _ (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.2)) q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1))
variable {a b:z.Reg}
set_option synthInstance.maxSize 2048 in
def countOre (x:z.Ore a):(r5):=(Prog.read _ (fun q=>ℝ) (fun q=>(↑(Gems.SlotList.size (Gems.Bundle.l q.2)):ℝ)) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.2)) q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) x) (r5) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a.1 _ (zt (zv b)) (fun c _ d=>zd x _ (zt (zp (zv (zi b c)) d)) (fun e _ i=>zb (zf (zp (zp (zv (zi (zi b c) e)) (zi d e)) i) (zs ℝ))))))))
set_option synthInstance.maxSize 2048 in
def Fine (x:z.Ore a):=z.G.Mod (z.countOre x)
section
variable {j:Stage} {f:Sample→Frame} {A:∀ i,Shape (gridAt (f i))} {X:∀ i,Bundle (f i).C (A i)}
private theorem oreSh (h:Rep j z.f f):Rep j z.shapes (fun i=>Shape (gridAt (f i))):=zt (zv h)
private theorem oreTy (h:Rep j z.f f) (ha:Rep j a.val A):
 Rep j (z.Ore a) (fun i=>Bundle (f i).C (A i)):=zt (zp (zv h) ha)
private theorem oreCnt (h:Rep j z.f f) (ha:Rep j a.val A) {x:z.Ore a} (e:Rep j x X):
 Rep j (z.countOre x) (fun i=>((X i).l.size:ℝ)):=zr (zp (zp (zv h) ha) e)
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
def prodOre (x:z.Ore a) (y:z.Ore b):z.Ore (z.pair a b):=
 (Prog.read _ (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.1.1.1.2)) (Shape.prod q.1.1.1.2 q.1.1.2)) (fun q=>Gems.Bundle.prod q.1.2 q.2) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.1.1.2)) q.1.2) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.1.2)) q.1.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) x) y) (z.Ore (z.pair a b)) (by
  obtain ⟨j,f,h⟩:=exists_rep_hy z.f
  obtain ⟨r,A,l⟩:=(z.oreSh h).exists_rep a.val
  obtain ⟨s,B,m⟩:=(z.oreSh (zi h r)).exists_rep b.val
  have g:=zi (zi h r) s
  obtain ⟨t,X,u⟩:=(z.oreTy (a:=a) g (zi l s)).exists_rep x
  obtain ⟨w,Y,v⟩:=(z.oreTy (a:=b) (zi g t) (zi m t)).exists_rep y
  have g':=zi (zi g t) w
  have l':=zi (zi (zi l s) t) w
  have m':=zi (zi m t) w
  have p:Rep w.stage (z.pair a b).val (fun i=>(A (s (t (w i)))).prod (B (t (w i)))):=
   zr (zp (zp (zv g') l') m')
  exact Prog.fits _ _ _ _ _ _
   (zp (zp (zp (zp (zv g') l') m') (zi u w)) v) (z.oreTy (a:=z.pair a b) g' p)))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem fine_prodOre {x:z.Ore a} {y:z.Ore b}
  (hx:z.Fine x) (hy:z.Fine y):z.Fine (z.prodOre x y):=by
 have:z.countOre (z.prodOre x y)=z.countOre x+z.countOre y:=by
  obtain ⟨j,f,h⟩:=exists_rep_hy z.f
  obtain ⟨r,A,l⟩:=(z.oreSh h).exists_rep a.val
  obtain ⟨s,B,m⟩:=(z.oreSh (zi h r)).exists_rep b.val
  have g:=zi (zi h r) s
  obtain ⟨t,X,u⟩:=(z.oreTy (a:=a) g (zi l s)).exists_rep x
  obtain ⟨w,Y,v⟩:=(z.oreTy (a:=b) (zi g t) (zi m t)).exists_rep y
  have g':=zi (zi g t) w
  have l':=zi (zi (zi l s) t) w
  have m':=zi (zi m t) w
  have p:Rep w.stage (z.pair a b).val (fun i=>(A (s (t (w i)))).prod (B (t (w i)))):=
   zr (zp (zp (zv g') l') m')
  have d:Rep w.stage (z.prodOre x y) (fun i=>(X (w i)).prod (Y i)):=
   zr (zp (zp (zp (zp (zv g') l') m') (zi u w)) v)
  apply ((z.oreCnt (a:=z.pair a b) g' p d).eq_iff
   (pa (z.oreCnt (a:=a) g' l' (zi u w)) (z.oreCnt (a:=b) g' m' v))).mpr
  apply Eventually.of_forall
  intro i
  have card:((X (w i)).prod (Y i)).l.size=(X (w i)).l.size+(Y i).l.size:=
   Fintype.card_sum
  exact (congrArg (fun n:ℕ=>(n:ℝ)) card).trans (Nat.cast_add _ _)
 unfold Fine
 rw [this]
 exact Scale.Mod.add hx hy
def normOre (x:z.Ore a):(r5):=
 (Prog.read _ (fun q=>ℝ) (fun q=>Frame.normOre q.1.1.2 q.2) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.2)) q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) x) (r5) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a.1 _ (zt (zv b)) (fun c _ d=>zd x _ (zt (zp (zv (zi b c)) d)) (fun e _ i=>zb (zf (zp (zp (zv (zi (zi b c) e)) (zi d e)) i) (zs ℝ))))))))
def feeOre (x:z.Ore a):(r5):=
 (Prog.read _ (fun q=>ℝ) (fun q=>Frame.feeOre q.1.1.2 q.2) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.2)) q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) x) (r5) (zc (fun _=>zx z.2 _ (zs Frame) (fun _ b=>zd a.1 _ (zt (zv b)) (fun c _ d=>zd x _ (zt (zp (zv (zi b c)) d)) (fun e _ i=>zb (zf (zp (zp (zv (zi (zi b c) e)) (zi d e)) i) (zs ℝ))))))))
set_option synthInstance.maxSize 2048 in
def feeMap (x:z.Ore a) (f:z.Map a b):Oracle.Read:=
 (Prog.read _ (fun q=>Oracle.Reader) (fun q=>Frame.feeMap q.1.1.1.1.2 q.1.2 q.2) (zu (fun q=>Shape.Hom q.1.1.2 q.1.2) (zu (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.1.2)) q.1.2) (zu (fun q=>Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1) b.1) x) f) Oracle.Read (zc (fun _=>zx z.2 _ (zs Frame) (fun _ c=>zd a.1 _ (zt (zv c)) (fun d _ e=>zd x _ (zt (zp (zv (zi c d)) e)) (fun i _ j=>zd b.1 _ (zt (zv (zi (zi c d) i))) (fun k _ l=>zd f _ (zt (zp (zp (zv (zi (zi (zi c d) i) k)) (zi (zi e i) k)) l)) (fun m _ n=>zb (zf (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) i) k) m)) (zi (zi (zi e i) k) m)) (zi l m)) (zi (zi j k) m)) n) (zt (zp (zv (zs Oracle.World)) (zs ℝ))))))))))))
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
private lemma strand_order {S L:Type} [Fintype S] [Finite L] [DecidableEq S]
  {m} (R:Rail S m) {k} (hk:R.Fits k) {power} (h:R.Affine power)
  {left right:S→ Bool} {d}
  (a: ∀ i j,left i→ right j→ d≤ (R.index i).val- (R.index j).val):
  UniversalOrder (Pas.strand L (stencil left* R.decode k))
    (Pas.strand L (R.encode* stencil right))
    Prod.snd (fun i=> power i.1) d:=by
 classical
 let:=Fintype.ofFinite L
 unfold UniversalOrder
 rw [show Fintype.ofFinite (S× L)= instFintypeProd S L from Subsingleton.elim ..]
 intro A _ I u hu i j
 convert R.strand_ideal hk h left right a I u hu i j using 1
 congr!
variable (z:Archive)
private theorem packeqLaw60 {A B:NSA.Obj} {f:A→ B} (g:Arr A B)
  (e: ∀ i,f i= g i):ipack f= g:=by
 apply arr_ext
 intro i
 exact (ipack_apply_of_internal (show IsInternal f from ⟨g,funext e⟩) i).trans (e i)
private def line60 (z:Archive):Arr z.main.L (Rest z):=by
 refine (im (ad (ad start z.Spect) (Rest z)) _).pick ?_
 rintro ⟨⟨_,S⟩,L⟩
 exact fun i=> i.2
private def volt60 (z:Archive) (k:Steps z):Arr z.main.L (fixed ℤ):=by
 refine (im (ad (ad (ad start z.Spect) (Rest z)) k) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,L⟩,a⟩
 exact fun i=> -a i.1
private lemma eq_line60 (z:Archive):core z= line60 z:=by
 apply packeqLaw60
 intro i
 exact (Pin21.ask (ad (ad (ad start z.Spect) (Rest z)) i) _).use fun _=> rfl
private lemma eq_volt60 (z:Archive) (k:Steps z):charge z (-k)= volt60 z k:=by
 apply packeqLaw60
 intro i
 change (-k) (ifst i)= volt60 z k i
 rw [Arr.neg_apply]
 exact (Pin21.ask (ad (ad (ad (ad start z.Spect) (Rest z)) k) i) _).use fun _=> rfl
private def plain60 (z:Archive) (P Q:zMat z.Spect) (k:Steps z) (d:(fixed ℕ)):=
 pred (ad (ad (ad (ad (ad (ad start z.Spect) (Rest z)) P) Q) k) d) (by
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,P⟩,Q⟩,k⟩,d⟩
  exact Finite I→ ∀ hfin:Finite (S× I),letI:=hfin; UniversalOrder (Pas.strand I P) (Pas.strand I Q) Prod.snd (fun i=> -k i.1) d)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 240000 in
private lemma lift60 (z:Archive) (P Q:zMat z.Spect) (k:Steps z) (d:(fixed ℕ))
  (p:plain60 z P Q k d):
  z.main.HasOrder (mast z P) (mast z Q) (line60 z) (volt60 z k) d:=by
 have f:HFinite (Rest z):=inferInstance
 have fin:HFinite z.main.L:=inferInstance
 revert p f
 refine (liftC ((Pin21.ask (ad (ad (ad (ad (ad (ad start z.Spect) (Rest z))
  P) Q) k) d) (HFinite z.main.L)).keep fin) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,P⟩,Q⟩,k⟩,d⟩,fin⟩ h f
 change Finite I→ ∀ hfin:Finite (S× I),letI:=hfin; UniversalOrder
  (Pas.strand I P) (Pas.strand I Q) Prod.snd (fun i=> -k i.1) d at h
 exact h f fin
namespace Rotor
variable {z} {m:(fixed ℕ)}
set_option maxHeartbeats 280000 in
private lemma sep60 {S:NSA.Obj.{0}} {D:Rotor S m} {l r:Swatch S} {d:(fixed ℕ)} (apart:D.Apart l r d):
 pred (ad (ad (ad (ad (ad (ad start S) m) D) l) r) d)
  (by
   rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,l⟩,r⟩,d⟩
   exact ∀ i j,l i→ r j→ d≤ (D.rail.index i).val- (D.rail.index j).val):=by
 unfold Apart at apart
 revert apart
 refine (Pin21.askM (ad (ad (ad (ad (ad (ad start S) m) D) l) r) d) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,l⟩,r⟩,d⟩ a
 exact a
variable {D:Rotor z.Spect m} {t:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 310000 in
lemma Valid.mast_order (h:D.Valid t) (s:D.Sized)
  {l r d} (apart:D.Apart l r d):
  z.main.HasOrder (mast z (zMask l* D.decode)) (mast z (D.encode* zMask r))
    (core z) (charge z (-D.k)) d:=by
 have p:=h.affine
 have g:=h.fits s
 rw [eq_line60,eq_volt60]
 apply lift60 z _ _ D.k
 have separated:=sep60 apart
 clear apart
 revert separated
 revert g
 revert p
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start z.Spect)
  (HIdx.idxFin (I:=z.Spect)) (HMatrix.finImage here))
  (HIdx.idxDec (I:=z.Spect)) (HMatrix.decImage here1))
  (Rest z)) m) D) l) r) d) pencilWidthN) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,fi⟩,de⟩,I⟩,m⟩,D⟩,l⟩,r⟩,d⟩,w⟩ p g apart f fg
 letI:Fintype S:=fi
 letI:DecidableEq S:=de
 letI:Finite I:=f
 change D.rail.Affine D.k at p
 change D.rail.Fits (w*w) at g
 change ∀ i j,l i→ r j→ d≤ (D.rail.index i).val- (D.rail.index j).val at apart
 change UniversalOrder (Pas.strand I (stencil l* D.rail.decode (w*w)))
  (Pas.strand I (D.rail.encode* stencil r)) Prod.snd (fun i=> -D.k i.1) d
 exact strand_order (L:=I) D.rail (k:=w*w) g (D.rail.affine_neg p) (left:=l) (right:=r) (d:=d) apart
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
open Filter Topology
namespace Mist
open Momentum MeasureTheory
open scoped ENNReal
variable (a) (k:Sector ι) (b:Band)
lemma through:
  (frame a).moment ((Frame.slab (frame a) b)∩ mom ι ⁻¹' k.cone)= b.ell* k.mass:=by
 let f:=(Ioo b.a b.b).indicator ENNReal.ofReal
 let γ:=(∫⁻ r,ENNReal.ofReal ((r^2)⁻¹)* f r).toReal
 have slice (U:Set (Slope ι)) (m:MeasurableSet U):
   (frame a).moment ((Frame.slab (frame a) b)∩ (Wind.slope∘ mom ι) ⁻¹' U)=
    γ* (angular ι).real U:=by
  let g:=U.indicator (fun _=> (1:ℝ≥0∞))
  let V:Set (Space ι):=(Frame.slab (frame a) b)∩ (Wind.slope∘ mom ι) ⁻¹' U
  have mV:MeasurableSet V:=((frame a).slab_cell b).isOpen.measurableSet.inter
   (m.preimage (measurable_slope.comp (mom ι).continuous.measurable))
  change (∫ p in V,mom ι p none ∂(Λ (Space ι)))= _
  rw [integral_eq_lintegral_of_nonneg_ae (f:=fun p=> mom ι p none) ((ae_restrict_mem mV).mono
   fun p hp=> (b.pos.trans hp.1.1).le) (by fun_prop),← lintegral_indicator mV]
  have fun_eq:
    V.indicator (fun p=> ENNReal.ofReal (mom ι p none))=
    fun p=> f (mom ι p none)* g (slope (mom ι p)):=by
   ext p
   rw [show V= (fun p=> mom ι p none) ⁻¹' Ioo b.a b.b∩
    (Wind.slope∘ mom ι) ⁻¹' U by rfl]
   simp only [indicator,mem_inter_iff,mem_preimage,Function.comp_apply,g,f]
   split_ifs with h<;> simp_all only [mul_one,mul_zero]<;> aesop
  rw [fun_eq,lambda_mul (f:=f) (g:=g) (Measurable.indicator (by fun_prop) measurableSet_Ioo)
   (fun r hr=> indicator_of_notMem (fun h:r∈ Ioo b.a b.b=> (b.pos.trans h.1).not_ge hr) _)
   (by unfold g; fun_prop),ENNReal.toReal_mul]
  unfold g
  rw [lintegral_indicator m,setLIntegral_const,one_mul]
  rfl
 have e:b.ell= γ:=by
  simpa [Frame.moment_slab] using slice _ MeasurableSet.univ
 have eq:(Frame.slab (frame a) b)∩ mom ι ⁻¹' k.cone= (Frame.slab (frame a) b)∩ (Wind.slope∘ mom ι) ⁻¹' (k:Set (Slope ι)):=by
  ext p
  rw [mem_inter_iff,mem_inter_iff,mem_preimage]
  exact and_congr_right fun hp=> Sector.cone_iff (b.pos.trans hp.1)
 rw [eq,e]
 exact slice _ k.compact.measurableSet
lemma through_limit:
   Tendsto (fun d=> (frame a).moment ((Frame.slab (frame a) b)∩ halo k d))
     (𝓝[>] (0:ℝ)) (𝓝 (b.ell*k.mass)):=by
 let f (p:(frame a).M):=mom ι p none
 have mf:Measurable f:=by change Measurable (fun p:Space ι=> mom ι p none); fun_prop
 have repr (U:Set (frame a).M) (m:MeasurableSet U):
     (frame a).moment ((Frame.slab (frame a) b)∩ U)= ∫ p in (Frame.slab (frame a) b),U.indicator f p ∂Λ (frame a).M:=by
   rw [integral_indicator m,Measure.restrict_restrict m,inter_comm U]
   rfl
 have mh (d:ℝ):MeasurableSet (halo k d):=
   isOpen_interior.measurableSet.preimage
     (measurable_const.add (mom ι).continuous.measurable)
 rw [← through a k b]
 simp_rw [fun d=> repr _ (mh d)]
 rw [repr _ (k.cone_closed.measurableSet.preimage (mom ι).continuous.measurable)]
 have top:Λ (frame a).M (Frame.slab (frame a) b)≠ ⊤ :=by
   rw [Frame.measure_slab]; exact ENNReal.ofReal_ne_top
 refine tendsto_integral_filter_of_dominated_convergence (fun _=> b.b)
   (Eventually.of_forall fun d=> (mf.indicator (mh d)).aestronglyMeasurable)
   (Eventually.of_forall fun d=> ?_)
   (integrableOn_const top)
   (Eventually.of_forall fun p=> tendsto_const_nhds.congr'
     ((halo_settles k p).mono fun d e=> ?_))
 · refine (ae_restrict_mem ((frame a).slab_cell b).isOpen.measurableSet).mono
     fun p hp=> ?_
   rw [Real.norm_eq_abs]
   by_cases hm:p∈ halo k d
   · rw [Set.indicator_of_mem hm]
     rw [abs_of_pos (show 0< f p from b.pos.trans hp.1)]
     exact hp.2.le
   · rw [Set.indicator_of_notMem hm,abs_zero]
     exact b.pos'.le
 · simp only [indicator]
   exact if_congr e.symm rfl rfl
end Mist
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
namespace Spot
def tagMap {X Y:Type} (f:X→ Y) (x:Spot ι X):Spot ι Y:=
 ⟨x.D,f x.tag,x.s,x.t⟩
lemma Good.tagMap {X Y:Type} {x:Spot ι X} (f:X→ Y) (h:x.Good):
 (x.tagMap f).Good:=⟨h.compact,h.cell,h.cs,h.ct⟩
end Spot
namespace Prism
open Laser
variable (P:Prism A)
def fleet:Fleet where
 I:=P.T.Bin× P.K
 finite:=Fintype.ofFinite _
 c k:=(P.F k.2).c
def bulb (s:P.fleet.Slot):Spot ι P.G.Port:=
 Sum.elim
  (fun x=> ((P.F s.1.2).x x.1 x.2).tagMap Sum.inl)
  (fun y=> ((P.F s.1.2).y y.1 y.2).tagMap Sum.inr)
  s.2
def screen (j:P.fleet.Entry):=(P.F j.1.2).z j.2.1 j.2.2
def weight (s:P.fleet.Slot):ℝ:=
 Sum.elim (fun _=> P.T.w) (fun _=> 1) s.2
def D (s:P.fleet.Slot):=zone s.1.1 (P.bulb s)
def Z (j:P.fleet.Entry):=zone j.1.1 (P.screen j)
def slot_score (s:P.fleet.Slot):=
 score s.1.1 (P.weight s) (P.F s.1.2).χ (P.bulb s)
def out_score (j:P.fleet.Entry):=
 score j.1.1 (P.T.w+ 1) (P.F j.1.2).χ (P.screen j)
def h (k:P.fleet.I):=P.T.c k.1* (1-2*P.T.q)* beat
def rate (s:P.fleet.Slot):=(P.F s.1.2).r s.2/ P.T.c s.1.1
namespace Valid
variable {P} {r:ℝ} (g:P.Valid r)
include g
lemma bulb_good (s):(P.bulb s).Good:=by
 rcases s with ⟨k,x|y⟩
 · exact ((g.facet k.2).gx ..).toGood.tagMap _
 · exact ((g.facet k.2).gy ..).toGood.tagMap _
lemma bulb_money (s):(P.bulb s).Offers ((P.F s.1.2).r s.2):=by
 rcases s with ⟨k,x|y⟩
 · exact ((g.facet k.2).gx ..).money
 · exact ((g.facet k.2).gy ..).money
lemma gz (j):Facet.GoodZ P.G P.T (P.screen j):=
 (g.facet j.1.2).gz j.2.1 j.2.2
lemma cover (s) (p) (hp:p∈ closure (P.D s)):
   ∃ i,(P.bulb s).tag= P.G.mark i∧
    mom ι p∈ (A.color i).cone∧ p.fst∈ Ioo (P.T.minima i) (2*P.T.minima i):=by
 have hx:u s.1.1 p∈ (P.bulb s).D:=home _ (g.bulb_good s) hp
 rw [← c_u s.1.1 p,← fst_u s.1.1 p]
 rcases s with ⟨k,x|y⟩
 · have f:=(g.facet k.2).gx x.1 x.2
   obtain ⟨i,e,v⟩:=f.cover _ hx
   refine ⟨.inl i,congrArg Sum.inl e.symm,Sector.smul (P.T.c_pos _).le v,?_⟩
   simpa [Tint.minima] using g.tint.in_x k.1 (f.shell _ hx)
 · have f:=(g.facet k.2).gy y.1 y.2
   obtain ⟨i,e,v⟩:=f.cover _ hx
   exact ⟨.inr i,congrArg Sum.inr e.symm,Sector.smul (P.T.c_pos _).le v,
    g.tint.in_y k.1 (f.shell _ hx)⟩
lemma z_ext (j) (p) (hp:p∈ closure (P.Z j)):
  p.fst∈ Ioo (1+10*P.T.q) (2-10*P.T.q):=by
 rw [← fst_u j.1.1 p]
 exact g.tint.middle _ ((g.gz j).shell _ (home _ (g.gz j).toGood hp))
variable (a)
def stencil:Stencil (frame a) P.fleet P.G.Port where
 D:=P.D
 Z:=P.Z
 slot s:=by
  refine ⟨zone_cell _ (g.bulb_good s),⟨P.T.δ,2,g.tint.δ_pos,
    by linarith only [g.tint.δ_le,g.tint.q_le,g.tint.q_pos]⟩,fun p hp=> ?_⟩
  obtain ⟨i,_,_,w⟩:=g.cover s p (subset_closure hp)
  change p.fst∈ Ioo P.T.δ 2
  rw [mem_Ioo]
  cases i
  · change _∈ Ioo (1:ℝ) (2*1) at w
    exact ⟨lt_trans (by linarith only [g.tint.δ_le,g.tint.q_le,g.tint.q_pos]) w.1,w.2.trans_le (by norm_num)⟩
  · change _∈ Ioo P.T.δ (2*P.T.δ) at w
    exact ⟨w.1,lt_trans w.2 (by linarith only [g.tint.δ_le,g.tint.q_le,g.tint.q_pos])⟩
 out j:=by
  refine ⟨zone_cell _ (g.gz j).toGood,⟨1,2,zero_lt_one,by norm_num⟩,fun p hp=> ?_⟩
  obtain ⟨x,y⟩:=g.z_ext j p (subset_closure hp)
  change 1< p.fst∧ p.fst< 2
  exact ⟨lt_trans (by linarith only [g.tint.δ_le,g.tint.q_le,g.tint.q_pos]) x,lt_trans y (by linarith only [g.tint.δ_le,g.tint.q_le,g.tint.q_pos])⟩
 tag s:=(P.bulb s).tag
 edge j:=P.G.parses (P.screen j).tag
 h:=P.h
 R:=P.rate
 q:=P.T.q
end Valid
end Prism
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→ Type} {β:W'→ Type} {ι:Type}
namespace Ctx.Reindex
variable {c d e f:Ctx α}
def cell (c:Ctx α) (i:c.I) (x:c.Ω):Sigma α:=⟨_,c.sym i x⟩
theorem cast_iff {s t:W} (h:s= t) (x:α s) (y:α t):
  cast (congrArg α h) x= y↔ (⟨s,x⟩:Sigma α)= ⟨t,y⟩:=by
 subst t; simp
theorem cell_eq (r:Reindex c d) (i:c.I) (x:c.Ω):
  cell c i x= cell d (r.a i) (r.b x):=
 (cast_iff (r.ha i) _ _).mp (r.hb i x)
def ofCell (a:c.I≃ d.I) (b:c.Ω≃ d.Ω)
   (ha: ∀ i,c.slot i= d.slot (a i))
   (hb: ∀ i x,cell c i x= cell d (a i) (b x)):
   Reindex c d:=
 ⟨a,b,ha,fun i x=> (cast_iff (ha i) _ _).mpr (hb i x)⟩
def refl (c:Ctx α):Reindex c c:=
 ⟨.refl _,.refl _,fun _=> rfl,fun _ _=> rfl⟩
def trans (r:Reindex c d) (s:Reindex d e):Reindex c e:=
 ofCell (r.a.trans s.a) (r.b.trans s.b)
  (fun i=> (r.ha i).trans (s.ha _))
  (fun i x=> (r.cell_eq i x).trans (s.cell_eq ..))
def symm (r:Reindex c d):Reindex d c:=
 ofCell r.a.symm r.b.symm
  (fun i=> by rw [r.ha,r.a.apply_symm_apply])
  (fun i x=> by rw [r.cell_eq,r.a.apply_symm_apply,r.b.apply_symm_apply])
def prod (r:Reindex c d) (s:Reindex e f):Reindex (c.prod e) (d.prod f):=
 ofCell (Equiv.sumCongr r.a s.a) (Equiv.prodCongr r.b s.b)
  (by rintro (i|j); exact r.ha i; exact s.ha j)
  (by rintro (i|j) x; exact r.cell_eq i x.1; exact s.cell_eq j x.2)
def pi [Fintype ι] {c d:ι→ Ctx α} (r: ∀ j,Reindex (c j) (d j)):
  Reindex (Ctx.pi c) (Ctx.pi d):=
 ofCell (Equiv.sigmaCongrRight fun j=> (r j).a) (Equiv.piCongrRight fun j=> (r j).b)
  (fun i=> (r i.1).ha i.2)
  (fun i x=> (r i.1).cell_eq i.2 (x i.1))
def map (ρ:Rename α β) (r:Reindex c d):
  Reindex (ρ.ctx c) (ρ.ctx d):=
 ofCell r.a r.b
  (fun i=> congrArg ρ.slot (r.ha i))
  (fun i x=> congrArg
   (fun z:Sigma α=> (⟨_,ρ.alphabet z.1 z.2⟩:Sigma β))
   (r.cell_eq i x))
theorem bag (r:Reindex c d):c.toSlotList.bag= d.toSlotList.bag:=
 (SlotList.bag_eq_iff ..).mpr ⟨r.a,r.ha⟩
end Ctx.Reindex
end OAI.NumberTheory.EllipticRank.Gems
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real
variable {x:Desk P α} {e:I→ Entry K} {f:J→ α→ 𝓞 K}
lemma width_exists [Finite α] [Finite J] (f:J→ α→ 𝓞 K):
  ∃ B:ℝ,0≤ B∧ ∀ j,Width (f j) B:=by
 let g (z:J× Arch K× α):= ‖z.2.1 (f z.1 z.2.2)‖
 obtain ⟨m,h⟩:=(Set.finite_range g).bddAbove
 refine ⟨max 0 m,le_max_left _ _,?_⟩
 intro j σ a
 exact (h (Set.mem_range_self (j,σ,a))).trans
  ((le_max_right _ _).trans (add_one_le_exp _ |>.trans' (by linarith)))
variable [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P] [Fintype J]
lemma tour {A:Type} [Fintype A]
  {b:A→ Band} {σ:Gal(K/ℚ)} {r d B ε:ℝ}
  (q: ∀ i,Offer P e (b i) σ r)
  (rate: ∀ i,d≤ r- (B+1)/(b i).a)
  (err: ∀ i,Fintype.card J* (100* Real.exp (-1)/(b i).a)≤ ε)
  (vine:Vineyard e x f) (hB:0≤ B) (width: ∀ j,Width (f j) B):
  ∃ y h,Move x y d (Fintype.card A* ε) h∧
    ∀ i j,y.Tag (b i) (hue σ∘ f j):=by
 classical
 suffices ∀ s:Finset A,∃ y h,Move x y d (s.card* ε) h∧
    ∀ i∈ s,∀ j,y.Tag (b i) (hue σ∘ f j) by simpa using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty=> exact ⟨x,0,by simpa using Move.refl x d,by simp⟩
 | @insert i s hi ih=>
  obtain ⟨y,h,m,ty⟩:=ih
  obtain ⟨z,n,tz⟩:=Offer.collection (q i) (m.keep vine) hB width le_rfl (rate i)
  rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine ⟨z,_,m.trans (n.mono (err i) le_rfl),?_⟩
  intro l hl j
  rcases Finset.mem_insert.mp hl with rfl|hl
  · exact tz j
  · exact n.tag (ty l hl j)
variable [PrismAPI] [Fintype I]
lemma at_rate (pnt:PNT.Basic) (sep:Separate e)
  (vine:Vineyard e x f) (inj:Separates f)
  {d:ℝ} (lt:d< mu e):
  d* x.e≤ x.ht:=by
 obtain ⟨r,dr,hr⟩:=exists_between lt
 obtain ⟨p,late⟩:=Pitch.sky_palette pnt P sep hr
 have:=x.finite
 let src:=Sweep.prime (Nat.card Gal(K/ℚ)) (by exact_mod_cast Nat.card_pos) pnt
  (fun v=> Unram K v∧ Distinct f v)
  ((cofinite_unram K).and (distinct_cofinite inj))
 obtain ⟨σ,v,A,fin,cover⟩:=src.cover p.δ p.depth (fun t σ=> Offer P e (p.tube t) σ r) late
 obtain ⟨B,hB,width⟩:=width_exists f
 let:=Fintype.ofFinite A
 have lim:Tendsto (fun ε:ℝ=> x.ht+ Fintype.card A* ε) (𝓝[>] 0) (𝓝 x.ht):=by
  simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
    from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul (Fintype.card A:ℝ)).const_add x.ht)
 apply ge_of_tendsto lim
 filter_upwards [self_mem_nhdsWithin] with ε (pos:0< ε)
 have ev: ∀ᶠ t:ℝ in atTop,d≤ r- (B+1)/exp t:=by
  have g:=((tendsto_const_nhds (x:=B+1)).div_atTop tendsto_exp_atTop).const_sub r
  rw [sub_zero] at g
  exact g.eventually (le_mem_nhds dr)
 have err: ∀ᶠ t:ℝ in atTop,Fintype.card J* (100* exp (-1)/exp t)≤ ε:=by
  have g:=((tendsto_const_nhds (x:=100* exp (-1))).div_atTop tendsto_exp_atTop).const_mul
    (Fintype.card J:ℝ)
  rw [mul_zero] at g
  exact g.eventually (ge_mem_nhds pos)
 obtain ⟨M,big⟩:=eventually_atTop.mp (ev.and err)
 obtain ⟨t,ht,c⟩:=cover M
 obtain ⟨y,h,m,tags⟩:=tour (fun i=> (ht i).2)
  (fun i=> (big _ (ht i).1).1) (fun i=> (big _ (ht i).1).2)
  vine hB width
 have hy:=extinct tags v.property.1 (v.property.2.hue σ) c
 have pay:=m.ht
 rw [hy,sub_zero] at pay
 linarith only [pay,y.ht_nonneg]
lemma high_sep (pnt:PNT.Basic) (sep:Separate e)
  (vine:Vineyard e x f) (inj:Separates f):
  mu e* x.e≤ x.ht:=
 le_of_tendsto ((show Tendsto id (𝓝[<] (mu e)) (𝓝 (mu e)) from
  tendsto_id'.mpr nhdsWithin_le_nhds).mul_const x.e)
  (eventually_mem_nhdsWithin.mono fun _ h=> at_rate pnt sep vine inj h)
omit [PrismAPI] [DeskTheory.Laws P] [Fintype I] [Fintype J] in
lemma image_vine {f:α→ J→ 𝓞 K} (vine:Vineyard e x (Function.swap f))
  {y} (im:Image x f y):
  Vineyard e y (fun j a=> a.val j):=
 fun i j=> carry_tagged (im.carry.comp (fun z=> z j)) (vine i j)
lemma high (pnt:PNT.Basic) (sep:Separate e) {f:α→ J→ 𝓞 K}
  (vine:Vineyard e x (Function.swap f)):
  mu e* x.H f≤ x.ht:=by
 obtain ⟨y,im⟩:=Grading.image x f
 rw [← im.e]
 exact (high_sep pnt sep (image_vine vine im) Subtype.val_injective).trans im.ht
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
lemma highSub [PrismAPI] [WAPI] [IsGalois ℚ K] [DeskTheory.Laws P]
  (pnt:PNT.Basic)
  {L:Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype I] [Fintype J]
  (x:Desk P α) (ι:L →+* K) (e:I→ Entry L) (sep:Separate e)
  (f:α→ J→ 𝓞 L)
  (tag: ∀ i j,x.SubTagged ι (e i) fun a=> f a j):
  mu e* x.H f≤ x.ht:=by
 classical
 let:=ι.toAlgebra
 let R:Gal(K/ℚ) →* Gal(L/ℚ):=AlgEquiv.restrictNormalHom L
 have onto:Function.Surjective R:=AlgEquiv.restrictNormalHom_surjective K
 choose s hs using fun x=> onto x
 let E (k:I× R.ker):Entry K:=
  ⟨s (e k.1).color* k.2.val,(e k.1).band,(e k.1).order⟩
 have law (k):R (E k).color= (e k.1).color:=by
  dsimp [E]
  rw [map_mul,hs,show R k.2.val= 1 from k.2.property,mul_one]
 have sepE:Separate E:=by
  rintro ⟨i,a⟩ ⟨j,b⟩ ne eqn
  have ij:i≠ j:=by
    rintro rfl
    exact ne (Prod.ext rfl (Subtype.ext (mul_left_cancel eqn)))
  exact sep ij ((law _).symm.trans ((congrArg R eqn).trans (law _)))
 let:=Fintype.ofFinite R.ker
 have W:wt K* Fintype.card R.ker= wt L:=by
  have card:=Subgroup.card_eq_card_quotient_mul_card_subgroup R.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective R onto).toEquiv,
    IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card] at card
  have nne:(Fintype.card R.ker:ℝ)≠ 0:=by positivity
  rw [wt,wt,card,Nat.cast_mul,mul_inv,mul_assoc,inv_mul_cancel₀ nne,mul_one]
 have μ:mu E= mu e:=by
  simp only [mu,Fintype.sum_prod_type,E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum,← mul_assoc,W]
 let g (z:J→ 𝓞 L):=RingOfIntegers.mapRingHom ι∘ z
 have inj:Function.Injective g:=by
  intro a b h
  funext j
  exact Subtype.ext (ι.injective (congrArg (fun z=> (z j:K)) h))
 rw [← μ,Desk.H,← x.ctx.ent_comp_eq inj]
 apply high pnt sepE
 have:=x.finite
 intro k j v F b hb
 let v':=v.2.comp (E k).color.toAlgHom.toRingHom
 refine World.Tag.map (f:=fun a=> f a j) ?_ ι v' rfl
 have eqn:v'.comp ι= (v.2.comp ι).comp (e k.1).color.toAlgHom.toRingHom:=by
  apply RingHom.ext
  intro z
  rw [← law k]
  exact congrArg v.2 ((E k).color.restrictNormal_commutes L z).symm
 rw [eqn]
 exact tag k.1 j v F b hb
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- B065 supplies Pas.Radio.Triple, including the Deck identities.
end
