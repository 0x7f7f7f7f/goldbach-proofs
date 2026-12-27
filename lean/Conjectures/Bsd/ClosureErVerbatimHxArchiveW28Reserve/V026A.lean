import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V025
import Conjectures.Bsd.ClosureDotPort02.HwThetaFourier
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin25
open ShelfModel Transfer Transfer.Prog
universe u v w z
open OAI.NumberTheory.RankCircuits.NSA.Pin21
variable {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v}
abbrev sx:=start
theorem pv25 {p:Prop} (h:p):p:=h
theorem dataW {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
 {f:∀ t,A t} {h:Fits Δ A f e I} {b:Γ→Type v}
 {g:∀ t,b t} (he:Model C e s) (eq:(fun t=>A (s t))=b) (eg:HEq (fun t=>f (s t)) g):
 Val C (read Δ A f e I h) (a:=b) g:=by
 subst b
 obtain rfl:=eq_of_heq eg
 exact dataV he
theorem pushW {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {x:I} {s:Γ→Δ}
 {b:Γ→Type v} {y:∀ t,b t} {z:∀ t,A (s t)} (he:Model C e s) (hx:Val C x y)
 (eq:b=fun t=>A (s t)) (ez:HEq y z):
 Model C (push Δ A I e x) (fun t=>⟨s t,z t⟩):=by
 subst b
 obtain rfl:=eq_of_heq ez
 exact pushV he hx
theorem laterVal {x:I} {f g:∀ t,a t} (h:Val C x f) (e:f=g):Val C x g:= e ▸ h
theorem unaryV {A:Type v} {B:Type w} {x:Hy A} {f:A→B} {a:Γ→A}
 (h:Val C x a):Val C (Lift.map f x) (fun t=>f (a t)):=⟨fun w=>Lift.rep_map f (h.get w)⟩
theorem binaryV {A:Type v} {B:Type w} {D:Type z} {x:Hy A} {y:Hy B}
 {f:A→B→D} {a:Γ→A} {b:Γ→B} (h:Val C x a) (k:Val C y b):
 Val C (Lift.map₂ f x y) (fun t=>f (a t) (b t)):=⟨fun w=>Lift.rep_map₂ f (h.get w) (k.get w)⟩
theorem trueV {x:Hy Prop} {a:Γ→Prop} (h:Val C x a):
 Rel C (Truth x) a:=⟨fun w=>rep_truth (h.get w)⟩
theorem packV {J:Obj.{w}} {b:Γ→Type w} {p:I→J}
 {q:∀ t:Sigma a,b t.1} (h:Val C I a) (k:Val C J b)
 (l:∀ x,Val (extend C x h) (p x) (a:=fun t=>b t.1) q):
 Val C (opack p) (a:=fun t=>a t→b t) (fun t x=>q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact opack_rep _ _ _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w) (k.get w)
  (fun x r y g=>(l x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
abbrev im (C:Context Γ) (I:Obj.{v}) (d:Image C I:=by
 constructor
 repeat' first
  | apply here | apply here1 | apply here2
  | (solve | repeat' first | apply here | apply backV | apply underV | rfl)
  | apply constV | apply emptyV | apply pushW | apply proofV
  | apply dataW | apply typeV | apply propV | apply eqV | apply andV | apply orV
  | apply unaryV | apply binaryV | apply trueV | apply packV
  | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
  | apply everyV | apply someV | apply underV | apply backV | (intro;apply laterV) | (intro;apply laterVal)
  | (solve | intro t; first | exact pv25 t.2 | exact pv25 t.1.2 | exact pv25 t.1.1.2 | exact pv25 t.1.1.1.2 | exact pv25 t.1.1.1.1.2 | infer_instance | (letI h:=t.2;letI g:=t.1.2;infer_instance))
  | (dsimp only;rfl) | rfl
 all_goals try rfl
 all_goals try (simp only[Sigma.casesOn];rfl)
 all_goals try rfl):=d
abbrev ask (C:Context Γ) (p:Prop) (d:Claim C p:=by
 constructor
 repeat' first
  | apply here | apply here1 | apply here2
  | (solve | repeat' first | apply here | apply backV | apply underV | rfl)
  | apply constV | apply emptyV | apply pushW | apply proofV
  | apply dataW | apply typeV | apply propV | apply eqV | apply andV | apply orV
  | apply unaryV | apply binaryV | apply trueV | apply packV
  | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
  | apply everyV | apply someV | apply underV | apply backV | (intro;apply laterV) | (intro;apply laterVal)
  | (solve | intro t; first | exact pv25 t.2 | exact pv25 t.1.2 | exact pv25 t.1.1.2 | exact pv25 t.1.1.1.2 | exact pv25 t.1.1.1.1.2 | infer_instance | (letI h:=t.2;letI g:=t.1.2;infer_instance))
  | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
 all_goals try rfl
 all_goals try (simp only[Sigma.casesOn];rfl)
 all_goals try rfl):=d
abbrev ad (C:Context Γ) {I:Obj.{v}} (x:I) (d:Image C I:=by exact im _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin25
end
namespace OAI.NumberTheory.RankCircuits
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA (Hy Arr ProdObj)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→PMuch
-- OAI.NumberTheory.RankCircuits.Harp.Frame
noncomputable section
private abbrev sr25:=ad sx Igneous.rack
private abbrev se25 (E:EC.Env):=ad sr25 (Igneous.job E)
namespace NSA.P743Read
section
open ShelfModel Transfer Transfer.Prog
variable {A B C:Type*} {j:Stage} {x:Hy A} {y:Hy B} {a:Sample→A} {b:Sample→B}
def env (x:Hy A):=push Unit (λ _=>A) (fixed A) empty x
def env₂ (x:Hy A) (y:Hy B):=
 push _ (λ _=>B) (fixed B) (env x) y
lemma model (h:Rep j x a):
  Models j (env x) (λ i=>⟨(),a i⟩):=
 models_push _ (λ _=>A) (fixed A) empty x _ a models_empty h
lemma model₂
  (h:Rep j x a) (k:Rep j y b):
  Models j (env₂ x y) (λ i=>⟨⟨(),a i⟩,b i⟩):=
 models_push _ (λ _=>B) (fixed B) (env x) y _ b (model h) k
abbrev map (f:A→B):=Lift.map f
abbrev map₂ (f:A→B→C):=Lift.map₂ f
def typeOf (f:A→Type*) (x:Hy A):Obj:=
 readType _ (λ p:(Σ _:Unit,A)=>f p.2) (env x)
def typeOf₂ (f:A→B→Type*) (x:Hy A) (y:Hy B):Obj:=
 readType _ (λ p:(Σ _:(Σ _:Unit,A),B)=>f p.1.2 p.2) (env₂ x y)
def pred (f:A→Prop) (x:Hy A):Prop:=
 readProp _ (λ p:(Σ _:Unit,A)=>f p.2) (env x)
lemma mapRep (f:A→B) (h:Rep j x a):
  Rep j (map f x) (λ i=>f (a i)):=Lift.rep_map f h
lemma mapRep₂
  (f:A→B→C) (h:Rep j x a) (k:Rep j y b):
  Rep j (map₂ f x y) (λ i=>f (a i) (b i)):=Lift.rep_map₂ f h k
lemma predRep (f:A→Prop) (h:Rep j x a):
  Tr j (pred f x) (λ i=>f (a i)):=
 tr_readProp _ (λ p:(Σ _:Unit,A)=>f p.2) (env x) _ (model h)
end
section
open ShelfModel Transfer Transfer.Prog
variable {A:Type*}
abbrev pred₂ {B:Type*} (p:A→B→Prop) (x:Hy A) (y:Hy B):=
 Truth (map₂ p x y)
lemma predRep₂ {B:Type*} {j:Stage} {x:Hy A} {y:Hy B}
  {a:Sample→A} {b:Sample→B} (f:A→B→Prop) (h:Rep j x a) (k:Rep j y b):
  Tr j (pred₂ f x y) (λ i=>f (a i) (b i)):=rep_truth (mapRep₂ f h k)
variable (F:A→Type*) (x:Hy A)
abbrev Root (A:Type*):=Σ _:Unit,A
abbrev Ext {A:Type*} (F:A→Type*):=Σ s:Root A,F s.2
lemma objRep {j:Stage} {a:Sample→A} (h:Rep j x a):
  Rep j (typeOf F x) (λ i=>F (a i)):=
 rep_readType _ (λ p:Root A=>F p.2) (env x) _ (model h)
def extend (u:typeOf F x):=
 push _ (λ p:Root A=>F p.2) (typeOf F x) (env x) u
variable {F x}
variable {j:Stage} {a:Sample→A} {u v:typeOf F x} {b c: ∀ i,F (a i)}
lemma extModel (h:Rep j x a) (k:Rep j u b):
  Models j (extend F x u) (λ i=>⟨⟨(),a i⟩,b i⟩):=
 models_push _ (λ p:Root A=>F p.2) (typeOf F x) (env x) u
  (λ i=>⟨(),a i⟩) b (model h) k
variable (F x)
lemma bundle (u:typeOf F x):
  ∃ j, ∃ a:Sample→A, ∃ b: ∀ i,F (a i),Rep j x a∧Rep j u b:=by
 have ⟨j,a,h⟩:=exists_rep_hy x
 have ⟨r,b,k⟩:=(objRep F x h).exists_rep u
 exact⟨_,_,b,h.reidx r,k⟩
end
section
open ShelfModel Transfer Transfer.Prog
variable {A B:Type*} (F:A→Type*) (x:Hy A)
def atIndex (f: ∀ a,B→F a) (y:Hy B):typeOf F x:=
 read _ (λ s:(Σ _:Root A,B)=>F s.1.2) (λ s=>f s.1.2 s.2)
  (env₂ x y) (typeOf F x) (by
   have ⟨j,a,b,h,k⟩:=pair_rep_hy x y
   exact fits _ _ _ _ _ _ (model₂ h k) (objRep F x h))
def action (f: ∀ a,B→F a→F a) (y:Hy B) (u:typeOf F x):typeOf F x:=
 read _ (λ s:(Σ _:Ext F,B)=>F s.1.1.2) (λ s=>f s.1.1.2 s.2 s.1.2)
  (push _ (λ _=>B) (fixed B) (extend F x u) y) (typeOf F x) (by
   have ⟨j,a,b,h,k⟩:=bundle F x u
   have ⟨r,c,l⟩:=(rep_std j B).exists_rep y
   have m:=extModel (h.reidx r) (k.reidx r)
   exact fits _ _ _ _ _ _ (models_push _ (λ _=>B) (fixed B) _ y _ c m l)
    (objRep F x (h.reidx r)))
end
section
open ShelfModel Transfer Filter
variable {A B C D:Type*}
lemma pred_in {j:Stage} {x:Hy A} {a:Sample→A}
  (f:A→Prop) (h:Rep j x a):pred f x↔ ∀ᶠ i in base j,f (a i):=predRep f h
lemma neq_std {j:Stage} {x:Hy A} {a:Sample→A} (h:Rep j x a) (v:A)
  (hx:x≠std v): ∀ᶠ i in base j,a i≠v:=
 (tr_not _ _ (h.eq_iff (rep_std j v))).mp hx
end
section
open ShelfModel Transfer
lemma finPow (n:Hy Nat):Nonempty (typeOf Fin (map₂ (· ^ ·) (std (2:Nat)) n)):=by
 have ⟨j,a,h⟩:=exists_rep_hy n
 exact (tr_nonempty _ _ (objRep Fin _ (mapRep₂ (· ^ ·) (rep_std j (2:Nat)) h))).mpr
   (.of_forall λ _=> by infer_instance)
end
section
lemma simpleMono {g x:fixed ℝ} (hp:0< x)
  (h:PMuch g 1 x):1≤x:=by
 have h' :=Growth.Much.abs_lt h
 rw[abs_one,abs_of_pos hp] at h'
 exact h'.le
open Transfer
set_option maxHeartbeats 1200000 in
lemma ltIndex {n:fixed Nat} (i:HFin n):hval i< n:=
 by
   have ⟨_,_,_,h,k⟩:=bundle Fin n i
   exact (predRep₂ (· < ·) (rep_hval h k) h).mpr (.of_forall λ _=>Fin.isLt _)
set_option maxHeartbeats 1200000 in
lemma indexLeg {n:fixed Nat}:Legal (@hval n):=by
 apply legal_fun
 intro I u hu
 unfold hval
 apply Transfer.Prog.plot_read
 apply Transfer.Prog.plot_push
 · exact (legal_all _).plot
 · exact hu
set_option maxHeartbeats 1200000 in
lemma indexSuccLeg {n:fixed Nat}:Legal (λ i:HFin n=>hval i+1):=by
 apply legal_fun
 intro I u hu
 have h:=indexLeg.map hu
 exact Lift.plot_map₂ (· + ·) h (legal_all (1:Hy Nat)).plot
end
end NSA.P743Read
namespace Ramp
open NSA Growth ScaleSeq
private lemma costScale {x g:Hy ℝ} (p:0≤x) (e:x≤g):Grow g x 1:=
 ⟨1,by rw[abs_of_nonneg p,pow_one,abs_one,mul_one];exact e.trans ((le_abs_self g).trans (le_max_right _ _))⟩
private lemma qG {i j:ℕ} (e:i≤j):Grow (Q j) (Q i) 1:=
 costScale (Q_pos i).le (Q_strictMono.monotone e)
private lemma gp {g x:Hy ℝ} (a:Grow g x 1) (n:ℕ):Grow g (x^n) 1:=by
 simpa only[one_pow] using a.pow n
private lemma gm {g x y:Hy ℝ} (a:Grow g x 1) (b:Grow g y 1):Grow g (x*y) 1:=by
 simpa only[one_mul] using a.mul b
private lemma gd {g x y:Hy ℝ} (p:Grow g x 1) (h:Much g 1 y):Much 2 x y:=
 λ q=>p.trans_much h q.weaken
private lemma gn {g:Hy ℝ} (n:ℕ):Grow g n 1:=by
 simpa only[nsmul_eq_mul,mul_one] using Grow.nsmul (g:=g) 1 n
private lemma gl {g:Hy ℝ}:Grow g (hlog 2) 1:=
 Grow.of_abs_le (by rw[abs_one,abs_of_nonneg ((by norm_num:(0:Hy ℝ)≤1/2).trans hlog_two.1)];exact hlog_two.2)
end Ramp
namespace Harp
open NSA Growth ScaleSeq Igneous
private lemma rate25 {m d b e s l g:Hy ℝ} (mp:0<m) (ep:0<e) (lp:0<l)
 (ds:1≤d) (bs:1≤b) (lo:l⁻¹≤s) (hi:s≤l) (ml:Much g 1 m)
 (gl:Grow g l 1) (gd:Grow g d 1) (gb:Grow g b 1)
 (ge:Grow g e 1) (gi:Grow g e⁻¹ 1):
 m⁻¹^2≤m*d*b*e/m^2*s^2∧Much l (m*d*b*e/m^2*s^2) 1:=by
 have sp:0<s:=(inv_pos.mpr lp).trans_le lo
 have dp:=zero_lt_one.trans_le ds
 have bp:=zero_lt_one.trans_le bs
 constructor
 · have h:l^2*e⁻¹<m:=by
    have a:Grow g (l^2*e⁻¹) 1:=by simpa only[one_pow,one_mul] using (gl.pow 2).mul gi
    simpa only[abs_of_pos mp,abs_of_pos (mul_pos (pow_pos lp 2) (inv_pos.mpr ep))]
     using (a.trans_much ml).abs_lt
   have h1:1≤m*e*s^2:=by
    calc
     _=l^2*e⁻¹*e*(l⁻¹)^2:=by field_simp
     _≤m*e*s^2:=by gcongr
   have h2:1≤m*d*b*e*s^2:=by
    refine h1.trans ?_
    have hh:m≤m*d*b:=(le_mul_of_one_le_right mp.le ds).trans
     (le_mul_of_one_le_right (mul_pos mp dp).le bs)
    gcongr
   rw[inv_pow,div_mul_eq_mul_div,←one_div]
   exact div_le_div_of_nonneg_right h2 (sq_nonneg _)
 · intro z
   have gs:Grow g s 1:=(Grow.of_abs_le (g:=g) (by
    rw[abs_of_pos sp,abs_of_pos lp];exact hi)).trans gl
   have w:Grow g (d*b*e*s^2) 1:=by
    simpa only[one_mul,one_pow] using ((gd.mul gb).mul ge).mul (gs.pow 2)
   have y:= (z.change gl).mul (Grow.refl (g:=g) m)
   rw[one_mul,show m*d*b*e/m^2*s^2*m=d*b*e*s^2 by field_simp] at y
   exact ml (y.trans w)
private lemma vec25 {s l c v x:Hy ℝ} (lp:0<l) (lo:l⁻¹≤s) (hi:s≤l)
 (cp:1≤c) (cl:c≤l) (vv:Grow l v 1) (hx:|x/(s*c)|≤v):Grow l x 1:=by
 have p:=mul_pos ((inv_pos.mpr lp).trans_le lo) (zero_lt_one.trans_le cp)
 have a:Grow l (s*c) 1:=by
  simpa only[one_mul] using (Grow.base_of_le (show |s|≤|l| from by
   rw[abs_of_pos ((inv_pos.mpr lp).trans_le lo),abs_of_pos lp];exact hi)).mul
    (Grow.base_of_le (show |c|≤|l| from by
     rw[abs_of_pos (zero_lt_one.trans_le cp),abs_of_pos lp];exact cl))
 rw[abs_div,abs_of_pos p,div_le_iff₀ p] at hx
 exact (Grow.of_abs_le (hx.trans (le_abs_self _))).trans (by simpa only[one_mul] using vv.mul a)
private lemma mesh25 {G:Scale} {x y z:Hy ℝ} (hp:0<z) (h:Much G.v 1 z)
 (p:0≤x) (e:x≤y*z⁻¹) (u:G.Mod y):G.Tiny x:=by
 have h0:G.Tiny z⁻¹:=by
  intro a
  have t:=a.mul (Grow.refl (g:=G.v) z)
  rw[one_mul,inv_mul_cancel₀ hp.ne'] at t
  exact h t
 rw[mul_comm] at e
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg p).le.trans (e.trans (le_abs_self _)))) (h0.mul_mod u)
end Harp
namespace Harp
open NSA Growth ScaleSeq Igneous Matrix MatTrop NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
open scoped Matrix.Norms.Frobenius
open Grid
variable {I:Type*} [Fintype I] [DecidableEq I]
open scoped MatrixOrder in
lemma gram_sub (A:(Matrix I I ℝ)ˣ) (B:Matrix I I ℝ) {c:ℝ} (hc:0≤c)
   (h:c* ‖B*(A⁻¹).val‖^2≤1):
   ∃ R:Matrix I I ℝ, ‖R‖ ≤ ‖A.val‖ ∧
     c•(Bᵀ*B)+R*Rᵀ=A.valᵀ*A.val:=by
 have ps:0≤A.valᵀ*A.val - c•(Bᵀ*B):=by
   rw[nonneg_iff_posSemidef,posSemidef_iff_dotProduct_mulVec]
   constructor
   · rw[← conjTranspose_eq_transpose_of_trivial,← conjTranspose_eq_transpose_of_trivial B]
     exact (isHermitian_conjTranspose_mul_self _).sub
       ((isHermitian_conjTranspose_mul_self _).smul (IsSelfAdjoint.all _))
   intro x
   rw[star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
   have e (M:Matrix I I ℝ):x ⬝ᵥ (Mᵀ*M)*ᵥ x=vnorm (M*ᵥ x)^2:=by
     rw[← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,vnorm_sq]
   rw[e,e]
   have b:=vnorm_mulVec (B*(A⁻¹).val) (A.val*ᵥ x)
   rw[mulVec_mulVec,mul_assoc,A.inv_mul,mul_one] at b
   exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnorm_nonneg _) b 2) hc).trans
     (by rw[mul_pow,← mul_assoc];exact mul_le_of_le_one_left (sq_nonneg _) h)
 have ⟨R,e⟩:=CStarAlgebra.nonneg_iff_eq_mul_star_self.mp ps
 rw[star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at e
 refine⟨R,le_of_sq_le_sq ?_ (norm_nonneg _),by rw[← e,add_sub_cancel]⟩
 rw[SPD.frob_sq_trace, ← e,trace_sub,trace_smul,smul_eq_mul,
   trace_mul_comm Bᵀ,trace_mul_comm A.valᵀ, ← SPD.frob_sq_trace, ← SPD.frob_sq_trace]
 exact sub_le_self _ (mul_nonneg hc (sq_nonneg _))
end
def brace (b:Tile):HGL Col ℝ:=wide (frame b)
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
   Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
   Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private lemma bi25:Val sr25 Bit (fun t=>t.2.Bit):=(im sr25 Bit).val
private lemma bf25:Val sr25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val sr25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val sr25 Marker (fun t=>t.2.Marker):=(im sr25 Marker).val
private lemma mf25:Val sr25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val sr25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val sr25 Col (fun t=>t.2.Col):=(im sr25 Col).val
private lemma cf25:Val sr25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val sr25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
private lemma it26:Val sr25 Tile (fun t=>t.2.Tile):=(im sr25 Tile).val
private lemma im26:Val sr25 (HMatrix Col Col ℝ) (fun t=>Matrix t.2.Col t.2.Col ℝ):=
 (HMatrix.matImage ℝ ci25 ci25).val
private lemma ia26:Val sr25 (Arr Tile (HMatrix Col Col ℝ)) (fun t=>t.2.Tile→Matrix t.2.Col t.2.Col ℝ):=
 ⟨fun g=>rep_arr (it26.get g) (im26.get g)⟩
private lemma modWithin {G:Scale} {x y:(Hy ℝ)}
  (hx:0≤x) (e:x≤y) (hy:G.Mod y):G.Mod x:=by
 exact Grow.trans (Grow.of_abs_le (by rw[abs_of_nonneg hx];exact e.trans (le_abs_self _))) hy
private lemma bound501 {x:(Hy ℝ)} (hx:0≤x) (e:x≤Q 501):(QS 700).Mod x:=
 modWithin hx e (Scale.Mod.mono (G:=QS 501) (QS_cmp 501).2
  (QS_strictMono.monotone (by decide)))
private lemma bitIdentity:(QS 700).Mod (hfrob (hm (1:HGL Bit ℝ))):=by
 rw[hfrob_onegl]
 have ⟨hp,hq⟩:=trop_hsqrt (hcard Bit)
 rw[max_eq_left card_bit.1] at hq
 refine modWithin hp ?_ ((bound501 card_bit.1 card_bit.2.le).add ((QS 700).mod_one))
 linarith only [hq,sq_nonneg (hsqrt (hcard Bit) - 1),hp]
lemma brace_size (b:Tile):(QS 700).Mod (hfrob (hm (brace b))):=by
 unfold brace wide
 exact blockGL_mod (bound501 card_col.1 card_col.2.le)
  (bound501 (hfrob_nonneg _) ((frame_bounds b).1.trans frameRadius_bound.2))
  (by rw[hfrob_zero];exact (QS 700).mod_zero) bitIdentity
lemma brace_inv_size (b:Tile):(QS 700).Mod (hfrob (hm (brace b)⁻¹)):=by
 rw[brace,← wide_inv]
 exact blockGL_mod (bound501 card_col.1 card_col.2.le)
  (bound501 (hfrob_nonneg _) ((frame_bounds b).2.1.trans frameRadius_bound.2))
  (by rw[hfrob_zero];exact (QS 700).mod_zero) bitIdentity
abbrev hedge:=(Q 900)⁻¹
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1750000 in
lemma exists_reserve:
  ∃ R:Arr Tile (HMatrix Col Col ℝ),
   ∀ b,hfrob (R b)≤hfrob (hm (brace b))∧
    hedge•(1:HMatrix Col Col ℝ)+R b*htrans (R b)=
     htrans (hm (brace b))*hm (brace b):=by
 suffices ∀ b, ∃ R:HMatrix Col Col ℝ,
   hfrob R≤hfrob (hm (brace b))∧
    hedge•(1:HMatrix Col Col ℝ)+R*htrans R=
     htrans (hm (brace b))*hm (brace b) by
  revert this
  refine (ask (ad sr25 hedge ⟨_,constV⟩) _ (by
    constructor
    apply impV
    case' h =>
     apply everyV (prev it26)
     intro b
     apply someV (prev (prev im26))
     intro u
    case' k =>
     apply someV (prev ia26)
     intro u
     apply everyV (prev (prev it26))
     intro b
    all_goals
     apply andV
    all_goals
     repeat' first
         | apply pushV | apply emptyV | apply here | apply here1 | apply here2
         | (solve | repeat' first | apply hereD | apply here1D | exact here | exact it26 | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
         | apply constV | apply dataD | apply typeV | apply trueV | apply eqV | apply mapV₂ | apply mapV | apply impV | apply andV | apply someV (prev (prev im26)) | (intro;apply andV)
         | (dsimp +instances only [Sigma.casesOn];rfl) | rfl
    all_goals rfl)).use ?_
  rintro⟨⟨_,rk⟩,hdg⟩ this
  exact Classical.skolem.mp this
 intro b
 have h:hedge*hfrob (hm (brace b)⁻¹)^2≤1:=by
  rw[hedge,inv_mul_le_iff₀ (Q_pos 900),mul_one]
  by_contra! bad
  have h:=modWithin (Q_pos 900).le bad.le ((brace_inv_size b).pow 2)
  exact (QS_strictMono (by decide:700 < 900)).not_ge
   ((Scale.of_le (h:=Q_below 900)).mpr h)
 have p:0≤hedge:=(inv_pos.mpr (Q_pos 900)).le
 generalize hb:brace b=A at*
 revert p h
 refine (ask (ad (ad sr25 hedge ⟨_,constV⟩) A (glImage24 ℝ (prev ci25) (prev cf25) (prev cd25))) _ (by
    constructor
    repeat' first
         | apply pushV | apply emptyV | apply here | apply here1 | apply here2
         | (solve | repeat' first | apply hereD | apply here1D | exact here | exact it26 | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
         | apply constV | apply dataD | apply typeV | apply trueV | apply eqV | apply mapV₂ | apply mapV | apply impV | apply andV | apply someV (prev (prev im26)) | (intro;apply andV)
         | (dsimp +instances only [Sigma.casesOn];rfl) | rfl
    all_goals rfl)).use ?_
 rintro⟨⟨⟨_,rk⟩,hdg⟩,A⟩ p h
 simpa only[transpose_one,mul_one] using! gram_sub A 1 p (by rw[one_mul];exact h)
def reserve:Arr Tile (HMatrix Col Col ℝ):=exists_reserve.choose
lemma reserve_size (b:Tile):(QS 700).Mod (hfrob (reserve b)):=by
 exact modWithin (hfrob_nonneg _) (exists_reserve.choose_spec b).1 (brace_size b)
lemma reserve_gram (b:Tile):
  hedge•(1:HMatrix Col Col ℝ)+reserve b*htrans (reserve b)=
   htrans (hm (brace b))*hm (brace b):=
 (exists_reserve.choose_spec b).2
end Harp
-- OAI.NumberTheory.RankCircuits.Harp.Stencil
namespace Harp
open NSA Growth ScaleSeq Igneous
open EC MatTrop
abbrev Vec:=Arr Col (fixed ℝ)
abbrev IntCol:=Arr Col (fixed ℤ)
abbrev Cols:=Arr Tile IntCol
def Stencil:=ProdObj Cols (fixed ℝ)
namespace Stencil
def vec (s:Stencil):Cols:=ifst s
def size (s:Stencil):(Hy ℝ):=isnd s
def mk (v:Cols) (d:(Hy ℝ)):Stencil:=ipair v d
@[simp] lemma vec_mk (v d):vec (mk v d)=v:=ifst_ipair v d
@[simp] lemma size_mk (v d):size (mk v d)=d:=isnd_ipair v d
def rate (s:Stencil) (E:Env) (r:Row) (t:(Hy ℝ)):=
 rowPrice E r t*size s^2
def weight (s:Stencil) (b:Tile):Vec:=
 opack λ i=>(vec s b i:(Hy ℝ))/(size s*colScale i)
open NSA.Transfer.Prog
set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
private lemma scalePlot26:Legal colScale:=by
 have h:∃ f:Vec,∀ i,f i=colScale i:=by
  have c:Val crR Col (fun t=>t.2.Col):=(NSA.Pin21.im crR Col).val
  refine (askM (NSA.Pin21.ad (NSA.Pin21.ad crR W) noiseCut) _ (by
    constructor
    apply someV (HMatrix.vecImage ℝ (prev (prev c))).val
    intro f
    apply everyV (prev (prev (prev c)))
    intro i
    apply eqV (a:=fun _=>ℝ) (g:=fun t:(Σ u:(Σ r:(Σ _:(Σ _:(Σ _:Unit,Rack),ℝ),ℝ),r.1.1.2.Col→ℝ),u.1.1.1.2.Col)=>Sum.elim (fun _=>1)
      (fun b=>Real.exp ((5*t.1.1.1.2+((b.1.val:ℝ)-1)-t.1.1.2)/2)) (t.2:t.1.1.1.1.2.Col))
    · apply dataD
      · exact pushV (pushV (pushV (pushV emptyV (prev (prev (prev (prev c))))) constV) here1) here
      all_goals rfl
    · apply dataD
      · exact pushV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2) here
      · rfl
      · dsimp +instances only [Sigma.casesOn];rfl)).use ?_
  rintro ⟨⟨⟨_,r⟩,w⟩,n⟩;exact ⟨Sum.elim (fun _=>1) (fun b=>Real.exp ((5*w+((b.1.val:ℝ)-1)-n)/2)),fun i=>rfl⟩
 obtain ⟨f,u⟩:=h
 rw[←funext u]
 exact legal_ieval_const f
lemma weight_apply (s:Stencil) (b i):
  weight s b i=(vec s b i:(Hy ℝ))/(size s*colScale i):=by
 unfold weight
 refine opack_apply ?_ _
 refine legal_fun fun I j h=>?_
 exact Lift.plot_map₂ (· / ·) (Lift.plot_map (fun z:ℤ=>(z:ℝ)) ((legal_ieval_const (vec s b)).map h))
   (Lift.plot_map₂ (· * ·) (legal_all (size s)).plot (scalePlot26.map h))
def axis (i:Col):Stencil:=
 mk (opack λ _=>hsingle i 1) (colScale i)⁻¹
def mesh (w:Arr Tile Vec):Stencil:=
 mk (opack λ b=>opack λ i=>hfloor (w b i*(S*colScale i))) S
def aim (x:Vec) (b:Tile):Vec:=
 hmvec (htrans (hm (brace b))) x
def physical (x:Vec):Stencil:=mesh (opack (aim x))
def extra (i:Col):Stencil:=mesh (opack λ b=>hcol (reserve b) i)
@[simp] lemma axis_size (i):size (axis i)=(colScale i)⁻¹:=
 size_mk ..
@[simp] lemma axis_vec (i b):vec (axis i) b=hsingle i 1:=by
 rw[axis,vec_mk]
 exact ipack_apply_of_internal (isInternal_const Tile _) b
@[simp] lemma axis_rate (i E r t):
  rate (axis i) E r t=price E r t i:=by rw[rate,axis_size,inv_pow,← div_eq_mul_inv];rfl
@[simp] lemma mesh_size (w):size (mesh w)=S:=size_mk ..
@[simp] lemma physical_size (x):size (physical x)=S:=mesh_size ..
@[simp] lemma extra_size (i):size (extra i)=S:=mesh_size ..
lemma mesh_vec (w b i):
  vec (mesh w) b i=hfloor (w b i*(S*colScale i)):=by
 unfold mesh
 rw[vec_mk]
 have hf {I:Probe} {a:I→Tile} {c:I→Col} (u:Plot a) (v:Plot c):
    Plot (fun j=>hfloor (w (a j) (c j)*(S*colScale (c j)))):=by
   apply plot_read
   apply plot_push _ _ (legal_all _).plot
   exact Lift.plot_map₂ (· * ·) ((((legal_ieval.app (legal_auto Col)).app (legal_auto (fixed ℝ))).map ((legal_ieval_const w).map u)).app v)
     (Lift.plot_map₂ (· * ·) (legal_all S).plot (scalePlot26.map v))
 refine Eq.trans (congrArg (fun x:IntCol=>x i) (opack_apply ?_ b)) (opack_apply ?_ i)
 · refine legal_fun fun I a h=>?_
   apply plot_opack (legal_all _).plot (legal_all _).plot
   exact plot_fun fun J r j k=>hf (h.reindex r) k
 · exact legal_fun fun _ _ h=>hf (legal_all b).plot h
@[simp] lemma axis_weight (i b):
   weight (axis i) b=hsingle i 1:=by
 refine arr_ext λ k=> ?_
 rw[weight_apply,axis_vec,axis_size]
 by_cases e:k=i
 · rw[e,inv_mul_cancel₀ (zero_lt_one.trans_le (colScale_size i).1).ne',div_one]
   refine (ask (ad sr25 i) _).use ?_;rintro⟨⟨_,rk⟩,i⟩;simp
 · generalize (colScale i)⁻¹*colScale k=t
   revert e;refine (ask (ad (ad (ad sr25 i) k) t) _).use ?_;rintro⟨⟨⟨⟨_,rk⟩,i⟩,k⟩,t⟩ e
   simp[e]
open NSA.Transfer NSA.P743Read NSA.ShelfModel in
private lemma floorBound (x:Hy ℝ): |x - (hfloor x:Hy ℝ)| ≤1:=by
 have ⟨j,a,h⟩:=exists_rep_hy x
 have k:Rep j (hfloor x) (λ i=> ⌊a i⌋):=
   Prog.rep_read _ (λ _=>ℤ) (λ u:Root ℝ=> ⌊u.2⌋) _ _
     (Prog.fits _ _ _ _ _ _ (model h) (rep_std j ℤ)) _ (model h)
 have u:=Lift.rep_map (Int.cast:ℤ→ℝ) k
 have p:(hfloor x:Hy ℝ)≤x:=
   (predRep₂ (· ≤ ·) u h).mpr (.of_forall λ _=>Int.floor_le _)
 rw[abs_of_nonneg (sub_nonneg.mpr p)]
 exact (predRep₂ (· ≤ ·) (mapRep₂ (· - ·) h u) (rep_std j (1:ℝ))).mpr
   (.of_forall λ _=>(Int.fract_lt_one _).le)
lemma mesh_close (w b):
  gS.Tiny (hvnorm (weight (mesh w) b - w b)):=by
 have h (i:Col): |(weight (mesh w) b - w b) i| ≤S⁻¹:=by
  rw[Arr.sub_apply,weight_apply,mesh_vec,mesh_size]
  rw[div_sub' (show S*colScale i≠0 from
    (mul_pos (expJ_large 3).1 (zero_lt_one.trans_le (colScale_size i).1)).ne'),abs_div]
  refine (div_le_div_of_nonneg_right ?_ (abs_nonneg _)).trans
   (show 1/ |S*colScale i| ≤S⁻¹ by
    rw[one_div]
    exact inv_anti₀ (expJ_large 3).1
     ((le_mul_of_one_le_right (expJ_large 3).1.le (colScale_size i).1).trans (le_abs_self _)))
  rw[mul_comm (S*colScale _) (w b i),abs_sub_comm]
  exact floorBound _
 have hp:0<S:=(expJ_large 3).1
 have sg:Much gS.v 1 S:=fun t=>(expU_expJ_gap 1000000 3).2
  (t.change ((QS_cmp 1000000).1.change (qU 1000000 1000000)))
 have cg:gS.Mod (hcard Col):=(bound501 card_col.1 card_col.2.le).mono (QS_strictMono.monotone (by decide))
 apply mesh25 hp sg (hvnorm_nonneg _) (hvnorm_bound _ (inv_pos.mpr hp).le h)
 exact cg.root24
open Matrix
private lemma iv26:Val sr25 (Arr Tile Vec) (fun t=>t.2.Tile→t.2.Col→ℝ):=
 ⟨fun g=>rep_arr (it26.get g) ((HMatrix.vecImage ℝ ci25).val.get g)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private lemma ap26 (x:Vec) (b:Tile):opack (aim x) b=aim x b:=by
 suffices ∃ f:Arr Tile Vec,∀ j,f j=aim x j by
  obtain ⟨f,u⟩:=this
  rw[←funext u,opack_arr]
 refine (ask (ad sr25 x (HMatrix.vecImage ℝ ci25)) _ (by
   constructor
   apply someV (prev iv26)
   intro f
   apply everyV (prev (prev it26))
   intro b
   apply eqV (Γ:=Σ u:(Σ v:(Σ r:(Σ _:Unit,Rack),r.2.Col→ℝ),v.1.2.Tile→v.1.2.Col→ℝ),u.1.1.2.Tile)
    (a:=fun t=>t.1.1.1.2.Col→ℝ) (f:=fun t=>t.1.2 t.2)
    (g:=fun t=>(panels (t.1.1.1.2.frame t.2) 0 1).valᵀ *ᵥ t.1.1.2)
   repeat' first
    | apply pushV | apply emptyV
    | apply here | apply here1 | apply here2
    | (solve | repeat' first | apply hereD | exact here | exact it26 | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
    | apply constV | apply dataD | apply typeV | (dsimp only [Sigma.casesOn];rfl) | rfl)).use ?_
 rintro ⟨⟨_,r⟩,y⟩;exact ⟨fun b=>(panels (r.frame b) 0 1).valᵀ *ᵥ y,fun i=>rfl⟩
lemma physical_close (x b):
  gS.Tiny (hvnorm (weight (physical x) b - aim x b)):=by
 rw[← ap26 x b]
 exact mesh_close _ b
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma extra_close (i b):
  gS.Tiny (hvnorm (weight (extra i) b - hcol (reserve b) i)):=by
 rw[← show (opack λ b=> hcol (reserve b) i) b=hcol (reserve b) i by refine (ask (ad (ad (ad sr25 reserve) i) b) _).use ?_;rintro⟨⟨⟨⟨_,rk⟩,res⟩,i⟩,b⟩;rfl]
 exact mesh_close _ b
def Sized (s:Stencil):=S⁻¹≤size s∧size s≤S
private lemma high {x y:Hy ℝ} (p:0< y) (h:Much x 1 y):x≤y:=by
 have a:=((Grow.scale_self x).trans_much h).abs_lt.le
 rw[abs_of_pos (scale_pos _),abs_of_pos p] at a
 exact (le_abs_self _).trans ((le_max_right ..).trans a)
lemma axis_sized (i):Sized (axis i):=by
 rw[Sized,axis_size]
 have ⟨l,h⟩:=colScale_size i
 have e:=(high (expU_large 1024).1 h).trans (high (expJ_large 3).1 (expU_expJ_gap 1024 3).2)
 exact⟨inv_anti₀ (zero_lt_one.trans_le l) e,(inv_le_one_of_one_le₀ l).trans (l.trans e)⟩
lemma mesh_sized (w):Sized (mesh w):=by
 rw[Sized,mesh_size]
 have h:=P743Read.simpleMono (expJ_large 3).1 (expJ_large 3).2
 exact⟨(inv_le_one_of_one_le₀ h).trans h,le_rfl⟩
lemma physical_sized (x):Sized (physical x):=mesh_sized _
lemma extra_sized (i):Sized (extra i):=mesh_sized _
end Stencil
def Zone (G:Scale):=QS 1000≤G∧G≤gS
lemma zone_gS:Zone gS:= ⟨QS_strictMono.monotone (by decide),le_rfl⟩
namespace Stencil
structure Sound (G:Scale) (s:Stencil):Prop where
 sized:Sized s
 mod (b:Tile):G.Mod (hvnorm (weight s b))
lemma axis_sound (G) (i):Sound G (axis i):=
 ⟨axis_sized i,λ b=> by rw[axis_weight,hvnorm_hsingle,abs_one];exact Grow.refl _⟩
lemma physical_sound {G} (h:Zone G) {x} (hx:G.Mod (hvnorm x)):
  Sound G (physical x):=by
 refine⟨physical_sized x,λ b=> ?_⟩
 rw[← sub_add_cancel (weight _ _) (aim x b)]
 refine modWithin (hvnorm_nonneg _) (hvnorm_add ..) (((physical_close x b).mono h.2).mod.add ?_)
 unfold aim
 refine modWithin (hvnorm_nonneg _) (hvnorm_hmvec ..) ?_
 rw[hfrob_htrans]
 exact ((brace_size b).mono ((QS_strictMono.monotone (by decide:700≤1000)).trans h.1)).mul hx
lemma extra_sound {G} (h:Zone G) (i):Sound G (extra i):=by
 refine⟨extra_sized i,λ b=> ?_⟩
 rw[← sub_add_cancel (weight _ _) (hcol (reserve b) i)]
 refine modWithin (hvnorm_nonneg _) (hvnorm_add ..) (((extra_close i b).mono h.2).mod.add ?_)
 exact modWithin (hvnorm_nonneg _) (hvnorm_hcol ..)
  ((reserve_size b).mono ((QS_strictMono.monotone (by decide:700≤1000)).trans h.1))
lemma rate_bounds {s} (hs:Sized s) (E) (r) {t} (ht: |t| ≤clockCap):
  (master E)⁻¹^2≤rate s E r t∧PMuch (S) (rate s E r t) (1):=by
 have a:=clock_bound ht
 have l:=expJ_large 3
 exact rate25 (master_pos E) a.1 l.1 (depthRate_size E (rowLevel r)).1
  (boost_size (rowBit r)).1 hs.1 hs.2 (master_size E).2.1 (Jbound 3 (by decide))
  (rootB E _) (boostB _) ((uJ _ 6).down a.1.le a.2.1)
  ((uJ _ 6).down (inv_pos.mpr a.1).le a.2.2)
lemma Sound.vec_bound {G} {s} (hs:Sound G s) (h:Zone G) (b i):
  Growth.Grow (S) (((vec s b i:(Hy ℤ)):(Hy ℝ))) (1):=by
 have a:=entry_le_hvnorm (weight s b) i
 rw[weight_apply] at a
 have ⟨p,q⟩:=colScale_size i
 have l:=expJ_large 3
 exact vec25 l.1 hs.sized.1 hs.sized.2 p
  ((high (expU_large 1024).1 q).trans (high l.1 (expU_expJ_gap 1024 3).2))
  (Grow.change ((hs.mod b).mono h.2) ((QS_cmp 1000000).1.change (pu 1000000 3))) a
end Stencil
end Harp
-- OAI.NumberTheory.RankCircuits.Harp.Rod
section
open NSA EC
namespace Igneous
variable {E:Env} {r:Rack} {j:EC.Job E}
namespace Rack
abbrev ToneSpace (r:Rack) (j:EC.Job E):=r.Tile×r.Registry j
abbrev Rod (r:Rack) (j:EC.Job E):=r.ToneSpace j→Grid j.d
abbrev Cols (r:Rack):=r.Tile→ r.Col→ℤ
abbrev Cord (r:Rack):=r.Tile→ r.Axis→ℤ
open Classical in
def insertCord (a:r.Row) (v:r.Cols):r.Cord:=
 λ b x=>if x.1=a then v b x.2 else 0
end Rack
def Rack.recall (v:r.Cord):r.Rod j:=
 λ x=> ∑ i,v x.1 i•x.2 i
namespace Rack
def oneRow (a:r.Row) (v:r.Cols):r.Rod j:=
 Rack.recall (insertCord a v)
lemma oneRow_apply (a:r.Row) (v:r.Cols) (x:r.ToneSpace j):
  oneRow a v x= ∑ i,v x.1 i•x.2 (a,i):=by
 classical
 rw[oneRow,Rack.recall,Fintype.sum_prod_type,Finset.sum_comm]
 simp only[insertCord,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
def strikeCord (v:r.Cord) (z:Grid j.d) (b:r.Tile):r.Registry j:=
 λ i=>v b i•z
end Rack
abbrev ToneSpace (E:Env):=ProdObj Tile (Registry E)
end Igneous
namespace Harp
open Igneous
section
variable {I J:Obj} {R S:Type}
scoped instance [Zero R]:Zero (Arr I (Arr J (fixed R))):= ⟨(by refine (im (ad (ad sx I) J) _).pick ?_;rintro⟨⟨_,I⟩,J⟩;exact 0)⟩
private def rows25 (f:R→R→R) (x y:Arr I (Arr J (fixed R))):Arr I (Arr J (fixed R)):=by
 let c:=ad (ad sx I) J
 let d:=im c (Arr I (Arr J (fixed R)))
 let q:=extend (extend c x d.val) y (prev d.val)
 refine (Image.pick (C:=q) ⟨_,prev (prev d.val)⟩ ?_)
 rintro⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩
 exact λ i j=>f (x i j) (y i j)
scoped instance [Add R]:Add (Arr I (Arr J (fixed R))):= ⟨rows25 (· + ·)⟩
scoped instance [Sub R]:Sub (Arr I (Arr J (fixed R))):= ⟨rows25 (· - ·)⟩
scoped instance [Neg R]:Neg (Arr I (Arr J (fixed R))):= ⟨λ x=>(by refine (im (ad (ad (ad sx I) J) x) _).pick ?_;rintro⟨⟨⟨_,I⟩,J⟩,x⟩;exact -x)⟩
scoped instance [SMul S R]:SMul (Hy S) (Arr I (Arr J (fixed R))):= ⟨λ a x=>(by refine (im (ad (ad (ad (ad sx I) J) a) x) _).pick ?_;rintro⟨⟨⟨⟨_,I⟩,J⟩,a⟩,x⟩;exact a•x)⟩
end
abbrev Rod (E:Env):=Arr (ToneSpace E) (GridM E)
abbrev Cord:=Arr Tile (Arr Axis (fixed ℤ))
end Harp
def Harp.recall (E:Env) (v:Harp.Cord):Harp.Rod E:=
 (by refine (im (ad (se25 E) v) _).pick ?_;rintro⟨_,v⟩;exact Igneous.Rack.recall v)
namespace Harp
open Igneous
variable (E:Env)
def insertCord (r:Row) (v:Cols):Cord:=
 (by refine (im (ad (ad sr25 r) v) _).pick ?_;rintro⟨⟨_,r⟩,v⟩;exact Rack.insertCord r v)
def oneRow (r:Row) (v:Cols):Rod E:=
 Harp.recall E (insertCord r v)
def Stencil.rod (r:Row) (s:Stencil):Rod E:=
 oneRow E r (Stencil.vec s)
def peg (r:Row) (i:Col):Rod E:=
 (by refine (im (ad (ad (se25 E) r) i) _).pick ?_;rintro⟨⟨_,r⟩,i⟩;exact λ x=>x.2 (r,i))
def strikeCord {E:Env} (v:Cord) (z:GridM E):Arr Tile (Registry E):=
 (by refine (im (ad (ad (se25 E) v) z) _).pick ?_;rintro⟨⟨_,v⟩,z⟩;exact Rack.strikeCord v z)
open OAI.NumberTheory.RankCircuits.NSA.Pin21 renaming prev→w6,pushV→p6,here2→j6,here1→h6,emptyV→e6,dataD→d6
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
private lemma axR:Val sr25 Axis (fun t=>t.2.Axis):= (im sr25 Axis).val
private lemma crD:Val sr25 Cord (fun t=>t.2.Cord):= (im sr25 Cord).val
private lemma rwR:Val sr25 Row (fun t=>t.2.Row):= (im sr25 Row).val
private lemma regR (E:Env):Val (se25 E) (Registry E) (fun t=>t.1.2.Registry t.2):= (im (se25 E) (Registry E)).val
private lemma tnR (E:Env):Val (se25 E) (ToneSpace E) (fun t=>t.1.2.ToneSpace t.2):= (im (se25 E) (ToneSpace E)).val
private lemma grR (E:Env):Val (se25 E) (GridM E) (fun t=>Grid t.2.d):= (im (se25 E) (GridM E)).val
private lemma azR:Val sr25 (Arr Axis (fixed ℤ)) (fun t=>t.2.Axis→ℤ):=(HMatrix.vecImage ℤ axR).val
private lemma vecR:Val sr25 IntCol (fun t=>t.2.Col→ℤ):=(HMatrix.vecImage ℤ ci25).val
lemma strikeCord_apply {E:Env} (v:Cord) (z:GridM E) (b i):
  strikeCord v z b i=v b i•z:=by
 refine (ask (ad (ad (ad (ad (se25 E) v ⟨_,w6 crD⟩) z ⟨_,w6 (grR E)⟩) b ⟨_,w6 (w6 (w6 it26))⟩) i ⟨_,w6 (w6 (w6 (w6 axR)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 axR)))));exact (w6 (w6 (w6 (w6 (grR E)))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 it26)))));exact (w6 (w6 (w6 (w6 (regR E)))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (w6 j6);exact j6;rfl;rfl);exact h6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact (w6 (w6 j6));rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 axR)))));exact constV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 it26)))));exact (w6 (w6 (w6 (w6 (w6 azR)))));exact (w6 j6);exact h6;rfl;rfl);exact here;rfl;rfl);exact j6;rfl;rfl))).use ?_;exact fun _=>rfl
@[simp] lemma recall_zero:Harp.recall E 0=0:=by
 refine (ask (se25 E) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact h6;exact here;exact (by apply d6;apply p6;apply p6;exact e6;exact (w6 it26);exact (w6 axR);rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact here;rfl;rfl);exact (tnR E);rfl;rfl))).use ?_;rintro⟨⟨_,rk⟩,je⟩;funext x;apply Finset.sum_eq_zero;intro i _;exact zero_smul ℤ _
lemma recall_add (v w:Cord):
  Harp.recall E (v+w)=Harp.recall E v+Harp.recall E w:=by
 refine (ask (ad (ad (se25 E) v ⟨_,w6 crD⟩) w ⟨_,w6 (w6 crD)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 it26)));exact (w6 (w6 (w6 axR)));exact h6;exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact j6;rfl;rfl);exact (w6 (w6 (tnR E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨_,rk⟩,je⟩,v⟩,w⟩;funext;simp only[Rack.recall,Pi.add_apply,add_smul,Finset.sum_add_distrib]
lemma recall_smul (a:(Hy ℤ)) (v:Cord):Harp.recall E (a•v)=a•Harp.recall E v:=by
 refine (ask (ad (ad (se25 E) a ⟨_,constV⟩) v ⟨_,w6 (w6 crD)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 it26)));exact (w6 (w6 (w6 axR)));exact h6;exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact j6;rfl;rfl);exact (w6 (w6 (tnR E)));exact h6;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨_,rk⟩,je⟩,a⟩,v⟩;funext;simp only[Rack.recall,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
@[simp] lemma Stencil.axis_rod (r:Row) (i:Col):
  rod E r (axis i)=peg E r i:=by
 unfold rod oneRow
 rw [show vec (axis i)=iconst Tile (hsingle i 1) by
  apply arr_ext
  intro b
  rw[axis_vec,iconst_apply]]
 refine (ask (ad (ad (se25 E) r ⟨_,w6 rwR⟩) i ⟨_,w6 (w6 ci25)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact h6;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 it26)));exact (w6 (w6 (w6 vecR)));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 ci25)));exact (w6 (w6 (w6 cf25)));exact (w6 (w6 (w6 cd25)));exact here;exact constV;rfl;rfl);rfl;rfl);rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;exact here;rfl;rfl))).use ?_;rintro⟨⟨⟨⟨_,rk⟩,je⟩,r⟩,i⟩
 funext x
 change Rack.oneRow _ _ x=_
 simp only[Rack.oneRow_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,
  Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end Harp
end
-- OAI.NumberTheory.RankCircuits.Harp.Note
namespace Harp
open NSA Growth ScaleSeq Igneous
open EC
abbrev tiltBudget:=pencilWidth*((Q 10000000)⁻¹*hsqrt ((Q 10000000)⁻¹))
open P743Read ShelfModel Transfer
open Ramp
private lemma scaleRoom (g:Hy ℝ):Grow g (g*2) 1:=
 gm ((Grow.of_abs_le (by rw[abs_of_pos (scale_pos g)];exact le_max_right ..)).trans
  (Grow.scale_self g)) (by simpa using gn (g:=g) 2)
set_option maxHeartbeats 2000000 in
private lemma tiltRoom:
   1≤tiltBudget∧tiltBudget*Q 1200*2< Q 1000000000:=by
 let a:=Q 10000000
 let b:=Q 1000000000
 let c:=Q 1200
 have ha:0< a:=Q_pos _
 have hb:0< b:=Q_pos _
 have hc:0< c:=Q_pos _
 have p:=inv_pos.mpr ha
 have u:a⁻¹≤1:=inv_le_one_of_one_le₀ (simpleMono ha (Q_large _).2)
 have ⟨t,r⟩:=trop_hsqrt a⁻¹
 rw[max_eq_left p.le] at r
 have v:hsqrt a⁻¹≤1:=le_of_sq_le_sq (by rw[r,one_pow];exact u) zero_le_one
 have w:a⁻¹≤hsqrt a⁻¹:=by
   simpa only[← sq,r] using mul_le_of_le_one_right t v
 have h:a^2≤b:=(le_abs_self _).trans (by simpa only[abs_of_pos (Q_pos 1000000000)] using!
   ((gp (qG le_rfl) 2).trans_much (Q_gap (by decide:10000000<1000000000))).abs_lt.le)
 constructor
 · calc
     (1:Hy ℝ) =a^2* (a⁻¹*a⁻¹):=by rw[← sq,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
     _≤b*(a⁻¹*hsqrt a⁻¹):=mul_le_mul h (mul_le_mul_of_nonneg_left w p.le)
       (mul_nonneg p.le p.le) hb.le
 have s:c*2< a:=by
   have e:=(Grow.trans_much (scaleRoom c) (Q_gap (by decide:1200 < 10000000))).abs_lt
   rwa [abs_of_pos (mul_pos hc zero_lt_two),abs_of_pos ha] at e
 change b*(a⁻¹*hsqrt a⁻¹)*c*2< b
 rw[mul_assoc,mul_assoc b]
 apply mul_lt_of_lt_one_right hb
 rw[mul_comm a⁻¹,mul_assoc]
 exact (mul_le_of_le_one_left (mul_nonneg p.le (mul_pos hc zero_lt_two).le) v).trans_lt
   ((inv_mul_lt_iff₀ ha).mpr (by rwa [mul_one]))
set_option maxHeartbeats 1400000 in
lemma endmark: ∃ n:(Hy ℕ),
   tiltBudget*Q 1200≤2^n∧(2:(Hy ℝ))^n≤tiltBudget*Q 1200*2:=by
 have h:=one_le_mul_of_one_le_of_one_le tiltRoom.1 (simpleMono (Q_pos 1200) (Q_large _).2)
 generalize tiltBudget*Q 1200=x at*
 have ⟨j,a,r⟩:=exists_rep_hy x
 have p:=(predRep₂ (· ≤ ·) (rep_std j 1) r).mp h
 apply (tr_ex _ _ _ (λ i n=>a i≤2^n∧(2:ℝ)^n≤a i*2) (rep_std j Nat) ?_).mpr
 · apply p.mono
   intro i hi
   have ⟨k,lo,hu⟩:=exists_nat_pow_near hi (by norm_num:(1:ℝ)<2)
   exact⟨k+1,hu.le,by rw[pow_succ];gcongr⟩
 intro n s v hv
 have b:=rep_std s.stage (2:ℝ)
 have t:=mapRep₂ (λ (x:ℝ) (n:Nat)=>x^n) b hv
 exact tr_and _ _ _ _ (predRep₂ (· ≤ ·) (r.reidx s) t)
   (predRep₂ (· ≤ ·) t (mapRep₂ (· * ·) (r.reidx s) b))
def tiltEnd:(Hy ℕ):=endmark.choose
lemma tiltEnd_bounds:
  tiltBudget*Q 1200≤2^tiltEnd∧(2:(Hy ℝ))^tiltEnd≤tiltBudget*Q 1200*2:=
 endmark.choose_spec
def tiltLen:(Hy ℕ):=tiltEnd+1
set_option maxHeartbeats 2000000 in
lemma tiltLen_bound:
   0<(tiltLen:(Hy ℝ))∧PMuch (2) ((tiltLen:(Hy ℝ))) (U):=by
 have h:=tiltEnd_bounds.2.trans_lt tiltRoom.2
 rw[Q_pow_two] at h
 have w:tiltLen≤Qbits 1000000000:=by
   have ⟨j,a,b,r,s⟩:=pair_rep_hy tiltEnd (Qbits 1000000000)
   have q:=rep_std j (2:ℝ)
   apply (predRep₂ (· ≤ ·) (mapRep₂ (· + ·) r (rep_std j 1)) s).mpr
   apply ((predRep₂ (· < ·) (mapRep₂ (· ^ ·) q r) (mapRep₂ (· ^ ·) q s)).mp h).mono
   intro i e
   exact Nat.succ_le_of_lt (lt_of_not_ge λ d=> e.not_ge (pow_le_pow_right₀ (by norm_num) d))
 have p:0<(tiltLen:Hy ℝ):=by
   rw[tiltLen,hnatCast_add,hnatCast_one]
   exact add_pos_of_nonneg_of_pos (trop_hnatCast _) zero_lt_one
 refine⟨p,λ d=>(logQ_large 1000000000).2.2 (Grow.trans (Grow.weaken d) ?_)⟩
 apply Grow.trans _ (scaleRoom _)
 rw[mul_comm]
 exact Grow.of_abs_le (by rw[abs_of_pos p];exact
   ((hnatCast_le.mpr w).trans (Qbits_cmp _).2).trans (le_abs_self _))
abbrev Check:=HFin tiltLen
def checkPower (i:Check):(Hy ℕ):=2^hval i
lemma checkPower_bound (i):(checkPower i:(Hy ℝ))≤tiltBudget*Q 1200*2:=by
 refine le_trans ?_ tiltEnd_bounds.2
 change HFin (tiltEnd+1) at i
 refine (ask (ad (ad sx tiltEnd) i) _).use ?_;rintro⟨⟨_,tiltEnd⟩,i⟩
 norm_cast
 exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)
def NoteTag:Obj:=P743Read.typeOf (λ C:Type=>Bool ⊕ C) Check
abbrev Note (E:Env):=ProdObj (Rod E) NoteTag
instance:HFinite NoteTag:=by constructor;refine (ask (ad sx tiltLen) _).use ?_;rintro⟨_,tl⟩;infer_instance
variable {E:Env}
def probeNote (u:Rod E) (s:Hy Bool):Note E:=(by refine (im (ad (ad (ad (se25 E) tiltLen) u) s) _).pick ?_;rintro⟨⟨⟨_,tl⟩,u⟩,s⟩;exact (u,.inl s))
def tiltNote (u:Rod E) (i:Check):Note E:=(by refine (im (ad (ad (ad (se25 E) tiltLen) u) i) _).pick ?_;rintro⟨⟨⟨_,tl⟩,u⟩,i⟩;exact (u,.inr i))
lemma note_cases (a:Note E):
   (∃ u s,a=probeNote u s)∨(∃ u i,a=tiltNote u i):=by
 refine (ask (ad (ad (se25 E) tiltLen) a) _).use ?_;rintro⟨⟨⟨⟨_,rk⟩,je⟩,tl⟩,a⟩
 rcases a with ⟨u,s|i⟩
 · exact Or.inl ⟨u,s,rfl⟩
 · exact Or.inr ⟨u,i,rfl⟩
def offset (a:Note E):(Hy ℝ):=
 (by refine (im (ad (ad (ad (se25 E) tiltLen) tiltBudget) a) _).pick ?_;rintro⟨⟨⟨_,tl⟩,tb⟩,a⟩;exact Sum.elim (λ _=>0) (λ i=>((2^i.val:ℕ):ℝ)/tb) a.2)
@[simp] lemma offset_probe (u:Rod E) (s):offset (probeNote u s)=0:=by
 exact (ask (ad (ad (ad (ad (se25 E) tiltLen) tiltBudget) u) s) _).use fun _=>rfl
@[simp] lemma offset_tilt (u:Rod E) (i):
   offset (tiltNote u i)=checkPower i/tiltBudget:=by
 exact (ask (ad (ad (ad (ad (se25 E) tiltLen) tiltBudget) u) i) _).use fun _=>rfl
lemma offset_size (a:Note E):0≤offset a∧Growth.Grow (2) (offset a) (Q 1200):=by
 rcases note_cases a with ⟨_,_,rfl⟩ | ⟨_,i,rfl⟩
 · rw[offset_probe];exact⟨le_rfl,Grow.zero _⟩
 rw[offset_tilt]
 have p:=zero_lt_one.trans_le tiltRoom.1
 have t:=trop_hnatCast (checkPower i)
 have v:=div_nonneg t p.le
 refine⟨v,1,?_⟩
 rw[pow_one,abs_of_nonneg v,abs_of_pos (Q_pos _),div_le_iff₀ p]
 apply (checkPower_bound i).trans
 rw[mul_comm tiltBudget,mul_right_comm,mul_comm (Q 1200)]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (Q_pos _).le) p.le
end Harp
end
end OAI.NumberTheory.RankCircuits
