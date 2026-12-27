import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup099PdBranch
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup094AngleAll
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup096AdjSymmetry
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup095MomScale

section zDirIsolate

/-! A product of brackets isolates a chosen nonzero root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma eval_eq_res {P Q : K[X]} (h : evalRingHom a P=evalRingHom a Q) :
    res (X-C a) P=res (X-C a) Q := by
  rw [res_diff,dvd_iff_isRoot,IsRoot,eval_sub,sub_eq_zero]
  exact h

lemma eval_flat (h : send (evalRingHom a) A=1) : Flat (X-C a) A := by
  rw [flat_iff,←send_one (res (X-C a))]
  rw [←send_one (evalRingHom a)] at h
  apply mat_ext
  exact Arr.ext (eval_eq_res (congrArg (fun g => (mat g).a) h))
    (eval_eq_res (congrArg (fun g => (mat g).b) h))
    (eval_eq_res (congrArg (fun g => (mat g).c) h))
    (eval_eq_res (congrArg (fun g => (mat g).d) h))

lemma ShearGroup.both (hg : ShearGroup H) (ha : a≠0) (he : a≠c) (ht : (2:K)≠0)
    (g : SL K) : UpAt H a c g := by
  obtain ⟨A,hA,hn,hs,hc⟩ := pair_move hg ha he ht
  refine elementary (fun _ _ h k => h.mul k) (upAt_up hg) ?_ g
  intro x
  let b := -(mat (send (evalRingHom a) A)).c^2
  let y := x/b
  refine ⟨_,H.mul_mem (H.mul_mem hA (hg.up y)) (H.inv_mem hA),?_,?_⟩
  · rw [send_mul,send_mul,send_inv,send_high,show evalRingHom a (C y)=y from eval_C,high_conj hs]
    exact congrArg low (mul_div_cancel₀ x (neg_ne_zero.mpr (pow_ne_zero 2 hn)))
  rw [send_mul,send_mul,send_inv,send_high,high_conj' hc]
  exact ⟨_,rfl⟩

lemma ShearGroup.single [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K)
    (ha : a≠0) (he : a≠c) (ht : (2:K)≠0) (g : SL K) : Separate H (X-C c) a g := by
  refine perfect hk (fun _ _ h k => h.mul k) ?_ g
  intro x y
  obtain ⟨A,hA,rfl,z,hz⟩ := hg.both ha he ht x
  obtain ⟨B,hB,rfl,w,hw⟩ := hg.both ha he ht y
  refine ⟨_,bracket_mem hA hB,eval_flat ?_,send_bracket ..⟩
  rw [send_bracket,hz,hw,bracket,←high_add,add_comm,high_add]
  group

end Generate
end DSWBlock.Cover

end

end zDirIsolate

section zDirTangent

/-! Realizable first coefficients in any prescribed congruence layer. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

def Jet (H : Subgroup (SL K[X])) (W : K[X]) (a : K) (M : Arr K) :=
  ∃ A ∈ H, ∃ B, mat A=1+scalar W*B ∧ B.map (evalRingHom a)=M

lemma vanish_eval (hw : W.eval a=0) {D : Arr K[X]} (he : mat A=1+scalar W*D) :
    send (evalRingHom a) A=1 := Flat.reduce _ hw ⟨_,he⟩

lemma Jet.add (hw : W.eval a=0) (h : Jet H W a M) (g : Jet H W a N) : Jet H W a (M+N) := by
  obtain ⟨A,hA,P,hP,rfl⟩ := h
  obtain ⟨B,hB,Q,hQ,rfl⟩ := g
  refine ⟨_,H.mul_mem hA hB,P*mat B+Q,?_,?_⟩
  · rw [mat_mul,hP,add_mul,one_mul,mul_add,←mul_assoc,hQ]
    abel
  rw [map_sum,Arr.map_mul,←mat_send,vanish_eval hw hQ,mat_one,mul_one]

lemma Jet.neg (hw : W.eval a=0) (h : Jet H W a M) : Jet H W a (-M) := by
  obtain ⟨A,hA,P,hP,rfl⟩ := h
  refine ⟨_,H.inv_mem hA,-(P*mat A⁻¹),?_,?_⟩
  · have he : mat A*mat A⁻¹=1 := by rw [←mat_mul,mul_inv_cancel,mat_one]
    rw [hP,add_mul,one_mul,mul_assoc] at he
    rw [mul_neg,←he,add_neg_cancel_right]
  rw [show ∀ Q : Arr K[X], (-Q).map (evalRingHom a) = -(Q.map (evalRingHom a)) from fun Q => by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;>simp [Arr.map],Arr.map_mul,←mat_send,send_inv,vanish_eval hw hP,inv_one,mat_one,mul_one]

lemma Jet.sub (hw : W.eval a=0) (h : Jet H W a M) (g : Jet H W a N) : Jet H W a (M-N) :=
  sub_eq_add_neg M N ▸ h.add hw (g.neg hw)

lemma Jet.conj (h : Jet H W a M) (ha : A ∈ H) :
    Jet H W a (conjugateBy (send (evalRingHom a) A) M) := by
  obtain ⟨B,hB,P,hP,rfl⟩ := h
  refine ⟨_,H.mul_mem (H.mul_mem ha hB) (H.inv_mem ha),mat A*P*mat A⁻¹,?_,?_⟩
  · rw [mat_mul,mat_mul,hP,mul_add,mul_one,add_mul,←mat_mul,mul_inv_cancel,mat_one,
      ←mul_assoc _ (scalar W),←scalar_comm]
    simp only [mul_assoc]
  rw [conjugateBy,Arr.map_mul,Arr.map_mul,←mat_send,←mat_send,send_inv]

end Generate
end DSWBlock.Cover

end

end zDirTangent

section zDirSpread

/-! The upper shear second difference generates the entire upper tangent line. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma Jet.shift (hg : ShearGroup H) (h : Jet H W a M) (x : K) :
    Jet H W a (conjugateBy (high x) M) := by
  have he := h.conj (hg.up x)
  rwa [send_high,show evalRingHom a (C x)=x from eval_C] at he

def Upper (z : K) : Arr K := ⟨0,z,0,0⟩
def Lower (z : K) : Arr K := ⟨0,0,z,0⟩
def Diag (z : K) : Arr K := ⟨z,0,0,-z⟩

lemma Jet.upper (hg : ShearGroup H) (hw : W.eval a=0) (ht : (2:K)≠0)
    (h : Jet H W a M) (hc : M.c≠0) (z : K) : Jet H W a (Upper z) := by
  let x := z/(-2*M.c)
  have he : conjugateBy (high (x+1)) M - conjugateBy (high x) M -
      conjugateBy (high 1) M + M = Upper z := by
    have hd : (-2*M.c)*x=z := mul_div_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr ht) hc)
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Upper,conjugateBy,adj] <;> first | ring1 | linear_combination hd
  rw [←he]
  exact (((h.shift hg (x+1)).sub hw (h.shift hg x)).sub hw (h.shift hg 1)).add hw h

def AllLow (H : Subgroup (SL K[X])) (W : K[X]) (a : K) := ∀ z, Jet H W a (Lower z)

lemma AllLow.diag (hg : ShearGroup H) (hw : W.eval a=0) (ht : (2:K)≠0)
    (h : AllLow H W a) (z : K) : Jet H W a (Diag z) := by
  have he : conjugateBy (high 1) (Lower z) - Lower z + Upper z = Diag z := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Diag,Lower,Upper,conjugateBy,adj] <;>ring
  rw [←he]
  exact (((h z).shift hg 1).sub hw (h z)).add hw
    ((h 1).upper hg hw ht (show (1:K)≠0 from one_ne_zero) z)

lemma AllLow.full (hg : ShearGroup H) (hw : W.eval a=0) (ht : (2:K)≠0)
    (h : AllLow H W a) (hm : M.a+M.d=0) : Jet H W a M := by
  have he : Diag M.a + Upper M.b + Lower M.c = M := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Diag,Upper,Lower]
    linear_combination -hm
  rw [←he]
  exact ((h.diag hg hw ht _).add hw ((h 1).upper hg hw ht one_ne_zero _)).add hw (h _)

end Generate
end DSWBlock.Cover

end

end zDirSpread

section zDirFourth

/-! A fourth power in the polynomial group detects the first infinitesimal neighborhood of every nonzero root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

def wheel (x d : R) := (high d*low x)^4

lemma wheel_root (x d : R) (h : d*x= -2) : wheel x d=1 := by
  have he : mat ((high d*low x)^2)= -1 := by
    rw [sq]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [h] <;> first | ring1 | linear_combination -h | linear_combination h
  rw [wheel,show (4:ℕ)=2+2 from rfl,pow_add]
  apply mat_ext
  rw [mat_mul,he,neg_mul_neg,one_mul,mat_one]

lemma wheel_c (x d : R) : (mat (wheel x d)).c=x*(2+d*x)*((2+d*x)^2-2) := by
  rw [wheel,show (4:ℕ)=2+2 from rfl,pow_add,sq]
  simp
  ring

lemma wheel_jet (hg : ShearGroup H) (ha : a≠0) (ht : (2:K)≠0) :
    ∃ M, Jet H (X-C a) a M ∧ M.c≠0 := by
  let d := -2/a
  have hd : d*a= -2 := div_mul_cancel₀ _ ha
  have hp : wheel (X:K[X]) (C d) ∈ H := by
    have ht : low X ∈ H := by simpa using hg.dn 1
    exact H.pow_mem (H.mul_mem (hg.up d) ht) _
  have he : send (evalRingHom a) (wheel X (C d))=1 := by
    change induced (evalRingHom a) ((high (C d)*low X)^4)=_
    rw [map_pow]
    change send (evalRingHom a) (high (C d)*low X) ^ 4=_
    rw [send_mul,send_high,send_low,show evalRingHom a (C d)=d from eval_C,
      show evalRingHom a X=a from eval_X]
    exact wheel_root a d hd
  obtain ⟨D,hD⟩ := eval_flat he
  refine ⟨_,⟨_,hp,D,hD,rfl⟩,?_⟩
  have hc := congrArg Arr.c hD
  rw [wheel_c] at hc
  have hf : 2+C d*X = (X-C a)*C d := by
    rw [sub_mul,← dswRoot_map_mul,mul_comm a,hd,map_neg,map_ofNat]
    ring
  have hv : D.c=X*C d*((2+C d*X)^2-2) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    simp [scalar] at hc
    rw [←hc,hf]
    ring
  change eval a D.c ≠ 0
  have h₂ : eval a (2:K[X])=2 := map_ofNat (evalRingHom a) 2
  rw [hv,eval_mul,eval_mul,eval_X,eval_C,eval_sub,eval_pow,eval_add,eval_mul,eval_C,
    eval_X,hd,h₂,add_neg_cancel,zero_pow (by decide : (2:ℕ)≠0),zero_sub]
  exact mul_ne_zero (mul_ne_zero ha (show d≠0 from div_ne_zero (neg_ne_zero.mpr ht) ha)) (neg_ne_zero.mpr ht)

end Generate
end DSWBlock.Cover

end

end zDirFourth

section zDirFirst

/-! All lower first coefficients at a root and normalized generators at different roots. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma ShearGroup.first (hg : ShearGroup H) (ht : (2:K)≠0) (a : K) :
    AllLow H (X-C a) a := by
  intro z
  by_cases ha : a=0
  · subst a
    rw [map_zero,sub_zero]
    refine ⟨_,hg.dn z,⟨0,0,C z,0⟩,?_,?_⟩
    · (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,Lower]
  obtain ⟨M,hM,hc⟩ := wheel_jet hg ha ht
  obtain ⟨A,hA,he,_⟩ := hg.both ha ha ht (flip K)
  have hf := (hM.upper hg (by simp) ht hc (-z)).conj hA
  have hh : conjugateBy (flip K) (Upper (-z))=Lower z := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [conjugateBy,Upper,Lower,adj]
  rwa [he,hh] at hf

lemma nonroot_jet {z : K} (hz : W.eval a=z) (hn : z≠0)
    (h : Separate H W a (low z)) : Jet H W a (Lower 1) := by
  obtain ⟨A,hA,⟨P,hP⟩,he⟩ := h
  refine ⟨_,hA,P,hP,?_⟩
  have hh := congrArg mat he
  rw [mat_send,hP,map_sum,Arr.map_one,Arr.map_mul,map_scalar,
    show evalRingHom a W=z from hz,mat_low] at hh
  have hs : scalar z*P.map (evalRingHom a)=scalar z*Lower 1 := by
    rw [← add_left_cancel_iff (a:=1),hh]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Lower,scalar]
  rw [scalar_comm,scalar_comm (Lower 1)] at hs
  exact Arr.mul_cancel _ _ (D:=scalar z) (by simp [Arr.det,scalar,hn]) hs

end Generate
end DSWBlock.Cover

end

end zDirFirst

section zDirAdvance

/-! Taking a commutator with a normalized lower shear adds one factor to the congruence without losing the tangent direction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma Jet.bracket_lower (hw : W.eval a=0) {z : K}
    (h : Jet H W a (Diag z)) (g : Jet H U a (Lower 1)) :
    Jet H (W*U) a (Lower (-2*z)) := by
  obtain ⟨A,hA,P,hP,he⟩ := h
  obtain ⟨B,hB,Q,hQ,hf⟩ := g
  refine ⟨_,bracket_mem hA hB,_,bracket_mat hP hQ,?_⟩
  have hb : send (evalRingHom a) B=low (eval a U) := by
    apply mat_ext
    rw [mat_send,hQ,map_sum,Arr.map_one,Arr.map_mul,map_scalar,hf]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;>simp [Lower,scalar]
  have hs (A B : Arr K[X]) : (A-B).map (evalRingHom a) =
      A.map (evalRingHom a)-B.map (evalRingHom a) := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  rw [Arr.map_mul,hs,Arr.map_mul,Arr.map_mul,he,hf,←mat_send,send_mul,send_inv,send_inv,
    vanish_eval hw hP,hb,inv_one,one_mul]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Lower,Diag,adj] <;>ring

lemma AllLow.advance (hg : ShearGroup H) (hw : W.eval a=0) (ht : (2:K)≠0)
    (h : AllLow H W a) (g : Jet H U a (Lower 1)) :
    AllLow H (W*U) a := by
  intro z
  have he := (h.diag hg hw ht (z / -2)).bracket_lower hw g
  rwa [mul_div_cancel₀ _ (neg_ne_zero.mpr ht)] at he

lemma ShearGroup.root_unit [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K)
    (ht : (2:K)≠0) (ha : a≠0 ∨ a=b) : Jet H (X-C b) a (Lower 1) := by
  by_cases h : a=b
  · subst b; exact hg.first ht a 1
  have hn : eval a (X-C b) ≠ 0 := by rw [eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr h
  exact nonroot_jet rfl hn (hg.single hk (ha.resolve_right h) h ht _)

end Generate
end DSWBlock.Cover

end

end zDirAdvance

section zDirLayers

/-! Root isolation and all tangent orders in products of linear factors. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma poly_nonzero (s : Multiset K) : poly s ≠0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => rw [poly_cons];exact mul_ne_zero (X_sub_C_ne_zero _) ih

lemma poly_eval (s : Multiset K) (a : K) : (poly s).eval a=0 ↔ a∈s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [poly_cons,eval_mul,mul_eq_zero,eval_sub,eval_X,eval_C,sub_eq_zero,ih,Multiset.mem_cons]

variable [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K) (ht : (2:K)≠0)
include hg hk ht

lemma ShearGroup.layers (a : K) (s : Multiset K) (hz : ∀ b ∈ s, a≠0 ∨ a=b) :
    AllLow H ((X-C a)*poly s) a := by
  induction s using Multiset.induction_on with
  | empty => rw [poly_empty,mul_one];exact hg.first ht a
  | @cons b s ih =>
    rw [poly_cons,mul_comm (X-C b),←mul_assoc]
    refine (ih (fun i hi => hz _ (Multiset.mem_cons_of_mem hi))).advance hg ?_ ht
      (hg.root_unit hk ht (hz _ (Multiset.mem_cons_self ..)))
    simp

lemma ShearGroup.isolate (ha : a≠0) {s : Multiset K} (hn : a∉s) (g : SL K) :
    Separate H (poly s) a g := by
  induction s using Multiset.induction_on generalizing g with
  | empty =>
    obtain ⟨A,hA,he,_⟩ := hg.both ha ha ht g
    rw [poly_empty]
    exact ⟨_,hA,⟨mat A-1,by rw [scalar_one,one_mul,add_sub_cancel]⟩,he⟩
  | @cons b s ih =>
    rw [poly_cons]
    rw [Multiset.mem_cons,not_or] at hn
    exact separate_mul hk (hg.single hk ha hn.1 ht) (ih hn.2) g

end Generate
end DSWBlock.Cover

end

end zDirLayers

section zDirMatch

/-! A tangent coefficient determines the entire correction at the lifted modulus. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma trace_jet {D : Arr K[X]} (hd : mat A=1+scalar W*D) (hw : W≠0)
    (he : W.eval a=0) :
    (D.map (evalRingHom a)).a + (D.map (evalRingHom a)).d=0 := by
  have hm := mat_det A
  rw [hd] at hm
  simp [Arr.det,scalar] at hm
  have hf : D.a+D.d+W*D.det=0 := by
    apply mul_left_cancel₀ hw
    rw [Arr.det]
    linear_combination hm
  have hg := congrArg (eval a) hf
  rw [eval_add,eval_add,eval_mul,he,zero_mul,add_zero,eval_zero] at hg
  exact hg

lemma match_entry {f g : K[X]} (he : evalRingHom a f=evalRingHom a g) :
    res ((X-C a)*W) (W*f)=res ((X-C a)*W) (W*g) := by
  rw [res_diff,←mul_sub,mul_comm (X-C a)]
  exact mul_dvd_mul_left W ((res_diff ..).mp (eval_eq_res he))

lemma match_jet {D E : Arr K[X]} (hd : mat A=1+scalar W*D) (he : mat B=1+scalar W*E)
    (hf : D.map (evalRingHom a)=E.map (evalRingHom a)) :
    send (res ((X-C a)*W)) A=send (res ((X-C a)*W)) B := by
  apply mat_ext
  rw [mat_send,mat_send,hd,he,map_sum,map_sum]
  rw [add_right_inj]
  apply Arr.ext
  · simpa [Arr.map,scalar] using (match_entry (W:=W) (f:=D.a) (g:=E.a) (congrArg Arr.a hf))
  · simpa [Arr.map,scalar] using (match_entry (W:=W) (f:=D.b) (g:=E.b) (congrArg Arr.b hf))
  · simpa [Arr.map,scalar] using (match_entry (W:=W) (f:=D.c) (g:=E.c) (congrArg Arr.c hf))
  simpa [Arr.map,scalar] using (match_entry (W:=W) (f:=D.d) (g:=E.d) (congrArg Arr.d hf))

end Generate
end DSWBlock.Cover

end

end zDirMatch

section zDirGrowth

/-! Approximation of an arbitrary polynomial matrix based at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

variable [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K) (ht : (2:K)≠0)
include hg hk ht

lemma ShearGroup.repeated (W : K[X]) (hw : W≠0) (he : W.eval a=0)
    (hl : AllLow H W a) (hb : send (res W) A ∈ reduction H W) :
    send (res ((X-C a)*W)) A ∈ reduction H ((X-C a)*W) := by
  obtain ⟨B,hB,hb⟩ := in_reduction.mp hb
  have hf : Flat W (A*B⁻¹) := by rw [flat_iff,send_mul,send_inv,hb,mul_inv_cancel]
  obtain ⟨D,hD⟩ := hf
  obtain ⟨F,hF,E,hE,h₀⟩ := hl.full hg he ht (trace_jet hD hw he)
  have hh := match_jet hE hD h₀
  exact in_reduction.mpr ⟨F*B,H.mul_mem hF hB,by
    rw [send_mul,hh,send_mul,send_inv,inv_mul_cancel_right]⟩

lemma ShearGroup.add_root (hA : send (evalRingHom 0) A=1)
    {s : Multiset K} (hs : send (res (poly s)) A ∈ reduction H (poly s))
    (hz : a≠0 ∨ ∀ b ∈ s, b=0) :
    send (res (poly (a ::ₘ s))) A ∈ reduction H (poly (a ::ₘ s)) := by
  rw [poly_cons]
  by_cases ha : a ∈ s
  · apply hg.repeated hk ht _ (poly_nonzero _) ((poly_eval s a).mpr ha) _ hs
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [poly_cons]
    apply hg.layers hk ht
    intro b hb
    by_cases he : a=0
    · exact .inr (he.trans ((hz.resolve_left (not_ne_iff.mpr he)) b
        (Multiset.mem_cons_of_mem hb)).symm)
    exact .inl he
  by_cases he : a=0
  · subst a
    have h₀ : s=0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb =>
      ha ((hz.resolve_left (not_ne_iff.mpr rfl) b hb) ▸ hb)
    rw [h₀,poly_empty,mul_one,flat_iff.mp (eval_flat hA)]
    exact (reduction ..).one_mem
  obtain ⟨B,hB,hb⟩ := in_reduction.mp hs
  obtain ⟨D,hd,hw,hv⟩ := hg.isolate hk ht he ha (send (evalRingHom a) (A*B⁻¹))
  refine in_reduction.mpr ⟨D*B,H.mul_mem hd hB,join (mt (poly_eval s a).mp ha) ?_ ?_⟩
  · rw [send_mul,hv,send_mul,send_inv,inv_mul_cancel_right]
  rw [send_mul,flat_iff.mp hw,one_mul,hb]

end Generate
end DSWBlock.Cover

end

end zDirGrowth

section zDirWord

/-! Shears suffice for a based target at an arbitrary split polynomial, taking the zero root first. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma ShearGroup.word [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K)
    (ht : (2:K)≠0) (hA : send (evalRingHom 0) A=1) (s : Multiset K) :
    send (res (poly s)) A ∈ reduction H (poly s) := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ a ∈ s, a≠0
    · obtain ⟨a,ha,he⟩ := h
      exact (congrArg (fun t => send (res (poly t)) A ∈ reduction H (poly t)) (Multiset.cons_erase ha)).mp (hg.add_root hk ht hA
        (ih _ (Multiset.erase_lt.mpr ha)) (.inl he))
    push Not at h
    by_cases he : 0∈s
    · have hs : ∀ b ∈ s.erase 0, b=0 :=
        fun b hb => h b (Multiset.mem_of_le (Multiset.erase_le _ _) hb)
      exact (congrArg (fun t => send (res (poly t)) A ∈ reduction H (poly t)) (Multiset.cons_erase he)).mp (hg.add_root hk ht hA
        (ih _ (Multiset.erase_lt.mpr he)) (a:=0) (.inr hs))
    have h₀ : s=0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb => he ((h b hb) ▸ hb)
    rw [h₀,poly_empty]
    exact Dense.unit H A

lemma ShearGroup.kernel [Fintype K] (hg : ShearGroup H) (hk : 3<Fintype.card K)
    (ht : (2:K)≠0) (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    {g : SL (AdjoinRoot V)} (he : send (atZero hx) g=1) : g ∈ reduction H V := by
  have hh : LinearGroup (⊤ : Subgroup (SL K[X])) := ⟨fun _ => trivial,fun _ => trivial⟩
  obtain ⟨A,_,rfl⟩ := hh.surjective hk ht hm hs g
  have ho : send (evalRingHom 0) A=1 := by
    refine Eq.trans ?_ he
    apply mat_ext
    apply Arr.ext <;> exact (atZero_res hx _).symm
  suffices ∀ W : K[X], W.Monic → W.Splits → send (res W) A ∈ reduction H W from this _ hm hs
  intro W hW hS
  rw [hS.eq_prod_roots_of_monic hW]
  exact hg.word hk ht ho _

end Generate
end DSWBlock.Cover

end

end zDirWord

section zDirFinite

/-! Removing the constant upper shears after interpolation. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

def shearBased (π : K[X] →+* R) (S : Subgroup (SL R)) : Subgroup (SL K[X]) where
  carrier := {A | (∃ z, send (evalRingHom 0) A=high z) ∧ ∀ x, sectionAt π A (high x) ∈ S}
  one_mem' := ⟨⟨0,by rw [send_one];apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;>simp⟩,fun x => by simp [sectionAt]⟩
  mul_mem' := by
    rintro A B ⟨⟨z,hz⟩,ha⟩ ⟨⟨w,hw⟩,hb⟩
    refine ⟨⟨z+w,by rw [send_mul,hz,hw,high_add]⟩,fun x => ?_⟩
    rw [section_mul,hz,←high_add]
    exact S.mul_mem (ha _) (hb _)
  inv_mem' := by
    rintro A ⟨⟨z,hz⟩,ha⟩
    refine ⟨⟨-z,by rw [send_inv,hz,high_neg]⟩,fun x => ?_⟩
    rw [section_inv,hz,←high_neg,←high_add]
    exact S.inv_mem (ha _)

def tilt (π : K[X] →+* R) (x y : K) : SL R :=
  high (π (C x))*low (π (C y*X))*(high (π (C x)))⁻¹

lemma shearBased_full {π : K[X] →+* R} {S : Subgroup (SL R)}
    (h : ∀ x y, tilt π x y ∈ S) : ShearGroup (shearBased π S) := by
  constructor
  · intro x
    refine ⟨⟨x,by rw [send_high];exact congrArg high eval_C⟩,fun z => ?_⟩
    rw [←send_high,section_const]
    exact S.one_mem
  intro y
  have he : send (evalRingHom 0) (low (C y*X))=1 := by
    rw [send_low]
    apply mat_ext
    change mat (low (eval 0 (C y*X)))=1
    rw [eval_mul,eval_X,mul_zero]
    rfl
  refine ⟨⟨0,by rw [he];apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp⟩,fun z => ?_⟩
  rw [sectionAt,he,mul_one,send_high,send_low]
  exact h z y

end Generate
end DSWBlock.Cover

end

end zDirFinite

section zDirGenerate

/-! Finite affine directions alone generate the kernel of evaluation at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

theorem finite_generate [Fintype K] (hk : 3<Fintype.card K) (ht : (2:K)≠0)
    (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    {S : Subgroup (SL (AdjoinRoot V))} (hh : ∀ x y, tilt (res V) x y ∈ S)
    {g : SL (AdjoinRoot V)} (he : send (atZero hx) g=1) : g∈S := by
  obtain ⟨A,hA,rfl⟩ := in_reduction.mp ((shearBased_full hh).kernel hk ht hm hs hx he)
  have h₀ : high (0:K)=1 := by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp
  have h := hA.2 0
  rwa [h₀,based_section hx he] at h

lemma tilt_inv (π : K[X] →+* R) (x y : K) : (tilt π x y)⁻¹=tilt π x (-y) := by
  have hl (t : R) : (low t)⁻¹=low (-t) := by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]
  simp only [tilt,mul_inv_rev,inv_inv,hl,map_neg,neg_mul]
  rw [mul_assoc]

lemma tilt_base (hx : X ∣ V) (x y : K) :
    send (atZero hx) (tilt (res V) x y)=1 := by
  rw [tilt,send_mul,send_mul,send_inv,send_low,atZero_res,eval_mul,eval_X,mul_zero,
    show low (0:K)=1 by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp,mul_one,mul_inv_cancel]

end Generate
end DSWBlock.Cover

end

end zDirGenerate

section zDirFollow

/-! Closing a relation under all words in the finite directions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

variable {l : ℕ} {T : (Fin l → Arr R) → (Fin l → Arr R) → Prop}
def Follow (T : (Fin l → Arr R) → (Fin l → Arr R) → Prop) (g : SL R) :=
  ∀ x, T x (fun i => conjugateBy g (x i))

lemma Follow.mul (ht : ∀ x y z, T x y → T y z → T x z) {g h : SL R} (hg : Follow T g) (hh : Follow T h) :
    Follow T (g*h) := by
  intro x
  simp only [conj_mul]
  exact ht _ _ _ (hh x) (hg _)

def moves (T : (Fin l → Arr R) → (Fin l → Arr R) → Prop)
    (hr : ∀ x, T x x) (ht : ∀ x y z, T x y → T y z → T x z) : Subgroup (SL R) where
  carrier := {g | Follow T g ∧ Follow T g⁻¹}
  one_mem' := by
    have he : Follow T 1 := fun x => by simp only [conj_one];exact hr x
    exact ⟨he,by rw [inv_one];exact he⟩
  mul_mem' hg hh := ⟨hg.1.mul ht hh.1,by rw [mul_inv_rev];exact hh.2.mul ht hg.2⟩
  inv_mem' hg := ⟨hg.2,by rw [inv_inv];exact hg.1⟩

variable [Fintype K] [Fintype (AdjoinRoot V)]
    {D : (Fin l → Arr (AdjoinRoot V)) → (Fin l → Arr (AdjoinRoot V)) → Prop}

lemma trajectory (hk : 3<Fintype.card K) (h₂ : (2:K)≠0)
    (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    (hr : ∀ x, D x x) (ht : ∀ x y z, D x y → D y z → D x z) (hd : ∀ x y, Follow D (tilt (res V) x y))
    (g : kernelGroup (atZero hx)) : Follow D g.val := by
  have he (x y : K) : tilt (res V) x y ∈ moves D hr ht :=
    ⟨hd x y,by rw [tilt_inv];exact hd x (-y)⟩
  exact (finite_generate hk h₂ hm hs hx he g.property).1

end Generate
end DSWBlock.Cover

end

end zDirFollow

section zDirReach

/-! The finite tilt paths give the precise orbit budget at every moment order. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

open DSWBlock.Phase DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable [Fintype K] [Fintype (AdjoinRoot V)] {l : ℕ}

theorem tilt_reaches [BasePrime] {I F G : Type} [Fintype I] [Fintype G]
    {p : Pol I} {e : Order I} {B : Finset I} {r : Radii Unit I}
    [Field F] [Fintype F] {ι : G → I} {u : F →*₀ Germ.K}
    (hk : 3<Fintype.card K) (h₂ : (2:K)≠0)
    (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    (J : (Fin l → Arr (AdjoinRoot V)) ≃ (G → F))
    (M : ∀ x, GridPoint p e B r ι u x)
    (h : ∀ x y, Follow (fun f g => Journey (M (J f)).toProbe (M (J g)).toProbe)
      (tilt (res V) x y)) :
    Reaches M (orbitNumber (atZero hx) l) := by
  let s := MulAction.orbitRel (kernelGroup (atZero hx)) (Fin l → Arr (AdjoinRoot V))
  let E := Fintype.equivFin (OrbitSet (atZero hx) l)
  refine ⟨fun i => J (Quotient.out (E.symm i)),fun x => ?_⟩
  obtain ⟨y,rfl⟩ := J.surjective x
  refine ⟨E (Quotient.mk s y),?_⟩
  simp only
  have hee : E.symm (E (Quotient.mk s y)) = Quotient.mk s y := E.symm_apply_apply _
  rw [hee]
  have he : s y (Quotient.out (Quotient.mk s y)) := Quotient.exact (Quotient.out_eq _).symm
  obtain ⟨g,hg⟩ := (MulAction.orbitRel_apply).mp he
  have ht := trajectory (l:=l) (D:=fun f g => Journey (M (J f)).toProbe (M (J g)).toProbe) hk h₂ hm hs hx (fun _ => Relation.ReflTransGen.refl)
    (fun _ _ _ a b => a.trans b) h g (Quotient.out (Quotient.mk s y))
  conv => rhs;rw [←hg]
  exact ht

end Generate
end DSWBlock.Cover

end

end zDirReach

section zFcVector

/-! Fourier orthogonality in any dimension and over an arbitrary finite field. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]

abbrev Dot (I F : Type) [Fintype I] [Field F] (x y : I → F) : F := ∑ i, x i*y i

lemma dot_zero (x : I → F) : Dot I F 0 x=0 := by simp [Dot]

lemma dot_sub (x y z : I → F) : Dot I F z (x-y)=Dot I F z x-Dot I F z y := by
  simp [Dot,mul_sub,sum_sub_distrib]

lemma add_sum (ψ : AddChar F ℂ) (w : I → F) : ψ (∑ i, w i) = ∏ i, ψ (w i) := by
  suffices ∀ S : Finset I, ψ (∑ i ∈ S, w i) = ∏ i ∈ S, ψ (w i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [sum_insert ha,prod_insert ha,ψ.map_add_eq_mul,ih]

lemma sum_dot [DecidableEq I] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0) (w : I → F) :
    ∑ x, ψ (h * Dot I F x w) = if w=0 then (Fintype.card (I → F):ℂ) else 0 := by
  by_cases hw : w=0
  · simp [hw,Dot]
  rw [ite_eq_right hw]
  have ha (x : I → F) : ψ (h * Dot I F x w) = ∏ i, ψ (x i * (h*w i)) := by
    rw [Dot,mul_sum,add_sum]
    exact prod_congr rfl fun i _ => by rw [mul_left_comm]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  simp_rw [ha]
  rw [← Fintype.prod_sum (fun i x => ψ (x * (h*w i)))]
  refine prod_eq_zero (mem_univ i) ?_
  rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  rw [ite_eq_right (mul_ne_zero hh hi),Nat.cast_zero]

abbrev Pt (F : Type) := Bool → F
def pair (x y : Pt F) := Dot Bool F x y
lemma pt_card (F : Type) [Fintype F] : Fintype.card (Pt F)=Fintype.card F^2 := by
  rw [Fintype.card_fun,Fintype.card_bool]

end DSWBlock.Phase.Count

end

end zFcVector

section zFcPlancherel

/-! Adapted from F3bgcWeilTwoFullModulusMoment.Fourier by @zhengjieji (Apache-2.0), in dimension two with arbitrary vertex weights. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]

theorem chain_parseval (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0) (w : Pt F → ℂ) :
    (∑ y, ‖∑ a, w a * ψ (h * (pair y a))‖ ^ 2) =
      (Fintype.card (Pt F) : ℝ) * (∑ a, ‖w a‖ ^ 2) := by
  have hgram (a b : Pt F) :
      (∑ y, ψ (h * (pair y a)) * conj (ψ (h * (pair y b)))) =
        if a = b then (Fintype.card (Pt F) : ℂ) else 0 := by
    have step (y : Pt F) :
        ψ (h * (pair y a)) * conj (ψ (h * (pair y b))) = ψ (h * pair y (a - b)) := by
      rw [← Complex.inv_eq_conj (ψ.norm_apply _), ← div_eq_mul_inv, ← ψ.map_sub_eq_div]
      rw [pair,pair,pair,dot_sub,mul_sub]
    simp_rw [step]
    unfold pair
    simpa only [Pt,sub_eq_zero] using sum_dot ψ hψ h hh (a-b)
  have hexp (z : Pt F → ℂ) :
      ((‖∑ a, z a‖^2 : ℝ) : ℂ) = ∑ a, ∑ b, z a * conj (z b) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    simp_rw [mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [hexp, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have he (b : Pt F) :
      (∑ y, w a * ψ (h * (pair y a)) * (conj (w b) * conj (ψ (h * (pair y b))))) =
        w a * conj (w b) * (if a = b then (Fintype.card (Pt F) : ℂ) else 0) := by
    rw [← hgram a b, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he, mul_ite, mul_zero]
  rw [sum_ite_eq (s := univ)]
  simp only [mem_univ, ite_true, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

def chainPhase : {k : ℕ} → (Fin k → Pt F → F) → Pt F → (Fin k → Pt F) → F
  | 0, _, _, _ => 0
  | _+1, g, y, x => pair y (x 0) + (g 0 (x 0) +
      chainPhase (fun i => g i.succ) (x 0) (fun i => x i.succ))

def chainValue (ψ : AddChar F ℂ) (h : F) (f : Pt F → ℂ) {k : ℕ}
    (g : Fin k → Pt F → F) (y : Pt F) : ℂ :=
  ∑ x : Fin k → Pt F, (∏ i, f (x i)) * ψ (h * chainPhase g y x)

lemma chain_step (ψ : AddChar F ℂ) (h : F) (f : Pt F → ℂ) {k : ℕ}
    (g : Fin (k+1) → Pt F → F) (y : Pt F) :
    chainValue ψ h f g y = ∑ a : Pt F,
      (f a * ψ (h * g 0 a) * chainValue ψ h f (fun i : Fin k => g i.succ) a) *
      ψ (h * (pair y a)) := by
  unfold chainValue
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Pt F)), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change (∏ i : Fin (k+1), f (Fin.cons (α := fun _ => Pt F) a x i)) *
    ψ (h * chainPhase g y (Fin.cons (α := fun _ => Pt F) a x)) = _
  rw [Fin.prod_univ_succ]
  simp only [chainPhase, Fin.cons_zero, Fin.cons_succ, mul_add, ψ.map_add_eq_mul]
  ring

omit [Fintype F] in
theorem chainPhase_eq {k : ℕ} (g : Fin (k+1) → Pt F → F)
    (y : Pt F) (x : Fin (k+1) → Pt F) :
    chainPhase g y x =
      pair y (x 0) + (∑ i, g i (x i)) + ∑ i : Fin k, pair (x i.castSucc) (x i.succ) := by
  induction k generalizing y with
  | zero => simp [chainPhase]
  | succ k ih =>
    have h := ih (fun i => g i.succ) (x 0) (fun i => x i.succ)
    rw [chainPhase, h, Fin.sum_univ_succ (fun i => g i (x i)),
      Fin.sum_univ_succ (fun i : Fin (k+1) => pair (x i.castSucc) (x i.succ))]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    ring

end DSWBlock.Phase.Count

end

end zFcPlancherel
