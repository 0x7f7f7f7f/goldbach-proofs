import Conjectures.LanglandsBridges.ExceptionalOpenCoadjointOrbit.SourceOne

section
namespace LiuOpen.Proj
open Polynomial Matrix
variable {R k : Type} [CommRing R] [Field k] {d : ℕ}
noncomputable def syl (d : ℕ) (f g : R[X]) : Matrix (Fin (2*d)) (Fin (2*d)) R :=
  Matrix.of fun i j => ∑ m ∈ Finset.range d,
    if i.val<d then (if i.val+m=j.val then f.coeff m else 0)
    else (if j.val+m=i.val then g.coeff m else 0)
theorem syl_map (a : R →+* k) (f g : R[X]) (d : ℕ) :
    a.mapMatrix (syl d f g)=syl d (f.map a) (g.map a) := by
  ext i j
  simp [syl,RingHom.mapMatrix_apply,map_sum,apply_ite a,coeff_map]
theorem syl_one (hd : 0<d) : syl d (1:R[X]) 1=1 := by
  ext i j
  rw [Matrix.one_apply,syl,Matrix.of_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · by_cases h : i.val<d <;> simp [h,Fin.ext_iff,eq_comm]
  · intro m _ h
    simp [coeff_one,h]
theorem det_zero {A : Matrix (Fin (2*d)) (Fin (2*d)) k} {x : Fin (2*d) → k}
    (hx : x≠0) (h : A.mulVec x=0) : A.det=0 := by
  by_contra hn
  have e := congrArg (fun y => A⁻¹.mulVec y) h
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mulVec,mulVec_zero] at e
  exact hx e
theorem det_col (A : Matrix (Fin (2*d)) (Fin (2*d)) k) (j : Fin (2*d))
    (h : ∀ i,A i j=0) : A.det=0 := by
  apply det_zero (x:=Pi.single j 1)
  · intro e
    simpa using congrFun e j
  · rw [mulVec_single_one]
    exact funext h
end LiuOpen.Proj
end

section
namespace LiuOpen.Proj
open Polynomial
variable {J k : Type} [Field k] [IsAlgClosed k]
abbrev A (J k : Type) [Field k] := MvPolynomial J k
def holds (C : (J → k) → k → Prop) (f : (A J k)[X]) :=
  ∀ z t,C z t → eval₂ (MvPolynomial.eval z) t f=0
def regular (C : (J → k) → k → Prop) :=
  ∀ y t,¬C y t → ∃ f : (A J k)[X],holds C f ∧ eval₂ (MvPolynomial.eval y) t f≠0
def ideal (C : (J → k) → k → Prop) : Ideal ((A J k)[X]) :=
  { add_mem' := by
      intro f g hf hg z t h
      rw [eval₂_add,hf z t h,hg z t h,add_zero]
    carrier := {f | holds C f}
    zero_mem' := by intro z t h;rw [eval₂_zero]
    smul_mem' := by
      intro f g hg z t h
      rw [smul_eq_mul,eval₂_mul,hg z t h,mul_zero] }
theorem cert {C : (J → k) → k → Prop} (hc : regular C) (y : J → k) (hy : ∀ t,¬C y t) :
    ∃ f : (A J k)[X],holds C f ∧ f.map (MvPolynomial.eval y)=1 := by
  let m := mapRingHom (MvPolynomial.eval y)
  have hm : Function.Surjective m := map_surjective (MvPolynomial.eval y)
    (fun x => ⟨MvPolynomial.C x,by simp⟩)
  let I := Ideal.map m (ideal C)
  let g := Submodule.IsPrincipal.generator I
  have hd : g.degree=0 := by
    by_contra h
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root g h
    obtain ⟨f,hf,he⟩ := hc y t (hy t)
    have hmem : m f ∈ I := Ideal.mem_map_of_mem m (show f ∈ ideal C from hf)
    rw [←Ideal.span_singleton_generator I,Ideal.mem_span_singleton] at hmem
    apply he
    rw [←eval_map]
    change eval t (m f)=0
    obtain ⟨q,hq⟩ := hmem
    rw [hq,eval_mul,show eval t g=0 from ht,zero_mul]
  have ht : (1:k[X]) ∈ I := by
    rw [←Ideal.span_singleton_generator I,Ideal.mem_span_singleton]
    exact (isUnit_iff_degree_eq_zero.mpr hd).dvd
  exact (Ideal.mem_map_iff_of_surjective m hm).mp ht
end LiuOpen.Proj
end

section
namespace LiuOpen.Proj
open Polynomial Matrix
variable {k : Type} [Field k] {d : ℕ}
theorem middle {f g : k[X]} (hf : f.natDegree<d) (hg : g.natDegree<d)
    {t : k} (ht : t≠0) (h : f.eval t=0) (l : g.eval t⁻¹=0) :
    (syl d f g).det=0 := by
  apply det_zero (x:=fun i => t^i.val)
  · intro e
    have := congrFun e (⟨0,by omega⟩ : Fin (2*d))
    exact one_ne_zero (α:=k) (by simpa using this)
  funext i
  simp only [mulVec,dotProduct,syl,Matrix.of_apply,Finset.sum_mul,Pi.zero_apply]
  rw [Finset.sum_comm]
  by_cases hi : i.val<d
  · conv_rhs => rw [←zero_mul (t^i.val),←h,eval_eq_sum_range' hf,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have := Finset.mem_range.mp hm
    rw [Finset.sum_eq_single_of_mem (⟨i.val+m,by omega⟩ : Fin (2*d)) (Finset.mem_univ _)]
    · simp [hi,pow_add,mul_assoc,mul_comm,mul_left_comm]
    · intro j _ hj
      have hn : i.val+m≠j.val := fun e => hj (Fin.ext e.symm)
      simp [hi,hn]
  · conv_rhs => rw [←zero_mul (t^i.val),←l,eval_eq_sum_range' hg,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have := Finset.mem_range.mp hm
    rw [Finset.sum_eq_single_of_mem (⟨i.val-m,by omega⟩ : Fin (2*d)) (Finset.mem_univ _)]
    · have eq : i.val-m+m=i.val := by omega
      simp only [ite_eq_right hi,eq,ite_true]
      rw [mul_assoc,inv_pow]
      congr 1
      have e : t^i.val=t^m*t^(i.val-m) := by rw [←pow_add];congr 1;omega
      rw [e,inv_mul_cancel_left₀ (pow_ne_zero m ht)]
    · intro j _ hj
      have hn : j.val+m≠i.val := fun e => hj (Fin.ext (by dsimp;omega))
      simp [hi,hn]
end LiuOpen.Proj
end

section
namespace LiuOpen.Proj
open Polynomial Matrix
variable {k : Type} [Field k] {d : ℕ}
theorem first (hd : 0<d) {f g : k[X]} (h : f.eval 0=0) : (syl d f g).det=0 := by
  apply det_col _ ⟨0,by omega⟩
  intro i
  simp only [syl,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have := Finset.mem_range.mp hm
  split
  · split
    · have e : m=0 := by omega
      rw [e,coeff_zero_eq_eval_zero,h]
    · rfl
  · exact ite_eq_right (by omega)
theorem last (hd : 0<d) {f g : k[X]} (h : g.eval 0=0) : (syl d f g).det=0 := by
  apply det_col _ ⟨2*d-1,by omega⟩
  intro i
  simp only [syl,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have := Finset.mem_range.mp hm
  split
  · exact ite_eq_right (by omega)
  · split
    · have e : m=0 := by omega
      rw [e,coeff_zero_eq_eval_zero,h]
    · rfl
end LiuOpen.Proj
end

section
namespace LiuOpen
variable {J k : Type} [Field k]
def closed (S : Set (J → k)) := ∀ y,y ∉ S →
  ∃ f : MvPolynomial J k,(∀ z ∈ S,MvPolynomial.eval z f=0) ∧ MvPolynomial.eval y f≠0
namespace Proj
open Polynomial Matrix
def image (C D : (J → k) → k → Prop) := {z | (∃ t,C z t) ∨ D z 0}
theorem project [IsAlgClosed k] {C D : (J → k) → k → Prop} (hc : regular C)
    (hd : regular D) (he : ∀ z t,t≠0 → (C z t ↔ D z t⁻¹)) : closed (image C D) := by
  intro y hy
  have cy (t) : ¬C y t := fun h => hy (.inl ⟨t,h⟩)
  have dy (t) : ¬D y t := by
    by_cases ht : t=0
    · subst t;exact fun h => hy (.inr h)
    · simpa using mt (he y t⁻¹ (inv_ne_zero ht)).mpr (cy _)
  obtain ⟨f,hf,fy⟩ := cert hc y cy
  obtain ⟨g,hg,gy⟩ := cert hd y dy
  let d := f.natDegree+g.natDegree+1
  have h : 0<d := by unfold d;omega
  refine ⟨(syl d f g).det,?_,?_⟩
  · intro z hz
    rw [RingHom.map_det,syl_map]
    rcases hz with ⟨t,ht⟩|ht
    · by_cases hn : t=0
      · subst t
        apply first h
        rw [eval_map];exact hf z 0 ht
      · apply middle (t:=t) _ _ hn
        · rw [eval_map];exact hf z _ ht
        · rw [eval_map];exact hg z _ ((he z t hn).mp ht)
        · exact lt_of_le_of_lt natDegree_map_le (by unfold d;omega)
        · exact lt_of_le_of_lt natDegree_map_le (by unfold d;omega)
    · apply last h
      rw [eval_map];exact hg z 0 ht
  · rw [RingHom.map_det,syl_map,fy,gy,syl_one h,det_one]
    exact one_ne_zero
end Proj
end LiuOpen
end

section
namespace LiuOpen
open MvPolynomial
abbrev Pol (k : Type) [Field k] := MvPolynomial Unit k
variable {J k : Type} [Field k]
noncomputable def ev (z : k) := eval (fun _ : Unit => z)
theorem compose (p : J → Pol k) (f : MvPolynomial J k) (z : k) :
    ev z (aeval p f)=aeval (fun j => ev z (p j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add]
  | mul_X _ _ h => rw [map_mul,map_mul,h,map_mul,aeval_X,aeval_X]
def connected (N : Set (J → k)) :=
  ∀ x ∈ N,∀ y ∈ N,∃ p : J → Pol k,
    (∀ z : k,(fun j => ev z (p j)) ∈ N) ∧ (∀ j,ev 0 (p j)=x j) ∧ (∀ j,ev 1 (p j)=y j)
theorem prime [Infinite k] {N : Set (J → k)} (hn : N.Nonempty) (h : connected N) :
    (vanishingIdeal k N).IsPrime := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := hn
    have hh : 1 ∈ vanishingIdeal k N := by rw [he];trivial
    have hm := mem_vanishingIdeal_iff.mp hh x hx
    simp at hm
  intro f g hfg
  rw [mem_vanishingIdeal_iff] at hfg
  rw [mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  by_contra! hh
  obtain ⟨⟨x,hx,hf⟩,y,hy,hg⟩ := hh
  obtain ⟨p,hp,h₀,h₁⟩ := h x hx y hy
  have hz : aeval p (f*g) = 0 := by
    apply MvPolynomial.funext
    intro t
    have ht : t = fun _ => t () := by funext i;cases i;rfl
    rw [ht,map_zero]
    exact (compose p _ _).trans (hfg _ (hp _))
  rw [map_mul] at hz
  rcases mul_eq_zero.mp hz with a|a
  · apply hf
    rw [←show (fun j => ev 0 (p j))=x from funext h₀,←compose,a,map_zero]
  · apply hg
    rw [←show (fun j => ev 1 (p j))=y from funext h₁,←compose,a,map_zero]
end LiuOpen
end

section
namespace LiuOpen
open MvPolynomial
variable {k I J : Type} [Field k]
noncomputable def run (F : J → MvPolynomial I k) (x : I → k) := fun j => eval x (F j)
theorem subst (F : J → MvPolynomial I k) (x : I → k) (f : MvPolynomial J k) :
    eval x (aeval F f)=eval (run F x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add]
  | mul_X _ _ h => rw [map_mul,map_mul,h,map_mul,aeval_X,eval_X]; rfl
variable [Fintype I]
noncomputable def du (x v : I → k) (f : MvPolynomial I k) :=
  ∑ i, eval x (pderiv i f) * v i
theorem duX (x v : I → k) (i : I) : du x v (X i)=v i := by
  classical
  simp [du,pderiv_X,Pi.single_apply,apply_ite (eval x)]
theorem duAdd (x v : I → k) (f g : MvPolynomial I k) :
    du x v (f+g)=du x v f+du x v g := by simp [du,add_mul,Finset.sum_add_distrib]
theorem duMul (x v : I → k) (f g : MvPolynomial I k) :
    du x v (f*g)=du x v f*eval x g+eval x f*du x v g := by
  simp only [du,pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
noncomputable def jac (F : J → MvPolynomial I k) (x : I → k) : (I → k) →ₗ[k] (J → k) where
  toFun v j := du x v (F j)
  map_add' v w := by funext j;simp [du,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by funext j;simp [du,Finset.mul_sum,mul_left_comm]
variable [Fintype J]
theorem chain (F : J → MvPolynomial I k) (x v : I → k) (f : MvPolynomial J k) :
    du x v (aeval F f)=du (run F x) (jac F x v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [du,pderiv_C]
  | add _ _ h g => rw [map_add,duAdd,h,g,duAdd]
  | mul_X _ _ h => rw [map_mul,duMul,h,subst,subst,duMul,duX,aeval_X]; rfl
variable [Infinite k]
theorem inj (F : J → MvPolynomial I k) (G : I → MvPolynomial J k)
    (h : ∀ x,run G (run F x)=x) (x : I → k) : Function.Injective (jac F x) := by
  have lin (v : I → k) : jac G (run F x) (jac F x v) = v := by
    funext i
    have hid : aeval F (G i)=X i := by
      apply MvPolynomial.funext
      intro t
      rw [subst,eval_X]
      exact congrFun (h t) i
    change du (run F x) _ (G i)=_
    rw [←chain,hid,duX]
  exact Function.LeftInverse.injective (g:=jac G (run F x)) lin
def tang (N : Set (J → k)) (y : J → k) := {v : J → k | ∀ f ∈ vanishingIdeal k N,du y v f=0}
theorem tangent (F : J → MvPolynomial I k) {N : Set (J → k)}
    (h : ∀ x,run F x ∈ N) (x v : I → k) : jac F x v ∈ tang N (run F x) := by
  intro f hf
  have H : aeval F f=0 := by
    apply MvPolynomial.funext
    intro y
    rw [subst,map_zero]
    simpa only [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hf _ (h y)
  rw [←chain,H]
  simp [du]
end LiuOpen
end

section
namespace LiuOpen
open MvPolynomial
variable {k I J : Type} [Field k] [Fintype I]
def mult (w : I → ℕ) (s : k) (x : I → k) (i : I) := s ^ w i * x i
noncomputable def mulP (w : I → ℕ) (s : k) (i : I) : MvPolynomial I k := C (s^w i)*X i
theorem mulRun (w : I → ℕ) (s : k) (x : I → k) : run (mulP w s) x = mult w s x := by
  funext i
  simp [mulP,run,mult]
theorem mulJac (w : I → ℕ) (s : k) (x : I → k) : jac (mulP w s) 0 x = mult w s x := by
  funext i
  change du 0 x _=_
  rw [mulP,duMul,duX,eval_C]
  simp [du,mult]
variable [Infinite k]
theorem jacScale (w : I → ℕ) (v : J → ℕ) (F : J → MvPolynomial I k)
    (h : ∀ s x,run F (mult w s x)=mult v s (run F x)) (s : k) (x : I → k) :
    jac F 0 (mult w s x)=mult v s (jac F 0 x) := by
  funext j
  have eq : aeval (mulP w s) (F j) = C (s ^ v j) * F j := by
    apply MvPolynomial.funext
    intro y
    rw [subst,mulRun,map_mul,eval_C]
    exact congrFun (h s y) j
  have e := congrArg (du 0 x) eq
  rw [chain,mulJac,mulRun,show mult w s 0=0 from by funext i;simp [mult],
    duMul,eval_C] at e
  rw [show du 0 x (C (s^v j))=0 by simp [du],zero_mul,zero_add] at e
  exact e
theorem tangPlus [Fintype J] {F : J → MvPolynomial I k} {N : Set (J → k)}
    (b : J → k) (hz : run F 0=0) (h : ∀ x,b+run F x ∈ N) (v : I → k) :
    jac F 0 v ∈ tang N b := by
  let f := fun j => C (b j) + F j
  have e (x : I → k) : run f x=b+run F x := by funext j;simp [run,f]
  have d : jac f 0 v=jac F 0 v := by
    funext j
    change du 0 v (C (b j)+F j)=du 0 v (F j)
    rw [duAdd]
    simp [du]
  have H := tangent f (N:=N) (fun x => by rw [e];exact h x) 0 v
  rwa [d,e,hz,add_zero] at H
theorem vanishZero (F : J → MvPolynomial I k) (w : I → ℕ) (v : J → ℕ)
    (h : ∀ s x,run F (mult w s x)=mult v s (run F x)) (hw : ∀ i,0<w i)
    (hz : ∃ x,run F x=0) : run F 0=0 := by
  obtain ⟨x,hx⟩ := hz
  have H := h 0 x
  rw [hx,show mult w 0 x=0 by funext i;simp [mult,zero_pow (hw i).ne']] at H
  exact H.trans (by funext j;simp [mult])
theorem off (F : J → MvPolynomial I k) (w : I → ℕ) (v : J → ℕ)
    (h : ∀ s x,run F (mult w s x)=mult v s (run F x)) (hw : ∀ i,0<w i)
    (x : I → k) (j : J) (hj : v j=0) : jac F 0 x j=0 := by
  have H := congrFun (jacScale w v F h 0 x) j
  rw [show mult w 0 x=0 by funext i;simp [mult,zero_pow (hw i).ne'],map_zero] at H
  simpa [mult,hj] using H.symm
end LiuOpen
end

section
namespace LiuOpen
open Matrix MvPolynomial
variable {J k : Type} [Field k]
def cl (S : Set (J → k)) := zeroLocus k (vanishingIdeal k S)
theorem cl_mem {S : Set (J → k)} {x : J → k} :
    x ∈ cl S ↔ ∀ f : MvPolynomial J k,(∀ y ∈ S,eval y f=0) → eval x f=0 := by
  rw [cl,mem_zeroLocus_iff]
  exact ⟨fun h f hf => h f (mem_vanishingIdeal_iff.mpr hf),
    fun h f hf => h f (mem_vanishingIdeal_iff.mp hf)⟩
theorem cl_sub (S : Set (J → k)) : S ⊆ cl S :=
  fun x hx => cl_mem.mpr fun f hf => hf _ hx
theorem cl_closed (S : Set (J → k)) : closed (cl S) := by
  intro x hx
  rw [cl_mem] at hx
  push Not at hx
  obtain ⟨f,hf,h⟩ := hx
  exact ⟨f,fun _ hy => cl_mem.mp hy f hf,h⟩
theorem closed.lift {S T : Set (J → k)} (h : closed T) (hs : S ⊆ T) : cl S ⊆ T := by
  intro x hx
  by_contra hn
  obtain ⟨f,hf,he⟩ := h x hn
  exact he (cl_mem.mp hx f (fun _ hy => hf _ (hs hy)))
theorem closed.eq {S : Set (J → k)} (h : closed S) : cl S=S :=
  Set.Subset.antisymm (h.lift (Set.Subset.rfl)) (cl_sub S)
variable [Fintype J]
theorem closed.pre {S : Set (J → k)} (h : closed S) (M : Matrix J J k) :
    closed {x | x ᵥ* M ∈ S} := by
  intro y hy
  obtain ⟨f,hf,he⟩ := h (y ᵥ* M) hy
  let L := fun j => ∑ i : J,X i * C (M i j)
  have sl (x : J → k) : eval x (aeval L f)=eval (x ᵥ* M) f := by
    rw [subst]
    have hl : run L x=x ᵥ* M := by funext j;simp [run,L,vecMul,dotProduct]
    rw [hl]
  refine ⟨aeval L f,fun x hx => ?_,?_⟩
  · rw [sl];exact hf _ hx
  · rw [sl];exact he
theorem cl_mul {S T : Set (J → k)} (h : closed T) (M : Matrix J J k)
    (hs : ∀ x ∈ S,x ᵥ* M ∈ T) : ∀ x ∈ cl S,x ᵥ* M ∈ T :=
  fun _ hx => (h.pre M).lift (fun {x} => hs x) hx
end LiuOpen
end

section
namespace LiuOpen
open Matrix Polynomial
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J]
def curve (m : k → Matrix J J k) :=
  ∃ P : Matrix J J k[X],∀ t,(evalRingHom t).mapMatrix P=m t
theorem curve.regular {m : k → Matrix J J k} (hm : curve m) {S : Set (J → k)}
    (hc : closed S) : Proj.regular (fun z t => z ᵥ* m t ∈ S) := by
  obtain ⟨P,hP⟩ := hm
  intro y t hy
  obtain ⟨f,hf,he⟩ := hc (y ᵥ* m t) hy
  let L : J → (Proj.A J k)[X] := fun j => ∑ i,C (MvPolynomial.X i)*(P i j).map MvPolynomial.C
  let u := MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) L f
  have ev (z : J → k) (s : k) :
      eval₂ (MvPolynomial.eval z) s u=MvPolynomial.eval (z ᵥ* m s) f := by
    rw [←hP]
    let E := eval₂RingHom (MvPolynomial.eval z) s
    have eq : E.comp (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) L) =
        MvPolynomial.eval (z ᵥ* (evalRingHom s).mapMatrix P) := by
      ext x
      · simp [E]
      · have ei (p : k[X]) : E (p.map MvPolynomial.C) = eval s p := by
          change eval₂ (MvPolynomial.eval z) s _=_
          rw [eval₂_map]
          have eh : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id k := by ext;simp
          rw [eh];rfl
        simp [L,map_sum,ei,vecMul,dotProduct,RingHom.mapMatrix_apply]
        all_goals simp [E]
    exact DFunLike.congr_fun eq f
  refine ⟨u,fun z s hz => ?_,?_⟩
  · rw [ev];exact hf _ hz
  · rw [ev];exact he
theorem curve.mul {m n : k → Matrix J J k} (h : curve m) (g : curve n) :
    curve (fun t => m t*n t) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := g
  exact ⟨P*Q,fun t => by rw [map_mul,hP,hQ]⟩
theorem curve.const (M : Matrix J J k) : curve (fun _ : k => M) :=
  ⟨C.mapMatrix M,fun t => by ext i j;simp [RingHom.mapMatrix_apply]⟩
theorem curve.fill [Infinite k] {m : k → Matrix J J k} (hm : curve m)
    {S : Set (J → k)} (hc : closed S) (x : J → k) (a : k)
    (h : ∀ t,t≠a → x ᵥ* m t ∈ S) (r : k) : x ᵥ* m r ∈ S := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := hm.regular hc x r hn
  let g := f.map (MvPolynomial.eval x)
  have hz : g*(X-C a)=0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_zero]
    by_cases ht : t=a
    · rw [ht,sub_self,mul_zero]
    · unfold g
      rw [eval_map,hf x t (h t ht),zero_mul]
  have e := (mul_eq_zero.mp hz).resolve_right (X_sub_C_ne_zero a)
  apply he
  unfold g at e
  rw [←eval_map,e,eval_zero]
end LiuOpen
end

section
namespace LiuOpen.Flag
open Matrix
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J]
abbrev Mat (J k : Type) := Matrix J J k
def stable (B : Set (Mat J k)) (S : Set (J → k)) :=
  ∀ b ∈ B,∀ x ∈ S,x ᵥ* b ∈ S
def keeps (B : Set (Mat J k)) (b : Mat J k) :=
  ∀ S : Set (J → k),stable B S → ∀ x ∈ S,x ᵥ* b ∈ S
def line (X : k → Mat J k) (S : Set (J → k)) :=
  {z | ∃ x ∈ S,∃ t,x ᵥ* X t=z}
structure Rank (B : Set (Mat J k)) where
  X : k → Mat J k
  Y : k → Mat J k
  W : Mat J k
  I : Mat J k
  cx : curve X
  cy : curve Y
  zx : X 0=1
  zy : Y 0=1
  ax : ∀ t u,X t*X u=X (t+u)
  ay : ∀ t u,Y t*Y u=Y (t+u)
  wi : W*I=1
  iw : I*W=1
  mem : ∀ t,Y t ∈ B
  bridge : ∀ t : k,t≠0 → ∃ b,keeps B b ∧ ∃ c,keeps B c ∧
    X t=b*W*Y (-t⁻¹) ∧ W*Y (-t⁻¹)=c*X t
variable {B : Set (Mat J k)} (R : Rank B) {S : Set (J → k)}
def chart (S : Set (J → k)) (x : J → k) (t : k) := x ᵥ* R.X (-t) ∈ S
def other (S : Set (J → k)) (x : J → k) (t : k) := x ᵥ* (R.Y t*R.I) ∈ S
theorem chart_iff (x : J → k) (t : k) :
    chart R S x t ↔ ∃ y ∈ S,y ᵥ* R.X t=x := by
  constructor
  · intro h
    exact ⟨_,h,by rw [vecMul_vecMul,R.ax,neg_add_cancel,R.zx,vecMul_one]⟩
  · rintro ⟨y,hy,rfl⟩
    unfold chart
    rw [vecMul_vecMul,R.ax,add_neg_cancel,R.zx,vecMul_one]
    exact hy
theorem other_iff (x : J → k) (t : k) :
    other R S x t ↔ ∃ y ∈ S,y ᵥ* (R.W*R.Y (-t))=x := by
  constructor
  · intro h
    exact ⟨_,h,by rw [vecMul_vecMul,←mul_assoc,mul_assoc _ R.I,R.iw,mul_one,R.ay,add_neg_cancel,R.zy,vecMul_one]⟩
  · rintro ⟨y,hy,rfl⟩
    unfold other
    rw [vecMul_vecMul,←mul_assoc,mul_assoc R.W (R.Y _),R.ay,neg_add_cancel,R.zy,mul_one,R.wi,vecMul_one]
    exact hy
theorem overlap (hs : stable B S) (x : J → k) (t : k) (ht : t≠0) :
    chart R S x t ↔ other R S x t⁻¹ := by
  obtain ⟨b,hb,c,hc,e,f⟩ := R.bridge t ht
  rw [chart_iff,other_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hb S hs y hy,by rw [vecMul_vecMul,←mul_assoc,←e]⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hc S hs y hy,by rw [vecMul_vecMul,←f]⟩
end LiuOpen.Flag
end

section
namespace LiuOpen
open Matrix Polynomial
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J]
theorem curve.neg {m : k → Matrix J J k} (h : curve m) : curve (fun t => m (-t)) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P.map (fun f => f.comp (-X)),fun t => ?_⟩
  dsimp only
  rw [←hP]
  ext i j
  simp [RingHom.mapMatrix_apply,eval_comp]
namespace Flag
variable {B : Set (Mat J k)} (R : Rank B) {S : Set (J → k)}
theorem boundary [Infinite k] (hs : stable B S) (x : J → k) (hx : x ∈ S) :
    x ᵥ* R.W ∈ cl (line R.X S) := by
  have h := ((curve.const R.W).mul R.cy.neg).fill (cl_closed (line R.X S)) x 0
  have e : ∀ t : k,t≠0 → x ᵥ* (R.W * R.Y (-t)) ∈ cl (line R.X S) := by
    intro t ht
    obtain ⟨b,hb,c,hc,_,f⟩ := R.bridge t⁻¹ (inv_ne_zero ht)
    rw [inv_inv] at f
    rw [f,←vecMul_vecMul]
    apply cl_sub
    exact ⟨_,hc S hs x hx,_,rfl⟩
  simpa [R.zy] using h e 0
theorem saturation [IsAlgClosed k] (hs : stable B S) (hc : closed S) :
    cl (line R.X S) = line R.X S ∪ (fun x => x ᵥ* R.W) '' S := by
  have h : closed (Proj.image (chart R S) (other R S)) :=
    Proj.project (R.cx.neg.regular hc) ((R.cy.mul (curve.const R.I)).regular hc) (overlap R hs)
  have e : Proj.image (chart R S) (other R S) = line R.X S ∪ (fun x => x ᵥ* R.W) '' S := by
    ext z
    change ((∃ t,chart R S z t) ∨ other R S z 0) ↔ _ ∨ _
    rw [other_iff,neg_zero,R.zy,mul_one]
    simp only [chart_iff,line,Set.mem_ofPred_eq,Set.mem_image]
    exact or_congr (by constructor
                       · rintro ⟨t,x,hx,he⟩;exact ⟨x,hx,t,he⟩
                       · rintro ⟨x,hx,t,he⟩;exact ⟨t,x,hx,he⟩) Iff.rfl
  rw [e] at h
  apply Set.Subset.antisymm (h.lift Set.subset_union_left)
  rintro z (hz|⟨x,hx,rfl⟩)
  · exact cl_sub _ hz
  · exact boundary R hs x hx
end Flag
end LiuOpen
end

section
namespace LiuOpen.Flag
open Matrix
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J]
variable {B : Set (Mat J k)} (R : Rank B) {S : Set (J → k)}
def pre (S : Set (J → k)) := {x | ∀ t,x ᵥ* R.X t ∈ S}
def patch (B : Set (Mat J k)) (A : Set (J → k)) :=
  {x | ∀ S,closed S → stable B S → A ⊆ S → x ∈ S}
theorem patch_closed (A : Set (J → k)) : closed (patch B A) := by
  intro x hx
  change ¬∀ S,closed S → stable B S → A ⊆ S → x ∈ S at hx
  push Not at hx
  obtain ⟨S,hc,hs,hsub,hx⟩ := hx
  obtain ⟨f,hf,he⟩ := hc x hx
  exact ⟨f,fun z hz => hf z (hz S hc hs hsub),he⟩
theorem patch_stable (A : Set (J → k)) : stable B (patch B A) :=
  fun b hb x hx S hc hs hsub => hs b hb _ (hx S hc hs hsub)
theorem patch_sub (A : Set (J → k)) : A ⊆ patch B A :=
  fun _ hx _ _ _ h => h hx
theorem pre_closed (hc : closed S) : closed (pre R S) := by
  intro x hx
  change ¬∀ t,x ᵥ* R.X t ∈ S at hx
  push Not at hx
  obtain ⟨t,ht⟩ := hx
  obtain ⟨f,hf,he⟩ := hc.pre (R.X t) x ht
  exact ⟨f,fun z hz => hf z (hz t),he⟩
def slides (b : Mat J k) :=
  ∃ a : k,∀ t : k,t≠a → ∃ s : k,∃ c : Mat J k,
    (∀ S : Set (J → k),stable B S → ∀ x ∈ S,x ᵥ* c ∈ S) ∧ R.X t*b=c*R.X s
def returns (b : Mat J k) :=
  ∃ a : k,∀ t : k,t≠a → ∃ s : k,∃ c : Mat J k,
    (∀ S : Set (J → k),stable B S → ∀ x ∈ S,x ᵥ* c ∈ S) ∧ b*R.X t=R.X s*c
variable [Infinite k]
theorem pre_stable (hc : closed S) (hs : stable B S) (hr : ∀ b ∈ B,returns R b) :
    stable B (pre R S) := by
  intro b hb x hx
  obtain ⟨a,ha⟩ := hr b hb
  apply R.cx.fill hc _ a
  intro t ht
  obtain ⟨s,c,hc,e⟩ := ha t ht
  rw [vecMul_vecMul,e,←vecMul_vecMul]
  exact hc S hs _ (hx s)
theorem line_stable (hs : stable B S) (hr : ∀ b ∈ B,slides R b) :
    stable B (cl (line R.X S)) := by
  intro b hb
  apply cl_mul (cl_closed _)
  rintro _ ⟨x,hx,t,rfl⟩
  rw [vecMul_vecMul]
  obtain ⟨a,ha⟩ := hr b hb
  apply (R.cx.mul (curve.const b)).fill (cl_closed _) x a _ t
  intro u hu
  obtain ⟨s,c,hc,e⟩ := ha u hu
  rw [e,←vecMul_vecMul]
  exact cl_sub _ ⟨_,hc S hs _ hx,s,rfl⟩
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J] [Infinite k]
variable {B : Set (Mat J k)} (R : Rank B) {A : Set (J → k)}
def consistent := (∀ b ∈ B,slides R b) ∧ (∀ b ∈ B,returns R b)
theorem ascent (hr : consistent R) (hin : ∀ x ∈ A,∀ t : k,t≠0 →
      x ᵥ* R.X t ∈ patch B ((fun y => y ᵥ* R.W) '' A)) :
    cl (line R.X (patch B A)) = patch B ((fun y => y ᵥ* R.W) '' A) := by
  let T := patch B ((fun y => y ᵥ* R.W) '' A)
  have hc : closed T := patch_closed _
  have hs : stable B T := patch_stable _
  have h : A ⊆ pre R T := by
    intro x hx
    apply R.cx.fill hc x 0
    intro t ht
    exact hin x hx t ht
  apply Set.Subset.antisymm
  · apply hc.lift
    rintro _ ⟨x,hx,t,rfl⟩
    exact hx (pre R T) (pre_closed R hc) (pre_stable R hc hs hr.2) h t
  · intro z hz
    apply hz _ (cl_closed _) (line_stable R (patch_stable A) hr.1)
    rintro _ ⟨x,hx,rfl⟩
    exact boundary R (patch_stable A) x (patch_sub A hx)
theorem descent (hr : consistent R) (hx : A ⊆ pre R A) : patch B A ⊆ pre R (patch B A) := by
  have h : A ⊆ pre R (patch B A) := fun x h t => patch_sub _ (hx h t)
  intro x hp
  exact hp _ (pre_closed R (patch_closed _))
    (pre_stable R (patch_closed _) (patch_stable _) hr.2) h
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J]
variable {B : Set (Mat J k)} (R : Rank B)
theorem keeps.mul {b c : Mat J k} (hb : keeps B b) (hc : keeps B c) : keeps B (b*c) := by
  intro S hs x hx
  rw [←vecMul_vecMul]
  exact hc S hs _ (hb S hs x hx)
theorem keeps.mem {b : Mat J k} (hb : b ∈ B) : keeps B b := fun _ h => h b hb
theorem gauss (u t : k) (ht : t≠u⁻¹) :
    ∃ s b c,keeps B b ∧ keeps B c ∧ R.X t*R.Y u=b*R.X s ∧ R.X s*R.Y (-u)=c*R.X t := by
  by_cases hn : t=0
  · subst t
    exact ⟨0,_,_,keeps.mem (R.mem u),keeps.mem (R.mem (-u)),by simp [R.zx]⟩
  let s := (t⁻¹-u)⁻¹
  have he : t⁻¹-u≠0 := by
    intro h
    exact ht (by rw [←sub_eq_zero.mp h,inv_inv])
  have hs : s≠0 := inv_ne_zero he
  obtain ⟨b,hb,c,hc,e,f⟩ := R.bridge t hn
  obtain ⟨d,hd,g,hg,v,w⟩ := R.bridge s hs
  have h : -t⁻¹+u= -s⁻¹ := by unfold s;rw [inv_inv];ring
  have h' : -s⁻¹+ -u= -t⁻¹ := by rw [←h];ring
  refine ⟨s,_,_,hb.mul hg,hd.mul hc,?_,?_⟩
  · rw [e,mul_assoc _ (R.Y _) _,R.ay,h,mul_assoc b R.W,w,mul_assoc b g]
  · rw [v,mul_assoc _ (R.Y _) _,R.ay,h',mul_assoc d R.W,f,mul_assoc d c]
theorem simple_swap (u : k) : slides R (R.Y u) ∧ returns R (R.Y u) := by
  constructor
  · refine ⟨u⁻¹,fun t ht => ?_⟩
    obtain ⟨s,b,c,hb,_,e,_⟩ := gauss R u t ht
    exact ⟨s,b,hb,e⟩
  · refine ⟨u⁻¹,fun t ht => ?_⟩
    obtain ⟨s,b,c,_,hc,_,f⟩ := gauss R (-u) (-t) (by simpa using ht)
    refine ⟨-s,c,hc,?_⟩
    have e := congrArg (fun m => R.X (-s)*m*R.X t) f
    rw [neg_neg,←mul_assoc,R.ax,neg_add_cancel,R.zx,one_mul,
      ←mul_assoc _ c,mul_assoc _ (R.X (-t)),R.ax,neg_add_cancel,R.zx,mul_one] at e
    exact e
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix MvPolynomial
variable {J k : Type} [Field k]
def param (O S : Set (J → k)) (d : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I=d ∧
  ∃ (P : J → MvPolynomial I k) (D : MvPolynomial I k),
    D≠0 ∧ cl (Set.range (run P))=S ∧ ∀ x,eval x D≠0 → run P x ∈ O
variable [Fintype J] [DecidableEq J]
theorem eval_poly (I : Type) (Q : Polynomial k) (z : Option I → k) :
    eval z (Q.eval₂ C (X none)) = Q.eval (z none) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add,map_add,Polynomial.eval_add,hp,hq]
  | monomial i a => simp
theorem more {I : Type} {m : k → Mat J k} (hm : curve m) (P : J → MvPolynomial I k) :
    ∃ Q : J → MvPolynomial (Option I) k,
      ∀ z,run Q z = run P (z ∘ some) ᵥ* m (z none) := by
  obtain ⟨M,hM⟩ := hm
  refine ⟨fun j => ∑ l,rename some (P l)*(M l j).eval₂ C (X none),?_⟩
  intro z
  rw [←hM]
  funext j
  simp [run,vecMul,dotProduct,map_sum,eval_rename,eval_poly,RingHom.mapMatrix_apply]
set_option maxHeartbeats 800000 in
theorem param.inc {O S : Set (J → k)} {d : ℕ} (hp : param O S d) {m : k → Mat J k}
    (hm : curve m) (ho : ∀ t x,x ∈ O → x ᵥ* m t ∈ O) :
    param O (cl (line m S)) (d+1) := by
  obtain ⟨I,hI,rfl,P,D,hD,rfl,hp⟩ := hp
  obtain ⟨Q,hQ⟩ := more hm P
  refine ⟨Option I,inferInstance,by simp,Q,rename some D,?_,?_,?_⟩
  · intro he
    exact hD (rename_injective some (fun _ _ e => Option.some.inj e) (he.trans (map_zero _).symm))
  · apply Set.Subset.antisymm
    · apply (cl_closed _).lift
      rintro _ ⟨z,rfl⟩
      rw [hQ]
      exact cl_sub _ ⟨_,cl_sub _ ⟨_,rfl⟩,_,rfl⟩
    · apply (cl_closed _).lift
      rintro _ ⟨x,hx,t,rfl⟩
      apply cl_mul (cl_closed _) (m t) _ _ hx
      rintro _ ⟨z,rfl⟩
      exact cl_sub _ ⟨(fun i => Option.elim i t z),by rw [hQ];rfl⟩
  · intro z hz
    rw [hQ]
    rw [eval_rename] at hz
    exact ho _ _ (hp _ hz)
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix
variable {J k : Type} [Field k] [Fintype J] [DecidableEq J] [IsAlgClosed k]
variable {B : Set (Mat J k)} {O N A : Set (J → k)} {d : ℕ}
structure Covered (B : Set (Mat J k)) (O N A : Set (J → k)) (d : ℕ) : Prop where
  into : patch B A ⊆ N
  chart : param O (patch B A) d
theorem Covered.step (h : Covered B O N A d) (R : Rank B) (hr : consistent R)
    (hin : ∀ x ∈ A,∀ t : k,t≠0 →
      x ᵥ* R.X t ∈ patch B ((fun y => y ᵥ* R.W) '' A))
    (ho : ∀ t x,x ∈ O → x ᵥ* R.X t ∈ O)
    (hn : ∀ t x,x ∈ N → x ᵥ* R.X t ∈ N)
    (hw : ∀ x ∈ N,x ᵥ* R.W ∈ N) :
    Covered B O N ((fun y => y ᵥ* R.W) '' A) (d+1) := by
  constructor
  · rw [←ascent R hr hin,saturation R (patch_stable _) (patch_closed _)]
    rintro _ (⟨x,hx,t,rfl⟩|⟨x,hx,rfl⟩)
    · exact hn _ _ (h.into hx)
    · exact hw _ (h.into hx)
  · rw [←ascent R hr hin]
    exact h.chart.inc R.cx ho
theorem ascent_sub (R : Rank B) (hr : consistent R)
    (hin : ∀ x ∈ A,∀ t : k,t≠0 →
      x ᵥ* R.X t ∈ patch B ((fun y => y ᵥ* R.W) '' A)) :
    patch B A ⊆ patch B ((fun y => y ᵥ* R.W) '' A) := by
  rw [←ascent R hr hin]
  exact fun x hx => cl_sub _ ⟨x,hx,0,by rw [R.zx,vecMul_one]⟩
end LiuOpen.Flag
end

section
namespace LiuOpen
open MvPolynomial
variable {J k σ : Type} [Field k] [Fintype J] [DecidableEq J]
def action (m : σ → Matrix J J k) (x : J → k) (l : List σ) :=
  fun j => ∑ i,x i*(l.map m).prod i j
def cone (m : σ → Matrix J J k) (S : J → Prop) :=
  {y : J → k | ∃ b : J → k,(∀ j,S j → b j=0) ∧ y ∈ Set.range (action m b)}
theorem path (m : σ → Matrix J J k) (S : J → Prop)
    (d : σ → k → σ) (M : σ → Pol k → Matrix J J (Pol k))
    (h₀ : ∀ u,m (d u 0)=1) (h₁ : ∀ u,d u 1=u)
    (he : ∀ u t z,(ev z).mapMatrix (M u t) = m (d u (ev z t))) :
    connected (cone m S) := by
  rintro _ ⟨a,ha,g,rfl⟩ _ ⟨b,hb,h,rfl⟩
  let A := fun l t => (List.map (fun u => M u t) l).prod
  let B := fun l z => (List.map (fun u => m (d u z)) l).prod
  have hA (l : List σ) (t : Pol k) (z : k) : (ev z).mapMatrix (A l t) = B l (ev z t) := by
    induction l with
    | nil => exact map_one _
    | cons u l ih =>
      simp only [A,B,List.map_cons,List.prod_cons,map_mul,he] at *
      rw [ih]
  have hb0 (l : List σ) : B l 0=1 := by simp [B,h₀]
  have hb1 (l : List σ) : B l 1=(l.map m).prod := by simp [B,h₁]
  let T : Pol k := X ()
  let P := fun j => ∑ i,((1-T)*C (a i)+T*C (b i))*(A g (1-T)*A h T) i j
  have law (z : k) (j : J) : ev z (P j) =
      ∑ i,((1-z)*a i+z*b i)*(B g (1-z)*B h z) i j := by
    have ht : ev z T=z := eval_X _
    have hc (a : k) : ev z (C a)=a := eval_C _
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_add,map_mul,map_sub,map_one,ht,hc,map_mul,hc]
    change _ * (ev z).mapMatrix (A g (1-T)*A h T) i j = _
    rw [map_mul,hA,hA,map_sub,map_one,ht]
  refine ⟨P,?_,?_,?_⟩
  · intro z
    refine ⟨fun i => (1-z)*a i+z*b i,fun i hi => by simp [ha i hi,hb i hi],
      g.map (fun u => d u (1-z)) ++ h.map (fun u => d u z),?_⟩
    funext j
    simp only [action,List.map_append,List.prod_append,List.map_map,Function.comp_def,law,B]
  · intro j
    simp [law,hb0,hb1,action]
  · intro j
    simp [law,hb0,hb1,action]
end LiuOpen
end

section
/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Common.lean
SHA256 a8c039fadcae503280d71ac0861f4158c1a821e68b6b86365f635fb58b236e69
Apache-2.0. See LICENSE in the target repository root.
Modifications: generalized step to an arbitrary signed root. Polynomial parameter interpolation is new.
-/
noncomputable section
namespace LiuOpen
open scoped Classical
open ECO MvPolynomial
variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)
variable {S : Type} [CommRing S]
def mat (u : Vec r) (t : S) : Matrix (Slot r n) (Slot r n) S :=

  Matrix.of fun l j : Slot r n =>
    let v := root a j
    (if l = j then (1 : S) else 0) +
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : S) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q =>
              let z := u q * len p q / B p u u
              (-(z : S) * t)
          | Sum.inr _ => if root a l = u then t ^ 2 else 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : S := if B p u v % 2 = 0 then 1 else -1
          ∑ d ∈ Finset.Icc (1 : ℕ) 3,
            if root a l = v + d • u then sign * (Nat.choose (b + d) d : S) * t ^ d
            else 0


theorem mat_zero (u : Vec r) :
    mat a p u (0:S) = 1 := by
  ext l j
  rw [Matrix.one_apply]
  cases j <;> cases l <;> simp [mat]
  all_goals
    intro _
    apply Finset.sum_eq_zero
    intro d hd
    have hn := (Finset.mem_Icc.mp hd).1
    simp [zero_pow (by omega : d ≠ 0)]
theorem mat_map {T : Type} [CommRing T] (f : S →+* T) (u : Vec r) (t : S) :
    f.mapMatrix (mat a p u t) = mat a p u (f t) := by
  ext l j
  cases j <;> cases l <;>
    simp [mat,RingHom.mapMatrix_apply,apply_ite f,map_sum]
variable {k : Type} [Field k]
abbrev token (n : ℕ) (k : Type) := Bool × Fin n × k
def step (d : token n k) := mat a p (if d.1 then a d.2.1 else -(a d.2.1)) d.2.2
def scale (d : token n k) (t : k) : token n k := (d.1,d.2.1,d.2.2*t)
def stepP (d : token n k) (t : Pol k) :=
  mat a p (if d.1 then a d.2.1 else -(a d.2.1)) (C d.2.2*t)
theorem connected_cone (S : Slot r n → Prop) :
    connected (cone (step (k:=k) a p) S) := by
  apply path _ _ scale (stepP a p)
  · intro u
    simp [step,scale,mat_zero]
  · intro u
    simp [scale]
  · intro u t z
    unfold stepP
    rw [mat_map]
    simp [ev,step,scale]
    rfl
theorem prime_cone [Infinite k] (S : Slot r n → Prop) :
    (vanishingIdeal k (cone (step (k:=k) a p) S)).IsPrime := by
  apply prime _ (connected_cone a p S)
  exact ⟨_,0,fun _ _ => rfl,[],rfl⟩
end LiuOpen
end
end

section
namespace LiuOpen
open MvPolynomial ECO
open scoped Classical
variable {r n p : ℕ} {k : Type} [Field k] (a : Fin n → Vec r)
noncomputable def nil (p : ℕ) (k : Type) [Field k] :=
  cone (step a p (k:=k)) (fun j => ht (root a j) ≤ 0)
theorem inside (p : ℕ) (x : Slot r n → k) (hx : ∀ j,ht (root a j) ≤ 0 → x j=0) :
    x ∈ nil a p k := by
  refine ⟨x,hx,[],?_⟩
  funext j
  simp [action,Matrix.one_apply]
theorem xi_vanish (j : Slot r n) (h : ht (root a j) ≤ 0) : xi a k j =0 := by
  simp [xi,show ht (root a j) ≠ 1 by omega]
theorem incl (p : ℕ) (k : Type) [Field k] :
    Set.range (action (step a p) (xi a k)) ⊆ nil a p k := by
  exact fun _ hx => ⟨xi a k,xi_vanish a,hx⟩
theorem positive (p : ℕ) (x : Fin n → k) : xi a k + phi a p x ∈ nil a p k := by
  apply incl
  refine ⟨List.ofFn fun i => (true,i,x i),?_⟩
  have he : ((List.ofFn fun i => (true,i,x i)).map (step a p)).prod=word a p x := by
    rw [List.map_ofFn]
    rfl
  funext j
  simp only [action,he,Pi.add_apply,phi]
  have e (l : Slot r n) :
      (if ht (root a l) = 1 then word a p x l j - (if l=j then 1 else 0) else 0) =
      xi a k l * word a p x l j - (if l=j then xi a k l else 0) := by
    by_cases h : ht (root a l)=1 <;> simp [xi,h]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel]
def extend (r : ℕ) (x : Fin n → k) : Slot r n → k :=
  Sum.elim (fun _ => 0) (fun t => if t.1 then x t.2 else 0)
variable {a}
theorem van (ha : Good p a) (x : Fin n → k) (j : Slot r n)
    (h : ht (root a j) ≤ 0) : extend r x j=0 := by
  rcases j with _|⟨_|_,i⟩
  · rfl
  · rfl
  · exact False.elim ((ht_pos ha i).not_ge h)
theorem inTang [Infinite k] (ha : Good p a) (x : Fin n → k) :
    extend r x ∈ tang (nil a p k) (xi a k) := by
  let f : Slot r n → Pol k := fun j => C (extend r x j)*X ()
  have hm (z : Unit → k) : xi a k + run f z ∈ nil a p k := by
    apply inside
    intro j hj
    simp [run,f,xi_vanish a j hj,van ha x j hj]
  have h0 : run f 0=0 := by funext j;simp [f,run]
  have he : jac f 0 (fun _ => 1)=extend r x := by
    funext j
    change du (0 : Unit → k) (fun _ => 1) (C (extend r x j)* X ())=_
    rw [duMul,duX]
    simp [du]
  rw [←he]
  exact tangPlus _ h0 hm _
end LiuOpen
end

section
namespace LiuOpen
open ECO
open scoped Classical
variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r}
def pos (r : ℕ) (j : Fin n) : Slot r n := .inr (true,j)
theorem extendMul (x : Fin n → k) (M : Matrix (Slot r n) (Slot r n) k) (j : Slot r n) :
    (∑ i,extend r x i * M i j)=∑ i,x i * M (pos r i) j := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [extend,pos]
theorem neg_small (ha : Good p a) (i l : Fin n) (t : k) (j : Slot r n)
    (hj : ht (root a j) ≤ 0) : mat a p (-a i) t (pos r l) j=0 := by
  have hp : 0 < ht (root a (pos r l)) := ht_pos ha l
  have hn : ht (-a i)<0 := by rw [ht_neg]; have := ht_pos ha i;omega
  have he : pos r l ≠ j := by intro h;rw [h] at hp;omega
  have hu : root a (pos r l) ≠ -a i := by intro h;rw [h] at hp;omega
  cases j with
  | inl q => simp [mat,he,hu]
  | inr u =>
    simp only [mat,Matrix.of_apply,ite_eq_right he,zero_add]
    by_cases hh : root a (Sum.inr u) = - -a i
    · simp only [hh,ite_true,pos] at *
      exact ite_eq_right hu
    · simp only [hh,ite_false]
      apply Finset.sum_eq_zero
      intro d _
      apply ite_eq_right
      intro h
      rw [h,ht_add,ht_nsmul] at hp
      have h₀ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℤ) from by omega) hn.le
      omega
variable {b : Fin 120 → Vec 8}
theorem neg_pos (ha : Good 5 b) (i l j : Fin 120) (t : k) :
    mat b 5 (-b i) t (pos 8 l) (pos 8 j) =
      (if l=j then (1:k) else 0) +
      if b l=b j-b i then EIC.sign k (b i) (b j)*t else 0 := by
  have hne : b l ≠ -b i := by
    intro h
    have hp := ht_pos ha l
    rw [h,ht_neg] at hp
    have := ht_pos ha i
    omega
  have hu := EIC.rt_neg (rt_eight ha i)
  have hv := rt_eight ha j
  simp only [mat,pos,Matrix.of_apply,root_pos,Sum.inr.injEq,Prod.mk.injEq,true_and]
  congr 1
  by_cases h : b j = - -b i
  · simp only [h,ite_true]
    simp [hne,pos_ne ha l]
  · simp only [h,ite_false]
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp only [one_smul,pow_one,←sub_eq_add_neg]
      by_cases hl : b l=b j-b i
      · simp only [hl,ite_true]
        have hd : EIC.Rt (b j + -b i) := by rw [←sub_eq_add_neg,←hl];exact rt_eight ha l
        erw [string_eight ha hu hv hd,B_eight]
        simp [EIC.sign,EIC.D_neg_left,show -EIC.D (b i) (b j) % 2=EIC.D (b i) (b j) % 2 by omega]
      · simp only [hl,ite_false]
    · intro d hd hn
      have := (Finset.mem_Icc.mp hd).1
      apply ite_eq_right
      intro hl
      exact no_higher_eight hu hv h (d:=d) (by omega) (hl ▸ rt_eight ha l)
end LiuOpen
end

section
namespace LiuOpen.Flag
open ECO
open Matrix hiding inv_zpow zpow_neg zpow_mul
open scoped Classical
noncomputable section
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]
def plus (a : Fin n → Vec r) (p : ℕ) (i : Fin r) (t : k) := mat a p (e i) t
def minus (a : Fin n → Vec r) (p : ℕ) (i : Fin r) (t : k) := mat a p (-e i) t
def rep (a : Fin n → Vec r) (p : ℕ) (i : Fin r) (t : k) :=
  plus a p i t * minus a p i t⁻¹ * plus a p i t
def diag (a : Fin n → Vec r) (c : Vec r → ℤ) (t : k) :=
  diagonal (fun j => t^c (root a j))
structure Laws (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] (c : Fin r → Vec r → ℤ) : Prop where
  pax : ∀ i,∀ s t : k,plus a p i s*plus a p i t=plus a p i (s+t)
  may : ∀ i,∀ s t : k,minus a p i s*minus a p i t=minus a p i (s+t)
  comm : ∀ i j,i≠j → ∀ s t : k,plus a p i s*minus a p j t=minus a p j t*plus a p i s
  sw : ∀ i,∀ t : k,rep a p i 1*plus a p i t=minus a p i t*rep a p i 1
  tor : ∀ i,∀ t : k,t≠0 → rep a p i t * rep a p i (-1) = diag a (c i) t
  lin : ∀ i u v,c i (u+v) = c i u+c i v
def borel (a : Fin n → Vec r) (p : ℕ) (c : Fin r → Vec r → ℤ) : Set (Mat (Slot r n) k) :=
  {b | (∃ i t,b=minus a p i t) ∨ ∃ i t,t≠0 ∧ b=diag a (c i) t}
variable {c : Fin r → Vec r → ℤ}
theorem pzero (i : Fin r) : plus a p i (0:k)=1 := mat_zero a p _
theorem mzero (i : Fin r) : minus a p i (0:k)=1 := mat_zero a p _
theorem rep_inv (h : Laws a p k c) (i : Fin r) (t : k) :
    rep a p i t * rep a p i (-t) = 1 := by
  unfold rep
  rw [inv_neg,←mul_assoc,←mul_assoc,mul_assoc _ (plus a p i t),h.pax,add_neg_cancel,pzero,
    mul_one,mul_assoc _ (minus a p i t⁻¹),h.may,add_neg_cancel,mzero,mul_one,
    h.pax,add_neg_cancel,pzero]
theorem dia_inv (h : Laws a p k c) (i : Fin r) {t : k} (ht : t≠0) :
    diag a (c i) t⁻¹ * diag a (c i) t=1 := by
  ext j l
  rw [diag,diag,diagonal_mul_diagonal,Matrix.one_apply,diagonal_apply]
  simp [inv_zpow,inv_mul_cancel₀ (zpow_ne_zero _ ht)]
theorem link (h : Laws a p k c) (i : Fin r) {t : k} (ht : t≠0) :
    plus a p i t=diag a (c i) t * minus a p i (-t) * rep a p i 1 * minus a p i (-t⁻¹) := by
  have e := rep_inv h i (-1)
  rw [neg_neg] at e
  rw [mul_assoc _ (minus _ _ _ _),←h.sw,←mul_assoc,←h.tor _ _ ht,
    mul_assoc _ (rep _ _ _ (-1)),e,mul_one]
  unfold rep
  rw [mul_assoc _ (plus a p i t),h.pax,add_neg_cancel,pzero,mul_one,
    mul_assoc,h.may,add_neg_cancel,mzero,mul_one]
end
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
noncomputable section
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
theorem iscurve (u : Vec r) : curve (mat a p u (S:=k)) := by
  refine ⟨mat a p u Polynomial.X,fun t => ?_⟩
  rw [mat_map]
  simp
def rank (h : Laws a p k c) (i : Fin r) : Rank (borel (k:=k) a p c) where
  X := plus a p i
  Y := minus a p i
  W := rep a p i 1
  I := rep a p i (-1)
  cx := iscurve _
  cy := iscurve _
  zx := pzero i
  zy := mzero i
  ax := h.pax i
  ay := h.may i
  wi := rep_inv h i 1
  iw := by simpa using rep_inv h i (-1)
  mem t := .inl ⟨i,t,rfl⟩
  bridge t ht := by
    have m (u : k) : keeps (borel a p c) (minus a p i u) := keeps.mem (.inl ⟨i,u,rfl⟩)
    have d (u : k) (hu : u≠0) : keeps (borel a p c) (diag a (c i) u) :=
      keeps.mem (.inr ⟨i,u,hu,rfl⟩)
    refine ⟨_,(d t ht).mul (m (-t)),_,(m t).mul (d t⁻¹ (inv_ne_zero ht)),link h i ht,?_⟩
    rw [link h i ht,←mul_assoc,←mul_assoc,←mul_assoc,mul_assoc _ (diag a _ t⁻¹),
      dia_inv h i ht,mul_one,h.may,add_neg_cancel,mzero,one_mul]
end
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open ECO
open Matrix hiding inv_zpow zpow_neg zpow_mul
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Vec r → ℤ}
def lin (c : Vec r → ℤ) := ∀ u v,c (u+v)=c u+c v
theorem lin.zero (h : lin c) : c 0=0 := by have e := h 0 0;rw [add_zero] at e;omega
theorem lin.neg (h : lin c) (u : Vec r) : c (-u)= -c u := by
  have e := h u (-u)
  rw [add_neg_cancel,h.zero] at e
  omega
theorem lin.nat (h : lin c) (u : Vec r) (d : ℕ) : c (d • u)=(d:ℤ)*c u := by
  induction d with
  | zero => simp [h.zero]
  | succ d ih => rw [succ_nsmul,h,ih];push_cast;ring
set_option maxHeartbeats 1400000 in
theorem scaled (a : Fin n → Vec r) (p : ℕ) (h : lin c) (u : Vec r) {d : k} (hd : d≠0) (t : k) :
    diag a c d * mat a p u t = mat a p u (d^c u*t) * diag a c d := by
  ext l j
  rw [diag,diagonal_mul,mul_diagonal]
  have e : d^c (root a l) * (if l=j then (1:k) else 0)=
      (if l=j then 1 else 0)*d^c (root a j) := by by_cases hj : l=j <;> simp [hj]
  simp only [mat,Matrix.of_apply,mul_add,add_mul,e]
  congr 1
  cases j with
  | inl i =>
    by_cases hn : root a l=u <;> simp [hn,root_cart,h.zero] <;> ring
  | inr j =>
    by_cases hn : root a (.inr j)= -u
    · simp only [hn,ite_true,h.neg]
      cases l with
      | inl i =>
        rw [root_cart,h.zero,zpow_zero,zpow_neg]
        have := zpow_ne_zero (c u) hd
        field_simp
      | inr l =>
        by_cases hl : root a (.inr l)=u
        · rw [ite_eq_left hl,ite_eq_left hl,hl,zpow_neg]
          have := zpow_ne_zero (c u) hd
          field_simp
        · simp [hl]
    · simp only [ite_eq_right hn,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      by_cases he : root a l=root a (.inr j)+m • u
      · rw [ite_eq_left he,ite_eq_left he,he,h,h.nat,zpow_add₀ hd,mul_comm (m:ℤ),
          zpow_mul,zpow_natCast,mul_pow]
        ring
      · simp only [ite_eq_right he,mul_zero,zero_mul]
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
theorem laws_consistent (h : Laws a p k c) (i : Fin r) : consistent (rank h i) := by
  have both : ∀ b ∈ borel a p c,slides (rank h i) b ∧ returns (rank h i) b := by
    rintro b hb
    have mem := keeps.mem hb
    rcases hb with ⟨j,t,rfl⟩|⟨j,t,ht,rfl⟩
    · by_cases hij : i=j
      · subst j;exact simple_swap (rank h i) t
      · exact ⟨⟨0,fun u _ => ⟨u,_,mem,h.comm i j hij u t⟩⟩,
          ⟨0,fun u _ => ⟨u,_,mem,(h.comm i j hij u t).symm⟩⟩⟩
    · constructor
      · refine ⟨0,fun u _ => ⟨u/t^c j (e i),_,mem,?_⟩⟩
        have eq := scaled a p (h.lin j) (e i) ht (u/t^c j (e i))
        rw [mul_div_cancel₀ _ (zpow_ne_zero _ ht)] at eq
        exact eq.symm
      · exact ⟨0,fun u _ => ⟨_,_,mem,scaled a p (h.lin j) (e i) ht u⟩⟩
  exact ⟨fun b hb => (both b hb).1,fun b hb => (both b hb).2⟩
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
def chamber (a : Fin n → Vec r) (χ : Vec r → ℤ) : Set (Slot r n → k) :=
  {x | ∀ j,χ (root a j) ≤ 0 → x j=0}
variable {χ : Vec r → ℤ}
theorem chamber_closed (a : Fin n → Vec r) (χ : Vec r → ℤ) : closed (chamber (k:=k) a χ) := by
  intro y hy
  change ¬∀ j,χ (root a j) ≤ 0 → y j=0 at hy
  push Not at hy
  obtain ⟨j,hj,h⟩ := hy
  exact ⟨MvPolynomial.X j,fun z hz => by rw [MvPolynomial.eval_X];exact hz j hj,
    by rw [MvPolynomial.eval_X];exact h⟩
theorem chamber_diag {x : Slot r n → k} (hx : x ∈ chamber a χ) (f : Vec r → ℤ) (d : k) :
    x ᵥ* diag a f d ∈ chamber a χ := by
  intro j hj
  rw [diag,vecMul_diagonal,hx j hj,zero_mul]
theorem lower (p : ℕ) (h : lin χ) {u : Vec r} (hu : χ u<0) {x : Slot r n → k}
    (hx : x ∈ chamber a χ) (s : k) : x ᵥ* mat a p u s ∈ chamber a χ := by
  intro j hj
  change ∑ l,x l * mat a p u s l j=0
  apply Finset.sum_eq_zero
  intro l _
  rcases le_or_gt (χ (root a l)) 0 with he|he
  · rw [hx l he,zero_mul]
  have ne : l≠j := by rintro rfl;omega
  have nu : root a l≠u := by intro e;rw [e] at he;omega
  apply mul_eq_zero_of_right
  simp only [mat,Matrix.of_apply,ite_eq_right ne,zero_add]
  cases j with
  | inl i => exact ite_eq_right nu
  | inr b =>
    have hn : root a (.inr b)≠ -u := by intro e;rw [e,h.neg] at hj;omega
    rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right
    intro e
    rw [e,h _ _,h.nat] at he
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) hu.le
    omega
theorem advance (h : Laws a p k c) (i : Fin r) (hc : lin χ) (hi : 0<χ (e i))
    (x : Slot r n → k) (hx : x ∈ chamber a χ) (t : k) (ht : t≠0) :
    x ᵥ* (rank h i).X t ∈ patch (borel a p c) ((fun y => y ᵥ* (rank h i).W) '' chamber a χ) := by
  have he : χ (-e i)<0 := by rw [hc.neg];omega
  change x ᵥ* plus a p i t ∈ _
  rw [link h i ht,←vecMul_vecMul,←vecMul_vecMul,←vecMul_vecMul]
  apply patch_stable _ _ (Or.inl ⟨i,_,rfl⟩)
  exact patch_sub _ ⟨_,lower p hc he (chamber_diag hx _ _) (-t),rfl⟩
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
def flip (c : Fin r → Vec r → ℤ) (i : Fin r) (v : Vec r) := v - c i v • e i
def tracks (h : Laws a p k c) := ∀ i l j,(rank h i).W l j≠0 → root a l=flip c i (root a j)
theorem lin.int {χ : Vec r → ℤ} (hc : lin χ) (v : Vec r) (z : ℤ) : χ (z • v)=z*χ v := by
  cases z with
  | ofNat d => simpa using hc.nat v d
  | negSucc d =>
    change χ (-((d+1:ℕ):ℤ) • v)= -((d+1:ℕ):ℤ)*χ v
    rw [neg_smul,hc.neg,natCast_zsmul,hc.nat,neg_mul]
theorem lin.flip {χ : Vec r → ℤ} (hc : lin χ) (i : Fin r) (v : Vec r) :
    χ (Flag.flip c i v) = χ v - c i v * χ (e i) := by
  rw [Flag.flip,sub_eq_add_neg,hc _ _,hc.neg,hc.int,sub_eq_add_neg]
theorem flip_twice (h : Laws a p k c) (h₂ : ∀ i,c i (e i)=2) (i : Fin r) (v : Vec r) :
    flip c i (flip c i v)=v := by
  have l : lin (c i) := h.lin i
  have e : c i (flip c i v)= -c i v := by rw [l.flip,h₂];ring
  unfold flip at *
  rw [e,neg_smul,sub_neg_eq_add,sub_add_cancel]
theorem mirror (h : Laws a p k c) (ht : tracks h) (i : Fin r)
    (χ : Vec r → ℤ) {x : Slot r n → k} (hx : x ∈ chamber a χ) :
    x ᵥ* (rank h i).W ∈ chamber a (χ ∘ flip c i) := by
  intro j hj
  change ∑ l,x l*(rank h i).W l j=0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hn : (rank h i).W l j=0
  · exact mul_eq_zero_of_right _ hn
  · apply mul_eq_zero_of_left
    exact hx l (by rw [ht i l j hn];exact hj)
theorem next (h : Laws a p k c) (ht : tracks h) (h₂ : ∀ i,c i (e i)=2) (i : Fin r)
    (χ : Vec r → ℤ) : (fun x => x ᵥ* (rank h i).W) '' chamber a χ=chamber a (χ ∘ flip c i) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩;exact mirror h ht i χ hx
  · intro x hx
    refine ⟨x ᵥ* (rank h i).I,?_,by dsimp only;rw [vecMul_vecMul,(rank h i).iw,vecMul_one]⟩
    have eq : (rank h i).I=diag a (c i) (-1:k) * (rank h i).W := by
      change rep a p i (-1:k)=_ * rep a p i 1
      rw [←h.tor i _ (neg_ne_zero.mpr one_ne_zero),mul_assoc,
        show rep a p i (-1:k)*rep a p i 1=1 from (rank h i).iw,mul_one]
    rw [eq,←vecMul_vecMul]
    have e : (χ ∘ flip c i) ∘ flip c i=χ := funext fun v => congrArg χ (flip_twice h h₂ i v)
    exact e ▸ mirror h ht i _ (chamber_diag hx (c i) (-1))
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
def check (C : Fin r → Fin r → ℤ) (v : Vec r) : List (Fin r × Vec r) → Prop
  | [] => ∀ j,v j<0
  | (i,w)::l => 0<v i ∧ (∀ j,w j=v j-C i j*v i) ∧ check C w l
def verified (C : Fin r → Fin r → ℤ) (v : Vec r) : List (Fin r × Vec r) → Bool
  | [] => decide (∀ j,v j<0)
  | (i,w)::l => decide (0<v i ∧ ∀ j,w j=v j-C i j*v i) && verified C w l
theorem checked (C : Fin r → Fin r → ℤ) (v : Vec r) (l : List (Fin r × Vec r))
    (h : verified C v l=true) : check C v l := by
  induction l generalizing v with
  | nil => simpa [verified,check] using h
  | cons t l ih =>
    rcases t with ⟨i,w⟩
    simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih w h.2⟩
structure Path (c : Fin r → Vec r → ℤ) (n : ℕ) : Prop where
  self : ∀ i,c i (e i)=2
  exists_list : ∃ l : List (Fin r × Vec r),l.length=n ∧ check (fun i j => c i (e j)) (fun _ => 1) l
theorem after_lin {χ : Vec r → ℤ} (h : lin χ) (i : Fin r) (hc : lin (c i)) :
    lin (χ ∘ flip c i) := by
  intro x y
  simp only [Function.comp_apply,h.flip,h x y,hc x y]
  ring
theorem start_lin : lin (ht (r:=r)) := ht_add
theorem start_val (i : Fin r) : ht (e i)=1 := by simp [ht,e]
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] [IsAlgClosed k]
variable {c : Fin r → Vec r → ℤ} {O N : Set (Slot r n → k)}
theorem walk (h : Laws a p k c) (ht : tracks h) (h₂ : ∀ i,c i (e i)=2)
    (ho : ∀ i t,∀ x ∈ O,x ᵥ* plus a p i t ∈ O)
    (hn : ∀ i t,∀ x ∈ N,x ᵥ* plus a p i t ∈ N)
    (hw : ∀ i,∀ x ∈ N,x ᵥ* rep a p i 1 ∈ N)
    (χ : Vec r → ℤ) (hl : lin χ) (v : Vec r) (hv : ∀ j,χ (e j)=v j)
    (l : List (Fin r × Vec r)) (hlst : check (fun i j => c i (e j)) v l)
    (d : ℕ) (hm : Covered (borel a p c) O N (chamber a χ) d) :
    ∃ T : Set (Slot r n → k),patch (borel a p c) (chamber a χ) ⊆ T ∧ T ⊆ N ∧
      stable (borel a p c) T ∧ (∀ i,T ⊆ pre (rank h i) T) ∧ param O T (d+l.length) := by
  induction l generalizing χ v d with
  | nil =>
    refine ⟨_,Set.Subset.rfl,hm.into,patch_stable _,?_,hm.chart⟩
    intro i
    apply descent _ (laws_consistent h i)
    intro x hx t
    exact lower p hl (u:=e i) (by rw [hv];exact hlst i) hx t
  | cons iw l ih =>
    obtain ⟨i,w⟩ := iw
    rw [check] at hlst
    have hi : 0<χ (e i) := by rw [hv];exact hlst.1
    have hh := advance h i hl hi
    have hm' := hm.step (rank h i) (laws_consistent h i) hh (ho i) (hn i) (hw i)
    have hsub := ascent_sub (rank h i) (laws_consistent h i) hh
    rw [next h ht h₂] at hm' hsub
    have eq (j) : (χ ∘ flip c i) (e j)=w j := by
      rw [Function.comp_apply,hl.flip,hv,hv]
      exact (hlst.2.1 j).symm
    obtain ⟨T,hT,hN,hs,hpr,hpar⟩ :=
      ih _ (after_lin hl i (h.lin i)) w eq hlst.2.2 (d+1) hm'
    refine ⟨T,hsub.trans hT,hN,hs,hpr,?_⟩
    rw [List.length_cons,show d+(l.length+1)=d+1+l.length by omega]
    exact hpar
end LiuOpen.Flag
end

section
namespace LiuOpen
open ECO
open Matrix (diagonal diagonal_mul_diagonal)
variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r}
def words (a : Fin n → Vec r) (p : ℕ) (M : Matrix (Slot r n) (Slot r n) k) :=
  ∃ g : List (token n k), (g.map (step a p)).prod=M
theorem words_mul {M N : Matrix (Slot r n) (Slot r n) k} (h : words a p M) (l : words a p N) :
    words a p (M*N) := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := l
  exact ⟨g++f,by rw [List.map_append,List.prod_append]⟩
theorem words_simple (ha : Good p a) (i : Fin r) (x : k) :
    words a p (mat a p (e i) x) ∧ words a p (mat a p (-e i) x) := by
  obtain ⟨j,hj⟩ := simple_mem ha i
  exact ⟨⟨[(true,j,x)],by simp [step,hj]⟩,⟨[(false,j,x)],by simp [step,hj]⟩⟩
theorem words_prod (s : Finset (Fin r)) (w : Fin r → Slot r n → k)
    (hw : ∀ i,words a p (diagonal (w i))) :
    words a p (diagonal (fun j => ∏ i ∈ s,w i j)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s hi ih =>
    have hh := words_mul (hw i) ih
    rw [diagonal_mul_diagonal] at hh
    simpa only [Finset.prod_insert hi] using hh
theorem inverse_sum (A C : Fin r → Fin r → ℤ)
    (h : ∀ i j,∑ b,A i b*C b j=if i=j then 1 else 0)
    (c : Fin r → kˣ) (i : Fin r) :
    (∏ b,(∏ j,c j^C b j)^A i b)=c i := by
  simp_rw [← Finset.prod_zpow,←zpow_mul]
  rw [Finset.prod_comm]
  have aux (z : kˣ) (f : Fin r → ℤ) (s : Finset (Fin r)) : ∏ b ∈ s,z^f b = z^(∑ b ∈ s,f b) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih => rw [Finset.prod_insert hb,Finset.sum_insert hb,zpow_add,ih]
  simp_rw [mul_comm (C _ _),aux,h]
  simp
end LiuOpen

end

section
namespace LiuOpen
open ECO Matrix
variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r}
def prescribe (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] :=
  ∀ c : Fin r → kˣ,∃ w : Slot r n → kˣ,
    words a p (diagonal (fun j => (w j:k))) ∧
    ∀ j i,root a j=e i → w j=c i
theorem prescribe_of (b : Vec r → Fin r → ℤ) (C : Fin r → Fin r → ℤ)
    (h : ∀ i j,∑ u,b (e i) u*C u j=if i=j then 1 else 0)
    (hw : ∀ i,∀ d : kˣ,words a p (diagonal (fun j => (d:k)^b (root a j) i))) :
    prescribe a p k := by
  intro c
  let d : Fin r → kˣ := fun u => ∏ j,c j^C u j
  refine ⟨fun j => ∏ u,d u^b (root a j) u,?_,?_⟩
  · have he := words_prod Finset.univ (fun i j => (d i:k)^b (root a j) i) (fun i => hw i (d i))
    have prod (f : Fin r → kˣ) : (↑(∏ u,f u):k) = ∏ u,(f u:k) := map_prod (Units.coeHom k) f Finset.univ
    simpa only [prod,Units.val_zpow_eq_zpow_val] using he
  · intro j i hj
    dsimp only
    rw [hj]
    exact inverse_sum (fun i => b (e i)) C h c i
end LiuOpen
end

section
namespace LiuOpen
open ECO
open scoped Classical
variable {k : Type} [Field k]
variable {a : Fin 120 → Vec 8}
noncomputable def get (a : Fin 120 → Vec 8) (x : Fin 120 → k) (v : Vec 8) : k :=
  if v ∈ Set.range a then x (idx a v) else 0
theorem get_sum (ha : Good 5 a) (x : Fin 120 → k) (v : Vec 8) (z : k) :
    (∑ i,x i * (if a i=v then z else 0)) = get a x v*z := by
  unfold get
  split
  · rename_i hv
    obtain ⟨j,rfl⟩ := hv
    simp [ha.1.eq_iff,idx_a ha]
  · rename_i hv
    have he (i) : a i ≠ v := fun h => hv ⟨i,h⟩
    simp [he]
noncomputable def move (a : Fin 120 → Vec 8) (x : Fin 120 → k)
    (u : Vec 8) (t : k) (j : Fin 120) :=
  x j + get a x (a j-u)*(EIC.sign k u (a j)*t)
theorem oneMove (ha : Good 5 a) (x : Fin 120 → k) (i : Fin 120) (t : k) :
    action (step a 5) (extend 8 x) [(false,i,t)] = extend 8 (move a x (a i) t) := by
  funext j
  simp only [action,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,extendMul]
  have e : step a 5 (false,i,t) = mat a 5 (-a i) t := rfl
  rw [e]
  by_cases hj : ht (root a j) ≤ 0
  · rw [van ha _ _ hj]
    exact Finset.sum_eq_zero fun l _ => by rw [neg_small ha i l t j hj,mul_zero]
  rcases j with q|⟨_|_,j⟩
  · simp [root_cart,ht_zero] at hj
  · rw [root_neg,ht_neg] at hj
    have := ht_pos ha j
    omega
  · change (∑ l,x l*mat a 5 (-a i) t (pos 8 l) (pos 8 j))=move a x (a i) t j
    simp only [neg_pos ha,mul_add,Finset.sum_add_distrib,get_sum ha,move]
    simp
end LiuOpen
end

section
namespace LiuOpen.Arc
open ECO
abbrev R := Vec 8
abbrev Table := List (R × ℤ)
def read : Table → R → ℤ
  | [],_ => 0
  | (a,t)::q,v => if a=v then t else read q v
def roots := [1,2,3,4,5,6].flatMap eBlock
def legal (v : R) := (∀ i,0 ≤ v i) ∧ EIC.Rt v
instance (v : R) : Decidable (legal v) := by unfold legal; infer_instance
def grid (X : Table) := ∀ e ∈ X,legal e.1
instance (X : Table) : Decidable (grid X) := by unfold grid;infer_instance
def update (X Y : Table) (u : R) (t : ℤ) := ∀ v ∈ roots,
  read Y v = (read X v + read X (v-u) * (EIC.sign ℤ u v * t)) % 5
instance (X Y : Table) (u : R) (t : ℤ) : Decidable (update X Y u t) := by unfold update;infer_instance
theorem small_mem {v : R} {d : ℕ} (h : v ∈ eBlock d) (h₀ : 0<d) (h₁ : d≤6) : v ∈ roots :=
  List.mem_flatMap.mpr ⟨d,by simp;omega,h⟩
variable {a : Fin 120 → R} {k : Type} [Field k] [CharP k 5]
theorem mod5 (z : ℤ) : ((z % 5:ℤ):k)=(z:k) := by
  have he := congrArg (fun x : ℤ => (x:k)) (Int.emod_add_mul_ediv z 5)
  have h5 : (5:k)=0 := by exact_mod_cast CharP.cast_eq_zero k 5
  simpa [h5] using he
theorem readzero {X : Table} {v : R} (h : grid X) (hv : ¬ legal v) : read X v=0 := by
  induction X with
  | nil => rfl
  | cons e l ih =>
    have he := h e (List.mem_cons_self ..)
    have hn : e.1 ≠ v := fun hh => hv (hh ▸ he)
    rw [read,ite_eq_right hn]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
def tracks (a : Fin 120 → R) (x : Fin 120 → k) (X : Table) :=
  ∀ i,wt a i≤6 → x i=(read X (a i) : k)
theorem readget (ha : Good 5 a) {x : Fin 120 → k} {X : Table} (hx : tracks a x X)
    (hg : grid X) {v : R} (hv : ht v ≤ 6) : get a x v=(read X v:k) := by
  unfold get
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := h
    rw [idx_a ha,hx j (by unfold wt;omega)]
  · rename_i h
    rw [readzero hg (show ¬legal v from fun hh => h ((mem_eight ha _).mpr hh)),Int.cast_zero]
theorem follow (ha : Good 5 a) {x : Fin 120 → k} {X Y : Table} (hx : tracks a x X)
    (hg : grid X) {u : R} {t : ℤ} (hu : legal u) (he : update X Y u t) :
    tracks a (move a x u (t:k)) Y := by
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_eight ha _).mpr hu
  have hp : ht (a i-a j) ≤ 6 := by
    rw [sub_eq_add_neg,ht_add,ht_neg,ht_wt ha,ht_wt ha];omega
  rw [move,hx i hi,readget ha hx hg hp,he (a i) (small_mem (mem_eBlock_wt ha i) (wt_pos ha i) hi),mod5]
  simp [EIC.sign,apply_ite (Int.cast : ℤ → k)]
end LiuOpen.Arc
end

section
namespace LiuOpen
open ECO
variable {J k σ : Type} [Field k] [Fintype J] [DecidableEq J]
theorem action_append (m : σ → Matrix J J k) (x : J → k) (g h : List σ) :
    action m x (g++h)=action m (action m x g) h := by
  unfold action
  rw [List.map_append,List.prod_append]
  exact (Matrix.vecMul_vecMul x (g.map m).prod (h.map m).prod).symm
namespace Arc
variable {a : Fin 120 → R}
def scaling (a : Fin 120 → R) (z : k) (x : Fin 120 → k) (i : Fin 120) :=
  x i * z ^ (wt a i-1)
theorem hom (ha : Good 5 a) (x : Fin 120 → k) (z t : k) (i : Fin 120) :
    move a (scaling a z x) (a i) (t*z^wt a i)=scaling a z (move a x (a i) t) := by
  funext j
  rw [move,scaling,scaling,move,add_mul]
  congr 1
  unfold get
  split
  · rename_i h
    obtain ⟨l,hl⟩ := h
    have e := congrArg ht (eq_sub_iff_add_eq.mp hl)
    rw [ht_add,ht_wt ha,ht_wt ha,ht_wt ha] at e
    have hlp := wt_pos ha l
    rw [←hl,idx_a ha,scaling,show wt a j-1=(wt a l-1)+wt a i by omega,pow_add]
    ring
  · simp
def reach (a : Fin 120 → R) (k : Type) [Field k] (X : Table) :=
  ∃ x : Fin 120 → k, tracks a x X ∧ ∀ z : k,∃ g : List (token 120 k),
    (∀ u ∈ g,u.1=false) ∧ action (step a 5) (xi a k) g=extend 8 (scaling a z x)
theorem next [CharP k 5] (ha : Good 5 a) {X Y : Table} (hx : reach a k X)
    {u : R} {t : ℤ} (he : grid X ∧ legal u ∧ update X Y u t) : reach a k Y := by
  obtain ⟨x,hx,hg⟩ := hx
  obtain ⟨i,rfl⟩ := (mem_eight ha u).mpr he.2.1
  refine ⟨_,follow ha hx he.1 he.2.1 he.2.2,?_⟩
  intro z
  obtain ⟨g,hn,heq⟩ := hg z
  refine ⟨g++[(false,i,(t:k)*z^wt a i)],?_,?_⟩
  · simpa using hn
  · rw [action_append,heq,oneMove ha,hom ha]
end Arc
end LiuOpen
end

section
namespace LiuOpen
open ECO Matrix
variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r}
theorem nonzero_simple (ha : Good p a) (hp : prescribe a p k)
    (hr : ∀ x : Fin n → k,(∀ j,wt a j=1 → x j=1) →
      extend r x ∈ Set.range (action (step a p) (xi a k)))
    (y : Fin n → k) (hy : ∀ j,wt a j=1 → y j≠0) :
    extend r y ∈ Set.range (action (step a p) (xi a k)) := by
  choose q hq using simple_mem ha
  have eq (i : Fin r) : wt a (q i)=1 := by simp [wt,hq,ht,e]
  obtain ⟨w,⟨g,hg⟩,hw⟩ := hp (fun i => ⟨y (q i),(y (q i))⁻¹,
    mul_inv_cancel₀ (hy _ (eq i)),inv_mul_cancel₀ (hy _ (eq i))⟩)
  let x : Fin n → k := fun j => y j/(w (pos r j):k)
  have hx (j) (hj : wt a j=1) : x j=1 := by
    obtain ⟨i,hi⟩ := (ht_one_iff ha (j:=pos r j)).mp (by change ht (a j)=1;rw [ht_wt ha,hj];rfl)
    have he : q i=j := ha.1 ((hq i).trans hi.symm)
    unfold x
    rw [hw _ i hi]
    change y j / y (q i)=1
    rw [he,div_self (hy j hj)]
  obtain ⟨f,hf⟩ := hr x hx
  refine ⟨f++g,?_⟩
  rw [action_append,hf]
  funext j
  simp only [action,hg,diagonal_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [if_pos rfl]
    rcases j with i|⟨_|_,i⟩
    · exact zero_mul _
    · exact zero_mul _
    · exact div_mul_cancel₀ _ (w (pos r i)).ne_zero
  · intro i _ h
    simp [h]
end LiuOpen
end

section
namespace LiuOpen.Flag
open Matrix ECO MvPolynomial
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
theorem initial_borel (a : Fin n → Vec r) (p : ℕ) (c : Fin r → Vec r → ℤ) :
    patch (borel (k:=k) a p c) (chamber a ht)=chamber a ht := by
  have hs : stable (borel a p c) (chamber (k:=k) a ht) := by
    rintro _ (⟨i,t,rfl⟩|⟨i,t,_,rfl⟩) x hx
    · exact lower p start_lin (u:= -e i) (by rw [ht_neg,start_val];decide) hx t
    · exact chamber_diag hx _ _
  exact Set.Subset.antisymm (fun _ hx => hx _ (chamber_closed _ _) hs Set.Subset.rfl) (patch_sub _)
theorem initial (ha : Good p a) (c : Fin r → Vec r → ℤ)
    (horb : ∀ y : Fin n → k,(∀ j,wt a j=1 → y j≠0) →
        extend r y ∈ Set.range (action (step a p) (xi a k))) :
    Covered (borel a p c) (Set.range (action (step a p) (xi a k))) (nil a p k) (chamber a ht) n := by
  constructor <;> rw [initial_borel]
  · exact fun x hx => inside a p x hx
  let P : Slot r n → MvPolynomial (Fin n) k :=
    fun j => match j with | .inr (true,i) => X i | _ => 0
  have hP (x : Fin n → k) : run P x=extend r x := by
    funext j
    rcases j with _|⟨_|_,_⟩ <;> simp [run,P,extend]
  refine ⟨Fin n,inferInstance,Fintype.card_fin _,P,∏ i : Fin n,X i,?_,?_,?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  · apply Set.Subset.antisymm
    · apply (chamber_closed _ _).lift
      rintro _ ⟨x,rfl⟩
      rw [hP];exact van ha x
    · intro y hy
      apply cl_sub
      refine ⟨fun i => y (pos r i),?_⟩
      rw [hP]
      funext j
      rcases j with j|⟨_|_,j⟩
      · exact (hy _ (by rw [root_cart,ht_zero])).symm
      · exact (hy _ (by rw [root_neg,ht_neg];exact neg_nonpos.mpr (ht_pos ha _).le)).symm
      · rfl
  · intro x hx
    rw [hP]
    rw [map_prod] at hx
    exact horb x (fun i _ => by simpa using Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
abbrev MatA (a : Fin n → Vec r) (k : Type) := Mat (Slot r n) k
inductive Simple (a : Fin n → Vec r) (p : ℕ) : MatA a k → Prop
  | id : Simple a p 1
  | pos (i : Fin r) (t : k) : Simple a p (plus a p i t)
  | neg (i : Fin r) (t : k) : Simple a p (minus a p i t)
  | mul {M N} : Simple a p M → Simple a p N → Simple a p (M*N)
theorem simple_rep (a : Fin n → Vec r) (p : ℕ) (i : Fin r) (t : k) :
    Simple a p (rep a p i t) := .mul (.mul (.pos _ _) (.neg _ _)) (.pos _ _)
def generates (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] :=
  ∀ d : token n k,Simple a p (step a p d)
theorem Simple.word (ha : Good p a) {M : MatA a k} (h : Simple a p M) : words a p M := by
  induction h with
  | id => exact ⟨[],rfl⟩
  | pos i t => exact (words_simple ha i t).1
  | neg i t => exact (words_simple ha i t).2
  | mul _ _ h g => exact words_mul h g
theorem Simple.inv (hl : Laws a p k c) {M : MatA a k} (h : Simple a p M) :
    ∃ N,Simple a p N ∧ M*N=1 ∧ N*M=1 := by
  induction h with
  | id => exact ⟨1,.id,by simp⟩
  | pos i t => exact ⟨_,.pos i (-t),by simp [hl.pax,pzero]⟩
  | neg i t => exact ⟨_,.neg i (-t),by simp [hl.may,mzero]⟩
  | @mul M N _ _ h g =>
    obtain ⟨A,ha,f,f'⟩ := h
    obtain ⟨B,hb,e,e'⟩ := g
    exact ⟨_,.mul hb ha,by rw [←mul_assoc,mul_assoc M N,e,mul_one,f],
      by rw [←mul_assoc,mul_assoc B A,f',mul_one,e']⟩
theorem simple_list (hg : generates a p k) (l : List (token n k)) :
    Simple a p (l.map (step a p)).prod := by
  induction l with
  | nil => exact .id
  | cons t l ih => exact .mul (hg t) ih
theorem lift_action (ha : Good p a) {M : MatA a k} (h : Simple a p M) (b : Slot r n → k)
    {x : Slot r n → k} (hx : x ∈ Set.range (action (step a p) b)) :
    x ᵥ* M ∈ Set.range (action (step a p) b) := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := Simple.word ha h
  exact ⟨g++l,action_append _ _ _ _⟩
theorem lift_nil (ha : Good p a) {M : MatA a k} (h : Simple a p M)
    {x : Slot r n → k} (hx : x ∈ nil a p k) : x ᵥ* M ∈ nil a p k := by
  obtain ⟨b,hb,hx⟩ := hx
  exact ⟨b,hb,lift_action ha h b hx⟩
end LiuOpen.Flag
end

section
namespace LiuOpen.Flag
open Matrix ECO
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
theorem invariant (h : Laws a p k c) (T : Set (Slot r n → k)) (hs : stable (borel a p c) T)
    (hr : ∀ i,T ⊆ pre (rank h i) T) {M : MatA a k} (hm : Simple a p M) :
    ∀ x ∈ T,x ᵥ* M ∈ T := by
  induction hm with
  | id => simp
  | pos i t => exact fun _ hx => hr i hx t
  | neg i t => exact hs _ (.inl ⟨i,t,rfl⟩)
  | mul _ _ f g => exact fun x hx => by rw [←vecMul_vecMul];exact g _ (f x hx)
theorem incidence [IsAlgClosed k] (ha : Good p a) (h : Laws a p k c) (ht : tracks h)
    (hl : Path c n) (hg : generates a p k)
    (horb : ∀ y : Fin n → k,(∀ j,wt a j=1 → y j≠0) →
        extend r y ∈ Set.range (action (step a p) (xi a k))) :
    cl (nil a p k)=nil a p k ∧
    param (Set.range (action (step a p) (xi a k))) (nil a p k) (2*n) := by
  obtain ⟨l,hlen,he⟩ := hl.exists_list
  obtain ⟨T,hT,hN,hs,hpr,hpar⟩ :=
    walk h ht hl.self (fun i t _ hx => lift_action ha (.pos i t) _ hx)
      (fun i t _ hx => lift_nil ha (.pos i t) hx)
      (fun i _ hx => lift_nil ha (simple_rep a p i 1) hx)
      _ start_lin _ start_val l he n (initial ha c horb)
  have e : T=nil a p k := by
    apply Set.Subset.antisymm hN
    rintro _ ⟨b,hb,g,rfl⟩
    exact invariant h T hs hpr (simple_list hg g) _ (hT (patch_sub _ hb))
  rw [e,hlen,←two_mul] at hpar
  refine ⟨?_,hpar⟩
  obtain ⟨I,hI,_,P,D,_,eq,_⟩ := hpar
  rw [←eq]
  exact (cl_closed _).eq
end LiuOpen.Flag
end

section

end

section
namespace LiuOpen.Geo
open MvPolynomial
theorem int_dim (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsIntegral R A] : ringKrullDim A=ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro x y hxy
    exact Ideal.IsIntegral.under_lt_under (R:=R) (show x.asIdeal<y.asIdeal from hxy)
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    obtain ⟨x,hx⟩ := Algebra.IsIntegral.comap_surjective R A l.head
    haveI : x.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hx.symm⟩
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l x.asIdeal
    exact le_iSup_of_le L (by rw [hL])
theorem num_dim (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ d : ℕ, Algebra.trdeg k A=d ∧ ringKrullDim A=d := by
  obtain ⟨d,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
  haveI : Algebra.IsIntegral R A := ⟨hg⟩
  haveI : Algebra.IsAlgebraic R A := ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  refine ⟨d,?_,?_⟩
  · rw [←trdeg_add_eq k R,trdeg_eq_zero (R:=R),add_zero]
    simp [R,trdeg_of_isDomain]
  · rw [int_dim R A]
    have e : ringKrullDim k=0 := ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
    simp [R,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,e]
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
variable {J k : Type} [Field k] [Fintype J]
def shadow (s : Set J) (x : J → k) : s → k := fun i => x i
def full (T : Set (J → k)) (s : Set J) := ∀ y : s → k,∃ x ∈ T,shadow s x=y
theorem tangent_space (N : Set (J → k)) (x : J → k) : ∃ T : Submodule k (J → k),↑T=tang N x := by
  let T : Submodule k (J → k) :=
    { add_mem' := by
        intro v w hv hw f hf
        change du x _ f=0
        have e : du x (v+w) f=du x v f+du x w f := by simp [du,mul_add,Finset.sum_add_distrib]
        rw [e,hv f hf,hw f hf,add_zero]
      carrier := tang N x
      zero_mem' := by intro f hf;simp [du]
      smul_mem' := by
        intro c v hv f hf
        change du x _ f=0
        have e := hv f hf
        have g : du x (c • v) f=c * du x v f := by simp [du,Finset.mul_sum,mul_left_comm]
        rw [g,e,mul_zero] }
  exact ⟨T,rfl⟩
theorem lift_more (T : Submodule k (J → k)) {s : Set J} (h : full (↑T : Set (J → k)) s)
    (z : J → k) (hz : z ∈ T) (he : shadow s z=0) (j : J) (hj : z j≠0) :
    full (↑T : Set (J → k)) (insert j s) := by
  intro y
  obtain ⟨x,hx,hxy⟩ := h (fun i => y ⟨i,Set.mem_insert_of_mem _ i.property⟩)
  let c := (y ⟨j,Set.mem_insert _ _⟩-x j)/z j
  refine ⟨x+c • z,T.add_mem hx (T.smul_mem c hz),?_⟩
  funext i
  rcases i with ⟨b,hb⟩
  change x b+c*z b=_
  rcases hb with e|hb
  · subst b
    unfold c
    rw [div_mul_cancel₀ _ hj,add_sub_cancel]
  · have e : z b=0 := congrFun he ⟨b,hb⟩
    rw [e,mul_zero,add_zero]
    exact congrFun hxy ⟨b,hb⟩
theorem projection (T : Submodule k (J → k)) :
    ∃ s : Set J,full (↑T : Set (J → k)) s ∧ (∀ z ∈ T,shadow s z=0 → z=0) := by
  classical
  let A := Finset.univ.filter (fun s : Set J => full (↑T : Set (J → k)) s)
  have hn : A.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun y => ⟨0,T.zero_mem,funext fun i => False.elim i.property⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image A (fun s => s.toFinset.card) hn
  have h := (Finset.mem_filter.mp hs).2
  refine ⟨s,h,?_⟩
  intro z hz he
  funext j
  by_contra hj
  have hj' : j ∉ s := fun h => hj (congrFun he ⟨j,h⟩)
  have hmore := lift_more T h z hz he j hj
  have e := hmax (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmore⟩)
  simpa [Set.toFinset_insert,hj'] using e
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
variable {k I : Type} [Field k] [Fintype I] {p : ℕ} [Fact p.Prime] [CharP k p]
theorem dlt {f : MvPolynomial I k} (hf : 0<f.totalDegree) (i : I) :
    (pderiv i f).totalDegree < f.totalDegree := by
  apply Nat.lt_of_le_pred hf
  apply Finset.sup_le
  intro s hs
  rw [mem_support_iff,coeff_pderiv] at hs
  have he := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  classical
  simp only [Finsupp.add_apply,Finset.sum_add_distrib] at he
  simp [Finsupp.single_apply] at he
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [Nat.pred_eq_sub_one]
  omega
theorem divide (p : ℕ) [CharP k p] {f : MvPolynomial I k} (hh : ∀ i,pderiv i f=0)
    {s : I →₀ ℕ} (hs : s ∈ f.support) (i : I) : p ∣ s i := by
  by_cases hi : s i=0
  · rw [hi];exact dvd_zero _
  have h := coeff_pderiv (i:=i) f (s-Finsupp.single i 1)
  rw [hh,show (AddMonoidAlgebra.coeff (0:MvPolynomial I k)) (s-Finsupp.single i 1)=0 from rfl,Finsupp.sub_add_single_one_cancel hi,Finsupp.tsub_apply,Finsupp.single_eq_same] at h
  have he := (mul_eq_zero.mp h.symm).resolve_left (mem_support_iff.mp hs)
  rw [←Nat.cast_add_one,Nat.sub_add_cancel (by omega)] at he
  exact (CharP.cast_eq_zero_iff k p _).mp he
theorem get_root (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] {f : MvPolynomial I k}
    (hf : 0<f.totalDegree) (hh : ∀ i,pderiv i f=0) :
    ∃ g : MvPolynomial I k,g^p=f ∧ g.totalDegree<f.totalDegree := by
  have hp : p.Prime := Fact.out
  let q := fun s : I →₀ ℕ => Finsupp.equivFunOnFinite.symm (fun i => s i / p)
  have hq (s : I →₀ ℕ) (hs : s ∈ f.support) : p • q s=s := by
    ext i
    change p • (s i / p) = s i
    exact Nat.mul_div_cancel' (divide p hh hs i)
  choose a ha using (fun s : I →₀ ℕ => IsAlgClosed.exists_pow_nat_eq (f.coeff s) hp.pos)
  refine ⟨∑ s ∈ f.support,monomial (q s) (a s),?_,?_⟩
  · rw [sum_pow_char]
    refine Eq.trans ?_ f.as_sum.symm
    apply Finset.sum_congr rfl
    intro s hs
    rw [monomial_pow,ha,hq s hs]
  · apply Nat.lt_of_le_pred hf
    apply totalDegree_finsetSum_le
    intro s hs
    apply le_trans (totalDegree_monomial_le _ _)
    have he := le_totalDegree hs
    rw [←hq s hs,Finsupp.sum_fintype _ _ (by simp)] at he
    simp only [Finsupp.smul_apply,smul_eq_mul,←Finset.mul_sum] at he
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have := hp.two_le
    simp only [id_eq]
    have hle := le_trans (Nat.mul_le_mul_right _ this) he
    rw [Nat.pred_eq_sub_one]
    omega
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
variable {k I : Type} [Field k] [Fintype I] [IsAlgClosed k]
def dependent (S : Set (I → k)) := ∃ f : MvPolynomial I k,f≠0 ∧ ∀ x ∈ S,eval x f=0
theorem relation (p : ℕ) [Fact p.Prime] [CharP k p] {S : Set (I → k)}
    (hn : S.Nonempty) (hd : dependent S) :
    ∃ f : MvPolynomial I k,(∀ x ∈ S,eval x f=0) ∧
      ∃ i,∃ x ∈ S,eval x (pderiv i f)≠0 := by
  classical
  let P := fun n : ℕ => ∃ f : MvPolynomial I k,f≠0 ∧ (∀ x ∈ S,eval x f=0) ∧ f.totalDegree=n
  have ex : ∃ n,P n := by obtain ⟨f,h,hf⟩ := hd;exact ⟨_,f,h,hf,rfl⟩
  obtain ⟨f,hf,h,eq⟩ := Nat.find_spec ex
  have he : 0<f.totalDegree := by
    by_contra! hh
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
    obtain ⟨y,hy⟩ := hn
    have z := h y hy
    rw [e,eval_C] at z
    exact hf (e.trans (by rw [z,map_zero]))
  refine ⟨f,h,?_⟩
  by_contra! hg
  have hh (i : I) : pderiv i f=0 := by
    by_contra hi
    exact Nat.find_min ex (eq ▸ dlt he i) ⟨_,hi,hg i,rfl⟩
  obtain ⟨g,eg,lt⟩ := get_root p he hh
  have gn : g≠0 := by
    intro e
    exact hf (by rw [←eg,e,zero_pow (Fact.out (p:=p.Prime)).ne_zero])
  have gv (x) (hx : x ∈ S) : eval x g=0 := by
    apply eq_zero_of_pow_eq_zero (n:=p)
    rw [←map_pow,eg,h x hx]
  exact Nat.find_min ex (lt.trans_eq eq) ⟨_,gn,gv,rfl⟩
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
open scoped Classical
variable {J k : Type} [Field k] [Fintype J] {N O : Set (J → k)}
noncomputable def coords (s : Set J) (k : Type) [Field k] : s → MvPolynomial J k :=
  fun i => X i.val
theorem proj_eval (s : Set J) (f : MvPolynomial s k) (x : J → k) :
    eval x (aeval (coords s k) f)=eval (shadow s x) f := by
  rw [subst]
  have e : run (coords s k) x=shadow s x := by funext i; simp [run,coords,shadow]
  rw [e]
theorem is_bad (s : Set J) (f : MvPolynomial s k)
    (hf : ∀ y ∈ shadow s '' N,eval y f=0)
    {x : J → k} (hx : full (tang N x) s) (i : s) : eval (shadow s x) (pderiv i f)=0 := by
  have h : aeval (coords s k) f ∈ vanishingIdeal k N := by
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    exact (proj_eval s f y).trans (hf _ ⟨y,hy,rfl⟩)
  obtain ⟨v,hv,he⟩ := hx (Pi.single i 1)
  have hz := hv _ h
  rw [chain] at hz
  have ej : jac (coords s k) x v=shadow s v := funext fun j => duX x v j.val
  have er : run (coords s k) x=shadow s x := by funext j;simp [run,coords,shadow]
  rw [ej,er,he] at hz
  simpa [du,Pi.single_apply] using hz
theorem generic (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (hn : N.Nonempty) (hp : (vanishingIdeal k N).IsPrime)
    (he : vanishingIdeal k O=vanishingIdeal k N) :
    ∃ x ∈ O,∀ s : Set J,full (tang N x) s → ¬dependent (shadow s '' N) := by
  have choose (s : Set J) : ∃ f : MvPolynomial J k,f ∉ vanishingIdeal k N ∧
      ∀ x,eval x f≠0 → full (tang N x) s → ¬dependent (shadow s '' N) := by
    by_cases hd : dependent (shadow s '' N)
    · obtain ⟨f,hf,i,_,⟨z,hz,rfl⟩,h⟩ := relation p (hn.image (shadow s)) hd
      refine ⟨aeval (coords s k) (pderiv i f),?_,?_⟩
      · intro e
        exact h ((proj_eval s _ z).symm.trans (mem_vanishingIdeal_iff.mp e z hz))
      · intro x hx hs _
        exact hx ((proj_eval s _ x).trans (is_bad s f hf hs i))
    · exact ⟨1,hp.one_notMem,fun _ _ _ => hd⟩
  choose f hf h using choose
  have nz : (∏ s,f s) ∉ vanishingIdeal k O := by
    rw [he]
    exact fun h => by obtain ⟨s,_,e⟩ := Ideal.IsPrime.prod_mem_iff.mp h;exact hf s e
  rw [mem_vanishingIdeal_iff] at nz
  push Not at nz
  obtain ⟨x,hx,e⟩ := nz
  change eval x (∏ s,f s)≠0 at e
  rw [map_prod] at e
  exact ⟨x,hx,fun s => h s x (Finset.prod_ne_zero_iff.mp e s (Finset.mem_univ _))⟩
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
open scoped Classical
variable {J k : Type} [Field k] {N O : Set (J → k)} {d : ℕ}
abbrev Alg (N : Set (J → k)) := MvPolynomial J k ⧸ vanishingIdeal k N
theorem ker {I : Type} [Infinite k] (P : J → MvPolynomial I k)
    (h : cl (Set.range (run P))=N) (f : MvPolynomial J k) :
    aeval P f=0 ↔ f ∈ vanishingIdeal k N := by
  rw [mem_vanishingIdeal_iff,←h]
  constructor
  · intro e y hy
    apply cl_mem.mp hy
    rintro _ ⟨z,rfl⟩
    rw [←subst,e,map_zero]
  · intro e
    apply MvPolynomial.funext
    intro z
    rw [subst,map_zero]
    exact e _ (cl_sub _ ⟨z,rfl⟩)
theorem tr_upper [Infinite k] (h : Flag.param O N d) : Algebra.trdeg k (Alg N) ≤ d := by
  obtain ⟨I,hI,rfl,P,_,_,hp,_⟩ := h
  let F := Ideal.Quotient.liftₐ (vanishingIdeal k N) (aeval P) (fun f => (ker P hp f).mpr)
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    change aeval P f=0 → _
    rw [ker P hp,Ideal.Quotient.eq_zero_iff_mem]
    exact id
  simpa [trdeg_of_isDomain] using trdeg_le_of_injective F hi
theorem tr_lower [Fintype J] (s : Set J) (h : ¬dependent (shadow s '' N)) :
    (Fintype.card s : Cardinal) ≤ Algebra.trdeg k (Alg N) := by
  let F := (Ideal.Quotient.mkₐ k (vanishingIdeal k N)).comp (aeval (coords s k))
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro f hf
    by_contra hn
    have he : aeval (coords s k) f ∈ vanishingIdeal k N :=
      Ideal.Quotient.eq_zero_iff_mem.mp hf
    apply h
    refine ⟨f,hn,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (proj_eval s f y).symm.trans (mem_vanishingIdeal_iff.mp he y hy)
  simpa [trdeg_of_isDomain] using trdeg_le_of_injective F hi
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open Matrix MvPolynomial
variable {J k : Type} [Field k] [Fintype J]
noncomputable def row (M : Matrix J J k) : (J → k) →ₗ[k] (J → k) where
  toFun x := x ᵥ* M
  map_add' := by intro v w;rw [add_vecMul]
  map_smul' := by intro s v;rw [smul_vecMul];rfl
theorem push {N : Set (J → k)} {x v : J → k} (M : Matrix J J k)
    (hm : ∀ y ∈ N,y ᵥ* M ∈ N) (hv : v ∈ tang N x) : v ᵥ* M ∈ tang N (x ᵥ* M) := by
  classical
  let P : J → MvPolynomial J k := fun j => ∑ i,X i * C (M i j)
  have e (y : J → k) : run P y=y ᵥ* M := by funext j;simp [run,P,vecMul,dotProduct]
  have ej : jac P x v=v ᵥ* M := by
    funext j
    change du x v _=_
    have aux (s : Finset J) : du x v (∑ i ∈ s,X i*C (M i j))=∑ i ∈ s,v i*M i j := by
      induction s using Finset.induction_on with
      | empty => simp [du]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,duAdd,duMul,duX,ih]
        simp [du]
    exact aux _
  intro f hf
  rw [←e,←ej,←chain]
  apply hv
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  change eval y (aeval P f)=0
  rw [subst,e]
  exact mem_vanishingIdeal_iff.mp hf _ (hm _ hy)
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open Matrix MvPolynomial
open scoped Classical
variable {J k I : Type} [Field k] [Fintype I] [Fintype J]
theorem span_rows {T : Submodule k (J → k)} (L : (I → k) →ₗ[k] (J → k))
    (hi : Function.Injective L) (hL : Set.range L ⊆ (↑T : Set (J → k)))
    (s : Set J) (he : ∀ z ∈ T,shadow s z=0 → z=0)
    (hle : Fintype.card s ≤ Fintype.card I) :
    Fintype.card I ≤ Fintype.card s ∧ Set.range L=↑T := by
  let A := L.codRestrict T (fun x => hL ⟨x,rfl⟩)
  let D : T →ₗ[k] (s → k) := LinearMap.pi fun j => (LinearMap.proj j.val).comp T.subtype
  have hA : Function.Injective A := fun _ _ h => hi (congrArg Subtype.val h)
  have hD : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    exact Subtype.ext (he x x.property hx)
  have ha := LinearMap.finrank_le_finrank_of_injective hA
  have hd := LinearMap.finrank_le_finrank_of_injective hD
  rw [Module.finrank_pi] at hd
  rw [Module.finrank_pi] at ha
  refine ⟨ha.trans hd,Set.Subset.antisymm hL ?_⟩
  have e : Module.finrank k (I → k)=Module.finrank k T := by rw [Module.finrank_pi];omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hA
  intro z hz
  obtain ⟨x,hx⟩ := hs ⟨z,hz⟩
  exact ⟨x,congrArg Subtype.val hx⟩
theorem dimension [IsAlgClosed k] {N O : Set (J → k)}
    (hn : N.Nonempty) (hp : (vanishingIdeal k N).IsPrime)
    (hpar : Flag.param O N (Fintype.card I)) {x : J → k}
    (hx : ∀ s : Set J,full (tang N x) s → ¬dependent (shadow s '' N))
    (L : (I → k) →ₗ[k] (J → k))
    (hi : Function.Injective L) (hL : Set.range L ⊆ tang N x) :
    ringKrullDim (Alg N)=↑(Fintype.card I) ∧ Set.range L=tang N x := by
  obtain ⟨T,hT⟩ := tangent_space N x
  obtain ⟨s,hs,hz⟩ := projection T
  rw [hT] at hs
  have hu := tr_upper hpar
  have hl := tr_lower s (hx s hs)
  have hle : Fintype.card s ≤ Fintype.card I := by exact_mod_cast hl.trans hu
  rw [←hT] at hL ⊢
  obtain ⟨hcard,he⟩ := span_rows L hi hL s hz hle
  refine ⟨?_,he⟩
  obtain ⟨d,hd,eq⟩ := num_dim k (Alg N)
  rw [hd] at hl hu
  have hde : d=Fintype.card I := by
    have h₁ : d ≤ Fintype.card I := by exact_mod_cast hu
    have h₂ : Fintype.card s ≤ d := by exact_mod_cast hl
    omega
  rw [eq,hde]
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open PrimeSpectrum Topology
variable {R : Type} [CommRing R]
theorem local_const (z : PrimeSpectrum R) {U : Set (PrimeSpectrum R)} (h : IsConstructible U) :
    ∃ f : R,f ∉ z.asIdeal ∧
      ∀ y : PrimeSpectrum R,z.asIdeal ≤ y.asIdeal → f ∉ y.asIdeal → (y ∈ U ↔ z ∈ U) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    obtain ⟨S,hS⟩ := (isOpen_iff U).mp ho
    by_cases hz : z ∈ U
    · have hn : z ∉ zeroLocus S := by rw [←hS];simp [hz]
      rw [mem_zeroLocus] at hn
      obtain ⟨f,hf,he⟩ := Set.not_subset.mp hn
      refine ⟨f,he,fun y _ hy => iff_of_true ?_ hz⟩
      by_contra hc
      have H : y ∈ zeroLocus S := by rw [←hS];exact hc
      exact hy ((mem_zeroLocus _ _).mp H hf)
    · refine ⟨1,z.isPrime.one_notMem,fun y hle _ => iff_of_false ?_ hz⟩
      have H : z ∈ zeroLocus S := by rw [←hS];exact hz
      have e : y ∈ zeroLocus S := by
        rw [mem_zeroLocus] at H ⊢
        exact fun _ hx => hle (H hx)
      rw [←hS] at e
      exact e
  | union S _ T _ hs ht =>
    obtain ⟨f,hf,hf'⟩ := hs
    obtain ⟨g,hg,hg'⟩ := ht
    refine ⟨f*g,fun e => (z.isPrime.mem_or_mem e).elim hf hg,?_⟩
    intro y hle hy
    exact or_congr (hf' y hle (fun e => hy (y.asIdeal.mul_mem_right _ e)))
      (hg' y hle (fun e => hy (y.asIdeal.mul_mem_left _ e)))
  | compl S _ hs =>
    obtain ⟨f,hf,h⟩ := hs
    exact ⟨f,hf,fun y hle hy => not_congr (h y hle hy)⟩
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open MvPolynomial
variable {k J I : Type} [Field k] [IsAlgClosed k] [Fintype J] [Fintype I]
theorem lift_point {P : J → MvPolynomial I k} {y : J → k}
    (q : PrimeSpectrum (MvPolynomial I k))
    (e : Ideal.comap (aeval P).toRingHom q.asIdeal = RingHom.ker (eval y))
    (D : MvPolynomial I k) (hd : D ∉ q.asIdeal) :
    ∃ z : I → k,eval z D≠0 ∧ run P z=y := by
  have hz : D ∉ vanishingIdeal k (zeroLocus k q.asIdeal) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact hd
  rw [mem_vanishingIdeal_iff] at hz
  push Not at hz
  obtain ⟨x,hx,he⟩ := hz
  refine ⟨x,he,?_⟩
  funext j
  have hm : X j-C (y j) ∈ Ideal.comap (aeval P).toRingHom q.asIdeal := by
    rw [e,RingHom.mem_ker];simp
  have f : eval x (aeval P (X j-C (y j)))=0 := mem_zeroLocus_iff.mp hx _ (Ideal.mem_comap.mp hm)
  rwa [subst,map_sub,eval_X,eval_C,sub_eq_zero] at f
theorem piece {N O : Set (J → k)} {d : ℕ} (h : Flag.param O N d) :
    ∃ f : MvPolynomial J k,f ∉ vanishingIdeal k N ∧ ∀ y ∈ N,eval y f≠0 → y ∈ O := by
  obtain ⟨I,hI,_,P,D,hD,he,ho⟩ := h
  let φ : MvPolynomial J k →+* MvPolynomial I k := (aeval P).toRingHom
  let z := PrimeSpectrum.comap φ ⊥
  have hz : z.asIdeal=vanishingIdeal k N := by
    ext f
    rw [PrimeSpectrum.comap_asIdeal,Ideal.mem_comap,PrimeSpectrum.asIdeal_bot,Ideal.mem_bot]
    exact ker P he f
  have hφ : φ.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f:=algebraMap k (MvPolynomial J k))
    have e : φ.comp (algebraMap k (MvPolynomial J k))=algebraMap k (MvPolynomial I k) :=
      RingHom.ext fun x => (aeval P).commutes x
    rw [e,RingHom.finiteType_algebraMap]
    infer_instance
  obtain ⟨f,hf,h⟩ := local_const z (PrimeSpectrum.isConstructible_comap_image hφ
      (PrimeSpectrum.isConstructible_basicOpen (f:=D)))
  rw [hz] at hf
  refine ⟨f,hf,?_⟩
  intro y hy ey
  let w : PrimeSpectrum (MvPolynomial J k) := ⟨RingHom.ker (eval y),RingHom.ker_isPrime _⟩
  have hle : z.asIdeal ≤ w.asIdeal := by
    rw [hz];exact fun g hg => RingHom.mem_ker.mpr (mem_vanishingIdeal_iff.mp hg y hy)
  have e := (h w hle (fun e => ey (RingHom.mem_ker.mp e))).mpr
    ⟨⊥,by apply (PrimeSpectrum.mem_basicOpen D _).mpr;rw [PrimeSpectrum.asIdeal_bot,Ideal.mem_bot];exact hD,rfl⟩
  obtain ⟨q,hq,heq⟩ := e
  obtain ⟨x,hx,rfl⟩ := lift_point (P:=P) (y:=y) q (congrArg PrimeSpectrum.asIdeal heq) D
    ((PrimeSpectrum.mem_basicOpen _ _).mp hq)
  exact ho x hx
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open Matrix MvPolynomial ECO LiuOpen.Flag
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
noncomputable def orbit (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] :=
  Set.range (action (LiuOpen.step a p) (xi a k))
theorem start (a : Fin n → Vec r) (p : ℕ) : xi a k ∈ orbit a p k := by
  exact ⟨[],by funext j;simp [action,Matrix.one_apply]⟩
theorem trans (h : Laws a p k c) (hg : generates a p k)
    {x y : Slot r n → k} (hx : x ∈ orbit a p k) (hy : y ∈ orbit a p k) :
    ∃ M,Simple a p M ∧ x ᵥ* M=y := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := hy
  obtain ⟨A,hA,e,_⟩ := Simple.inv h (simple_list hg g)
  refine ⟨_,.mul hA (simple_list hg l),?_⟩
  change xi a k ᵥ* (g.map (LiuOpen.step a p)).prod ᵥ* _=_
  rw [vecMul_vecMul,←mul_assoc,e,one_mul]
  rfl
theorem pullback {J : Type} [Fintype J] (M : Matrix J J k) (f : MvPolynomial J k) :
    ∃ g : MvPolynomial J k,∀ x,eval x g=eval (x ᵥ* M) f := by
  let P : J → MvPolynomial J k := fun j => ∑ i,X i * C (M i j)
  have e (y : J → k) : run P y=y ᵥ* M := by funext j;simp [run,P,vecMul,dotProduct]
  exact ⟨aeval P f,fun x => by rw [subst,e]⟩
theorem opened [IsAlgClosed k] (ha : Good p a) (h : Laws a p k c) (hg : generates a p k)
    (hpar : param (orbit a p k) (nil a p k) (2*n))
    (he : vanishingIdeal k (orbit a p k)=vanishingIdeal k (nil a p k))
    (x : Slot r n → k) (hx : x ∈ orbit a p k) :
    ∃ f : MvPolynomial (Slot r n) k,eval x f≠0 ∧ ∀ y ∈ nil a p k,eval y f≠0 → y ∈ orbit a p k := by
  obtain ⟨f,hf,ho⟩ := piece hpar
  rw [←he,mem_vanishingIdeal_iff] at hf
  push Not at hf
  obtain ⟨z,hz,hne⟩ := hf
  obtain ⟨M,hM,ex⟩ := trans h hg hx hz
  obtain ⟨N,hN,e,_⟩ := Simple.inv h hM
  obtain ⟨g,gf⟩ := pullback M f
  refine ⟨g,by rw [gf,ex];exact hne,?_⟩
  intro y hy ev
  rw [gf] at ev
  have h₁ := ho _ (lift_nil ha hM hy) ev
  have h₂ := lift_action ha hN (xi a k) h₁
  rw [vecMul_vecMul,e,vecMul_one] at h₂
  exact h₂
end LiuOpen.Geo
end

section
namespace LiuOpen.Geo
open Matrix MvPolynomial ECO LiuOpen.Flag
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
variable {I : Type} {x : Slot r n → k} {L : (I → k) →ₗ[k] (Slot r n → k)}
theorem travel (ha : Good p a) (h : Laws a p k c) {M : MatA a k} (hm : Simple a p M)
    (hi : Function.Injective L) (hs : Set.range L ⊆ tang (nil a p k) x) :
    Function.Injective ((row M).comp L) ∧
    Set.range ((row M).comp L) ⊆ tang (nil a p k) (x ᵥ* M) ∧
    (Set.range L=tang (nil a p k) x ↔ Set.range ((row M).comp L)=tang (nil a p k) (x ᵥ* M)) := by
  obtain ⟨A,hA,e,f⟩ := Simple.inv h hm
  have pull (v : Slot r n → k) (hv : v ∈ tang (nil a p k) (x ᵥ* M)) :
      v ᵥ* A ∈ tang (nil a p k) x := by
    have eh := push A (fun _ hx => lift_nil ha hA hx) hv
    rw [vecMul_vecMul,e,vecMul_one] at eh
    exact eh
  have H : Set.range ((row M).comp L) ⊆ tang (nil a p k) (x ᵥ* M) := by
    rintro _ ⟨z,rfl⟩
    exact push M (fun _ hy => lift_nil ha hm hy) (hs ⟨z,rfl⟩)
  refine ⟨?_,H,?_,?_⟩
  · intro v w he
    change L v ᵥ* M=L w ᵥ* M at he
    have eh := congrArg (fun y => y ᵥ* A) he
    rw [vecMul_vecMul,vecMul_vecMul,e,vecMul_one,vecMul_one] at eh
    exact hi eh
  · intro he
    apply Set.Subset.antisymm H
    intro v hv
    obtain ⟨z,hz⟩ := he.symm ▸ pull v hv
    exact ⟨z,by change L z ᵥ* M=v;rw [hz,vecMul_vecMul,f,vecMul_one]⟩
  · intro he
    apply Set.Subset.antisymm hs
    intro v hv
    have eh := push M (fun _ hx => lift_nil ha hm hx) hv
    rw [←he] at eh
    obtain ⟨z,hz⟩ := eh
    change L z ᵥ* M=v ᵥ* M at hz
    exact ⟨z,by simpa only [vecMul_vecMul,e,vecMul_one] using congrArg (fun y => y ᵥ* A) hz⟩
end LiuOpen.Geo
end

section
namespace LiuOpen
open ECO MvPolynomial
variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r}
noncomputable def join (F : Slot r n → MvPolynomial (Fin n) k) :
    ((Fin n ⊕ Fin n) → k) →ₗ[k] (Slot r n → k) where
  toFun x := extend r (x ∘ Sum.inl) + jac F 0 (x ∘ Sum.inr)
  map_add' x y := by
    change extend _ ((x+y) ∘ Sum.inl) + jac F 0 ((x ∘ Sum.inr)+(y ∘ Sum.inr)) = _
    rw [map_add,add_add_add_comm]
    funext j
    rcases j with _|⟨_|_,i⟩ <;> simp [extend]
  map_smul' b x := by
    change extend _ ((b • x) ∘ Sum.inl) + jac F 0 (b • (x ∘ Sum.inr)) = _
    rw [map_smul]
    funext j
    rcases j with _|⟨_|_,i⟩ <;> simp [extend,mul_add]
theorem inSum [Infinite k] (ha : Good p a) (F : Slot r n → MvPolynomial (Fin n) k)
    (hz : run F 0=0) (h : ∀ x,xi a k + run F x ∈ nil a p k) :
    Set.range (join F) ⊆ tang (nil a p k) (xi a k) := by
  rintro _ ⟨x,rfl⟩ f hf
  have h₁ := inTang ha (x ∘ Sum.inl) f hf
  have h₂ := tangPlus (xi a k) hz h (x ∘ Sum.inr) f hf
  simp only [join,LinearMap.coe_mk,AddHom.coe_mk,du,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
  rw [h₁,h₂,add_zero]
variable [Infinite k]
variable {F : Slot r n → MvPolynomial (Fin n) k} {w : Fin n → ℕ}
theorem inject (ha : Good p a) (hw : ∀ i,0<w i)
    (h : ∀ s x,run F (mult w s x)=mult (ow a) s (run F x))
    (hi : Function.Injective (jac F 0)) : Function.Injective (join F) := by
  intro x y e
  change extend _ (x ∘ Sum.inl)+jac F 0 (x ∘ Sum.inr) =
    extend _ (y ∘ Sum.inl)+jac F 0 (y ∘ Sum.inr) at e
  have hl : x ∘ Sum.inl=y ∘ Sum.inl := by
    funext i
    have he := congrFun e (Sum.inr (true,i))
    have ho : ow a (Sum.inr (true,i))=0 := by
      rw [ow,root_pos]
      have hp := ht_pos ha i
      omega
    simp only [Pi.add_apply,off F w _ h hw _ _ ho,add_zero] at he
    exact he
  rw [hl] at e
  have hm := hi (add_left_cancel e)
  funext j
  cases j with
  | inl i => exact congrFun hl i
  | inr i => exact congrFun hm i
theorem eqvt (ha : Good p a) (hw : ∀ i,0<w i)
    (h : ∀ s x,run F (mult w s x)=mult (ow a) s (run F x))
    (s : kˣ) (x : (Fin n ⊕ Fin n) → k) (j : Slot r n) :
    join F (fun i => (s:k) ^ (Sum.elim (fun m => 1 - ht (a m)) (fun m => (w m : ℤ)) i) * x i) j =
      (s:k) ^ (1-ht (root a j)) * join F x j := by
  let y : (Fin n ⊕ Fin n) → k := fun i =>
    (s:k) ^ (Sum.elim (fun m => 1 - ht (a m)) (fun m => (w m : ℤ)) i) * x i
  have he : y ∘ Sum.inr=mult w (s:k) (x ∘ Sum.inr) := by funext i;simp [y,mult]
  change extend r (y ∘ Sum.inl) j+jac F 0 (y ∘ Sum.inr) j=
    _ * (extend r (x ∘ Sum.inl) j+jac F 0 (x ∘ Sum.inr) j)
  rw [he,mul_add]
  congr 1
  · rcases j with _|⟨_|_,i⟩ <;> simp [extend,y,root_pos]
  · by_cases h0 : 0 ≤ 1-ht (root a j)
    · rw [jacScale _ _ _ h,mult,←zpow_natCast,ow,Int.toNat_of_nonneg h0]
    · have hz : ow a j=0 := by unfold ow;omega
      rw [off F w _ h hw _ _ hz,off F w _ h hw _ _ hz,mul_zero]
end LiuOpen
end

section
namespace LiuOpen
open ECO MvPolynomial
open scoped Classical
variable {k : Type} [Field k] [IsAlgClosed k] {r n p : ℕ} {a : Fin n → Vec r}
def deg (a : Fin n → Vec r) (p : ℕ) (q : Fin n) : Fin n ⊕ Fin n → ℤ :=
  Sum.elim (fun i => 1-ht (a i)) (fun i => if i=q then ((p*(p+1) : ℕ) : ℤ) else ht (a i))
def lower (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] :=
  ∃ (q : Fin n) (L : ((Fin n ⊕ Fin n) → k) →ₗ[k] (Slot r n → k)),
    ht (a q)=((p+1:ℕ):ℤ) ∧ Function.Injective L ∧ Set.range L ⊆ tang (nil a p k) (xi a k) ∧
    ∀ (s : kˣ) (x : (Fin n ⊕ Fin n) → k) (j : Slot r n),
      L (fun i => (s:k)^deg a p q i * x i) j = (s:k)^(1-ht (root a j))*L x j
theorem fromPositive (ha : Good p a) (hp : 0<p) (q : Fin n)
    (C D : Fin n → MvPolynomial (Fin n) k) (F : Slot r n → MvPolynomial (Fin n) k)
    (G : Fin n → MvPolynomial (Slot r n) k) (hq : wt a q=p+1)
    (hc : ∀ x,run C (run D x)=x) (hf : ∀ x,run G (run F x)=x)
    (h : ∀ x,phi a p x=run F (fun i => if i=q then (run C x i)^p else run C x i))
    (hs : ∀ s x,run F (mult (fun i => if i=q then p*(p+1) else wt a i) s x)=
      mult (ow a) s (run F x)) : lower a p k := by
  let w := fun i => if i=q then p*(p+1) else wt a i
  have hw (i) : 0 < w i := by
    unfold w
    split
    · exact Nat.mul_pos hp (Nat.succ_pos _)
    · exact wt_pos ha _
  have surj (x : Fin n → k) : ∃ y : Fin n → k,phi a p y=run F x := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x q) hp
    let b := fun i => if i=q then z else x i
    refine ⟨run D b,?_⟩
    rw [h,hc]
    apply congrArg (run F)
    funext i
    by_cases hi : i=q <;> simp [b,hi,hz]
  have hz : run F 0=0 := by
    apply vanishZero F w _ hs hw
    refine ⟨_,(h 0).symm.trans ?_⟩
    have he (i : Fin n) : ECO.step a p i (0:k) = 1 := mat_zero a p (a i)
    have e : word a p (0 : Fin n → k)=1 := by
      unfold word
      simp [he,List.ofFn_eq_map]
    funext j
    simp [phi,e,Matrix.one_apply]
  have hx (x : Fin n → k) : xi a k + run F x ∈ nil a p k := by
    obtain ⟨y,hy⟩ := surj x
    rw [←hy]
    exact positive _ _ _
  refine ⟨q,join F,?_,inject ha hw hs (inj F G hf 0),inSum ha F hz hx,?_⟩
  · rw [ht_wt ha,hq]
  · have he : deg a p q=Sum.elim (fun i => 1-ht (a i)) (fun i => (w i : ℤ)) := by
      funext j
      cases j with
      | inl => rfl
      | inr i => by_cases hi : i=q <;> simp [w,deg,hi,ht_wt ha]
    rw [he]
    exact eqvt ha hw hs
end LiuOpen
end

section
namespace LiuOpen
open ECO MvPolynomial
variable {k : Type} [Field k] [Infinite k] {n r p : ℕ} {a : Fin n → Vec r}
theorem orbit_dense (ha : Good p a)
    (horb : ∀ y : Fin n → k,(∀ j,wt a j=1 → y j≠0) →
        extend r y ∈ Set.range (action (step a p) (xi a k))) :
    vanishingIdeal k (Set.range (action (step a p) (xi a k))) =
      vanishingIdeal k (nil a p k) := by
  ext f
  rw [mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  refine ⟨?_,fun h _ hx => h _ (incl a p k hx)⟩
  rintro h _ ⟨b,hb,g,rfl⟩
  dsimp only at hb
  let M := (g.map (step a p)).prod
  let P : Slot r n → MvPolynomial (Fin n) k :=
    fun j => ∑ l,(match l with | .inr (true,i) => X i | _ => 0) * C (M l j)
  have he (x : Fin n → k) : eval x (aeval P f) = eval (action (step a p) (extend r x) g) f := by
    rw [subst]
    have eq : run P x=action (step a p) (extend r x) g := by
      funext j
      simp only [run,P,map_sum,map_mul,eval_C,action,M]
      apply Finset.sum_congr rfl
      intro l _
      rcases l with _|⟨_|_,_⟩ <;> simp [extend]
    rw [eq]
  have hz : (∏ i : Fin n,X i) * aeval P f = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_prod,map_zero]
    by_cases hz : ∀ i,z i≠0
    · obtain ⟨l,hl⟩ := horb z (fun i _ => hz i)
      rw [show eval z (aeval P f)=_ from he z,←hl,←action_append]
      exact mul_eq_zero_of_right _ (h _ ⟨l++g,rfl⟩)
    · push Not at hz
      obtain ⟨i,hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),zero_mul]
  have hf := (mul_eq_zero.mp hz).resolve_left (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i))
  let x : Fin n → k := fun j => b (pos r j)
  have hx : extend r x=b := by
    funext j
    rcases j with j|⟨_|_,j⟩
    · exact (hb _ (by rw [root_cart,ht_zero])).symm
    · exact (hb _ (by rw [root_neg,ht_neg]; exact neg_nonpos.mpr (ht_pos ha j).le)).symm
    · rfl
  change eval (action (step a p) b g) f = 0
  rw [←hx,←he,hf,map_zero]
end LiuOpen
end

section
namespace LiuOpen.Geo
open Matrix MvPolynomial ECO LiuOpen.Flag
open scoped Classical
variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k] {c : Fin r → Vec r → ℤ}
def result (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k] :=
  cl (nil a p k)=nil a p k ∧ (vanishingIdeal k (nil a p k)).IsPrime ∧
  ringKrullDim (Alg (nil a p k))=↑(2*n) ∧ orbit a p k ⊆ nil a p k ∧
  (∀ x ∈ orbit a p k,∃ f : MvPolynomial (Slot r n) k,eval x f≠0 ∧
    ∀ y ∈ nil a p k,eval y f≠0 → y ∈ orbit a p k) ∧
  (∀ x ∈ orbit a p k,∃ L : ((Fin n ⊕ Fin n) → k) →ₗ[k] (Slot r n → k),
    Function.Injective L ∧ Set.range L=tang (nil a p k) x) ∧
  ∃ (q : Fin n) (L : ((Fin n ⊕ Fin n) → k) →ₗ[k] (Slot r n → k)),
    ht (a q)=((p+1:ℕ):ℤ) ∧ Function.Injective L ∧ Set.range L=tang (nil a p k) (xi a k) ∧
    ∀ (s : kˣ) (x : (Fin n ⊕ Fin n) → k) (j : Slot r n),
      L (fun i => (s:k)^deg a p q i * x i) j = (s:k)^(1-ht (root a j))*L x j
set_option maxHeartbeats 1400000 in
theorem finish [IsAlgClosed k] [Fact p.Prime] [CharP k p] (ha : Good p a)
    (h : Laws a p k c) (hg : generates a p k)
    (hall : ∀ y : Fin n → k,(∀ j,wt a j=1 → y j≠0) → extend r y ∈ orbit a p k)
    (hcl : cl (nil a p k)=nil a p k ∧ param (orbit a p k) (nil a p k) (2*n))
    (hl : LiuOpen.lower a p k) : result a p k := by
  have hp : (vanishingIdeal k (nil a p k)).IsPrime := prime_cone a p _
  have he : vanishingIdeal k (orbit a p k)=vanishingIdeal k (nil a p k) := orbit_dense ha hall
  have hn : (nil a p k).Nonempty := ⟨_,incl a p k (start a p)⟩
  obtain ⟨q,L,hq,hi,hs,hw⟩ := hl
  obtain ⟨x,hx,hgen⟩ := generic p hn hp he
  obtain ⟨M,hM,e⟩ := trans h hg (start a p) hx
  obtain ⟨h₁,h₂,h₃⟩ := travel ha h hM hi hs
  rw [e] at h₂ h₃
  have hc : Fintype.card (Fin n ⊕ Fin n) = 2*n := by simp [two_mul]
  obtain ⟨hd,hL⟩ := dimension hn hp (hc.symm ▸ hcl.2) hgen _ h₁ h₂
  rw [hc] at hd
  have hfull := h₃.mpr hL
  refine ⟨hcl.1,hp,hd,incl a p k,opened ha h hg hcl.2 he,?_,q,L,hq,hi,hfull,hw⟩
  intro y hy
  obtain ⟨U,hU,eu⟩ := trans h hg (start a p) hy
  obtain ⟨inj,_,eq⟩ := travel ha h hU hi hs
  exact ⟨_,inj,eu ▸ eq.mp hfull⟩
end LiuOpen.Geo
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
abbrev S := Slot 8 120
abbrev R := Vec 8
variable {k : Type} [Field k] {a : Fin 120 → R}
noncomputable def rv (a : Fin 120 → R) (k : Type) [Field k] (u : R) (l : S) :=
  if root a l=u then (1:k) else 0
noncomputable def H (q : Fin 8) : S → k := Pi.single (Sum.inl q) 1
theorem col_of (ha : Good 5 a) (j : Bool × Fin 120) :
    rv a k (root a (.inr j)) = Pi.single (Sum.inr j) 1 := by
  funext l
  have he : root a l = root a (.inr j) ↔ l = .inr j :=
    ⟨fun e => root_unique ha e (rt_ne_zero (root_eight ha j)),fun h => h ▸ rfl⟩
  simp [rv,he,Pi.single_apply]
theorem slot (ha : Good 5 a) {v : R} (hv : Rt v) :
    ∃ j : Bool × Fin 120,root a (.inr j)=v := by
  rcases (isRoot_eight ha _).mpr hv with ⟨i,h⟩|⟨i,h⟩
  · exact ⟨(true,i),h⟩
  · exact ⟨(false,i),by rw [root_neg,h,neg_neg]⟩
theorem ordinary (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (he : v ≠ -u) (t : k) :
    (mat a 5 u t).mulVec (rv a k v) =
      rv a k v+(sign k u v*t) • rv a k (v+u) := by
  obtain ⟨j,rfl⟩ := slot ha hv
  rw [col_of ha,Matrix.mulVec_single_one,←col_of ha]
  funext l
  have eq : (if l=.inr j then (1:k) else 0)=rv a k (root a (.inr j)) l := by
    rw [col_of ha,Pi.single_apply]
  change mat a 5 u t l (.inr j)=_
  simp only [mat,Matrix.of_apply,ite_eq_right he,Pi.add_apply,Pi.smul_apply,eq]
  congr 1
  rw [Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [one_smul,pow_one]
    by_cases h : root a l=root a (.inr j)+u
    · have ht : Rt (root a (.inr j)+u) := by
        cases l with
        | inr l => rw [←h];exact root_eight ha _
        | inl l => exact False.elim ((no_zero_eight hu hv he (d:=1) (by decide))
            (by rw [one_smul,←h];rfl))
      erw [string_eight ha hu hv ht,B_eight]
      simp [rv,h,sign]
    · simp [rv,h]
  · intro d hd hn
    have := (Finset.mem_Icc.mp hd).1
    apply ite_eq_right
    intro h
    cases l with
    | inl q => exact no_zero_eight hu hv he (d:=d) this h.symm
    | inr l => exact no_higher_eight hu hv he (d:=d) (by omega) (h ▸ root_eight ha l)
theorem rv_zero (ha : Good 5 a) {u : R} (hu : ¬Rt u) (hn : u ≠ 0) : rv a k u=0 := by
  funext j
  apply ite_eq_right
  intro h
  cases j with
  | inl q => exact hn h.symm
  | inr j => exact hu (h ▸ root_eight ha j)
theorem fixed (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (he : v ≠ -u)
    (h : ip v u ≠ -1) (t : k) : (mat a 5 u t).mulVec (rv a k v)=rv a k v := by
  rw [ordinary ha hu hv he,rv_zero ha (fun e => h ((rt_add_iff hv hu).mp e))
    (by simpa using no_zero_eight hu hv he (d:=1) (by decide)),smul_zero,add_zero]
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
theorem cart (a : Fin 120 → R) (u : R) (i : Fin 8) (t : k) :
    (mat a 5 u t).mulVec (H i) =
      H i - ((ip u (ECO.e i):k)*t) • rv a k u := by
  rw [H,Matrix.mulVec_single_one]
  funext l
  change mat a 5 u t l (.inl i)=_
  simp only [mat,Matrix.of_apply,Pi.sub_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,
    rv,len_eight,B_eight,Int.ediv_one,ip]
  by_cases h : root a l=u <;> simp [h,sub_eq_add_neg] <;> ring
theorem opposite (ha : Good 5 a) {u : R} (hu : Rt u) (t : k) (l : S) :
    (mat a 5 u t).mulVec (rv a k (-u)) l =
      rv a k (-u) l + match l with
      | .inl j => -(u j:k)*t
      | .inr _ => t^2 * rv a k u l := by
  obtain ⟨j,h⟩ := slot ha (rt_neg hu)
  have he : rv a k (-u) = Pi.single (Sum.inr j) 1 := h ▸ col_of ha j
  rw [he,Matrix.mulVec_single_one]
  change mat a 5 u t l (.inr j)=_
  cases l with
  | inl b =>
    simp [mat,h,len_eight,B_eight,show D u u=1 from hu]
  | inr b =>
    simp [mat,h,Pi.single_apply,rv]
theorem opp_plus (ha : Good 5 a) (i : Fin 8) (t : k) :
    (mat a 5 (ECO.e i) t).mulVec (rv a k (-ECO.e i)) =
      rv a k (-ECO.e i) - t • H i + t^2 • rv a k (ECO.e i) := by
  have hr : Rt (ECO.e i) := rt_e i
  funext l
  rw [opposite ha hr]
  cases l with
  | inl j =>
    have hn := rt_ne_zero hr
    simp [hn,H,ECO.e,rv,root_cart,Pi.single_apply,eq_comm,sub_eq_add_neg]
  | inr j => simp [H]
theorem opp_minus (ha : Good 5 a) (i : Fin 8) (t : k) :
    (mat a 5 (-ECO.e i) t).mulVec (rv a k (ECO.e i)) =
      rv a k (ECO.e i) + t • H i + t^2 • rv a k (-ECO.e i) := by
  have hr : Rt (ECO.e i) := rt_e i
  funext l
  have he := opposite ha (rt_neg hr) t l
  rw [neg_neg] at he
  rw [he]
  cases l with
  | inl j =>
    have hn := rt_ne_zero hr
    simp [hn,H,ECO.e,rv,root_cart,Pi.single_apply,eq_comm]
  | inr j => simp [H]
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
noncomputable def tor (a : Fin 120 → R) (u : R) (d : k) : Matrix S S k :=
  diagonal (fun j => d ^ ip (root a j) u)
theorem tor_r (a : Fin 120 → R) (u v : R) (d : k) :
    (tor a u d).mulVec (rv a k v) = (d ^ ip v u) • rv a k v := by
  funext j
  by_cases h : root a j=v <;> simp [tor,mulVec_diagonal,rv,h]
theorem tor_h (a : Fin 120 → R) (u : R) (d : k) (i : Fin 8) :
    (tor a u d).mulVec (H i)=H i := by
  funext j
  by_cases h : j=Sum.inl i
  · subst j
    simp [tor,mulVec_diagonal,root_cart,ip_zero_left]
  · simp [tor,mulVec_diagonal,H,Pi.single_apply,h]
theorem fixed_self (ha : Good 5 a) {u : R} (hu : Rt u) (t : k) :
    (mat a 5 u t).mulVec (rv a k u)=rv a k u := by
  apply fixed ha hu hu _ _ t
  · intro he
    have eq := congrArg (ip u) he
    rw [ip_neg_right,ip_self hu] at eq
    omega
  · rw [ip_self hu]; decide
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
noncomputable def W (a : Fin 120 → R) (u : R) (x : k) :=
  mat a 5 u x * mat a 5 (-u) x⁻¹ * mat a 5 u x
set_option maxHeartbeats 1200000 in
theorem triple (ha : Good 5 a) (i : Fin 8) {x : k} (hx : x≠0) :
    (W a (ECO.e i) x).mulVec (rv a k (ECO.e i)) = (x⁻¹)^2 • rv a k (-ECO.e i) ∧
    (W a (ECO.e i) x).mulVec (rv a k (-ECO.e i)) = x^2 • rv a k (ECO.e i) ∧
    ∀ j : Fin 8,(W a (ECO.e i) x).mulVec (H j) = H j - (ip (ECO.e i) (ECO.e j) : k) • H i := by
  have h : Rt (ECO.e i) := rt_e i
  refine ⟨?_,?_,fun j => ?_⟩ <;>
    simp only [W,← mulVec_mulVec,mulVec_add,mulVec_sub,mulVec_smul,
      fixed_self ha h,fixed_self ha (rt_neg h),opp_minus ha,opp_plus ha,cart,ip_neg_left,ip_self h] <;>
    funext l <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_neg,
      Int.cast_ofNat] <;> field_simp <;> ring
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
set_option maxHeartbeats 1200000 in
theorem pair (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (h : ip v u = -1)
    {x : k} (hx : x≠0) :
    (W a u x).mulVec (rv a k v)=(sign k u v*x) • rv a k (v+u) ∧
    (W a u x).mulVec (rv a k (v+u))=(-(sign k u v)*x⁻¹) • rv a k v := by
  have hh := (rt_add_iff hv hu).mpr h
  have h₁ : ip (v+u) u=1 := by rw [ip_add_left,h,ip_self hu];decide
  have neq : ∀ w : R,ip w u = -1 ∨ ip w u = 1 → w ≠ -u ∧ w ≠ - -u := by
    intro w hw
    constructor <;> intro e <;> rw [e] at hw <;> simp [ip_neg_left,ip_self hu] at hw
  obtain ⟨ne₁,ne₂⟩ := neq v (.inl h)
  obtain ⟨ne₃,ne₄⟩ := neq (v+u) (.inr h₁)
  have em := fun (y : k) => ordinary ha (rt_neg hu) hh ne₄ y
  simp only [sign_neg_left,sign_add_right,sign_self k hu,mul_neg_one,add_neg_cancel_right] at em
  have ef := fixed (k:=k) ha (rt_neg hu) hv ne₂ (by rw [ip_neg_right,h];decide)
  have eg := fixed (k:=k) ha hu hh ne₃ (by rw [h₁];decide)
  have ee : sign k u v=1 ∨ sign k u v= -1 := by unfold sign;split <;> simp
  constructor <;> simp only [W,← mulVec_mulVec,mulVec_add,mulVec_smul,ef,eg,em,
    ordinary ha hu hv ne₁] <;> funext l <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    rcases ee with ee|ee <;> rw [ee] <;> field_simp <;> ring
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
set_option maxHeartbeats 1200000 in
theorem tor_pair (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (h : ip v u = -1)
    {x : k} (hx : x≠0) :
    ∀ w : R, w=v ∨ w=v+u →
      (W a u x * W a u (-1)).mulVec (rv a k w)=(tor a u x).mulVec (rv a k w) := by
  obtain ⟨e,f⟩ := pair ha hu hv h hx
  obtain ⟨g,l⟩ := pair ha hu hv h (neg_ne_zero.mpr (one_ne_zero (α:=k)))
  rintro w (h₀|h₀) <;> subst w <;> rw [←mulVec_mulVec,tor_r] <;>
    simp only [g,l,mulVec_smul,e,f,ip_add_left,h,ip_self hu,smul_smul] <;>
    have hs : sign k u v = 1 ∨ sign k u v = -1 := by unfold sign; split <;> simp
  all_goals rcases hs with hs|hs <;> rw [hs] <;> norm_num
set_option maxHeartbeats 1600000 in
theorem tor_eq (ha : Good 5 a) (i : Fin 8) {x : k} (hx : x≠0) :
    W a (ECO.e i) x * W a (ECO.e i) (-1) = tor a (ECO.e i) x := by
  have hu : Rt (ECO.e i) := rt_e i
  obtain ⟨e,f,g⟩ := triple ha i hx
  obtain ⟨e',f',g'⟩ := triple ha i (neg_ne_zero.mpr (one_ne_zero (α:=k)))
  ext l j
  change (W a (ECO.e i) x * W a (ECO.e i) (-1)).col j l = (tor a (ECO.e i) x).col j l
  rw [← mulVec_single_one,← mulVec_single_one]
  apply congrFun
  cases j with
  | inl j =>
    change _ *ᵥ H j = _ *ᵥ H j
    rw [tor_h,←mulVec_mulVec,g',mulVec_sub,mulVec_smul,g,g,ip_self hu]
    funext l
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_ofNat]
    ring
  | inr j =>
    rw [← col_of ha]
    generalize hv : root a (.inr j)=v
    have hr : Rt v := hv ▸ root_eight ha j
    by_cases h : v=ECO.e i
    · rw [h,tor_r,ip_self hu,←mulVec_mulVec,e',mulVec_smul,f]
      norm_num
    by_cases h' : v= -ECO.e i
    · rw [h',tor_r,ip_neg_left,ip_self hu,←mulVec_mulVec,f',mulVec_smul,e]
      norm_num [inv_pow]
    have hb := ip_bound hu hr h h'
    rw [ip_comm] at hb
    have hc : ip v (ECO.e i) = -1 ∨ ip v (ECO.e i)=0 ∨ ip v (ECO.e i)=1 := by omega
    rcases hc with hc|hc|hc
    · exact tor_pair ha hu hr hc hx v (.inl rfl)
    · have hp := fixed (k:=k) ha hu hr h' (by rw [hc];decide)
      have hm := fixed (k:=k) ha (rt_neg hu) hr (by simpa using h) (by rw [ip_neg_right,hc];decide)
      simp only [tor_r,W,←mulVec_mulVec,hp,hm,hc,zpow_zero,one_smul]
    · have hr' : Rt (v+ -ECO.e i) := (rt_add_iff hr (rt_neg hu)).mpr (by rw [ip_neg_right,hc])
      exact tor_pair ha hu hr' (by rw [ip_add_left,ip_neg_left,ip_self hu,hc];decide)
        hx v (.inr (by simp))
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
theorem root_inter (ha : Good 5 a) {u : R} (hu : Rt u) :
    eightBridge ha k (rv a k u) = EIC.rv k u := by
  obtain ⟨j,rfl⟩ := slot ha hu
  rw [col_of ha,eightBridge_root]
def cv (u : R) : S → k := Sum.elim (fun i => (u i:k)) (fun _ => 0)
theorem cv_inter (ha : Good 5 a) (u : R) :
    eightBridge ha k (cv u) = cor k u := by
  refine space_ext (fun i => rfl) ?_
  intro b hb
  obtain ⟨t,rfl⟩ := slot ha hb
  rw [eightBridge_coord]
  simp [cor,cv]
theorem dual (ha : Good 5 a) {u : R} (hu : Rt u) (t : k) :
    (mat a 5 u t).mulVec (rv a k (-u)) = rv a k (-u) - t • cv u + t^2 • rv a k u := by
  funext l
  rw [opposite ha hu]
  cases l with
  | inl i =>
    have e : rv a k u (.inl i)=0 := ite_eq_right (rt_ne_zero hu).symm
    simp [e,cv,sub_eq_add_neg,mul_comm]
  | inr j => simp [cv]
theorem on_root (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (t : k) :
    eightBridge ha k ((mat a 5 u t).mulVec (rv a k v)) =
      EIC.x u t (eightBridge ha k (rv a k v)) := by
  rw [root_inter ha hv,x_apply,rootOp_rv k hu hv,coord_rv k _ (rt_neg hu)]
  by_cases h : v= -u
  · subst v
    rw [dual ha hu,map_add,map_sub,map_smul,map_smul,root_inter ha hu,root_inter ha (rt_neg hu),
      cv_inter,ite_eq_left rfl,ite_eq_left rfl,one_smul,smul_neg,sub_eq_add_neg]
  rw [ordinary ha hu hv h,map_add,map_smul,root_inter ha hv,ite_eq_right h,
    ite_eq_right (Ne.symm h),zero_smul,smul_zero,add_zero]
  by_cases hm : Rt (u+v)
  · rw [ite_eq_left hm,add_comm v u,root_inter ha hm,smul_smul,mul_comm t]
  · rw [ite_eq_right hm,add_comm v u,rv_zero ha hm (by intro e;exact h (eq_neg_of_add_eq_zero_right e)),
      map_zero,smul_zero,smul_zero]
theorem inter (ha : Good 5 a) {u : R} (hu : Rt u) (t : k) (v : S → k) :
    eightBridge ha k ((mat a 5 u t).mulVec v) = EIC.x u t (eightBridge ha k v) := by
  have he : (eightBridge ha k).comp (mat a 5 u t).mulVecLin =
      (EIC.x u t).comp (eightBridge ha k) := by
    apply (Pi.basisFun k S).ext
    intro j
    rw [Pi.basisFun_apply,LinearMap.comp_apply,mulVecLin_apply,LinearMap.comp_apply]
    cases j with
    | inr j =>
      rw [←col_of ha]
      exact on_root ha hu (root_eight ha j) t
    | inl i =>
      rw [eightBridge_cart]
      change eightBridge ha k ((mat a 5 u t).mulVec (H i))=_
      rw [LiuOpen.E8.cart,map_sub,map_smul,root_inter ha hu,H,eightBridge_cart,x_apply,rootOp_cor]
      simp [cor,smul_smul,mul_comm,sub_eq_add_neg]
      rfl
  exact LinearMap.congr_fun he v
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
theorem mat_ext {A B : Matrix S S k} (h : ∀ v,A.mulVec v=B.mulVec v) : A=B := by
  ext i j
  have e := h (Pi.single j 1)
  rw [mulVec_single_one,mulVec_single_one] at e
  exact congrFun e i
theorem add (ha : Good 5 a) {u : R} (hu : Rt u) (s t : k) :
    mat a 5 u s*mat a 5 u t=mat a 5 u (s+t) := by
  apply mat_ext
  intro v
  apply eightBridge_injective ha k
  rw [←mulVec_mulVec,inter ha hu,inter ha hu,inter ha hu,←x_add u hu]
  rfl
theorem acts (A : Op k) {u v : R} (hu : Rt u) (hv : Rt v) (c t : k)
    (he : A * rootOp k u=c • rootOp k v * A) (h2 : (2:k)≠0) :
    A*EIC.x u t = EIC.x v (c*t)*A := by
  have hq : A*quad k u=c^2 • (quad k v * A) := by
    apply smul_right_injective _ h2
    dsimp only
    rw [←mul_smul_comm (2:k) A,←rootOp_sq k hu,←mul_assoc,he,mul_assoc,he,
      ←mul_assoc,smul_mul_smul_comm,rootOp_sq k hv,pow_two]
    simp only [smul_mul_assoc,smul_smul]
    ring_nf
  simp only [EIC.x,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,he,hq,smul_mul_assoc,
    smul_smul,mul_pow]
  rw [mul_comm t c,mul_comm (t^2)]
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
def auto (ha : Good 5 a) (A : Matrix S S k) :=
  ∃ F : Op k,(∀ v,eightBridge ha k (A.mulVec v)=F (eightBridge ha k v)) ∧
    ∀ v,F * ad v=ad (F v) * F
theorem auto.mul {ha : Good 5 a} {A B : Matrix S S k} (h : auto ha A) (l : auto ha B) :
    auto ha (A*B) := by
  obtain ⟨F,f,r⟩ := h
  obtain ⟨G,g,s⟩ := l
  refine ⟨F*G,fun v => ?_,fun v => ?_⟩
  · rw [←mulVec_mulVec,f,g];rfl
  · rw [mul_assoc,s,←mul_assoc,r,mul_assoc];rfl
variable [CharP k 5]
theorem two : (2:k)≠0 := by
  have h : ¬ 5 ∣ 2 := by decide
  simpa using mt (CharP.cast_eq_zero_iff k 5 2).mp h
theorem mat_auto (ha : Good 5 a) {u : R} (hu : Rt u) (t : k) :
    auto ha (mat a 5 u t) :=
  ⟨_,inter ha hu t,x_ad_of_unit (isUnit_iff_ne_zero.mpr two) hu t⟩
theorem conj (ha : Good 5 a) {A : Matrix S S k} (h : auto ha A)
    {u v : R} (hu : Rt u) (hv : Rt v) {c : k}
    (e : A.mulVec (rv a k u)=c • rv a k v) (t : k) :
    A * mat a 5 u t = mat a 5 v (c*t)*A := by
  obtain ⟨F,f,r⟩ := h
  have g := r (EIC.rv k u)
  have e' := f (rv a k u)
  rw [e,map_smul,root_inter ha hv,root_inter ha hu] at e'
  rw [←e',ad_smul,ad_rv k hu,ad_rv k hv] at g
  apply mat_ext
  intro z
  apply eightBridge_injective ha k
  rw [←mulVec_mulVec,←mulVec_mulVec,f,inter ha hu,inter ha hv,f]
  exact LinearMap.congr_fun (acts F hu hv c t g two) _
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO Matrix EIC
open scoped Classical
variable {k : Type} [Field k] {a : Fin 120 → R}
theorem pair_refl (ha : Good 5 a) {u v : R} (hu : Rt u) (hv : Rt v) (h : ip v u = -1) :
    ∀ w : R,w=v ∨ w=v+u → ∃ c : k,c≠0 ∧
      (W a u (1:k)).mulVec (rv a k w)=c • rv a k (EIC.refl u w) := by
  obtain ⟨e,f⟩ := pair ha hu hv h (one_ne_zero (α:=k))
  rintro w (hw|hw) <;> subst w
  · refine ⟨_,mul_ne_zero (sign_ne_zero k u v) one_ne_zero,?_⟩
    simpa [EIC.refl,ip_comm u v,h] using e
  · refine ⟨_,mul_ne_zero (neg_ne_zero.mpr (sign_ne_zero k u v)) (inv_ne_zero one_ne_zero),?_⟩
    simpa [EIC.refl,ip_add_right,ip_comm u v,h,ip_self hu] using f
set_option maxHeartbeats 900000 in
theorem reflect (ha : Good 5 a) (i : Fin 8) {v : R} (hv : Rt v) :
    ∃ c : k,c≠0 ∧ (W a (ECO.e i) (1:k)).mulVec (rv a k v)=c • rv a k (EIC.refl (ECO.e i) v) := by
  have hu : Rt (ECO.e i) := rt_e i
  obtain ⟨e,f,g⟩ := triple ha i (one_ne_zero (α:=k))
  by_cases h : v=ECO.e i
  · subst v
    refine ⟨1,one_ne_zero,?_⟩
    simpa [EIC.refl,ip_self hu,two_smul] using e
  by_cases h' : v= -ECO.e i
  · subst v
    refine ⟨1,one_ne_zero,?_⟩
    simpa [EIC.refl,ip_neg_right,ip_self hu,two_smul] using f
  have hb := ip_bound hu hv h h'
  rw [ip_comm] at hb
  have hc : ip v (ECO.e i) = -1 ∨ ip v (ECO.e i)=0 ∨ ip v (ECO.e i)=1 := by omega
  rcases hc with hc|hc|hc
  · exact pair_refl ha hu hv hc v (.inl rfl)
  · have hp := fixed (k:=k) ha hu hv h' (by rw [hc];decide)
    have hm := fixed (k:=k) ha (rt_neg hu) hv (by simpa using h) (by rw [ip_neg_right,hc];decide)
    exact ⟨1,one_ne_zero,by simp [EIC.refl,ip_comm (ECO.e i) v,hc,W,←mulVec_mulVec,hp,hm]⟩
  · have hr' : Rt (v+ -ECO.e i) := (rt_add_iff hv (rt_neg hu)).mpr (by rw [ip_neg_right,hc])
    exact pair_refl ha hu hr' (by rw [ip_add_left,ip_neg_left,ip_self hu,hc];decide)
      v (.inr (by simp))
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open Matrix ECO EIC LiuOpen.Flag
variable {k : Type} [Field k] [CharP k 5] {a : Fin 120 → R}
def charge (i : Fin 8) (v : R) := ip v (ECO.e i)
set_option maxHeartbeats 2500000 in
theorem cross : ∀ i j : Fin 8,i≠j → -ip (ECO.e j) (ECO.e i)≠ -1 := by decide +kernel
theorem W_auto (ha : Good 5 a) (i : Fin 8) (t : k) :
    auto ha (rep a 5 i t) :=
  ((mat_auto ha (rt_e i) t).mul (mat_auto ha (rt_neg (rt_e i)) t⁻¹)).mul (mat_auto ha (rt_e i) t)
theorem laws (ha : Good 5 a) : Laws a 5 k charge where
  pax i := add ha (rt_e i)
  may i := add ha (rt_neg (rt_e i))
  comm i j hij s t := by
    have hn : -ECO.e j ≠ -ECO.e i := by
      intro eq
      have h := congrFun (neg_inj.mp eq) i
      simp [ECO.e,hij,Ne.symm hij] at h
    have e := fixed ha (rt_e i) (rt_neg (rt_e j)) hn (by rw [ip_neg_left];exact cross i j hij) s
    have f := conj ha (mat_auto ha (rt_e i) s) (rt_neg (rt_e j)) (rt_neg (rt_e j))
      (c:=1) (by rw [one_smul];exact e) t
    rw [one_mul] at f
    exact f
  sw i t := by
    have e := (triple ha i (one_ne_zero (α:=k))).1
    have f := conj ha (W_auto ha i 1) (rt_e i) (rt_neg (rt_e i))
      (c:=1) (by simpa [rep,plus,minus,W] using! e) t
    rw [one_mul] at f
    exact f
  tor i t ht := tor_eq ha i ht
  lin i u v := ip_add_left _ _ _
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open Matrix ECO EIC
variable {k : Type} [Field k] [CharP k 5] {a : Fin 120 → R}
theorem flip_eq (i : Fin 8) (v : R) :
    Flag.flip charge i v=EIC.refl (ECO.e i) v := by
  unfold Flag.flip charge EIC.refl
  rw [ip_comm]
theorem tracking (ha : Good 5 a) : Flag.tracks (laws (k:=k) ha) := by
  intro i l j hn
  change W a (ECO.e i) (1:k) l j≠0 at hn
  rw [flip_eq]
  cases j with
  | inl q =>
    have eq := congrFun ((triple ha i (one_ne_zero (α:=k))).2.2 q) l
    rw [H,mulVec_single_one] at eq
    cases l with
    | inl b => simp [EIC.refl,root_cart,ip_zero_right]
    | inr b =>
      exfalso
      apply hn
      change (W _ _ _).col _ _=0
      rw [eq]
      simp [H]
  | inr j =>
    obtain ⟨d,_,hd⟩ := reflect (k:=k) ha i (root_eight ha j)
    rw [col_of ha,mulVec_single_one] at hd
    by_contra h
    apply hn
    change (W _ _ _).col _ _=0
    rw [hd]
    simp [rv,ite_eq_right h]
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO EIC
def inverse : Fin 8 → Fin 8 → ℤ :=
  ![![30,15,20,10,24,18,12,6],![15,8,10,5,12,9,6,3],
    ![20,10,14,7,16,12,8,4],![10,5,7,4,8,6,4,2],
    ![24,12,16,8,20,15,10,5],![18,9,12,6,15,12,8,4],
    ![12,6,8,4,10,8,6,3],![6,3,4,2,5,4,3,2]]
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5000 in
theorem check_inverse : ∀ i j : Fin 8,
    ∑ b : Fin 8,ip (ECO.e i) (ECO.e b) * inverse b j = if i=j then 1 else 0 := by
  decide +kernel
end LiuOpen.E8
end
