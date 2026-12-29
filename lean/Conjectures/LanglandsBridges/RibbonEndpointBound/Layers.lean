import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 39.14(2), pp. 2227 and 2229.
   The outer path argument uses the ordinary unit pivot. For the
   dimension computation we use the two shear charts with polynomial
   jet parameters and the Plücker cone, including its scalar. -/

namespace LiuRibbon39
open TrivSqZeroExt in
lemma endpointProduct {R K : Type} [CommRing R] [CommRing K]
    (inc : R →+* K) (s : K) :
    let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
    let pole := fun (n : ℕ) (x : DualNumber K) => reg n (fst x) ∧ reg n (snd x)
    let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
    let bound := fun (n : ℕ) (g : G) => Matrix.det g = 1 ∧ ∀ i j, pole n (g i j)
    ∀ (m : ℕ) (g : G) (A : Fin m → G) (B : G),
      (∀ j, bound 1 (A j)) → bound 0 B → (List.ofFn A).prod = g * B → bound m g := by
  intro reg pole G bound
  have add {n : ℕ} {x y : K} (hx : reg n x) (hy : reg n y) : reg n (x+y) := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,mul_add]⟩
  have mul {n m : ℕ} {x y : K} (hx : reg n x) (hy : reg m y) : reg (n+m) (x*y) := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a*b,by rw [map_mul,ha,hb,pow_add];ring⟩
  have neg {n : ℕ} {x : K} (hx : reg n x) : reg n (-x) := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨-a,by rw [map_neg,ha,mul_neg]⟩
  have pa {n} {x y : DualNumber K} (hx : pole n x) (hy : pole n y) : pole n (x+y) :=
    ⟨add hx.1 hy.1,add hx.2 hy.2⟩
  have pm {n m} {x y : DualNumber K} (hx : pole n x) (hy : pole m y) : pole (n+m) (x*y) := by
    refine ⟨mul hx.1 hy.1,?_⟩
    rw [DualNumber.snd_mul]
    exact add (mul hx.1 hy.2) (mul hx.2 hy.1)
  have pn {n} {x : DualNumber K} (hx : pole n x) : pole n (-x) :=
    ⟨neg hx.1,neg hx.2⟩
  have bm {n m} {x y : G} (hx : bound n x) (hy : bound m y) : bound (n+m) (x*y) := by
    refine ⟨by rw [Matrix.det_mul,hx.1,hy.1,one_mul],?_⟩
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact pa (pm (hx.2 i 0) (hy.2 0 j)) (pm (hx.2 i 1) (hy.2 1 j))
  have bp (m : ℕ) (A : Fin m → G) (h : ∀ i, bound 1 (A i)) : bound m (List.ofFn A).prod := by
    induction m with
    | zero =>
      simp only [List.ofFn_zero,List.prod_nil]
      refine ⟨Matrix.det_one,?_⟩
      intro i j
      by_cases e : i = j
      · subst j
        rw [Matrix.one_apply_eq]
        exact ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩
      · rw [Matrix.one_apply_ne e]
        exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
    | succ m ih =>
      rw [List.ofFn_succ,List.prod_cons]
      have hstep := bm (h 0) (ih (fun i => A i.succ) (fun i => h i.succ))
      rw [Nat.add_comm 1 m] at hstep
      exact hstep
  intro m g A B hA hB eq
  have adj : bound 0 B.adjugate := by
    refine ⟨by rw [Matrix.det_adjugate,hB.1,one_pow],?_⟩
    intro i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hB.2 1 1
    · exact pn (hB.2 0 1)
    · exact pn (hB.2 1 0)
    · exact hB.2 0 0
  have out := bm (bp m A hA) adj
  rwa [eq,mul_assoc,Matrix.mul_adjugate,hB.1,one_smul,mul_one,Nat.add_zero] at out


open PowerSeries in
lemma outerUnit {k K : Type} [Field k] [Field K]
    (inc : PowerSeries k →+* K) (hs : inc X ≠ 0) (m : ℕ) (x : K)
    (hm : m ≠ 0) (hx : inc X ^ m * x ∈ Set.range inc)
    (ht : inc X ^ (m-1) * x ∉ Set.range inc) :
    ∃ a : PowerSeries k, inc a = inc X ^ m * x ∧ IsUnit a := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,ha,isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  intro h
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr h
  apply ht
  refine ⟨b,mul_left_cancel₀ hs ?_⟩
  rw [← map_mul,← hb,ha,← mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]

open TrivSqZeroExt in
lemma dualReciprocal {R K : Type} [CommRing R] [Field K]
    (inc : R →+* K) (x : DualNumber K) (a b : R)
    (ha : inc a = fst x) (hb : inc b = snd x) (h : IsUnit a) :
    ∃ y : DualNumber K, fst y ∈ Set.range inc ∧ snd y ∈ Set.range inc ∧ x*y = 1 := by
  obtain ⟨d,hd⟩ := h.exists_right_inv
  have h1 : fst x * inc d = 1 := by rw [← ha,← map_mul,hd,map_one]
  refine ⟨⟨inc d,inc (-b*d^2)⟩,⟨d,rfl⟩,⟨-b*d^2,rfl⟩,?_⟩
  apply TrivSqZeroExt.ext
  · exact h1
  · change fst x * inc (-b*d^2) + snd x * inc d = 0
    rw [map_mul,map_neg,map_pow,hb]
    calc
      _ = snd x * inc d * (1 - fst x * inc d) := by ring
      _ = 0 := by rw [h1,sub_self,mul_zero]

lemma diagonalChart {R : Type} [CommRing R] (a b c d t z : R)
    (h : a*d-b*c=t^2) (hz : a*z=1) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) R) =
      !![a,0;c,z] * !![1,0;0,t^2] * !![1,z*b;0,1] := by
  have hd : d = c*(z*b)+z*t^2 := by
    calc
      d = (a*z)*d := by rw [hz,one_mul]
      _ = c*(z*b)+z*t^2 := by rw [← h]; ring
  have hab : a*(z*b) = b := by rw [← mul_assoc,hz,one_mul]
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  simp [hab,← hd]

namespace RibbonProof
variable {R : Type} [CommRing R] (O : Subring R)
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
def integral (A : Mat R) := ∀ i j, A i j ∈ O
def frame (A : Mat R) := A.det = 1 ∧ integral O A

lemma imul {A B : Mat R} (a : integral O A) (b : integral O B) : integral O (A*B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact O.add_mem (O.mul_mem (a _ _) (b _ _)) (O.mul_mem (a _ _) (b _ _))

lemma fmul {A B : Mat R} (a : frame O A) (b : frame O B) : frame O (A*B) :=
  ⟨by rw [Matrix.det_mul,a.1,b.1,one_mul],imul O a.2 b.2⟩

lemma inverseFrame {A : Mat R} (a : frame O A) : frame O A.adjugate := by
  refine ⟨by rw [Matrix.det_adjugate,a.1,one_pow],?_⟩
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact a.2 1 1
  · exact O.neg_mem (a.2 0 1)
  · exact O.neg_mem (a.2 1 0)
  · exact a.2 0 0

lemma movePivot (A : Mat R) (i j : Fin 2) :
    ∃ P Q : Mat R, frame O P ∧ frame O Q ∧ (P*A*Q) 0 0 = A i j := by
  let u : Mat R := !![0,1;-1,0]
  let v : Mat R := !![0,-1;1,0]
  have e : frame O (1 : Mat R) := by
    refine ⟨Matrix.det_one,?_⟩
    intro r c
    by_cases h : r=c <;> simp [Matrix.one_apply,h]
  have hu : frame O u := by
    refine ⟨by simp [u,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [u]
  have hv : frame O v := by
    refine ⟨by simp [v,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [v]
  fin_cases i <;> fin_cases j
  · exact ⟨1,1,e,e,by simp⟩
  · exact ⟨1,v,e,hv,by simp [v,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩
  · exact ⟨u,1,hu,e,by simp [u,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩
  · exact ⟨u,v,hu,hv,by simp [u,v,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩

lemma outerFrame (A : Mat R) (t : R) (det : A.det = t^2) (ha : integral O A)
    (i j : Fin 2) (z : R) (hz : z ∈ O) (hu : A i j * z = 1) :
    ∃ L N : Mat R, frame O L ∧ frame O N ∧ A = L * !![1,0;0,t^2] * N := by
  obtain ⟨P,Q,hP,hQ,h⟩ := movePivot O A i j
  let X := P*A*Q
  have hx : integral O X := imul O (imul O hP.2 ha) hQ.2
  have detx : X 0 0 * X 1 1 - X 0 1 * X 1 0 = t^2 := by
    rw [← Matrix.det_fin_two]
    simp [X,Matrix.det_mul,hP.1,hQ.1,det]
  have inv : X 0 0 * z = 1 := by change (P*A*Q) 0 0 * z = 1; rw [h,hu]
  let L : Mat R := !![X 0 0,0;X 1 0,z]
  let N : Mat R := !![1,z*X 0 1;0,1]
  have hl : frame O L := by
    refine ⟨by simp [L,Matrix.det_fin_two,inv],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [L,hx 0 0,hx 1 0,hz]
  have hn : frame O N := by
    refine ⟨by simp [N,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [N,O.mul_mem hz (hx 0 1)]
  have eq : X = L * !![1,0;0,t^2] * N := by
    refine Eq.trans ?_ (diagonalChart _ _ _ _ _ _ detx inv)
    ext r c
    fin_cases r <;> fin_cases c <;> rfl
  refine ⟨P.adjugate * L,N * Q.adjugate,fmul O (inverseFrame O hP) hl,
    fmul O hn (inverseFrame O hQ),?_⟩
  have h1 := congrArg (fun Y : Mat R => P.adjugate * Y * Q.adjugate) eq
  simp only [X,← mul_assoc,Matrix.adjugate_mul,hP.1,one_smul,one_mul] at h1
  rw [mul_assoc A,Matrix.mul_adjugate,hQ.1,one_smul,mul_one] at h1
  simpa only [mul_assoc] using h1
end RibbonProof
namespace RibbonProof
variable {R : Type} [CommRing R] (O : Subring R)

lemma pathFromChart (s u : R) (su : s*u=1) (hs : s ∈ O)
    (m : ℕ) (hm : m ≠ 0) (g L N : Mat R) (hl : frame O L) (hn : frame O N)
    (eq : s^m • g = L * !![1,0;0,(s^m)^2] * N) :
    ∃ (A : Fin m → Mat R) (B : Mat R),
      (∀ j, (A j).det = 1 ∧ integral O (s • A j)) ∧ frame O B ∧
      (List.ofFn A).prod = g * B := by
  let D : Mat R := !![u,0;0,s]
  have hD : D.det = 1 := by simp [D,Matrix.det_fin_two,mul_comm u s,su]
  have hdi : integral O (s • D) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D,smul_eq_mul,su,O.mul_mem hs hs]
  have dp (n : ℕ) : D^n = !![u^n,0;0,s^n] := by
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ,ih]
      simp [D,Matrix.mul_fin_two,pow_succ]
  have ds : s^m • D^m = !![1,0;0,(s^m)^2] := by
    rw [dp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul,← mul_pow,su,pow_two]
  have form : g = L * D^m * N := by
    rw [← ds,mul_smul_comm,smul_mul_assoc] at eq
    have h := congrArg (fun X : Mat R => u^m • X) eq
    simpa only [smul_smul,← mul_pow,mul_comm u s,su,one_pow,one_smul] using h
  have endeq : g * N.adjugate = L * D^m := by
    rw [form,mul_assoc,Matrix.mul_adjugate,hn.1,one_smul,mul_one]
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    let A : Fin (n+1) → Mat R := Fin.cons (L*D) (fun _ => D)
    refine ⟨A,N.adjugate,?_,inverseFrame O hn,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        change (L*D).det = 1 ∧ integral O (s • (L*D))
        rw [Matrix.det_mul,hl.1,hD,one_mul,← mul_smul_comm]
        exact ⟨rfl,imul O hl.2 hdi⟩
      | succ j => exact ⟨hD,hdi⟩
    · rw [endeq,List.ofFn_succ,List.prod_cons,pow_succ',← mul_assoc]
      simp [A,List.ofFn_const]
end RibbonProof
namespace RibbonProof
open TrivSqZeroExt PowerSeries
lemma outerReached {k K : Type} [Field k] [Field K]
    (inc : PowerSeries k →+* K) (hs : inc X ≠ 0) (m : ℕ) :
    let s := inc X
    let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
    let pole := fun (n : ℕ) (x : DualNumber K) => reg n (fst x) ∧ reg n (snd x)
    let G := Mat (DualNumber K)
    let bound := fun (n : ℕ) (g : G) => Matrix.det g = 1 ∧ ∀ i j, pole n (g i j)
    let ordinary := fun (q : ℕ) (g : G) => ∀ i j, reg q (fst (g i j))
    ∀ g : G, bound m g ∧ ordinary m g ∧ (m = 0 ∨ ¬ ordinary (m-1) g) →
      ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
        (List.ofFn A).prod = g * B := by
  intro s reg pole G bound ordinary g hyp
  have hb := hyp.1
  by_cases hm : m = 0
  · subst m
    refine ⟨fun _ => 1,g.adjugate,fun j => Fin.elim0 j,⟨?_,?_⟩,?_⟩
    · rw [Matrix.det_adjugate,hb.1,one_pow]
    · have neg {x : DualNumber K} (h : pole 0 x) : pole 0 (-x) := by
        obtain ⟨⟨a,ha⟩,⟨b,hb'⟩⟩ := h
        exact ⟨⟨-a,by rw [map_neg,ha,fst_neg,mul_neg]⟩,
          ⟨-b,by rw [map_neg,hb',snd_neg,mul_neg]⟩⟩
      intro i j
      rw [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j
      · exact hb.2 1 1
      · exact neg (hb.2 0 1)
      · exact neg (hb.2 1 0)
      · exact hb.2 0 0
    · rw [List.ofFn_zero,List.prod_nil,Matrix.mul_adjugate g,hb.1,one_smul]
  let O : Subring (DualNumber K) := {
    carrier := {x | fst x ∈ inc.range ∧ snd x ∈ inc.range}
    zero_mem' := ⟨inc.range.zero_mem,inc.range.zero_mem⟩
    one_mem' := ⟨inc.range.one_mem,inc.range.zero_mem⟩, add_mem' := fun hx hy => ⟨inc.range.add_mem hx.1 hy.1,inc.range.add_mem hx.2 hy.2⟩
    neg_mem' := fun hx => ⟨inc.range.neg_mem hx.1,inc.range.neg_mem hx.2⟩
    mul_mem' := fun hx hy => ⟨inc.range.mul_mem hx.1 hy.1,
      inc.range.add_mem (inc.range.mul_mem hx.1 hy.2) (inc.range.mul_mem hx.2 hy.1)⟩ }
  let ι := inlHom K K
  let t := ι s
  have it : t ∈ O := ⟨⟨X,rfl⟩,inc.range.zero_mem⟩
  have tu : t * ι (s⁻¹) = 1 := by
    unfold t
    rw [← map_mul,mul_inv_cancel₀ hs,map_one]
  have parts (n : ℕ) (x : DualNumber K) :
      fst (t^n*x) = s^n * fst x ∧ snd (t^n*x) = s^n * snd x := by
    change fst ((ι s)^n*x) = _ ∧ snd ((ι s)^n*x) = _
    rw [← map_pow,DualNumber.snd_mul,fst_mul]
    change _ = _ ∧ s^n * snd x + 0 * fst x = _
    exact ⟨rfl,by rw [zero_mul,add_zero]⟩
  have mem (n : ℕ) (x : DualNumber K) : t^n*x ∈ O ↔ pole n x := by
    change (fst (t^n*x) ∈ Set.range inc ∧ snd (t^n*x) ∈ Set.range inc) ↔ _
    rw [(parts n x).1,(parts n x).2]
  have no := hyp.2.2.resolve_left hm
  unfold ordinary at no
  push Not at no
  obtain ⟨i,j,bad⟩ := no
  obtain ⟨a,ha,unit⟩ := outerUnit inc hs m _ hm (hb.2 i j).1 bad
  obtain ⟨b,hb'⟩ := (hb.2 i j).2
  obtain ⟨z,hz,hz',inv⟩ := dualReciprocal inc (t^m*g i j) a b
    (ha.trans (parts m _).1.symm) (hb'.trans (parts m _).2.symm) unit
  have det : (t^m • g).det = (t^m)^2 := by rw [Matrix.det_smul,hb.1,mul_one,Fintype.card_fin]
  have integ : integral O (t^m • g) := fun i j => (mem m _).mpr (hb.2 i j)
  obtain ⟨L,N,hl,hn,eq⟩ := outerFrame O _ _ det integ i j z ⟨hz,hz'⟩ inv
  obtain ⟨A,B,hA,hB,endEq⟩ := pathFromChart O t _ tu it m hm g L N hl hn eq
  refine ⟨A,B,fun j => ⟨(hA j).1,?_⟩,⟨hB.1,?_⟩,endEq⟩
  · intro i l
    rw [← mem,pow_one]
    exact (hA j).2 i l
  · intro i l
    rw [← mem,pow_zero,one_mul]
    exact hB.2 i l
end RibbonProof


namespace RibbonProof
variable {k I M X : Type} [Field k]
noncomputable def vIdeal (pl : M → X → k → I → k) (ok : X → Prop) (P : M → Prop) :
    Ideal (MvPolynomial I k) :=
  ⨅ g : {g : M // P g}, ⨅ x : {x : X // ok x}, ⨅ a : k,
    RingHom.ker (MvPolynomial.eval (pl g.val x.val a))

lemma memVan (pl : M → X → k → I → k) (ok : X → Prop) (P : M → Prop)
    (f : MvPolynomial I k) : f ∈ vIdeal pl ok P ↔
    ∀ g, P g → ∀ x, ok x → ∀ a, MvPolynomial.eval (pl g x a) f = 0 := by
  simp only [vIdeal,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

lemma vanAnti (pl : M → X → k → I → k) (ok : X → Prop) {P Q : M → Prop}
    (h : ∀ g, P g → Q g) : vIdeal pl ok Q ≤ vIdeal pl ok P := by
  intro f hf
  rw [memVan] at hf ⊢
  exact fun g hg => hf g (h g hg)

lemma vanBetween (pl : M → X → k → I → k) (ok : X → Prop) {P Q T : M → Prop}
    (h1 : ∀ g, P g → Q g) (h2 : ∀ g, Q g → T g)
    (h : vIdeal pl ok P = vIdeal pl ok T) : vIdeal pl ok Q = vIdeal pl ok T := by
  exact le_antisymm ((vanAnti pl ok h1).trans h.le) (vanAnti pl ok h2)

lemma zeroChart [Infinite k] [Subsingleton I] [Nonempty I]
    (pl : M → X → k → I → k) (ok : X → Prop) (P : M → Prop)
    (g : M) (hg : P g) (x : X) (hx : ok x) (shape : ∀ a i, pl g x a i = a) :
    vIdeal pl ok P = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply MvPolynomial.funext
  intro y
  obtain ⟨i⟩ := ‹Nonempty I›
  have h : pl g x (y i) = y := funext (fun j => (shape _ _).trans
    (congrArg y (Subsingleton.elim i j)))
  have hz := (memVan pl ok P f).mp hf g hg x hx (y i)
  rw [h] at hz
  rw [map_zero,hz]

lemma vanChart {T : Type} [Infinite k]
    (pl : M → X → k → I → k) (ok : X → Prop) (P : M → Prop)
    (F : I → MvPolynomial T k)
    (covers : ∀ g, P g → ∀ x, ok x → ∀ a,
       ∃ z : T → k, ∀ i, pl g x a i = MvPolynomial.eval z (F i))
    (realizes : ∀ z : T → k, ∃ g, P g ∧ ∃ x, ok x ∧ ∃ a,
       ∀ i, pl g x a i = MvPolynomial.eval z (F i)) :
    vIdeal pl ok P = RingHom.ker (MvPolynomial.aeval F) := by
  have subst (z : T → k) (g : M) (x : X) (a : k)
      (eq : ∀ i, pl g x a i = MvPolynomial.eval z (F i)) :
      (MvPolynomial.aeval z).comp (MvPolynomial.aeval F) = MvPolynomial.aeval (pl g x a) := by
    ext i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_eq_eval,eq]
  ext f
  rw [memVan,RingHom.mem_ker]
  constructor
  · intro hf
    apply MvPolynomial.funext
    intro z
    obtain ⟨g,hg,x,hx,a,eq⟩ := realizes z
    have h := DFunLike.congr_fun (subst z g x a eq) f
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] at h
    exact h.trans ((hf g hg x hx a).trans (map_zero _).symm)
  · intro hf g hg x hx a
    obtain ⟨z,eq⟩ := covers g hg x hx a
    have h := DFunLike.congr_fun (subst z g x a eq) f
    simp only [AlgHom.comp_apply,hf,map_zero,MvPolynomial.aeval_eq_eval] at h
    exact h.symm

lemma zeroDim (k I : Type) [Field k] [Subsingleton I] [Nonempty I] :
    ringKrullDim (MvPolynomial I k ⧸ (⊥ : Ideal (MvPolynomial I k))) = 1 := by
  classical
  let _ : Unique I := ⟨⟨Classical.arbitrary I⟩,fun _ => Subsingleton.elim _ _⟩
  have hu : Nat.card I = 1 := by simp
  have h := ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := RingHom.id (MvPolynomial I k))
      (fun a => ⟨a,rfl⟩))
  have bot : RingHom.ker (RingHom.id (MvPolynomial I k)) = ⊥ := by
    ext p
    simp
  rw [bot] at h
  rw [h,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,hu,Nat.cast_one,zero_add]
end RibbonProof


namespace RibbonProof

lemma integralDim {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro P Q h
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      (Ideal.IsIntegral.under_lt_under (R := R) ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h))
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim_eq_iSup_length,Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    apply iSup_le
    intro l
    have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨P,hP,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal hker
    have lo : P.LiesOver l.head.asIdeal := ⟨h.symm⟩
    obtain ⟨L,eq,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [eq])

lemma chartDimUpper {k T S : Type} [Field k] [Fintype T] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] (F : S →ₐ[k] MvPolynomial T k)
    (hi : Function.Injective F) : ringKrullDim S ≤ (Fintype.card T : WithBot ENat) := by
  obtain ⟨n,g,hg,hint⟩ := exists_integral_inj_algHom_of_fg k S
  have h := trdeg_le_of_injective (F.comp g) (hi.comp hg)
  rw [MvPolynomial.trdeg_of_isDomain,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,
    Cardinal.mk_fintype] at h
  have hn : n ≤ Fintype.card T := by simpa using h
  let _ : Algebra (MvPolynomial (Fin n) k) S := g.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin n) k) S := ⟨hint⟩
  rw [integralDim (R := MvPolynomial (Fin n) k) (S := S) hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin]
  exact_mod_cast hn


-- The scalar of a cone is one extra variable. Setting it to one
-- recovers the affine chart via the distinguished minors.
lemma chartDim {k I T : Type} [Field k] [Finite I] [Fintype T]
    (F : MvPolynomial I k →ₐ[k] MvPolynomial (Option T) k)
    (ev : MvPolynomial (Option T) k →ₐ[k] MvPolynomial T k)
    (u : MvPolynomial I k) (hu : F u ≠ 0) (hz : ev (F u) = 0)
    (recover : ∀ t : T, ∃ p, ev (F p) = MvPolynomial.X t) :
    (RingHom.ker F).IsPrime ∧
    ringKrullDim (MvPolynomial I k ⧸ RingHom.ker F) = (↑((Fintype.card T + 1 : ℕ) : ENat) : WithBot ENat) := by
  let A := MvPolynomial I k
  let J : Ideal A := RingHom.ker F
  have hp : J.IsPrime := RingHom.ker_isPrime F
  let f := Ideal.Quotient.liftₐ J F (fun p h => h)
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change F (p-q) = 0
    exact (map_sub F p q).trans (sub_eq_zero.mpr h)
  refine ⟨hp,le_antisymm ?_ ?_⟩
  · have h := chartDimUpper f hi
    simpa only [Fintype.card_option,WithBot.coe_natCast] using h
  let g := ev.comp f
  have sur : Function.Surjective g := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap k _ a,g.commutes a⟩
    | add p q ih jh =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨y,rfl⟩ := jh
      exact ⟨x+y,map_add g x y⟩
    | mul_X p t ih =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨y,hy⟩ := recover t
      refine ⟨x * Ideal.Quotient.mk J y,?_⟩
      rw [map_mul]
      exact congrArg (fun z => g x * z) hy
  have hn : Ideal.Quotient.mk J u ≠ 0 := fun h => hu (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h := ringKrullDim_succ_le_of_surjective g.toRingHom sur
    (mem_nonZeroDivisors_of_ne_zero hn) hz
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      zero_add,Nat.card_eq_fintype_card] at h
  rw [WithBot.coe_natCast,Nat.cast_add,Nat.cast_one]
  exact h

end RibbonProof


namespace RibbonProof

lemma primeMeetsLayer {R : Type} [CommRing R] {P : Ideal R} (hp : P.IsPrime)
    (J : ℕ → Ideal R) (m : ℕ) (h : (⨅ q, ⨅ _ : q ≤ m, J q) ≤ P) :
    ∃ q, q ≤ m ∧ J q ≤ P := by
  induction m with
  | zero =>
    refine ⟨0,le_rfl,le_trans ?_ h⟩
    exact le_iInf fun q => le_iInf fun le => (Nat.eq_zero_of_le_zero le) ▸ le_rfl
  | succ m ih =>
    have h' : (⨅ q, ⨅ _ : q ≤ m, J q) ⊓ J (m+1) ≤ P := by
      apply le_trans _ h
      refine le_iInf (fun q => le_iInf (fun hq => ?_))
      rcases Nat.eq_or_lt_of_le hq with rfl|lt
      · exact inf_le_right
      · exact inf_le_left.trans (iInf_le_of_le q (iInf_le _ (Nat.le_of_lt_succ lt)))
    rcases hp.inf_le.mp h' with prev|now
    · obtain ⟨q,hq,hj⟩ := ih prev
      exact ⟨q,by omega,hj⟩
    · exact ⟨_,le_rfl,now⟩

variable {k I M X : Type} [Field k]

lemma layerDensity (pl : M → X → k → I → k) (ok : X → Prop)
    (P : M → Prop) (S : ℕ → M → Prop) (m : ℕ)
    (part : ∀ g, P g → ∃ q, q ≤ m ∧ S q g)
    (sub : ∀ g, S m g → P g)
    (small : ∀ q < m, ringKrullDim (MvPolynomial I k ⧸ vIdeal pl ok (S q)) <
      (↑((4*m+1 : ℕ) : ENat) : WithBot ENat))
    (lower : ∀ J ∈ (vIdeal pl ok P).minimalPrimes,
      (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤ ringKrullDim (MvPolynomial I k ⧸ J)) :
    vIdeal pl ok (S m) = vIdeal pl ok P := by
  have radical : (vIdeal pl ok P).IsRadical := by
    apply Ideal.isRadical_iInf
    intro g
    apply Ideal.isRadical_iInf
    intro x
    apply Ideal.isRadical_iInf
    exact fun _ => (RingHom.ker_isPrime _).isRadical
  apply le_antisymm _ (vanAnti pl ok sub)
  have hs : sInf (vIdeal pl ok P).minimalPrimes = vIdeal pl ok P :=
    Ideal.sInf_minimalPrimes.trans radical.radical
  have hpart : (⨅ q, ⨅ _ : q ≤ m, vIdeal pl ok (S q)) ≤ vIdeal pl ok P := by
    intro f hf
    rw [memVan]
    intro g hg
    obtain ⟨q,hq,hg'⟩ := part g hg
    have h := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hf q) hq
    exact (memVan _ _ _ _).mp h g hg'
  refine le_trans (le_sInf ?_) hs.le
  intro J hJ
  obtain ⟨q,hq,hqJ⟩ := primeMeetsLayer hJ.1.1 (fun i => vIdeal pl ok (S i)) m
    (hpart.trans hJ.1.2)
  rcases Nat.eq_or_lt_of_le hq with eq|lt
  · exact eq ▸ hqJ
  · have le := ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hqJ)
    exact ((small q lt).not_ge ((lower J hJ).trans le)).elim

end RibbonProof
namespace RibbonProof


theorem zeroRadius : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let m : ℕ := 0
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
      let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
      let pole := fun (n : ℕ) (x : DualNumber K) =>
        reg n (TrivSqZeroExt.fst x) ∧ reg n (TrivSqZeroExt.snd x)
      let bound := fun (n : ℕ) (g : G) =>
        Matrix.det g = 1 ∧ ∀ i j : Fin 2, pole n (g i j)
      let ordinary := fun (q : ℕ) (g : G) =>
        ∀ i j : Fin 2, reg q (TrivSqZeroExt.fst (g i j))
      let stratum := fun (q : ℕ) (g : G) =>
        bound m g ∧ ordinary q g ∧ (q = 0 ∨ ¬ ordinary (q - 1) g)
      let reached := fun g : G =>
        ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
          (List.ofFn A).prod = g * B
      let rows := Fin 2 × Fin 2 × Fin (2 * m)
      let idx := Fin (4 * m) → rows
      let cols := Fin (4 * m) → Fin 2 → DualNumber K
      let coord := fun (y : Fin 2 → DualNumber K) (j : rows) =>
        let u := if j.2.1 = 0 then TrivSqZeroExt.fst (y j.1)
                 else TrivSqZeroExt.snd (y j.1)
        if h : ∃ x : PowerSeries k, inc x = s ^ m * u
        then PowerSeries.coeff j.2.2.val (Classical.choose h)
        else 0
      let pl := fun (g : G) (x : cols) (a : k) (J : idx) =>
        a * Matrix.det (Matrix.of (fun (r c : Fin (4 * m)) =>
          coord (Matrix.mulVec g (x c)) (J r)))
      let van : (G → Prop) → Ideal (MvPolynomial idx k) := fun P =>
        ⨅ g : {g : G // P g},
          ⨅ x : {x : cols // ∀ c i, pole 0 (x c i)},
            ⨅ a : k, RingHom.ker (MvPolynomial.eval (pl g.val x.val a))
      let dim := fun I : Ideal (MvPolynomial idx k) =>
        ringKrullDim (MvPolynomial idx k ⧸ I)
      (van (bound m)).IsPrime ∧
      dim (van (bound m)) = (↑((4 * m + 1 : ℕ) : ENat) : WithBot ENat) ∧
      (∀ q : ℕ, q ≤ m →
        dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
      (∀ g : G, reached g → bound m g) ∧
      (∀ g : G, stratum m g → reached g) ∧
      van reached = van (bound m)) := by
  classical
  intro k _ _ _ m K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim
  have hs : inc PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective (PowerSeries k) K)).mpr PowerSeries.X_ne_zero
  have h1 : ∀ g, reached g → bound m g := by
    rintro g ⟨A,B,hA,hB,h⟩
    exact endpointProduct inc s m g A B hA hB h
  have h2 : ∀ g, stratum m g → reached g := outerReached inc hs m
  have h0 : ∀ g, bound m g → stratum m g :=
    fun _ hg => ⟨hg,fun i j => (hg.2 i j).1,.inl rfl⟩
  have hp : bound m 1 := by
    refine ⟨Matrix.det_one,?_⟩
    intro i j
    change reg 0 _ ∧ reg 0 _
    have hz : reg 0 0 := ⟨0,by rw [map_zero,mul_zero]⟩
    have ho : reg 0 1 := ⟨1,by rw [map_one,pow_zero,one_mul]⟩
    by_cases h : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact ⟨ho,hz⟩
    · rw [Matrix.one_apply_ne h]
      exact ⟨hz,hz⟩
  have empty : IsEmpty (Fin (4*m)) := by change IsEmpty (Fin 0); infer_instance
  let x : cols := fun i => isEmptyElim i
  have shape (a : k) (j : idx) : pl 1 x a j = a := by
    unfold pl
    rw [Matrix.det_isEmpty,mul_one]
  have zero (P : G → Prop) (h : P 1) : van P = ⊥ := by
    exact zeroChart pl (fun y => ∀ i j, pole 0 (y i j)) P 1 h x
      (fun i => isEmptyElim i) shape
  have hv := zero (bound m) hp
  have hv' := zero (stratum m) (h0 1 hp)
  have hd : dim ⊥ = 1 := zeroDim k idx
  refine ⟨hv.symm ▸ Ideal.isPrime_bot,?_,?_,h1,h2,?_⟩
  · rw [hv,hd]; norm_num [m]
  · intro q hq
    have eq : q = m := Nat.eq_zero_of_le_zero hq
    subst q
    rw [hv',hd]; norm_num [m]
  · exact (zero reached (h2 1 (h0 1 hp))).trans hv.symm


theorem endpointFromCharts : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ),
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
      let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
      let pole := fun (n : ℕ) (x : DualNumber K) =>
        reg n (TrivSqZeroExt.fst x) ∧ reg n (TrivSqZeroExt.snd x)
      let bound := fun (n : ℕ) (g : G) =>
        Matrix.det g = 1 ∧ ∀ i j : Fin 2, pole n (g i j)
      let ordinary := fun (q : ℕ) (g : G) =>
        ∀ i j : Fin 2, reg q (TrivSqZeroExt.fst (g i j))
      let stratum := fun (q : ℕ) (g : G) =>
        bound m g ∧ ordinary q g ∧ (q = 0 ∨ ¬ ordinary (q - 1) g)
      let reached := fun g : G =>
        ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
          (List.ofFn A).prod = g * B
      let rows := Fin 2 × Fin 2 × Fin (2 * m)
      let idx := Fin (4 * m) → rows
      let cols := Fin (4 * m) → Fin 2 → DualNumber K
      let coord := fun (y : Fin 2 → DualNumber K) (j : rows) =>
        let u := if j.2.1 = 0 then TrivSqZeroExt.fst (y j.1)
                 else TrivSqZeroExt.snd (y j.1)
        if h : ∃ x : PowerSeries k, inc x = s ^ m * u
        then PowerSeries.coeff j.2.2.val (Classical.choose h)
        else 0
      let pl := fun (g : G) (x : cols) (a : k) (J : idx) =>
        a * Matrix.det (Matrix.of (fun (r c : Fin (4 * m)) =>
          coord (Matrix.mulVec g (x c)) (J r)))
      let van : (G → Prop) → Ideal (MvPolynomial idx k) := fun P =>
        ⨅ g : {g : G // P g},
          ⨅ x : {x : cols // ∀ c i, pole 0 (x c i)},
            ⨅ a : k, RingHom.ker (MvPolynomial.eval (pl g.val x.val a))
      let dim := fun I : Ideal (MvPolynomial idx k) =>
        ringKrullDim (MvPolynomial idx k ⧸ I)
      (m ≠ 0 → ((van (stratum m)).IsPrime ∧
        (∀ q : ℕ, q ≤ m →
          dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
        ∀ J ∈ (van (bound m)).minimalPrimes, (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤ dim J)) →
      (van (bound m)).IsPrime ∧
      dim (van (bound m)) = (↑((4 * m + 1 : ℕ) : ENat) : WithBot ENat) ∧
      (∀ q : ℕ, q ≤ m →
        dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
      (∀ g : G, reached g → bound m g) ∧
      (∀ g : G, stratum m g → reached g) ∧
      van reached = van (bound m)) := by
  classical
  intro k _ _ _ m
  by_cases hm : m = 0
  · subst m
    intro K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim _
    exact zeroRadius k
  intro K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim charts
  obtain ⟨prime,dims,lower⟩ := charts hm
  have hs : inc PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective (PowerSeries k) K)).mpr PowerSeries.X_ne_zero
  have h1 : ∀ g, reached g → bound m g := by
    rintro g ⟨A,B,hA,hB,h⟩
    exact endpointProduct inc s m g A B hA hB h
  have h2 : ∀ g, stratum m g → reached g := outerReached inc hs m
  have cover (g : G) (hg : bound m g) : ∃ q, q ≤ m ∧ stratum q g := by
    have em : ordinary m g := fun i j => (hg.2 i j).1
    have ex : ∃ q, ordinary q g := ⟨m,em⟩
    refine ⟨Nat.find ex,Nat.find_min' ex em,hg,Nat.find_spec ex,?_⟩
    by_cases hz : Nat.find ex = 0
    · exact .inl hz
    · exact .inr (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
  let good := fun x : cols => ∀ c i, pole 0 (x c i)
  have dense : van (stratum m) = van (bound m) := by
    apply layerDensity pl good (bound m) stratum m cover (fun _ h => h.1) _ lower
    intro q hq
    change dim (van (stratum q)) < _
    rw [dims q hq.le]
    exact WithBot.coe_lt_coe.mpr (by exact_mod_cast (show 3*m+q+1 < 4*m+1 by omega))
  have hdim := dims m le_rfl
  rw [dense,show 3*m+m+1 = 4*m+1 by omega] at hdim
  rw [dense] at prime
  exact ⟨prime,hdim,dims,h1,h2,vanBetween pl good h2 h1 dense⟩

end RibbonProof


namespace RibbonProof
open MvPolynomial

section Chart
variable {k R T C : Type} [Field k] [Fintype C] [DecidableEq C]
  (G : R → C → MvPolynomial T k)

noncomputable def graphPoly (J : C → R) : MvPolynomial T k :=
  (Matrix.of fun i j => G (J i) j).det
noncomputable def conePoly (J : C → R) : MvPolynomial (Option T) k :=
  X none * rename some (graphPoly G J)
noncomputable def sliceOne (k T : Type) [Field k] :
    MvPolynomial (Option T) k →ₐ[k] MvPolynomial T k :=
  aeval (fun t => t.elim 1 X)

lemma coneEval (J : C → R) (z : Option T → k) :
    eval z (conePoly G J) = z none *
      (Matrix.of (fun i j => eval (z ∘ some) (G (J i) j))).det := by
  rw [conePoly,map_mul,eval_X,eval_rename,graphPoly,RingHom.map_det]
  rfl

lemma sliceGraph (J : C → R) :
    sliceOne k T (conePoly G J) = graphPoly G J := by
  have h : (sliceOne k T).comp (rename (R := k) some) = AlgHom.id k (MvPolynomial T k) := by
    ext i
    simp [sliceOne]
  rw [conePoly,map_mul]
  have he : sliceOne k T (X none) = 1 := by simp [sliceOne]
  rw [he,one_mul]
  exact DFunLike.congr_fun h (graphPoly G J)

lemma chartPivot (ι : C → R) (hi : ∀ i j, G (ι i) j = (1 : Matrix C C (MvPolynomial T k)) i j) :
    graphPoly G ι = 1 := by
  have he : (Matrix.of fun i j => G (ι i) j) = 1 := Matrix.ext hi
  rw [graphPoly,he,Matrix.det_one]

lemma chartRead (ι : C → R) (hi : ∀ i j, G (ι i) j = (1 : Matrix C C (MvPolynomial T k)) i j)
    (r : R) (c : C) : graphPoly G (Function.update ι c r) = G r c := by
  let E : Matrix C C (MvPolynomial T k) := 1
  have row : (∑ j, G r j • E j) = G r := by
    funext i
    simp [E,Finset.sum_apply,Matrix.one_apply]
  have he : (Matrix.of fun i j => G (Function.update ι c r i) j) = E.updateRow c (G r) := by
    ext i j
    by_cases h : i = c
    · subst i; simp [Matrix.updateRow_apply]
    · simp [Function.update_of_ne h,Matrix.updateRow_apply,h,hi,E]
  have h := Matrix.det_updateRow_sum E c (G r)
  rw [row] at h
  rw [graphPoly,he,h]
  simp [E]

lemma coneDimension [Fintype T] [Finite R]
    (ι : C → R) (hi : ∀ i j, G (ι i) j = (1 : Matrix C C (MvPolynomial T k)) i j)
    (readout : ∀ t : T, ∃ r c, G r c = X t) :
    let I := RingHom.ker (aeval (R := k) (conePoly G))
    I.IsPrime ∧ ringKrullDim (MvPolynomial (C → R) k ⧸ I) =
      (↑((Fintype.card T + 1 : ℕ) : ENat) : WithBot ENat) := by
  intro I
  apply chartDim (aeval (R := k) (conePoly G)) (sliceOne k T) (X ι - 1)
  · rw [map_sub,aeval_X,conePoly,chartPivot G ι hi,map_one,map_one,mul_one]
    intro eq
    have h := congrArg (eval (fun _ : Option T => (0:k))) eq
    simpa using h
  · rw [map_sub,aeval_X,map_one,map_sub,sliceGraph,chartPivot G ι hi,map_one,sub_self]
  · intro t
    obtain ⟨r,c,h⟩ := readout t
    exact ⟨X (Function.update ι c r), by rw [aeval_X,sliceGraph,chartRead G ι hi,h]⟩

end Chart
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k R T C : Type} [Field k] [Fintype C] [DecidableEq C]

lemma pluckerFactor (G : R → C → MvPolynomial T k) (z : T → k)
    (Y : R → C → k) (D : Matrix C C k)
    (h : ∀ r j, Y r j = ∑ i, eval z (G r i) * D i j) (a : k) :
    ∃ w : Option T → k, ∀ J : C → R,
       a * (Matrix.of fun i j => Y (J i) j).det = eval w (conePoly G J) := by
  refine ⟨fun t => t.elim (a*D.det) z, fun J => ?_⟩
  rw [coneEval]
  have he : (Matrix.of fun i j => Y (J i) j) =
      (Matrix.of fun i j => eval z (G (J i) j)) * D := Matrix.ext (fun i j => h _ j)
  rw [he,Matrix.det_mul]
  rw [← mul_assoc,mul_right_comm a]; rfl

end RibbonProof


namespace RibbonProof
open PowerSeries TrivSqZeroExt

abbrev Slot (n : ℕ) := Fin 2 × Fin n

noncomputable def jet {k : Type} [Field k] {n : ℕ}
    (x : DualNumber (PowerSeries k)) (r : Slot n) : k :=
  coeff r.2.val (if r.1 = 0 then fst x else snd x)

noncomputable def fill {k : Type} [Field k] {n : ℕ} (z : Slot n → k) :
    DualNumber (PowerSeries k) :=
  ⟨PowerSeries.mk (fun j => if h : j < n then z (0,⟨j,h⟩) else 0),
   PowerSeries.mk (fun j => if h : j < n then z (1,⟨j,h⟩) else 0)⟩

lemma jetFill {k : Type} [Field k] {n : ℕ} (z : Slot n → k) (r : Slot n) :
    jet (fill z) r = z r := by
  rcases r with ⟨i,j⟩
  fin_cases i <;> simp [jet,fill,coeff_mk,j.isLt]

lemma jetShift {k : Type} [Field k] {n : ℕ} (a b : DualNumber (PowerSeries k))
    (r : Slot n) :
    jet (a + (inlHom (PowerSeries k) (PowerSeries k)) (X^n) * b) r = jet a r := by
  unfold jet
  rw [fst_add,snd_add,fst_mul,DualNumber.snd_mul]
  change coeff _ (if _ then fst a + X^n * fst b else snd a + (X^n * snd b + 0 * fst b)) = _
  rw [zero_mul,add_zero]
  split <;> rw [map_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr r.2.isLt),add_zero]

lemma convolution {k : Type} [Field k] (p q : PowerSeries k) {n : ℕ} (i : Fin n) :
    coeff i.val (p*q) = ∑ j : Fin n, (if j.val ≤ i.val then coeff (i.val-j.val) p else 0) *
      coeff j.val q := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i q * coeff j p) i.val]
  let f := fun j : ℕ => (if j ≤ i.val then coeff (i.val-j) p else 0) * coeff j q
  calc
    _ = ∑ j ∈ Finset.range (i.val+1), f j := by
      apply Finset.sum_congr rfl
      intro j hj
      have le := Finset.mem_range.mp hj
      dsimp [f]
      rw [ite_eq_left (by omega),mul_comm]
    _ = ∑ j ∈ Finset.range n, f j := by
      apply Finset.sum_subset (Finset.range_mono i.isLt)
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [f,show ¬ j ≤ i.val by omega]
    _ = _ := (Fin.sum_univ_eq_sum_range f n).symm

noncomputable def shearPoly (k : Type) [Field k] {n : ℕ}
    (r j : Slot n) : MvPolynomial (Slot n) k :=
  if j.2.val ≤ r.2.val then
    if j.1 ≤ r.1 then MvPolynomial.X
      (if j.1 = r.1 then 0 else 1, ⟨r.2.val - j.2.val,by omega⟩)
    else 0
  else 0

lemma shearEval {k : Type} [Field k] {n : ℕ}
    (p q : DualNumber (PowerSeries k)) (r : Slot n) :
    jet (p*q) r = ∑ j : Slot n, MvPolynomial.eval (jet p) (shearPoly k r j) * jet q j := by
  obtain ⟨i,a⟩ := r
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases i
  · change coeff a.val (fst p * fst q) = _
    rw [convolution _ _ a]
    simp [shearPoly,jet,apply_ite (MvPolynomial.eval _)]
  · change coeff a.val (fst p * snd q + snd p * fst q) = _
    rw [map_add,convolution _ _ a,convolution _ _ a,add_comm]
    simp [shearPoly,jet,apply_ite (MvPolynomial.eval _)]

noncomputable def slotEquiv (m : ℕ) : Fin (4*m) ≃ Slot (2*m) :=
  Fintype.equivOfCardEq (by simp [Slot]; omega)

noncomputable def outerGraph (k : Type) [Field k] (m : ℕ)
    (r : Fin 2 × Slot (2*m)) (j : Fin (4*m)) : MvPolynomial (Slot (2*m)) k :=
  if r.1 = 0 then if (slotEquiv m) j = r.2 then 1 else 0
  else shearPoly k r.2 (slotEquiv m j)

lemma graphPivot (k : Type) [Field k] (m : ℕ) (i j : Fin (4*m)) :
    outerGraph k m (0,slotEquiv m i) j =
      (1 : Matrix (Fin (4*m)) (Fin (4*m)) (MvPolynomial (Slot (2*m)) k)) i j := by
  simp [outerGraph,Matrix.one_apply,eq_comm]

lemma graphRead (k : Type) [Field k] (m : ℕ) (t : Slot (2*m)) :
    ∃ r j, outerGraph k m r j = MvPolynomial.X t := by
  obtain ⟨i,a⟩ := t
  refine ⟨(1,i,a),(slotEquiv m).symm (0,⟨0,by have := a.isLt; omega⟩),?_⟩
  fin_cases i <;> simp [outerGraph,shearPoly]

lemma outerProduct {k : Type} [Field k] (m : ℕ) (p q t : DualNumber (PowerSeries k))
    (r : Fin 2 × Slot (2*m)) :
    jet (if r.1 = 0 then q else p*q + inlHom (PowerSeries k) (PowerSeries k) (X^(2*m))*t) r.2 =
      ∑ i : Fin (4*m), MvPolynomial.eval (jet p) (outerGraph k m r i) * jet q (slotEquiv m i) := by
  by_cases h : r.1 = 0
  · simp [outerGraph,h,apply_ite (MvPolynomial.eval _),← Equiv.eq_symm_apply]
  · rw [ite_eq_right h,jetShift,shearEval]
    symm
    apply Fintype.sum_equiv (slotEquiv m)
    intro i
    simp [outerGraph,h]

end RibbonProof

namespace RibbonProof
open TrivSqZeroExt PowerSeries

variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)

noncomputable def liftD : DualNumber (PowerSeries k) →+* DualNumber K where
  toFun x := ⟨inc (fst x),inc (snd x)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> rfl
  map_mul' x y := by ext <;> simp [DualNumber.snd_mul] <;> rfl

lemma liftInj (hi : Function.Injective inc) : Function.Injective (liftD inc) := by
  intro x y h
  exact TrivSqZeroExt.ext (hi (congrArg fst h)) (hi (congrArg snd h))

noncomputable def sd (m : ℕ) : DualNumber K :=
  inlHom K K ((inc X)^m)

lemma scaleParts (m : ℕ) (x : DualNumber K) :
    fst (sd inc m * x) = (inc X)^m * fst x ∧ snd (sd inc m * x) = (inc X)^m * snd x := by
  rw [fst_mul,DualNumber.snd_mul]
  change _ = _ ∧ (inc X)^m * snd x + 0 * fst x = _
  exact ⟨rfl,by rw [zero_mul,add_zero]⟩

lemma liftScale (m : ℕ) (x : DualNumber K)
    (h : inc X ^ m * fst x ∈ Set.range inc ∧ inc X ^ m * snd x ∈ Set.range inc) :
    ∃ y, liftD inc y = sd inc m * x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨⟨a,b⟩,TrivSqZeroExt.ext (ha.trans (scaleParts inc m x).1.symm)
    (hb.trans (scaleParts inc m x).2.symm)⟩

lemma liftBound (m : ℕ) (x : DualNumber K) (y : DualNumber (PowerSeries k))
    (h : liftD inc y = sd inc m * x) :
    inc X ^ m * fst x ∈ Set.range inc ∧ inc X ^ m * snd x ∈ Set.range inc :=
  ⟨⟨fst y,(congrArg fst h).trans (scaleParts inc m x).1⟩,
    ⟨snd y,(congrArg snd h).trans (scaleParts inc m x).2⟩⟩

lemma fromFrame (hi : Function.Injective inc) (m : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (DualNumber K)) (det : g.det = 1)
    (H : Matrix (Fin 2) (Fin 2) (DualNumber (PowerSeries k)))
    (he : ∀ i j, liftD inc (H i j) = sd inc m * g i j) :
    H.det = inlHom (PowerSeries k) (PowerSeries k) (X^(2*m)) := by
  apply liftInj inc hi
  have eq : (liftD inc).mapMatrix H = sd inc m • g := Matrix.ext he
  rw [RingHom.map_det,eq,Matrix.det_smul,det,mul_one,Fintype.card_fin]
  unfold sd
  rw [← map_pow,← pow_mul,Nat.mul_comm]
  apply TrivSqZeroExt.ext
  · change (inc X)^(2*m) = inc (X^(2*m))
    exact (map_pow _ _ _).symm
  · change 0 = inc 0
    exact (map_zero inc).symm

lemma liftAct (m : ℕ) (g : Matrix (Fin 2) (Fin 2) (DualNumber K))
    (H : Matrix (Fin 2) (Fin 2) (DualNumber (PowerSeries k)))
    (he : ∀ i j, liftD inc (H i j) = sd inc m * g i j)
    (v : Fin 2 → DualNumber (PowerSeries k)) (i : Fin 2) :
    liftD inc (H.mulVec v i) = sd inc m * g.mulVec (fun j => liftD inc (v j)) i := by
  simp [Matrix.mulVec,dotProduct,he,mul_add,mul_assoc]

end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
noncomputable def pointCoord (m : ℕ) (x : Fin 2 → DualNumber K)
    (r : Fin 2 × Slot (2*m)) : k := by
  classical
  let u := if r.2.1 = 0 then fst (x r.1) else snd (x r.1)
  exact if h : ∃ a, inc a = inc X ^ m * u then coeff r.2.2.val (Classical.choose h) else 0

lemma coordLift (hi : Function.Injective inc) (m : ℕ) (x : Fin 2 → DualNumber K)
    (y : Fin 2 → DualNumber (PowerSeries k)) (h : ∀ i, liftD inc (y i) = sd inc m * x i)
    (r : Fin 2 × Slot (2*m)) : pointCoord inc m x r = jet (y r.1) r.2 := by
  have eq : inc (if r.2.1 = 0 then fst (y r.1) else snd (y r.1)) =
      inc X ^ m * (if r.2.1 = 0 then fst (x r.1) else snd (x r.1)) := by
    split
    · exact (congrArg fst (h r.1)).trans (scaleParts inc _ _).1
    · exact (congrArg snd (h r.1)).trans (scaleParts inc _ _).2
  unfold pointCoord
  dsimp only
  have ex : ∃ a, inc a = inc X ^ m * (if r.2.1 = 0 then fst (x r.1) else snd (x r.1)) := ⟨_,eq⟩
  rw [dite_eq_left ex]
  exact congrArg (coeff r.2.2.val) (hi ((Classical.choose_spec ex).trans eq.symm))

lemma pivRel {R : Type} [CommRing R] (H : Matrix (Fin 2) (Fin 2) R)
    (j : Fin 2) (z : R) (hz : H 0 j * z = 1) (v : Fin 2 → R) :
    ∃ t : R, H.mulVec v 1 = (H 1 j*z) * H.mulVec v 0 + H.det * t := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  fin_cases j
  · refine ⟨z * v 1,?_⟩
    change H 0 0 * z = 1 at hz
    calc
      _ = (H 0 0*z)*(H 1 0*v 0 + H 1 1*v 1) := by rw [hz,one_mul]
      _ = _ := by simp; ring
  · refine ⟨-(z * v 0),?_⟩
    change H 0 1 * z = 1 at hz
    calc
      _ = (H 0 1*z)*(H 1 0*v 0 + H 1 1*v 1) := by rw [hz,one_mul]
      _ = _ := by simp; ring

end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
abbrev A (k : Type) [Field k] := DualNumber (PowerSeries k)
abbrev MatA (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) (A k)
noncomputable def deltaA (k : Type) [Field k] (m : ℕ) : A k :=
  inlHom (PowerSeries k) (PowerSeries k) (X^(2*m))
noncomputable def evalJets (m : ℕ) (H : MatA k)
    (x : Fin (4*m) → Fin 2 → A k) (a : k) (J : Fin (4*m) → Fin 2 × Slot (2*m)) :=
  a * (Matrix.of fun i j => jet (H.mulVec (x j) (J i).1) (J i).2).det
def topChart (m : ℕ) (H : MatA k) : Prop :=
  H.det = deltaA k m ∧ ∃ j z, H 0 j * z = 1

lemma topVan [Infinite k] (m : ℕ) :
    vIdeal (evalJets (k := k) m) (fun _ => True) (topChart m) =
      RingHom.ker (MvPolynomial.aeval (conePoly (outerGraph k m))) := by
  apply vanChart
  · rintro H ⟨hd,j,z,hz⟩ x _ a
    refine pluckerFactor (outerGraph k m) (jet (H 1 j*z))
      (fun r c => jet (H.mulVec (x c) r.1) r.2)
      (Matrix.of fun i c => jet (H.mulVec (x c) 0) (slotEquiv m i)) ?_ a
    intro r c
    obtain ⟨t,ht⟩ := pivRel H j z hz (x c)
    rw [hd] at ht
    refine Eq.trans ?_ (outerProduct m (H 1 j*z) (H.mulVec (x c) 0) t r)
    congr 1
    rcases r with ⟨i,b⟩
    fin_cases i
    · rfl
    · exact ht
  · intro w
    let p := fill (w ∘ some)
    let H : MatA k := !![1,0;p,deltaA k m]
    let u (c : Fin (4*m)) := fill (fun r => if slotEquiv m c = r then (1:k) else 0)
    let x (c : Fin (4*m)) : Fin 2 → A k := ![u c,0]
    refine ⟨H,⟨by simp [H,Matrix.det_fin_two],0,1,by simp [H]⟩,x,trivial,w none,?_⟩
    intro J
    rw [coneEval,evalJets]
    congr 2
    apply Matrix.ext
    intro i j
    have he := outerProduct m p (u j) 0 (J i)
    have hp : (jet p : Slot (2*m) → k) = w ∘ some := funext (jetFill _)
    rw [hp] at he
    simp only [u,jetFill,Equiv.apply_eq_iff_eq,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,add_zero] at he
    refine Eq.trans ?_ he
    simp [H,x,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val',u]
    generalize (J i).1 = b
    fin_cases b <;> simp
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
noncomputable def transH (H : MatA k) (t : k) : MatA k :=
  let b := inlHom (PowerSeries k) (PowerSeries k) (C t)
  fun i j => if i = 0 then H 0 j + b * H 1 j else H 1 j

lemma transDet (H : MatA k) (t : k) : (transH H t).det = H.det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp [transH]
  ring

lemma transZero (H : MatA k) : transH H 0 = H := by
  ext i j : 1
  fin_cases i <;> simp [transH]

lemma jetTrans (H : MatA k) (t : k) (x : Fin 2 → A k)
    {n : ℕ} (r : Fin 2 × Slot n) :
    jet ((transH H t).mulVec x r.1) r.2 =
      jet (H.mulVec x r.1) r.2 + t * (if r.1 = 0 then jet (H.mulVec x 1) r.2 else 0) := by
  rcases r with ⟨i,s⟩
  fin_cases i
  · have he : (transH H t).mulVec x 0 =
        H.mulVec x 0 + inlHom (PowerSeries k) (PowerSeries k) (C t) * H.mulVec x 1 := by
      simp [transH,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      ring
    change jet ((transH H t).mulVec x 0) s = jet (H.mulVec x 0) s + t * jet (H.mulVec x 1) s
    rw [he]
    unfold jet
    rw [fst_add,snd_add,fst_mul,DualNumber.snd_mul]
    split <;> simp [coeff_C_mul]
  · simp [transH,Matrix.mulVec,dotProduct]

lemma specZero [Infinite k] {I : Type} (F : I → MvPolynomial Unit k)
    (f : MvPolynomial I k)
    (h : ∀ t : k, t ≠ 0 → MvPolynomial.eval (fun i => MvPolynomial.eval (fun _ => t) (F i)) f = 0) :
    MvPolynomial.eval (fun i => MvPolynomial.eval (fun _ => (0:k)) (F i)) f = 0 := by
  open MvPolynomial in
    have he (t : k) : (aeval (fun _ : Unit => t)).comp (aeval F) =
        aeval (fun i => eval (fun _ => t) (F i)) := by
      ext i
      simp [aeval_eq_eval]
    have hh (t : k) : eval (fun _ => t) (aeval F f) =
        eval (fun i => eval (fun _ => t) (F i)) f := by
      simpa [aeval_eq_eval] using DFunLike.congr_fun (he t) f
    have hz : X () * aeval F f = 0 := by
      apply MvPolynomial.funext
      intro w
      have e : w = fun _ => w () := by ext u; cases u; rfl
      rw [map_mul,eval_X,map_zero]
      by_cases hw : w () = 0
      · rw [hw,zero_mul]
      · rw [show eval w (aeval F f) = 0 from by rw [e,hh,h _ hw],mul_zero]
    rw [← hh, (mul_eq_zero.mp hz).resolve_left (X_ne_zero _),map_zero]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]

lemma denseShear [Infinite k] (m : ℕ) (H : MatA k)
    (x : Fin (4*m) → Fin 2 → A k) (a : k)
    (f : MvPolynomial (Fin (4*m) → Fin 2 × Slot (2*m)) k)
    (h : ∀ t : k, t ≠ 0 → MvPolynomial.eval (evalJets m (transH H t) x a) f = 0) :
    MvPolynomial.eval (evalJets m H x a) f = 0 := by
  let F (J : Fin (4*m) → Fin 2 × Slot (2*m)) : MvPolynomial Unit k :=
    MvPolynomial.C a * (Matrix.of fun i j =>
      MvPolynomial.C (jet (H.mulVec (x j) (J i).1) (J i).2) + MvPolynomial.X () *
        MvPolynomial.C (if (J i).1 = 0 then jet (H.mulVec (x j) 1) (J i).2 else 0)).det
  have he (t : k) : (fun i => MvPolynomial.eval (fun _ => t) (F i)) =
      evalJets m (transH H t) x a := by
    funext J
    simp only [F,map_mul,MvPolynomial.eval_C,RingHom.map_det,evalJets]
    congr 2
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval (fun _ : Unit => t) (_ + _ * _) = _
    rw [map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,MvPolynomial.eval_C,
      Matrix.of_apply,jetTrans H t (x j) (J i)]
  have hh := specZero F f (fun t ht => by rw [he]; exact h t ht)
  rw [he,transZero] at hh
  exact hh

def isPivot (u : A k) : Prop := constantCoeff (fst u) ≠ 0
lemma pivotInv (u : A k) : isPivot u ↔ ∃ z, u*z = 1 := by
  rw [isPivot,← isUnit_iff_ne_zero,← isUnit_iff_constantCoeff]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.exists_right_inv
    refine ⟨⟨d,-snd u*d^2⟩,TrivSqZeroExt.ext hd ?_⟩
    change fst u * (-snd u*d^2) + snd u * d = 0
    calc
      _ = snd u * d * (1 - fst u * d) := by ring
      _ = 0 := by rw [hd,sub_self,mul_zero]
  · rintro ⟨z,hz⟩
    have he : fst u * fst z = 1 := congrArg fst hz
    exact ⟨⟨fst u,fst z,he,(mul_comm _ _).trans he⟩,rfl⟩

def maxChart (m : ℕ) (H : MatA k) : Prop :=
  H.det = deltaA k m ∧ ∃ i j, isPivot (H i j)

lemma maxVan [Infinite k] (m : ℕ) :
    vIdeal (evalJets (k := k) m) (fun _ => True) (maxChart m) =
      RingHom.ker (MvPolynomial.aeval (conePoly (outerGraph k m))) := by
  rw [← topVan]
  apply le_antisymm
  · apply vanAnti
    rintro H ⟨hd,j,hj⟩
    exact ⟨hd,0,j,(pivotInv _).mpr hj⟩
  intro f hf
  rw [memVan] at hf ⊢
  rintro H ⟨hd,i,j,hj⟩ x hx a
  by_cases h : isPivot (H 0 j)
  · exact hf H ⟨hd,j,(pivotInv _).mp h⟩ x hx a
  have hi : i = 1 := by fin_cases i; exact (h hj).elim; rfl
  subst i
  apply denseShear
  intro t ht
  apply hf _ ⟨(transDet H t).trans hd,j,(pivotInv _).mp ?_⟩ x hx a
  unfold isPivot at *
  simp [transH,not_ne_iff.mp h,ht,hj]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
abbrev MatK (K : Type) [Field K] := Matrix (Fin 2) (Fin 2) (DualNumber K)
def linked (m : ℕ) (g : MatK K) (H : MatA k) : Prop :=
  ∀ i j, liftD inc (H i j) = sd inc m * g i j
def poles (m : ℕ) (x : DualNumber K) : Prop :=
  inc X ^ m * fst x ∈ Set.range inc ∧ inc X ^ m * snd x ∈ Set.range inc
def bounded (m : ℕ) (g : MatK K) : Prop :=
  g.det = 1 ∧ ∀ i j, poles inc m (g i j)
def layer (m q : ℕ) (g : MatK K) : Prop :=
  bounded inc m g ∧ (∀ i j, inc X ^ q * fst (g i j) ∈ Set.range inc) ∧
  (q = 0 ∨ ¬∀ i j, inc X ^ (q-1) * fst (g i j) ∈ Set.range inc)
noncomputable def rawPl (m : ℕ) (g : MatK K)
    (x : Fin (4*m) → Fin 2 → DualNumber K) (a : k)
    (J : Fin (4*m) → Fin 2 × Slot (2*m)) :=
  a * (Matrix.of fun i j => pointCoord inc m (g.mulVec (x j)) (J i)).det
noncomputable def rawVan (m : ℕ) :=
  vIdeal (rawPl inc m) (fun x => ∀ c i, poles inc 0 (x c i))

lemma unscale (hs : inc X ≠ 0) (m : ℕ) (H : MatA k)
    (hd : H.det = deltaA k m) : ∃ g, bounded inc m g ∧ linked inc m g H := by
  let b := inlHom K K ((inc X ^ m)⁻¹)
  have hb : sd inc m * b = 1 := by
    unfold sd b
    rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero m hs),map_one]
  let g := b • (liftD inc).mapMatrix H
  have he : linked inc m g H := by
    intro i j
    change _ = sd inc m * (b * liftD inc (H i j))
    rw [← mul_assoc,hb,one_mul]
  refine ⟨g,⟨?_,fun i j => liftBound inc m _ _ (he i j)⟩,he⟩
  have e : liftD inc (H.det) = sd inc m ^ 2 := by
    rw [hd,sd,← map_pow,← pow_mul,Nat.mul_comm]
    apply TrivSqZeroExt.ext
    · exact map_pow inc X (2*m)
    · exact map_zero inc
  unfold g
  rw [Matrix.det_smul,Fintype.card_fin,← RingHom.map_det,e,← mul_pow,mul_comm b,hb,one_pow]

lemma rawTransfer (hi : Function.Injective inc) (m : ℕ)
    (P : MatK K → Prop) (Q : MatA k → Prop)
    (fw : ∀ g, P g → ∃ H, Q H ∧ linked inc m g H)
    (bw : ∀ H, Q H → ∃ g, P g ∧ linked inc m g H) :
    rawVan inc m P = vIdeal (evalJets m) (fun _ => True) Q := by
  let fx (x : Fin (4*m) → Fin 2 → A k) := fun c i => liftD inc (x c i)
  have eq (g H) (he : linked inc m g H) (x) (a) :
      rawPl inc m g (fx x) a = evalJets m H x a := by
    funext J
    unfold rawPl evalJets
    congr 2
    exact Matrix.ext (fun i j => coordLift inc hi m _ _ (liftAct inc m g H he (x j)) (J i))
  ext f
  rw [rawVan,memVan,memVan]
  constructor
  · intro hf H hH x _ a
    obtain ⟨g,hg,he⟩ := bw H hH
    rw [← eq g H he]
    apply hf g hg
    intro c i
    simp only [poles,pow_zero,one_mul]
    exact ⟨⟨fst (x c i),rfl⟩,⟨snd (x c i),rfl⟩⟩
  · intro hf g hg x hx a
    obtain ⟨H,hH,he⟩ := fw g hg
    choose y hy using fun c i => liftScale inc 0 (x c i) (hx c i)
    simp only [sd,pow_zero,map_one,one_mul] at hy
    rw [← show fx y = x from funext fun c => funext (hy c),eq g H he]
    exact hf H hH y trivial a
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
lemma divided (hi : Function.Injective inc) (hs : inc X ≠ 0)
    (m q : ℕ) (hq : q ≤ m) (g : MatK K) (H : MatA k) (he : linked inc m g H)
    (i j : Fin 2) :
    inc X ^ q * fst (g i j) ∈ Set.range inc ↔ X^(m-q) ∣ fst (H i j) := by
  have hh : inc (fst (H i j)) = inc X ^ m * fst (g i j) :=
    (congrArg fst (he i j)).trans (scaleParts inc _ _).1
  rw [← Nat.sub_add_cancel hq,pow_add,mul_assoc] at hh
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,hi ?_⟩
    rw [hh,map_mul,map_pow,ha]
  · rintro ⟨a,ha⟩
    refine ⟨a,mul_left_cancel₀ (pow_ne_zero (m-q) hs) ?_⟩
    rw [ha,map_mul,map_pow] at hh
    exact hh

lemma maxTransfer (hi : Function.Injective inc) (hs : inc X ≠ 0)
    (m : ℕ) (hm : m ≠ 0) :
    rawVan inc m (layer inc m m) = vIdeal (evalJets m) (fun _ => True) (maxChart m) := by
  have e : m - (m-1) = 1 := by omega
  apply rawTransfer inc hi
  · rintro g ⟨⟨hd,hb⟩,_,h⟩
    choose F he using fun i j => liftScale inc m (g i j) (hb i j)
    let H : MatA k := Matrix.of F
    refine ⟨H,⟨fromFrame inc hi m g hd H he,?_⟩,he⟩
    by_contra! hn
    apply h.resolve_left hm
    intro i j
    rw [divided inc hi hs m _ (by omega) g H he i j,e,pow_one,X_dvd_iff]
    exact not_ne_iff.mp (hn i j)
  · rintro H ⟨hd,i,j,hp⟩
    obtain ⟨g,hg,he⟩ := unscale inc hs m H hd
    refine ⟨g,⟨hg,fun a b => (hg.2 a b).1,.inr ?_⟩,he⟩
    intro h
    have hh := h i j
    rw [divided inc hi hs m _ (by omega) g H he i j,e,pow_one,X_dvd_iff] at hh
    exact hp hh

lemma outerGeometry [Infinite k] (hi : Function.Injective inc) (hs : inc X ≠ 0)
    (m : ℕ) (hm : m ≠ 0) :
    let I := rawVan inc m (layer inc m m)
    I.IsPrime ∧ ringKrullDim (MvPolynomial (Fin (4*m) → Fin 2 × Slot (2*m)) k ⧸ I) =
      (↑((3*m+m+1 : ℕ) : ENat) : WithBot ENat) := by
  dsimp only
  rw [maxTransfer inc hi hs m hm,maxVan]
  have h := coneDimension (outerGraph k m) (fun i => (0,slotEquiv m i)) (graphPivot k m)
    (graphRead k m)
  rw [show 3*m+m = Fintype.card (Slot (2*m)) by simp [Slot]; omega]
  exact h
end RibbonProof

theorem endpointFromInterior : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ),
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
      let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
      let pole := fun (n : ℕ) (x : DualNumber K) =>
        reg n (TrivSqZeroExt.fst x) ∧ reg n (TrivSqZeroExt.snd x)
      let bound := fun (n : ℕ) (g : G) =>
        Matrix.det g = 1 ∧ ∀ i j : Fin 2, pole n (g i j)
      let ordinary := fun (q : ℕ) (g : G) =>
        ∀ i j : Fin 2, reg q (TrivSqZeroExt.fst (g i j))
      let stratum := fun (q : ℕ) (g : G) =>
        bound m g ∧ ordinary q g ∧ (q = 0 ∨ ¬ ordinary (q - 1) g)
      let reached := fun g : G =>
        ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
          (List.ofFn A).prod = g * B
      let rows := Fin 2 × Fin 2 × Fin (2 * m)
      let idx := Fin (4 * m) → rows
      let cols := Fin (4 * m) → Fin 2 → DualNumber K
      let coord := fun (y : Fin 2 → DualNumber K) (j : rows) =>
        let u := if j.2.1 = 0 then TrivSqZeroExt.fst (y j.1)
                 else TrivSqZeroExt.snd (y j.1)
        if h : ∃ x : PowerSeries k, inc x = s ^ m * u
        then PowerSeries.coeff j.2.2.val (Classical.choose h)
        else 0
      let pl := fun (g : G) (x : cols) (a : k) (J : idx) =>
        a * Matrix.det (Matrix.of (fun (r c : Fin (4 * m)) =>
          coord (Matrix.mulVec g (x c)) (J r)))
      let van : (G → Prop) → Ideal (MvPolynomial idx k) := fun P =>
        ⨅ g : {g : G // P g},
          ⨅ x : {x : cols // ∀ c i, pole 0 (x c i)},
            ⨅ a : k, RingHom.ker (MvPolynomial.eval (pl g.val x.val a))
      let dim := fun I : Ideal (MvPolynomial idx k) =>
        ringKrullDim (MvPolynomial idx k ⧸ I)
      (m ≠ 0 → ((∀ q : ℕ, q < m →
          dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
        ∀ J ∈ (van (bound m)).minimalPrimes, (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤ dim J)) →
      (van (bound m)).IsPrime ∧
      dim (van (bound m)) = (↑((4 * m + 1 : ℕ) : ENat) : WithBot ENat) ∧
      (∀ q : ℕ, q ≤ m →
        dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
      (∀ g : G, reached g → bound m g) ∧
      (∀ g : G, stratum m g → reached g) ∧
      van reached = van (bound m)) := by

  classical
  intro k _ _ _ m
  intro K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim charts
  apply RibbonProof.endpointFromCharts k m
  intro hm
  have hi : Function.Injective inc := IsFractionRing.injective (PowerSeries k) K
  have hs : inc PowerSeries.X ≠ 0 := (map_ne_zero_iff inc hi).mpr PowerSeries.X_ne_zero
  have geom := RibbonProof.outerGeometry inc hi hs m hm
  obtain ⟨dims,lower⟩ := charts hm
  refine ⟨geom.1,?_,lower⟩
  intro q hq
  rcases hq.eq_or_lt with rfl | h
  · exact geom.2
  · exact dims q h

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
abbrev MatO (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) (PowerSeries k)
def position (m q : ℕ) (H : MatA k) (U : MatO k) : Prop :=
  H.det = deltaA k m ∧ U.det = X^(2*q) ∧ ∀ i j, fst (H i j) = X^(m-q) * U i j
def fullLayer (m q : ℕ) (H : MatA k) : Prop :=
  ∃ U, position m q H U ∧ ∃ i j, constantCoeff (U i j) ≠ 0
def shearLayer (m q : ℕ) (H : MatA k) : Prop :=
  ∃ U, position m q H U ∧ ∃ j, constantCoeff (U 0 j) ≠ 0

lemma normDet {m q : ℕ} (hq : q ≤ m) {H : MatA k} {U : MatO k}
    (hd : H.det = deltaA k m) (he : ∀ i j, fst (H i j) = X^(m-q) * U i j) :
    U.det = X^(2*q) := by
  have h := congrArg fst hd
  rw [Matrix.det_fin_two,fst_sub,fst_mul,fst_mul,he,he,he,he] at h
  apply mul_left_cancel₀ (pow_ne_zero (2*(m-q)) (X_ne_zero (R:=k)))
  rw [← pow_add,show 2*(m-q)+2*q = 2*m by omega]
  rw [Matrix.det_fin_two,Nat.mul_comm 2, pow_mul]
  exact Eq.trans (by ring) h

lemma innerTransfer (hi : Function.Injective inc) (hs : inc X ≠ 0)
    (m q : ℕ) (hq : q ≤ m) :
    rawVan inc m (layer inc m q) = vIdeal (evalJets m) (fun _ => True) (fullLayer m q) := by
  apply rawTransfer inc hi
  · rintro g ⟨⟨hd,hb⟩,ho,h⟩
    choose F he using fun i j => liftScale inc m (g i j) (hb i j)
    let H : MatA k := Matrix.of F
    choose V hv using fun i j => (divided inc hi hs m q hq g H he i j).mp (ho i j)
    let U : MatO k := Matrix.of V
    have hd' : H.det = deltaA k m := fromFrame inc hi m g hd H he
    have hu : U.det = X^(2*q) := normDet hq hd' hv
    refine ⟨H,⟨U,⟨hd',hu,hv⟩,?_⟩,he⟩
    by_contra! hn
    rcases h with hz | hn'
    · subst q
      have e := congrArg constantCoeff hu
      simp [Matrix.det_fin_two,hn] at e
    · apply hn'
      intro i j
      rw [divided inc hi hs m _ (by omega) g H he i j,hv]
      by_cases hz : q = 0
      · subst q; exact dvd_mul_right _ _
      rw [show m-(q-1) = m-q+1 by omega,pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.mpr (hn i j))
  · rintro H ⟨U,⟨hd,hu,hv⟩,i,j,hp⟩
    obtain ⟨g,hg,he⟩ := unscale inc hs m H hd
    refine ⟨g,⟨hg,fun a b => (divided inc hi hs m q hq g H he a b).mpr ⟨_,hv a b⟩,?_⟩,he⟩
    by_cases hz : q = 0
    · exact .inl hz
    right
    intro hh
    have h := hh i j
    rw [divided inc hi hs m _ (by omega) g H he i j,hv,
      show m-(q-1) = m-q+1 by omega,pow_succ] at h
    exact hp (X_dvd_iff.mp ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h))
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
lemma shearCover [Infinite k] (m q : ℕ) :
    vIdeal (evalJets (k := k) m) (fun _ => True) (fullLayer m q) =
      vIdeal (evalJets m) (fun _ => True) (shearLayer m q) := by
  apply le_antisymm
  · apply vanAnti
    rintro H ⟨U,hU,j,hj⟩
    exact ⟨U,hU,0,j,hj⟩
  intro f hf
  rw [memVan] at hf ⊢
  rintro H ⟨U,⟨hd,hu,he⟩,i,j,hj⟩ x hx a
  by_cases h : constantCoeff (U 0 j) ≠ 0
  · exact hf H ⟨U,⟨hd,hu,he⟩,j,h⟩ x hx a
  have hi : i = 1 := by fin_cases i; exact (h hj).elim; rfl
  subst i
  apply denseShear
  intro t ht
  let V : MatO k := Matrix.of fun i l => if i = 0 then U 0 l + C t * U 1 l else U 1 l
  refine hf _ ⟨V,⟨(transDet H t).trans hd,?_,?_⟩,j,?_⟩ x hx a
  · rw [← hu,Matrix.det_fin_two,Matrix.det_fin_two]
    simp [V]; ring
  · intro i l
    fin_cases i <;> simp [V,transH,he]
    ring
  · simp [V,not_ne_iff.mp h,ht,hj]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
noncomputable def finiteSeries {n : ℕ} (p : Fin n → k) : PowerSeries k :=
  PowerSeries.mk fun i => if h : i < n then p ⟨i,h⟩ else 0
lemma splitFinite (n : ℕ) (y : PowerSeries k) :
    ∃ p : Fin n → k, ∃ z, y = finiteSeries p + X^n*z := by
  let p : Fin n → k := fun i => coeff i.val y
  have hd : X^n ∣ y - finiteSeries p := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp [finiteSeries,coeff_mk,p,hi]
  obtain ⟨z,hz⟩ := hd
  exact ⟨p,z,by rw [← hz];ring⟩

lemma ordinaryFrame (U : Matrix (Fin 2) (Fin 2) (PowerSeries k)) (n : ℕ)
    (hd : U.det = X^n) (hp : ∃ j, constantCoeff (U 0 j) ≠ 0) :
    ∃ (p : Fin n → k) (V : Matrix (Fin 2) (Fin 2) (PowerSeries k)),
      V.det = 1 ∧ U * V = !![1,0;finiteSeries p,X^n] := by
  have h : ∃ x y, U 0 0*x + U 0 1*y = 1 := by
    obtain ⟨j,hj⟩ := hp
    obtain ⟨z,hz⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hj)).exists_right_inv
    fin_cases j
    · exact ⟨z,0,by rw [mul_zero,add_zero];exact hz⟩
    · exact ⟨0,z,by rw [mul_zero,zero_add];exact hz⟩
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨p,z,hp⟩ := splitFinite n (U 1 0*x + U 1 1*y)
  let V := !![x+U 0 1*z,-U 0 1;y-U 0 0*z,U 0 0]
  refine ⟨p,V,?_,?_⟩
  · simp [V,Matrix.det_fin_two]
    exact Eq.trans (by ring) hxy
  · rw [Matrix.det_fin_two] at hd
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [V,Matrix.mul_apply,Fin.sum_univ_two]
    · exact Eq.trans (by ring) hxy
    · ring
    · calc
        _ = (U 1 0*x + U 1 1*y) - (U 0 0*U 1 1 - U 0 1*U 1 0)*z := by ring
        _ = _ := by rw [hp,hd];ring
    · exact Eq.trans (by ring) hd
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
noncomputable def pairD (a b : PowerSeries k) : DualNumber (PowerSeries k) := ⟨a,b⟩
noncomputable def infinitesimal (x y z : PowerSeries k) :=
  !![pairD 1 (-x),pairD 0 (-y); pairD 0 (-z),pairD 1 x]
lemma infDet (x y z : PowerSeries k) : (infinitesimal x y z).det = 1 := by
  simp [infinitesimal,Matrix.det_fin_two]
  apply TrivSqZeroExt.ext
  · change (1:PowerSeries k)*1 - 0*0 = 1
    ring
  · change (1*x + (-x)*1) - (0*(-z) + (-y)*0) = 0
    ring

abbrev RibbonM (k : Type) [Field k] :=
  Matrix (Fin 2) (Fin 2) (DualNumber (PowerSeries k))
noncomputable def nf (h n : ℕ) (p : Fin n → k) (a b : Fin h → k)
    (d : Fin (h+n) → k) : RibbonM k :=
  !![pairD (X^h) (finiteSeries a),pairD 0 (finiteSeries b);
    pairD (X^h * finiteSeries p) (finiteSeries d),
    pairD (X^(h+n)) (finiteSeries p * finiteSeries b - X^n * finiteSeries a)]

lemma lastEntry (H : RibbonM k) (h n : ℕ) (P : PowerSeries k)
    (hd : snd H.det = 0) (hu : ∀ i j, fst (H i j) =
      (!![(X:PowerSeries k)^h,0;X^h*P,X^(h+n)]) i j) :
    snd (H 1 1) = P * snd (H 0 1) - X^n * snd (H 0 0) := by
  rw [Matrix.det_fin_two,snd_sub,DualNumber.snd_mul,DualNumber.snd_mul,hu,hu,hu,hu] at hd
  simp [pow_add] at hd
  apply mul_left_cancel₀ (pow_ne_zero h (X_ne_zero (R:=k)))
  apply sub_eq_zero.mp
  exact Eq.trans (by ring) hd

lemma normalize (H : RibbonM k) (h n : ℕ) (p : Fin n → k)
    (hd : snd H.det = 0) (hu : ∀ i j, fst (H i j) =
      (!![(X:PowerSeries k)^h,0;X^h*finiteSeries p,X^(h+n)]) i j) :
    ∃ a b d V, Matrix.det V = 1 ∧ H * V = nf h n p a b d := by
  obtain ⟨a,x,hx⟩ := splitFinite h (snd (H 0 0))
  obtain ⟨b,y,hy⟩ := splitFinite h (snd (H 0 1))
  obtain ⟨d,z,hz⟩ := splitFinite (h+n) (snd (H 1 0)-X^h*finiteSeries p*x)
  have hw := lastEntry H h n (finiteSeries p) hd hu
  refine ⟨a,b,d,infinitesimal x y z,infDet _ _ _,?_⟩
  have hz' := sub_eq_iff_eq_add.mp hz
  have fa (u v : DualNumber (PowerSeries k)) : fst (u*v) = fst u*fst v := rfl
  have sa (u v : DualNumber (PowerSeries k)) : snd (u*v) = fst u*snd v + snd u*fst v := rfl
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · rw [Matrix.mul_apply,Fin.sum_univ_two,fst_add,fa,fa,hu,hu]
    fin_cases i <;> fin_cases j <;> simp [infinitesimal,nf,pairD]
  · rw [Matrix.mul_apply,Fin.sum_univ_two,snd_add,sa,sa,hu,hu]
    fin_cases i <;> fin_cases j <;>
      simp [infinitesimal,nf,pairD,
        hw,hx,hy,hz',pow_add] <;> ring
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
def normLayer (m q : ℕ) (H : MatA k) : Prop :=
  ∃ p a b d, H = nf (m-q) (2*q) p a b d
lemma normCover {m q : ℕ} (H : MatA k) (h : shearLayer m q H) :
    ∃ V : MatA k, V.det = 1 ∧ normLayer m q (H*V) := by
  obtain ⟨U,⟨hd,hu,he⟩,hp⟩ := h
  obtain ⟨p,V,hv,heq⟩ := ordinaryFrame U (2*q) hu hp
  let W := (inlHom (PowerSeries k) (PowerSeries k)).mapMatrix V
  have hw : W.det = 1 := by unfold W; rw [← RingHom.map_det,hv,map_one]
  have h0 : snd (H*W).det = 0 := by rw [Matrix.det_mul,hw,mul_one,hd]; rfl
  have h1 : ∀ i j, fst ((H*W) i j) =
      (!![(X:PowerSeries k)^(m-q),0;X^(m-q)*finiteSeries p,X^(m-q+2*q)]) i j := by
    intro i j
    have e : fst ((H*W) i j) = X^(m-q) * (U*V) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,
        fst_add,fst_mul,fst_mul,he,he,mul_add,← mul_assoc,← mul_assoc]
      rfl
    rw [e,heq]
    fin_cases i <;> fin_cases j <;> simp [pow_add]
  obtain ⟨a,b,d,N,hn,en⟩ := normalize (H*W) (m-q) (2*q) p h0 h1
  exact ⟨W*N,by rw [Matrix.det_mul,hw,hn,one_mul],p,a,b,d,by rw [← mul_assoc,en]⟩
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
lemma normBack {m q : ℕ} (hq : q ≤ m) (H : MatA k) (h : normLayer m q H) :
    shearLayer m q H := by
  obtain ⟨p,a,b,d,rfl⟩ := h
  refine ⟨!![1,0;finiteSeries p,X^(2*q)],⟨?_,by simp [Matrix.det_fin_two],?_⟩,
    0,by simp⟩
  · rw [Matrix.det_fin_two]
    apply TrivSqZeroExt.ext
    · rw [fst_sub,fst_mul,fst_mul]
      change (X:PowerSeries k)^(m-q)*X^(m-q+2*q) - 0 * _ = X^(2*m)
      rw [zero_mul,sub_zero,← pow_add,show m-q+(m-q+2*q) = 2*m by omega]
    · rw [snd_sub,DualNumber.snd_mul,DualNumber.snd_mul]
      simp [nf,pairD,deltaA,pow_add];ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nf,pairD,pow_add]

lemma normVan {m q : ℕ} (hq : q ≤ m) :
    vIdeal (evalJets (k := k) m) (fun _ => True) (shearLayer m q) =
      vIdeal (evalJets m) (fun _ => True) (normLayer m q) := by
  apply le_antisymm (vanAnti _ _ (normBack hq))
  intro f hf
  rw [memVan] at hf ⊢
  intro H h x _ a
  obtain ⟨V,hv,hn⟩ := normCover H h
  have e : evalJets m (H*V) (fun c => V.adjugate.mulVec (x c)) a = evalJets m H x a := by
    funext J
    simp only [evalJets,Matrix.mulVec_mulVec,mul_assoc,Matrix.mul_adjugate,hv,one_smul,mul_one]
  rw [← e]
  exact hf _ hn _ trivial _
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
def blank (r t : ℕ) (f : PowerSeries k) : Prop :=
  ∀ i : Fin t, coeff (r+i.val) f = 0
lemma blankZero {r t : ℕ} {f : PowerSeries k} (h : blank r t (X^r * f)) :
    X^t ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  simpa [coeff_X_pow_mul'] using h ⟨i,hi⟩
def totalZero (L : ℕ) (v : Fin 2 → DualNumber (PowerSeries k)) : Prop :=
  ∀ i, X^L ∣ fst (v i) ∧ X^L ∣ snd (v i)
def selectedZero (h n : ℕ) (v : Fin 2 → DualNumber (PowerSeries k)) : Prop :=
  blank h (h+n) (fst (v 0)) ∧ blank (h+n) h (fst (v 1)) ∧
  blank h (h+n) (snd (v 0)) ∧ blank (h+n) h (snd (v 1))
lemma totalSub {L : ℕ} {v w : Fin 2 → DualNumber (PowerSeries k)}
    (hv : totalZero L v) (hw : totalZero L w) : totalZero L (v-w) := by
  intro i
  rw [Pi.sub_apply,fst_sub,snd_sub]
  exact ⟨dvd_sub (hv i).1 (hw i).1,dvd_sub (hv i).2 (hw i).2⟩
lemma selectedOfTotal {h n : ℕ} {v : Fin 2 → DualNumber (PowerSeries k)}
    (hv : totalZero (h+(h+n)) v) : selectedZero h n v := by
  exact ⟨fun i => X_pow_dvd_iff.mp (hv 0).1 _ (by omega),
    fun i => X_pow_dvd_iff.mp (hv 1).1 _ (by omega),
    fun i => X_pow_dvd_iff.mp (hv 0).2 _ (by omega),
    fun i => X_pow_dvd_iff.mp (hv 1).2 _ (by omega)⟩
lemma blankSub {r t : ℕ} {f g : PowerSeries k} (hf : blank r t f)
    (hg : blank r t g) : blank r t (f-g) := by
  intro i
  rw [map_sub,hf i,hg i,sub_zero]
lemma selectedSub {h n : ℕ} {v w : Fin 2 → DualNumber (PowerSeries k)}
    (hv : selectedZero h n v) (hw : selectedZero h n w) : selectedZero h n (v-w) := by
  simp only [selectedZero,Pi.sub_apply,fst_sub,snd_sub]
  exact ⟨blankSub hv.1 hw.1,blankSub hv.2.1 hw.2.1,blankSub hv.2.2.1 hw.2.2.1,
    blankSub hv.2.2.2 hw.2.2.2⟩

lemma ordinaryBlank {h n : ℕ} (p u v : PowerSeries k)
    (h1 : blank h (h+n) (X^h*u)) (h2 : blank (h+n) h (X^h*p*u + X^(h+n)*v)) :
    X^(h+(h+n)) ∣ X^h*u ∧ X^(h+(h+n)) ∣ X^h*p*u + X^(h+n)*v := by
  obtain ⟨a,ha⟩ := blankZero h1
  subst u
  have he : X^h*p*(X^(h+n)*a) + X^(h+n)*v = X^(h+n)*(X^h*p*a+v) := by ring
  rw [he] at h2 ⊢
  obtain ⟨b,hb⟩ := blankZero h2
  exact ⟨⟨a,by rw [← mul_assoc,← pow_add]⟩,⟨b,by rw [hb,← mul_assoc,← pow_add,Nat.add_comm (h+n)]⟩⟩
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k]
lemma faithful {h n : ℕ} (p : Fin n → k) (a b : Fin h → k) (d : Fin (h+n) → k)
    (x : Fin 2 → DualNumber (PowerSeries k))
    (hx : selectedZero h n ((nf h n p a b d).mulVec x)) :
    totalZero (h+(h+n)) ((nf h n p a b d).mulVec x) := by
  let P := finiteSeries p
  let A := finiteSeries a
  let B := finiteSeries b
  let D := finiteSeries d
  let H := nf h n p a b d
  have e0 : fst (H.mulVec x 0) = X^h*fst (x 0) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fst_add,fst_mul,fst_mul]
    simp [H,nf,pairD]
  have e1 : fst (H.mulVec x 1) = X^h*P*fst (x 0)+X^(h+n)*fst (x 1) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fst_add,fst_mul,fst_mul];rfl
  change selectedZero h n (H.mulVec x) at hx
  unfold selectedZero at hx
  rw [e0,e1] at hx
  have ho := ordinaryBlank P _ _ hx.1 hx.2.1
  obtain ⟨u,hu⟩ := blankZero hx.1
  have hv : X^h ∣ fst (x 1) := by
    have hh := ho.2
    rw [hu,pow_add X h (h+n)] at hh
    have hdiv : X^h * X^(h+n) ∣ X^h*P*(X^(h+n)*u) := ⟨P*u,by ring⟩
    have hv' := (dvd_add_right hdiv).mp hh
    rw [mul_comm (X^h)] at hv'
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hv'
  obtain ⟨v,hv⟩ := hv
  let s := snd (x 0) + A * X^n * u + B*v
  let t := snd (x 1) + (D-P*A)*u - A*v
  have f0 : snd (H.mulVec x 0) = X^h*s := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,snd_add,DualNumber.snd_mul,DualNumber.snd_mul,hu,hv]
    change X^h * snd (x 0) + A * _ + (0 * snd (x 1) + B * _) = _
    unfold s
    rw [pow_add];ring
  have f1 : snd (H.mulVec x 1) = X^h*P*s + X^(h+n)*t := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,snd_add,DualNumber.snd_mul,DualNumber.snd_mul,hu,hv]
    change X^h*P*snd (x 0) + D * _ + (X^(h+n)*snd (x 1) + (P*B-X^n*A)*_) = _
    unfold s t
    rw [pow_add];ring
  rw [f0,f1] at hx
  have hz := ordinaryBlank P s t hx.2.2.1 hx.2.2.2
  intro i
  change _ ∣ fst (H.mulVec x i) ∧ _ ∣ snd (H.mulVec x i)
  fin_cases i
  · rw [Fin.zero_eta,e0,f0]; exact ⟨ho.1,hz.1⟩
  · change _ ∣ fst (H.mulVec x 1) ∧ _ ∣ snd (H.mulVec x 1)
    rw [e1,f1]; exact ⟨ho.2,hz.2⟩
end RibbonProof

namespace RibbonProof
open PowerSeries
abbrev Param (h n : ℕ) := Fin n ⊕ Fin h ⊕ Fin h ⊕ Fin (h+n)
abbrev Selected (h n : ℕ) := Fin 2 × (Fin (h+n) ⊕ Fin h)
abbrev Index (L : ℕ) := Fin 2 × Fin 2 × Fin L
variable {R S : Type} [CommRing R] [CommRing S] {h n L : ℕ}
noncomputable def polyVec {r : ℕ} (v : Fin r → R) : PowerSeries R :=
  PowerSeries.mk fun i => if hi : i < r then v ⟨i,hi⟩ else 0
noncomputable def dropSeries (n : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun i => coeff (n+i) f
lemma mapPolyVec {r : ℕ} (f : R →+* S) (v : Fin r → R) :
    PowerSeries.map f (polyVec v) = polyVec (f ∘ v) := by
  ext i
  simp [polyVec,coeff_map,coeff_mk]
  split <;> simp
lemma mapDrop (f : R →+* S) (r : ℕ) (v : PowerSeries R) :
    PowerSeries.map f (dropSeries r v) = dropSeries r (PowerSeries.map f v) := by
  ext i
  simp [dropSeries,coeff_map,coeff_mk]
def selRow (e : L = h+(h+n)) (c : Selected h n) : Index L :=
  match c.2 with
  | .inl i => (0,c.1,⟨h+i.val,by omega⟩)
  | .inr i => (1,c.1,⟨h+n+i.val,by omega⟩)
noncomputable def solves (z : Param h n → R) (b : Selected h n → R) :
    Fin 2 → Fin 2 → PowerSeries R :=
  let P := polyVec fun i : Fin n => z (.inl i)
  let A := polyVec fun i : Fin h => z (.inr (.inl i))
  let B := polyVec fun i : Fin h => z (.inr (.inr (.inl i)))
  let D := polyVec fun i : Fin (h+n) => z (.inr (.inr (.inr i)))
  let u := polyVec fun i : Fin (h+n) => b (0,.inl i)
  let w := polyVec (fun i : Fin h => b (0,.inr i)) - dropSeries n (P*u)
  let v := polyVec (fun i : Fin (h+n) => b (1,.inl i)) - dropSeries h (A*u+B*w)
  let t := polyVec (fun i : Fin h => b (1,.inr i)) -
    dropSeries (h+n) (X^h*P*v+D*u+(P*B-X^n*A)*w)
  fun i j => if i = 0 then if j = 0 then u else v else if j = 0 then w else t
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S] {h n L : ℕ}
noncomputable def answer (z : Param h n → R) (b : Selected h n → R) (r : Index L) : R :=
  let P := polyVec fun i : Fin n => z (.inl i)
  let A := polyVec fun i : Fin h => z (.inr (.inl i))
  let B := polyVec fun i : Fin h => z (.inr (.inr (.inl i)))
  let D := polyVec fun i : Fin (h+n) => z (.inr (.inr (.inr i)))
  let u := solves z b 0 0
  let v := solves z b 0 1
  let w := solves z b 1 0
  let t := solves z b 1 1
  coeff r.2.2.val (if r.1 = 0 then
    if r.2.1 = 0 then X^h*u else X^h*v+(A*u+B*w)
    else if r.2.1 = 0 then X^h*P*u + X^(h+n)*w
    else X^(h+n)*t + (X^h*P*v+D*u+(P*B-X^n*A)*w))
lemma mapSolves (f : R →+* S) (z : Param h n → R) (b : Selected h n → R)
    (i j : Fin 2) : PowerSeries.map f (solves z b i j) = solves (f ∘ z) (f ∘ b) i j := by
  unfold solves
  split_ifs <;> simp only [map_sub,map_add,map_mul,mapDrop,mapPolyVec,map_pow,map_X] <;> rfl
lemma mapAnswer (f : R →+* S) (z : Param h n → R) (b : Selected h n → R)
    (r : Index L) : f (answer z b r) = answer (f ∘ z) (f ∘ b) r := by
  unfold answer
  dsimp only
  rw [← coeff_map]
  split_ifs <;> simp only [map_add,map_mul,map_sub,mapSolves,mapPolyVec,map_pow,map_X] <;> rfl
lemma extract (r : ℕ) (y : PowerSeries R) {l : ℕ} (a : Fin l → R) (i : Fin l) :
    coeff (r+i.val) (X^r*(polyVec a-dropSeries r y) + y) = a i := by
  rw [map_add,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,map_sub]
  simp [polyVec,dropSeries,coeff_mk,i.isLt]
lemma extract2 (h n : ℕ) (p u : PowerSeries R) {l : ℕ} (a : Fin l → R) (i : Fin l) :
    coeff (h+n+i.val) (X^h*p*u+X^(h+n)*(polyVec a-dropSeries n (p*u))) = a i := by
  rw [pow_add,mul_assoc,mul_assoc,← mul_add,Nat.add_assoc,coeff_X_pow_mul',
    ite_eq_left (by omega),Nat.add_sub_cancel_left,add_comm (p*u)]
  apply extract
lemma selAnswer (e : L = h+(h+n)) (z : Param h n → R) (b : Selected h n → R)
    (c : Selected h n) : answer z b (selRow e c) = b c := by
  rcases c with ⟨j,i|i⟩
  · fin_cases j
    · simp [answer,selRow,solves,coeff_X_pow_mul',polyVec,coeff_mk,i.isLt]
    · simp only [answer,selRow,solves,Fin.zero_eta,Fin.mk_one,ite_true,
        one_ne_zero,ite_false]
      apply extract
  · fin_cases j
    · simp only [answer,selRow,solves,Fin.zero_eta,Fin.mk_one,ite_true,one_ne_zero,ite_false]
      apply extract2
    · simp only [answer,selRow,solves,Fin.zero_eta,Fin.mk_one,ite_true,one_ne_zero,ite_false]
      apply extract
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {R : Type} [CommRing R] {h n L : ℕ}
noncomputable def basisS (c : Selected h n) (r : Selected h n) : R :=
  if r = c then 1 else 0
lemma vecZero (l : ℕ) : polyVec (fun _ : Fin l => (0:R)) = 0 := by
  ext i; simp [polyVec,coeff_mk]
lemma vecOne {l : ℕ} (hl : 0 < l) :
    polyVec (fun i : Fin l => if i = ⟨0,hl⟩ then (1:R) else 0) = 1 := by
  ext i
  by_cases h : i = 0
  · subst i; simp [polyVec,coeff_mk,hl]
  · simp [polyVec,coeff_mk,coeff_one,h,Fin.ext_iff]
lemma dropVec {l : ℕ} (v : Fin l → R) : dropSeries l (polyVec v) = 0 := by
  ext i
  simp [dropSeries,coeff_mk,polyVec]
lemma dropZero (l : ℕ) : dropSeries l (0:PowerSeries R) = 0 := by
  ext i; simp [dropSeries,coeff_mk]
lemma coeffVec {l : ℕ} (v : Fin l → R) (i : Fin l) : coeff i.val (polyVec v) = v i := by
  simp [polyVec,coeff_mk,i.isLt]
lemma readAnswer (e : L = h+(h+n)) (hh : 0 < h) (z : Param h n → R) (i : Param h n) :
    ∃ (r : Index L) (c : Selected h n), answer z (basisS c) r = z i := by
  have ha : 0 < h+n := by omega
  rcases i with i | i | i | i
  · refine ⟨(1,0,⟨h+i.val,by omega⟩),(0,.inl ⟨0,ha⟩),?_⟩
    simp [answer,solves,basisS,vecZero,vecOne,dropVec,dropZero,coeff_X_pow_mul',coeffVec]
  · refine ⟨(0,1,⟨i.val,by omega⟩),(0,.inl ⟨0,ha⟩),?_⟩
    simp [answer,solves,basisS,vecZero,vecOne,dropVec,dropZero,coeffVec]
  · refine ⟨(0,1,⟨i.val,by omega⟩),(0,.inr ⟨0,hh⟩),?_⟩
    simp [answer,solves,basisS,vecZero,vecOne,dropVec,dropZero,coeffVec]
  · refine ⟨(1,1,⟨i.val,by omega⟩),(0,.inl ⟨0,ha⟩),?_⟩
    simp [answer,solves,basisS,vecZero,vecOne,dropVec,dropZero,coeffVec]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {h n L : ℕ}
noncomputable def nMatrix (z : Param h n → k) : RibbonM k :=
  nf h n (fun i => z (.inl i)) (fun i => z (.inr (.inl i)))
    (fun i => z (.inr (.inr (.inl i)))) (fun i => z (.inr (.inr (.inr i))))
noncomputable def inputN (z : Param h n → k) (b : Selected h n → k) (i : Fin 2) : DualNumber (PowerSeries k) :=
  ⟨solves z b i 0,solves z b i 1⟩
noncomputable def projectN (z : Param h n → k) (x : Fin 2 → DualNumber (PowerSeries k)) (r : Index L) : k :=
  jet ((nMatrix z).mulVec x r.1) r.2
set_option maxHeartbeats 1500000 in
lemma projectCalculation (z : Param h n → k) (x : Fin 2 → DualNumber (PowerSeries k))
    (r : Index L) :
    projectN z x r =
  (let P := polyVec fun i : Fin n => z (.inl i)
   let A := polyVec fun i : Fin h => z (.inr (.inl i))
   let B := polyVec fun i : Fin h => z (.inr (.inr (.inl i)))
   let D := polyVec fun i : Fin (h+n) => z (.inr (.inr (.inr i)))
   let u := fst (x 0)
   let v := snd (x 0)
   let w := fst (x 1)
   let t := snd (x 1)
   coeff r.2.2.val (if r.1 = 0 then
     if r.2.1 = 0 then X^h*u else X^h*v+(A*u+B*w)
     else if r.2.1 = 0 then X^h*P*u + X^(h+n)*w
     else X^(h+n)*t + (X^h*P*v+D*u+(P*B-X^n*A)*w))) := by
  have fs {l : ℕ} (p : Fin l → k) : finiteSeries p = polyVec p := rfl
  rcases r with ⟨i,j,l⟩
  unfold projectN jet
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fst_add,fst_mul,fst_mul,snd_add,
    DualNumber.snd_mul,DualNumber.snd_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [nMatrix,nf,pairD,fs,add_comm,add_assoc,add_left_comm]
lemma answerProject (z : Param h n → k) (b : Selected h n → k) (r : Index L) :
    projectN z (inputN z b) r = answer z b r := by
  rw [projectCalculation]
  rfl
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {h n L : ℕ}
noncomputable def projection (z : Param h n → k) (r : Index L) :
    (Fin 2 → DualNumber (PowerSeries k)) →+ k where
  toFun x := projectN z x r
  map_zero' := by simp [projectN,jet]
  map_add' x y := by
    unfold projectN jet
    rw [Matrix.mulVec_add,Pi.add_apply,fst_add,snd_add]
    split <;> rw [map_add]
lemma projectScale (z : Param h n → k) (r : Index L)
    (a : k) (x : Fin 2 → DualNumber (PowerSeries k)) :
    projection z r ((inlHom (PowerSeries k) (PowerSeries k) (C a)) • x) =
      projection z r x * a := by
  change projectN z _ _ = projectN z _ _ * a
  unfold projectN jet
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,fst_mul,DualNumber.snd_mul]
  split <;> simp [coeff_C_mul,mul_comm]
lemma projectFaithful (e : L = h+(h+n)) (z : Param h n → k)
    (x : Fin 2 → DualNumber (PowerSeries k))
    (hx : ∀ i, projection z (selRow e i) x = 0) (r : Index L) :
    projection z r x = 0 := by
  have sel : selectedZero h n ((nMatrix z).mulVec x) := by
    refine ⟨fun i => hx (0,.inl i),fun i => hx (0,.inr i),fun i => hx (1,.inl i),
      fun i => hx (1,.inr i)⟩
  have t : totalZero (h+(h+n)) ((nMatrix z).mulVec x) := faithful _ _ _ _ x sel
  change projectN z x r = 0
  unfold projectN jet
  have lt : r.2.2.val < h+(h+n) := e ▸ r.2.2.isLt
  split
  · exact X_pow_dvd_iff.mp (t r.1).1 _ lt
  · exact X_pow_dvd_iff.mp (t r.1).2 _ lt
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {h n L : ℕ} {I : Type} [Fintype I] [DecidableEq I]
noncomputable def paramGraph (k : Type) [Field k] (E : I ≃ Selected h n)
    (r : Index L) (j : I) : MvPolynomial (Param h n) k :=
  answer MvPolynomial.X (basisS (E j)) r
lemma evalParam (E : I ≃ Selected h n) (z : Param h n → k) (r : Index L) (j : I) :
    MvPolynomial.eval z (paramGraph k E r j) = answer z (basisS (E j)) r := by
  rw [paramGraph,mapAnswer]
  have hz : (MvPolynomial.eval z) ∘ MvPolynomial.X = z := funext (fun i => MvPolynomial.eval_X i)
  have hb : (MvPolynomial.eval z) ∘ basisS (E j) = basisS (E j) := by
    funext i
    simp [basisS,apply_ite (MvPolynomial.eval z)]
  rw [hz,hb]
lemma paramPivot (k : Type) [Field k] (E : I ≃ Selected h n)
    (e : L = h+(h+n)) (i j : I) :
    paramGraph k E (selRow e (E i)) j = (1 : Matrix I I (MvPolynomial (Param h n) k)) i j := by
  rw [paramGraph,selAnswer]
  simp [basisS,Matrix.one_apply]
lemma paramRead (k : Type) [Field k] (E : I ≃ Selected h n) (e : L = h+(h+n))
    (hh : 0 < h) (t : Param h n) : ∃ (r : Index L) (j : I), paramGraph k E r j = MvPolynomial.X t := by
  obtain ⟨r,c,hc⟩ := readAnswer e hh (MvPolynomial.X (R := k)) t
  exact ⟨r,E.symm c,by rw [paramGraph,E.apply_symm_apply,hc]⟩
lemma paramFactor (E : I ≃ Selected h n) (e : L = h+(h+n))
    (z : Param h n → k) (x : Fin 2 → DualNumber (PowerSeries k)) (r : Index L) :
    projectN z x r = ∑ j : I, MvPolynomial.eval z (paramGraph k E r j) *
      projectN z x (selRow e (E j)) := by
  let y := ∑ j : I, inlHom (PowerSeries k) (PowerSeries k)
    (C (projectN z x (selRow e (E j)))) • inputN z (basisS (E j))
  have he (s : Index L) : projection z s y =
      ∑ j : I, answer z (basisS (E j)) s * projectN z x (selRow e (E j)) := by
    unfold y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [projectScale]
    exact congrArg (· * _) (answerProject z (basisS (E j)) s)
  have hz : ∀ i, projection z (selRow e i) (x-y) = 0 := by
    intro i
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [map_sub,he]
    simp [selAnswer,basisS]
    exact sub_self _
  have hr := projectFaithful e z (x-y) hz r
  rw [map_sub,he] at hr
  simp only [evalParam]
  exact sub_eq_zero.mp hr
end RibbonProof

namespace RibbonProof
variable {k : Type} [Field k] [Infinite k] {m q : ℕ}
lemma normKernel (E : Fin (4*m) ≃ Selected (m-q) (2*q))
    (e : 2*m = m-q+(m-q+2*q)) :
    vIdeal (evalJets (k := k) m) (fun _ => True) (normLayer m q) =
      RingHom.ker (MvPolynomial.aeval (conePoly (paramGraph (L:=2*m) k E))) := by
  apply vanChart
  · rintro H ⟨p,a,b,d,rfl⟩ x _ t
    let z : Param (m-q) (2*q) → k := Sum.elim p (Sum.elim a (Sum.elim b d))
    refine pluckerFactor (paramGraph k E) z (fun r j => projectN z (x j) r)
      (Matrix.of fun i j => projectN z (x j) (selRow e (E i))) ?_ t
    exact fun r j => paramFactor E e z (x j) r
  · intro w
    let z := w ∘ some
    refine ⟨nMatrix z,⟨_,_,_,_,rfl⟩,fun j => inputN z (basisS (E j)),trivial,w none,?_⟩
    intro J
    rw [coneEval,evalJets]
    congr 2
    apply Matrix.ext
    intro i j
    exact (answerProject z (basisS (E j)) (J i)).trans (evalParam E z (J i) j).symm

lemma innerDimension {K : Type} [Field K] (inc : PowerSeries k →+* K)
    (hi : Function.Injective inc) (hs : inc PowerSeries.X ≠ 0) (hq : q < m) :
    let I := rawVan inc m (layer inc m q)
    ringKrullDim (MvPolynomial (Fin (4*m) → Fin 2 × Slot (2*m)) k ⧸ I) =
      (↑((3*m+q+1 : ℕ) : ENat) : WithBot ENat) := by
  let E : Fin (4*m) ≃ Selected (m-q) (2*q) := Fintype.equivOfCardEq (by simp [Selected]; omega)
  have e : 2*m = m-q+(m-q+2*q) := by omega
  dsimp only
  rw [innerTransfer inc hi hs m q hq.le,shearCover,normVan hq.le,normKernel E e]
  rw [show 3*m+q = Fintype.card (Param (m-q) (2*q)) by simp [Param];omega]
  exact (coneDimension (paramGraph k E) (fun i => selRow e (E i)) (paramPivot k E e)
    (paramRead k E e (by omega))).2
end RibbonProof

theorem endpointFromHeight : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ),
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
      let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
      let pole := fun (n : ℕ) (x : DualNumber K) =>
        reg n (TrivSqZeroExt.fst x) ∧ reg n (TrivSqZeroExt.snd x)
      let bound := fun (n : ℕ) (g : G) =>
        Matrix.det g = 1 ∧ ∀ i j : Fin 2, pole n (g i j)
      let ordinary := fun (q : ℕ) (g : G) =>
        ∀ i j : Fin 2, reg q (TrivSqZeroExt.fst (g i j))
      let stratum := fun (q : ℕ) (g : G) =>
        bound m g ∧ ordinary q g ∧ (q = 0 ∨ ¬ ordinary (q - 1) g)
      let reached := fun g : G =>
        ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
          (List.ofFn A).prod = g * B
      let rows := Fin 2 × Fin 2 × Fin (2 * m)
      let idx := Fin (4 * m) → rows
      let cols := Fin (4 * m) → Fin 2 → DualNumber K
      let coord := fun (y : Fin 2 → DualNumber K) (j : rows) =>
        let u := if j.2.1 = 0 then TrivSqZeroExt.fst (y j.1)
                 else TrivSqZeroExt.snd (y j.1)
        if h : ∃ x : PowerSeries k, inc x = s ^ m * u
        then PowerSeries.coeff j.2.2.val (Classical.choose h)
        else 0
      let pl := fun (g : G) (x : cols) (a : k) (J : idx) =>
        a * Matrix.det (Matrix.of (fun (r c : Fin (4 * m)) =>
          coord (Matrix.mulVec g (x c)) (J r)))
      let van : (G → Prop) → Ideal (MvPolynomial idx k) := fun P =>
        ⨅ g : {g : G // P g},
          ⨅ x : {x : cols // ∀ c i, pole 0 (x c i)},
            ⨅ a : k, RingHom.ker (MvPolynomial.eval (pl g.val x.val a))
      let dim := fun I : Ideal (MvPolynomial idx k) =>
        ringKrullDim (MvPolynomial idx k ⧸ I)
      (m ≠ 0 → (∀ J ∈ (van (bound m)).minimalPrimes, (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤ dim J)) →
      (van (bound m)).IsPrime ∧
      dim (van (bound m)) = (↑((4 * m + 1 : ℕ) : ENat) : WithBot ENat) ∧
      (∀ q : ℕ, q ≤ m →
        dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
      (∀ g : G, reached g → bound m g) ∧
      (∀ g : G, stratum m g → reached g) ∧
      van reached = van (bound m)) := by


  classical
  intro k _ _ _ m K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim lower
  apply endpointFromInterior k m
  intro hm
  have hi : Function.Injective inc := IsFractionRing.injective (PowerSeries k) K
  have hs : inc PowerSeries.X ≠ 0 := (map_ne_zero_iff inc hi).mpr PowerSeries.X_ne_zero
  exact ⟨fun q hq => RibbonProof.innerDimension inc hi hs hq,lower hm⟩
end LiuRibbon39
