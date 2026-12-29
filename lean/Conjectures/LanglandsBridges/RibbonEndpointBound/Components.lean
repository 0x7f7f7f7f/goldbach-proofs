import Conjectures.LanglandsBridges.RibbonEndpointBound.Layers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 39.14(2), pp. 2227 and 2229.
   The chart projecting to degrees 0 through m-1 uses 8m scalar
   parameters and 4m determinant equations. The ordinary shear point
   meets this chart in every layer. Minimal primes can thus be tested
   here. The auxiliary inverse variable cuts out the open subset. -/

namespace LiuRibbon39


namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R : Type} [CommRing R] {m : ℕ}
def lo (m : ℕ) (x : PowerSeries R) : Prop :=
  ∀ i, m ≤ i → coeff i x = 0
lemma loAdd {a b : PowerSeries R} (ha : lo m a) (hb : lo m b) : lo m (a+b) :=
  fun i hi => by rw [map_add,ha i hi,hb i hi,zero_add]
lemma loSub {a b : PowerSeries R} (ha : lo m a) (hb : lo m b) : lo m (a-b) :=
  fun i hi => by rw [map_sub,ha i hi,hb i hi,sub_zero]
lemma loShift {a : PowerSeries R} (ha : lo m a) : lo (2*m) (X^m*a) := by
  intro i hi
  rw [coeff_X_pow_mul',ite_eq_left (by omega),ha _ (by omega)]
lemma loMul {a b : PowerSeries R} (ha : lo m a) (hb : lo m b) : lo (2*m) (a*b) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨x,y⟩ h
  have e : x+y = i := Finset.mem_antidiagonal.mp h
  by_cases hx : m ≤ x
  · simp [ha x hx]
  · simp [hb y (by omega)]
lemma loDiv {a : PowerSeries R} (ha : lo m a) (hd : X^m ∣ a) : a = 0 := by
  ext i
  rw [map_zero]
  rcases lt_or_ge i m with h|h
  · exact X_pow_dvd_iff.mp hd i h
  · exact ha i h
abbrev DSeries (R : Type) [CommRing R] := DualNumber (PowerSeries R)
def shortD (m : ℕ) (a : DSeries R) := lo m (fst a) ∧ lo m (snd a)
noncomputable def sD (R : Type) [CommRing R] (m : ℕ) : DSeries R :=
  inlHom (PowerSeries R) (PowerSeries R) (X^m)
lemma minusShort {a b : DSeries R} (ha : shortD m a) (hb : shortD m b) :
    shortD m (a-b) :=
  ⟨loSub ha.1 hb.1,loSub ha.2 hb.2⟩
lemma plusShort {a b : DSeries R} (ha : shortD m a) (hb : shortD m b) :
    shortD m (a+b) :=
  ⟨loAdd ha.1 hb.1,loAdd ha.2 hb.2⟩
lemma shiftShort {a : DSeries R} (ha : shortD m a) :
    shortD (2*m) (sD R m*a) := by
  refine ⟨loShift ha.1,?_⟩
  rw [DualNumber.snd_mul]
  change lo _ (X^m*snd a + (0:PowerSeries R)*fst a)
  rw [zero_mul,add_zero];exact loShift ha.2
lemma mulShort {a b : DSeries R} (ha : shortD m a) (hb : shortD m b) :
    shortD (2*m) (a*b) :=
  ⟨loMul ha.1 hb.1,loAdd (loMul ha.1 hb.2) (loMul ha.2 hb.1)⟩
lemma zeroShort {a : DSeries R} (ha : shortD m a) (hd : sD R m ∣ a) : a = 0 := by
  obtain ⟨b,rfl⟩ := hd
  apply TrivSqZeroExt.ext
  · exact loDiv ha.1 ⟨fst b,rfl⟩
  · apply loDiv ha.2
    rw [DualNumber.snd_mul]
    change X^m ∣ X^m*snd b + (0:PowerSeries R)*fst b
    rw [zero_mul,add_zero];exact dvd_mul_right _ _
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R : Type} [CommRing R] {m : ℕ}
abbrev DB (R : Type) [CommRing R] := Matrix (Fin 2) (Fin 2) (DSeries R)
abbrev BParam (m : ℕ) := Fin 2 × Fin 2 × Fin 2 × Fin m
noncomputable def smallB (z : BParam m → R) : DB R :=
  Matrix.of fun i j => ⟨polyVec (fun l : Fin m => z (i,j,0,l)),polyVec (fun l : Fin m => z (i,j,1,l))⟩
noncomputable def bigB (z : BParam m → R) : DB R := sD R m • (1 : DB R) + smallB z
lemma shortVec (v : Fin m → R) : lo m (polyVec v) := by
  intro i hi
  simp [polyVec,coeff_mk,not_lt.mpr hi]
lemma shortB (z : BParam m → R) (i j) : shortD m (smallB z i j) :=
  ⟨shortVec (fun l : Fin m => z (i,j,0,l)),shortVec (fun l : Fin m => z (i,j,1,l))⟩
lemma detShort (z : BParam m → R) :
    shortD (2*m) ((bigB z).det - sD R (2*m)) := by
  have e : sD R (2*m) = sD R m * sD R m := by
    unfold sD;rw [← map_mul,← pow_add,two_mul]
  have h : (bigB z).det - sD R (2*m) =
      sD R m*smallB z 0 0 + sD R m*smallB z 1 1 +
      (smallB z 0 0 * smallB z 1 1 - smallB z 0 1 * smallB z 1 0) := by
    simp [bigB,Matrix.det_fin_two,e];ring
  rw [h]
  exact plusShort (plusShort (shiftShort (shortB z _ _)) (shiftShort (shortB z _ _)))
    (minusShort (mulShort (shortB z _ _) (shortB z _ _)) (mulShort (shortB z _ _) (shortB z _ _)))
lemma detCriterion (z : BParam m → R) (hd : sD R (2*m) ∣ (bigB z).det) :
    (bigB z).det = sD R (2*m) :=
  sub_eq_zero.mp (zeroShort (detShort z) (dvd_sub hd (dvd_refl _)))
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
noncomputable def dMap (f : R →+* S) : DSeries R →+* DSeries S where
  toFun a := ⟨PowerSeries.map f (fst a),PowerSeries.map f (snd a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext (map_add (PowerSeries.map f) (fst x) (fst y)) (map_add (PowerSeries.map f) (snd x) (snd y))
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (PowerSeries.map f) (fst x) (fst y)
    · change PowerSeries.map f (fst x*snd y + snd x*fst y) = _
      rw [map_add,map_mul,map_mul];rfl
noncomputable def entryD (a : DSeries R) (j : Fin 2) (i : ℕ) :=
  coeff i (if j = 0 then fst a else snd a)
lemma dCoeff (f : R →+* S) (a : DSeries R) (j : Fin 2) (i : ℕ) :
    f (entryD a j i) = entryD (dMap f a) j i := by
  unfold entryD
  split <;> rw [← coeff_map] <;> rfl
lemma dS (f : R →+* S) (i : ℕ) : dMap f (sD R i) = sD S i := by
  apply TrivSqZeroExt.ext
  · change PowerSeries.map f (X^i) = X^i
    rw [map_pow,map_X]
  · exact map_zero (PowerSeries.map f)
lemma dBig (f : R →+* S) (z : BParam m → R) :
    (dMap f).mapMatrix (bigB z) = bigB (f ∘ z) := by
  have h (i j) : dMap f (smallB z i j) = smallB (f ∘ z) i j := by
    apply TrivSqZeroExt.ext
    · exact mapPolyVec f (fun l : Fin m => z (i,j,0,l))
    · exact mapPolyVec f (fun l : Fin m => z (i,j,1,l))
  apply Matrix.ext
  intro i j
  change dMap f (bigB z i j) = _
  simp [bigB,Matrix.one_apply,h,dS,apply_ite (dMap f)]
noncomputable def bigEqs (k : Type) [Field k] (m : ℕ) (r : Fin 2 × Fin (2*m)) :
    MvPolynomial (BParam m) k := entryD (bigB MvPolynomial.X).det r.1 r.2.val
lemma bigZero {k : Type} [Field k] (z : BParam m → k) :
    (∀ r, MvPolynomial.eval z (bigEqs k m r) = 0) ↔ (bigB z).det = sD k (2*m) := by
  have e (r : Fin 2 × Fin (2*m)) : MvPolynomial.eval z (bigEqs k m r) =
      entryD (bigB z).det r.1 r.2.val := by
    rw [bigEqs,dCoeff,RingHom.map_det,dBig,show (MvPolynomial.eval z) ∘ MvPolynomial.X = z
      from funext (fun i => MvPolynomial.eval_X i)]
  simp only [e]
  constructor
  · intro he
    apply detCriterion
    have h0 : X^(2*m) ∣ fst (bigB z).det :=
      X_pow_dvd_iff.mpr (fun i hi => he (0,⟨i,hi⟩))
    have h1 : X^(2*m) ∣ snd (bigB z).det :=
      X_pow_dvd_iff.mpr (fun i hi => he (1,⟨i,hi⟩))
    obtain ⟨a,ha⟩ := h0
    obtain ⟨b,hb⟩ := h1
    refine ⟨⟨a,b⟩,TrivSqZeroExt.ext ha ?_⟩
    change _ = X^(2*m)*b + (0:PowerSeries k)*a
    rw [zero_mul,add_zero,hb]
  · intro hd r
    rw [hd,entryD]
    split
    · change coeff _ ((X:PowerSeries k)^(2*m)) = 0
      rw [coeff_X_pow,ite_eq_right r.2.isLt.ne]
    · exact map_zero _
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R : Type} [CommRing R] {m : ℕ}
noncomputable def cd (a b : R) : DSeries R := ⟨C a,C b⟩
noncomputable def initD (R : Type) [CommRing R] (i j l : Fin 2) : DSeries R :=
  if l = i then cd (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) else 0
noncomputable def adjust (m : ℕ) (v : Fin 2 → DSeries R) (i : Fin 2) :=
  cd (coeff (m-1) (fst (v i))) (coeff (m-1) (snd (v i)))
noncomputable def makeCol (z : BParam m → R) (i j : Fin 2) : ℕ → Fin 2 → DSeries R
  | 0 => initD R i j
  | r+1 =>
    let u := makeCol z i j r
    sD R 1 • u - adjust m ((bigB z).mulVec u)
noncomputable def bigOut (z : BParam m → R) (c : Index m) :=
  (bigB z).mulVec (makeCol z c.1 c.2.1 c.2.2.val)
lemma shortConst {x : DSeries R} (hx : shortD m x) (a b : R) :
    shortD m (x*cd a b) := by
  constructor
  · intro n hn
    change coeff _ (fst x * C a) = 0
    rw [coeff_mul_C,hx.1 n hn,zero_mul]
  · intro n hn
    change coeff _ (fst x * C b + snd x * C a) = 0
    rw [map_add,coeff_mul_C,coeff_mul_C,hx.1 n hn,hx.2 n hn,zero_mul,zero_mul,add_zero]
lemma highProd (z : BParam m → R) (u : Fin 2 → DSeries R)
    (hu : ∀ i, ∃ a b, u i = cd a b) (i : Fin 2) (j : Fin 2) (n : ℕ) :
    entryD ((bigB z).mulVec u i) j (m+n) = entryD (u i) j n := by
  have h : shortD m ((smallB z).mulVec u i) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    obtain ⟨a,b,ha⟩ := hu 0
    obtain ⟨c,d,hc⟩ := hu 1
    rw [ha,hc]
    exact plusShort (shortConst (shortB z _ _) _ _) (shortConst (shortB z _ _) _ _)
  rw [bigB,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,entryD,entryD,fst_add,snd_add,fst_mul,DualNumber.snd_mul]
  split
  · rw [map_add,h.1 _ (by omega),add_zero]
    change coeff _ (X^m*fst (u i)) = _
    rw [coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · rw [map_add,h.2 _ (by omega),add_zero]
    change coeff _ (X^m*snd (u i)+ (0:PowerSeries R)*fst (u i)) = _
    rw [zero_mul,add_zero,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R : Type} [CommRing R] {m : ℕ}
def highRow (c : Index m) : Index (2*m) :=
  (c.1,c.2.1,⟨m+c.2.2.val,by omega⟩)
lemma eConst (a b : R) (j : Fin 2) (n : ℕ) :
    entryD (cd a b) j n = if n = 0 then (if j = 0 then a else b) else 0 := by
  unfold entryD cd
  split <;> simp [coeff_C]
lemma eShift (a : DSeries R) (j : Fin 2) (n : ℕ) (hn : 0 < n) :
    entryD (sD R 1 * a) j n = entryD a j (n-1) := by
  unfold entryD
  rw [fst_mul,DualNumber.snd_mul]
  split
  · change coeff _ (X^1 * fst a) = _
    rw [coeff_X_pow_mul',ite_eq_left (show 1 ≤ n from hn)]
  · change coeff _ (X^1 * snd a + (0:PowerSeries R)*fst a) = _
    rw [zero_mul,add_zero,coeff_X_pow_mul',ite_eq_left (show 1 ≤ n from hn)]
lemma eSub (a b : DSeries R) (j : Fin 2) (n : ℕ) :
    entryD (a-b) j n = entryD a j n - entryD b j n := by
  unfold entryD
  rw [fst_sub,snd_sub]
  split <;> rw [map_sub]
lemma initConst (i j l : Fin 2) : ∃ a b, initD R i j l = cd a b := by
  unfold initD
  split
  · exact ⟨_,_,rfl⟩
  · exact ⟨0,0,by simp [cd];rfl⟩
lemma bigKronecker (z : BParam m → R) (hm : 0 < m) (i j l u : Fin 2) (r n : ℕ) :
    entryD ((bigB z).mulVec (makeCol z i j r) l) u (m+n) =
      if l = i ∧ u = j ∧ n = r then 1 else 0 := by
  induction r generalizing n with
  | zero =>
    rw [makeCol,highProd z _ (initConst i j)]
    by_cases h : l = i
    · subst l
      rw [initD,ite_eq_left rfl,eConst]
      fin_cases u <;> fin_cases j <;> simp
    · simp [initD,h,entryD]
  | succ r ih =>
    rw [makeCol,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,eSub,eShift _ _ _ (by omega),highProd z (adjust m ((bigB z).mulVec (makeCol z i j r))) (fun _ => ⟨_,_,rfl⟩)]
    cases n with
    | zero =>
      rw [adjust,eConst]
      by_cases hu : u = 0 <;> simp [entryD,hu]
    | succ n =>
      rw [adjust,eConst,show m+n.succ-1 = m+n by omega,ih]
      simp
lemma bigIdentity (z : BParam m → R) (i j : Index m) :
    entryD (bigOut z j i.1) i.2.1 (m+i.2.2.val) = if i = j then 1 else 0 := by
  rw [bigOut,bigKronecker _ (by have := i.2.2.isLt; omega)]
  simp [Prod.ext_iff,Fin.ext_iff]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
lemma mapCd (f : R →+* S) (a b : R) : dMap f (cd a b) = cd (f a) (f b) := by
  apply TrivSqZeroExt.ext
  · exact map_C _ _
  · exact map_C _ _
lemma mapBAction (f : R →+* S) (z : BParam m → R) (v : Fin 2 → DSeries R) (i) :
    dMap f ((bigB z).mulVec v i) = (bigB (f ∘ z)).mulVec (fun j => dMap f (v j)) i := by
  rw [← dBig]
  simp [Matrix.mulVec,dotProduct]
lemma mapColumn (f : R →+* S) (z : BParam m → R) (i j : Fin 2) (r : ℕ) (l : Fin 2) :
    dMap f (makeCol z i j r l) = makeCol (f ∘ z) i j r l := by
  induction r generalizing l with
  | zero => simp [makeCol,initD,mapCd,apply_ite (dMap f),apply_ite f]
  | succ r ih =>
    rw [makeCol,makeCol,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,map_sub,map_mul,dS,ih,adjust,adjust,mapCd]
    have e := mapBAction f z (makeCol z i j r) l
    simp only [ih] at e
    rw [← e]
    rw [← coeff_map,← coeff_map];rfl
lemma mapOutput (f : R →+* S) (z : BParam m → R) (i : Index m) (j : Fin 2) :
    dMap f (bigOut z i j) = bigOut (f ∘ z) i j := by
  simp only [bigOut,mapBAction,mapColumn]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {R : Type} [CommRing R] {m : ℕ}
lemma basisInput (i : Fin 2) :
    initD R i 0 = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [initD,cd]
    rfl
  · simp [initD,h,Pi.single_eq_of_ne h]
lemma bigReadEntry (z : BParam m → R) (t : BParam m) :
    entryD (bigOut z (t.2.1,0,⟨0,by have := t.2.2.2.isLt;omega⟩) t.1)
      t.2.2.1 t.2.2.2.val = z t := by
  obtain ⟨i,j,l,r⟩ := t
  change entryD ((bigB z).mulVec (makeCol z j 0 0) i) l r.val = _
  rw [makeCol,basisInput,Matrix.mulVec_single_one]
  change entryD (bigB z i j) l r.val = _
  have ee : smallB z i j = (⟨polyVec (fun t : Fin m => z (i,j,0,t)),
      polyVec (fun t : Fin m => z (i,j,1,t))⟩ : DSeries R) := rfl
  rw [bigB,Matrix.add_apply,entryD,fst_add,snd_add,ee]
  by_cases hi : i = j
  · subst j
    fin_cases l <;> simp [entryD,bigB,smallB,polyVec,sD,coeff_mk,coeff_X_pow,r.isLt,r.isLt.ne]
  · fin_cases l <;> simp [entryD,bigB,smallB,polyVec,sD,coeff_mk,Matrix.one_apply,hi,r.isLt]
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] {m : ℕ}
noncomputable def bigE (m : ℕ) : Fin (4*m) ≃ Index m :=
  Fintype.equivOfCardEq (by simp [Index];omega)
noncomputable def bp (m : ℕ) (i : Fin (4*m)) := highRow (bigE m i)
noncomputable def bigGraph (k : Type) [Field k] (m : ℕ) (r : Index (2*m))
    (c : Fin (4*m)) : MvPolynomial (BParam m) k :=
  entryD (bigOut MvPolynomial.X (bigE m c) r.1) r.2.1 r.2.2.val
lemma bigPivot (k : Type) [Field k] (m : ℕ) (i j : Fin (4*m)) :
    bigGraph k m (bp m i) j =
      (1 : Matrix (Fin (4*m)) (Fin (4*m)) (MvPolynomial (BParam m) k)) i j := by
  unfold bigGraph bp highRow
  simp only [bigIdentity,Equiv.apply_eq_iff_eq,Matrix.one_apply]
lemma bigRead (k : Type) [Field k] (m : ℕ) (t : BParam m) :
    ∃ r j, bigGraph k m r j = X t := by
  have ht := t.2.2.2.isLt
  let c : Index m := (t.2.1,0,⟨0,by omega⟩)
  refine ⟨(t.1,t.2.2.1,⟨t.2.2.2.val,by omega⟩),(bigE m).symm c,?_⟩
  rw [bigGraph,Equiv.apply_symm_apply]
  exact bigReadEntry X t
lemma bigEval (z : BParam m → k) (r : Index (2*m)) (c : Fin (4*m)) :
    eval z (bigGraph k m r c) = jet (bigOut z (bigE m c) r.1) r.2 := by
  rw [bigGraph,dCoeff,mapOutput,show (eval z) ∘ X = z from funext (fun i => eval_X i)]
  rfl
lemma bigRealize (w : Option (BParam m) → k) :
    (fun i => eval w (conePoly (bigGraph k m) i)) =
    evalJets m (bigB (w ∘ some))
      (fun c => makeCol (w ∘ some) (bigE m c).1 (bigE m c).2.1 (bigE m c).2.2.val) (w none) := by
  funext J
  simp only [coneEval,bigEval]
  rfl
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {m : ℕ}
lemma splitGap (m : ℕ) (a : PowerSeries k) (h : ∀ i : Fin m, coeff (m+i.val) a = 0) :
    ∃ b, a = polyVec (fun i : Fin m => coeff i.val a) + X^(2*m)*b := by
  have hd : X^(2*m) ∣ a-polyVec (fun i : Fin m => coeff i.val a) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,polyVec,coeff_mk]
    by_cases he : i < m
    · simp [he]
    · rw [dite_eq_right he,sub_zero]
      simpa [Nat.add_sub_of_le (not_lt.mp he)] using h ⟨i-m,by omega⟩
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,by rw [← hb];ring⟩
noncomputable def part (m : ℕ) (a : DSeries k) : DSeries k :=
  ⟨polyVec (fun i : Fin m => coeff i.val (fst a)),polyVec (fun i : Fin m => coeff i.val (snd a))⟩
lemma lowPart (m : ℕ) (a : DSeries k) : shortD m (part m a) :=
  ⟨shortVec (fun i : Fin m => coeff i.val (fst a)),shortVec (fun i : Fin m => coeff i.val (snd a))⟩
lemma splitD (m : ℕ) (a : DSeries k)
    (h : ∀ j, ∀ i : Fin m, entryD a j (m+i.val) = 0) :
    ∃ b, a = part m a + sD k (2*m)*b := by
  obtain ⟨x,hx⟩ := splitGap m (fst a) (fun i => h 0 i)
  obtain ⟨y,hy⟩ := splitGap m (snd a) (fun i => h 1 i)
  refine ⟨⟨x,y⟩,TrivSqZeroExt.ext hx ?_⟩
  change _ = snd (part m a) + (X^(2*m)*y+(0:PowerSeries k)*x)
  rw [zero_mul,add_zero]
  exact hy
lemma noTor (m : ℕ) (x : DSeries k) (hx : sD k m * x = 0) : x = 0 := by
  apply TrivSqZeroExt.ext
  · exact (mul_eq_zero.mp (show (X:PowerSeries k)^m * fst x = 0 from congrArg fst hx)).resolve_left
      (pow_ne_zero _ X_ne_zero)
  · have he : X^m * snd x + (0:PowerSeries k) * fst x = 0 := congrArg snd hx
    rw [zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero)
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {m : ℕ}
lemma adjSmall (z : BParam m → k) (x : Fin 2 → DSeries k)
    (hx : ∀ i, shortD m (x i)) (i) :
    shortD (2*m) ((bigB z).adjugate.mulVec x i) := by
  have h0 : (bigB z).adjugate.mulVec x 0 =
      sD k m*x 0 + smallB z 1 1*x 0 - smallB z 0 1*x 1 := by
    simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,bigB];ring
  have h1 : (bigB z).adjugate.mulVec x 1 =
      sD k m*x 1 + smallB z 0 0*x 1 - smallB z 1 0*x 0 := by
    simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,bigB];ring
  fin_cases i
  · change shortD _ ((bigB z).adjugate.mulVec x 0)
    rw [h0]
    exact minusShort (plusShort (shiftShort (hx _)) (mulShort (shortB z _ _) (hx _)))
      (mulShort (shortB z _ _) (hx _))
  · change shortD _ ((bigB z).adjugate.mulVec x 1)
    rw [h1]
    exact minusShort (plusShort (shiftShort (hx _)) (mulShort (shortB z _ _) (hx _)))
      (mulShort (shortB z _ _) (hx _))

lemma bigFaithful (z : BParam m → k) (hd : (bigB z).det = sD k (2*m))
    (x : Fin 2 → DSeries k) (hx : ∀ i : Index m,
      entryD ((bigB z).mulVec x i.1) i.2.1 (m+i.2.2.val) = 0)
    (r : Index (2*m)) : jet ((bigB z).mulVec x r.1) r.2 = 0 := by
  let v := (bigB z).mulVec x
  let u := fun i => part m (v i)
  choose w hw using fun i => splitD m (v i) (fun j l => hx (i,j,l))
  have he : u = (bigB z).mulVec x - sD k (2*m) • w := by
    funext i
    exact eq_sub_iff_add_eq.mpr (hw i).symm
  have h0 : (bigB z).adjugate.mulVec u = 0 := by
    have hy := congrArg (fun x => (bigB z).adjugate.mulVec x) he
    simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      hd,Matrix.smul_mulVec,Matrix.one_mulVec,← smul_sub] at hy
    funext i
    apply zeroShort (adjSmall z u (fun j => lowPart m _) i)
    rw [hy,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  have hz := congrArg (fun y => (bigB z).mulVec y) h0
  simp only [Matrix.mulVec_mulVec,Matrix.mul_adjugate,hd,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_zero] at hz
  have hu : u r.1 = 0 := noTor _ _ (congrFun hz r.1)
  change jet (v r.1) r.2 = 0
  rw [hw r.1]
  change jet (u r.1 + _) r.2 = 0
  unfold sD
  rw [jetShift,hu]
  simp [jet]
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {m : ℕ}
noncomputable def pr (H : DB k) (r : Index (2*m)) :
    (Fin 2 → DSeries k) →+ k where
  toFun x := jet (H.mulVec x r.1) r.2
  map_zero' := by simp [jet]
  map_add' x y := by
    unfold jet
    rw [Matrix.mulVec_add,Pi.add_apply,fst_add,snd_add]
    split <;> rw [map_add]
noncomputable def linCol (x : Fin (4*m) → Fin 2 → DSeries k) (c : Fin (4*m) → k) :=
  ∑ i, inlHom (PowerSeries k) (PowerSeries k) (C (c i)) • x i
lemma prLin (H : DB k) (r : Index (2*m)) (x : Fin (4*m) → Fin 2 → DSeries k)
    (c : Fin (4*m) → k) : pr (m:=m) H r (linCol x c) = ∑ i, pr (m:=m) H r (x i) * c i := by
  rw [linCol,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change jet (H.mulVec _ r.1) r.2 = jet (H.mulVec (x i) r.1) r.2 * c i
  unfold jet
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,fst_mul,DualNumber.snd_mul]
  split <;> simp [mul_comm]
lemma prFactor (z : BParam m → k) (hd : (bigB z).det = sD k (2*m))
    (x : Fin 2 → DSeries k) (r : Index (2*m)) :
    pr (m:=m) (bigB z) r x = ∑ j, MvPolynomial.eval z (bigGraph k m r j) *
      pr (m:=m) (bigB z) (bp m j) x := by
  let u (c : Fin (4*m)) := makeCol z (bigE m c).1 (bigE m c).2.1 (bigE m c).2.2.val
  let y := linCol u (fun j => pr (m:=m) (bigB z) (bp m j) x)
  have he (s : Index (2*m)) : pr (m:=m) (bigB z) s y =
      ∑ j, MvPolynomial.eval z (bigGraph k m s j) * pr (m:=m) (bigB z) (bp m j) x := by
    rw [prLin]
    simp only [bigEval]
    rfl
  have hs (i : Index m) : pr (m:=m) (bigB z) (highRow i) (x-y) = 0 := by
    obtain ⟨j,rfl⟩ := (bigE m).surjective i
    change pr (m:=m) (bigB z) (bp m j) (x-y) = 0
    rw [map_sub,he]
    simp [bigPivot,Matrix.one_apply,apply_ite (MvPolynomial.eval z)]
  rw [← he]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact bigFaithful z hd _ hs r
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {m : ℕ}
lemma chooseColumn (H : DB k) (x : Fin (4*m) → Fin 2 → DSeries k) (a : k)
    (hp : evalJets m H x a (bp m) ≠ 0) (b : Index m → k) :
    ∃ v : Fin 2 → DSeries k, ∀ i : Index m, pr (m:=m) H (highRow i) v = b i := by
  classical
  let M : Matrix (Fin (4*m)) (Fin (4*m)) k :=
    Matrix.of fun i j => pr (m:=m) H (bp m i) (x j)
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hp)
  let y := (M⁻¹).mulVec (b ∘ bigE m)
  refine ⟨linCol x y,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := (bigE m).surjective i
  rw [prLin]
  change M.mulVec ((M⁻¹).mulVec (b ∘ bigE m)) j = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec]
  rfl

lemma recoverBig (H : DB k) (x : Fin (4*m) → Fin 2 → DSeries k) (a : k)
    (hm : 0 < m) (hd : H.det = sD k (2*m)) (hp : evalJets m H x a (bp m) ≠ 0) :
    ∃ z : BParam m → k, (bigB z).det = sD k (2*m) ∧ ∃ W : DB k, H = bigB z * W := by
  classical
  let U : DB k := sD k m • (1 : DB k)
  choose v hv using fun j : Fin 2 =>
    chooseColumn H x a hp (fun i => entryD (U i.1 j) i.2.1 (m+i.2.2.val))
  let V : DB k := Matrix.of fun i j => v j i
  let T := H*V-U
  have ht (i j l) (r : Fin m) : entryD (T i j) l (m+r.val) = 0 := by
    rw [show T i j = (H*V) i j-U i j from rfl,eSub]
    exact sub_eq_zero.mpr (hv j (i,l,r))
  choose w hw using fun i j => splitD m (T i j) (ht i j)
  let W := Matrix.of w
  let z : BParam m → k := fun t => entryD (T t.1 t.2.1) t.2.2.1 t.2.2.2.val
  have hs (i j) : smallB z i j = part m (T i j) := rfl
  have he : H*V-U = smallB z + sD k (2*m) • W := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,hs]
    exact hw i j
  let N := V-H.adjugate*W
  have hsw : (sD k (2*m) • (1 : DB k)) * W = sD k (2*m) • W := by
    ext i j : 1
    simp [Matrix.mul_apply,Matrix.one_apply,ite_mul]
  have hn : H*N = bigB z := by
    rw [show H*N = H*V-H*(H.adjugate*W) from mul_sub _ _ _,← mul_assoc,Matrix.mul_adjugate,
      hd,hsw,sub_eq_iff_eq_add.mp he]
    change _ = U + smallB z
    abel
  have hz : (bigB z).det = sD k (2*m) := by
    apply detCriterion
    rw [← hn,Matrix.det_mul,hd]
    exact dvd_mul_right _ _
  have hN : N.det = 1 := by
    apply sub_eq_zero.mp
    apply noTor (2*m)
    rw [mul_sub,mul_one,← hd,← Matrix.det_mul,hn,hz,hd,sub_self]
  exact ⟨z,hz,N.adjugate,by rw [← hn,mul_assoc,Matrix.mul_adjugate,hN,one_smul,mul_one]⟩
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] {m : ℕ}
lemma bigCover (H : DB k) (x : Fin (4*m) → Fin 2 → DSeries k) (a : k)
    (hm : 0 < m) (hd : H.det = sD k (2*m)) (hp : evalJets m H x a (bp m) ≠ 0) :
    ∃ w : Option (BParam m) → k, (bigB (w ∘ some)).det = sD k (2*m) ∧
      evalJets m H x a = fun i => eval w (conePoly (bigGraph k m) i) := by
  obtain ⟨z,hz,W,hw⟩ := recoverBig H x a hm hd hp
  let y (c) := W.mulVec (x c)
  let D : Matrix (Fin (4*m)) (Fin (4*m)) k :=
    Matrix.of fun i j => pr (m:=m) (bigB z) (bp m i) (y j)
  refine ⟨fun t => t.elim (a*D.det) z,hz,?_⟩
  funext J
  rw [coneEval]
  have he : (Matrix.of fun i j => jet (H.mulVec (x j) (J i).1) (J i).2) =
      (Matrix.of fun i j => eval z (bigGraph k m (J i) j))*D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply,hw,← Matrix.mulVec_mulVec]
    exact prFactor z hz (y j) (J i)
  rw [evalJets,he,Matrix.det_mul,← mul_assoc,mul_right_comm a]
  rfl
end RibbonProof

namespace RibbonProof
open PowerSeries TrivSqZeroExt
variable {k : Type} [Field k] {m q : ℕ}
lemma fromSmall (Y : DB k) (h : ∀ i j, shortD m (Y i j)) :
    ∃ z : BParam m → k, smallB z = Y := by
  let z : BParam m → k := fun t => entryD (Y t.1 t.2.1) t.2.2.1 t.2.2.2.val
  refine ⟨z,?_⟩
  apply Matrix.ext
  intro i j
  change part m (Y i j) = Y i j
  apply TrivSqZeroExt.ext
  · ext l
    change coeff l (polyVec (fun r : Fin m => coeff r.val (fst (Y i j)))) = _
    by_cases hl : l < m
    · simp [polyVec,coeff_mk,hl]
    · simp [polyVec,coeff_mk,hl,(h i j).1 l (not_lt.mp hl)]
  · ext l
    change coeff l (polyVec (fun r : Fin m => coeff r.val (snd (Y i j)))) = _
    by_cases hl : l < m
    · simp [polyVec,coeff_mk,hl]
    · simp [polyVec,coeff_mk,hl,(h i j).2 l (not_lt.mp hl)]
lemma shearPoint (k : Type) [Field k] (hq : q ≤ m) :
    ∃ z : BParam m → k, fullLayer m q (bigB z) := by
  let b : PowerSeries k := if q = 0 then 0 else 1
  let y := inlHom (PowerSeries k) (PowerSeries k) (X^(m-q)*b)
  let Y : DB k := !![0,y;0,0]
  have hzero : shortD m (0:DSeries k) := ⟨fun _ _ => map_zero _,fun _ _ => map_zero _⟩
  have hy : shortD m y := by
    refine ⟨?_,fun _ _ => map_zero _⟩
    intro i hi
    change coeff i (X^(m-q)*b) = 0
    by_cases hz : q = 0
    · simp [b,hz]
    · simp [b,hz,coeff_X_pow,show i ≠ m-q by omega]
  obtain ⟨z,hz⟩ := fromSmall Y (m:=m) (by
    intro i j; fin_cases i <;> fin_cases j <;> first | exact hzero | exact hy)
  let U : MatO k := !![X^q,b;0,X^q]
  refine ⟨z,U,⟨?_,?_,?_⟩,?_⟩
  · simp [bigB,hz,Y,Matrix.det_fin_two,sD,deltaA,two_mul]
    rw [pow_add];exact (map_mul (inlHom (PowerSeries k) (PowerSeries k)) (X^m) (X^m)).symm
  · simp [U,Matrix.det_fin_two,← pow_add,two_mul]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bigB,hz,Y,U,y,sD,← pow_add,Nat.sub_add_cancel hq]
  · by_cases h : q = 0
    · exact ⟨0,0,by simp [U,h]⟩
    · exact ⟨0,1,by simp [U,b,h]⟩
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T : Type} [Field k] [Fintype T]
lemma evalHeight (z : T → k) :
    (Fintype.card T : ℕ) ≤ (RingHom.ker (eval z)).height := by
  classical
  let F (s : Finset T) : MvPolynomial T k →ₐ[k] MvPolynomial T k :=
    aeval (fun t => if t ∈ s then C (z t) else X t)
  have step (s : Finset T) (t : T) (ht : t ∉ s) :
      RingHom.ker (F s) < RingHom.ker (F (insert t s)) := by
    have h : (F (insert t s)).comp (F s) = F (insert t s) := by
      ext i
      by_cases hi : i ∈ s <;> simp [F,hi]
    constructor
    · intro p hp
      rw [RingHom.mem_ker,← h,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
    · intro he
      have ht' : X t - C (z t) ∈ RingHom.ker (F (insert t s)) := by
        simp [RingHom.mem_ker,F]
      have hne := he ht'
      simp [RingHom.mem_ker,F,ht] at hne
      have hh := congrArg (eval (fun _ => z t + 1)) hne
      simp at hh
  have hl (s : Finset T) : (s.card : ENat) ≤ (RingHom.ker (F s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one]
      have : (RingHom.ker (F s)).IsPrime := RingHom.ker_isPrime _
      have : (RingHom.ker (F (insert t s))).IsPrime := RingHom.ker_isPrime _
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime (step s t ht))
  have hf : F Finset.univ = (IsScalarTower.toAlgHom k k (MvPolynomial T k)).comp (aeval z) := by
    ext i
    simp [F]
  have hker : RingHom.ker (F Finset.univ) ≤ RingHom.ker (eval z) := by
    intro p hp
    rw [RingHom.mem_ker,hf,AlgHom.comp_apply,aeval_eq_eval] at hp
    exact (injective_iff_map_eq_zero (algebraMap k (MvPolynomial T k))).mp (C_injective T k) _ hp
  simpa using (hl Finset.univ).trans (Ideal.height_mono hker)

lemma equationHeight {J : Type} [Fintype J] (eqs : J → MvPolynomial T k)
    (z : T → k) (hz : ∀ j, eval z (eqs j) = 0) :
    (↑((Fintype.card T : ℕ) : ENat) : WithBot ENat) ≤
      ringKrullDim (MvPolynomial T k ⧸ Ideal.span (Set.range eqs)) +
        (↑((Fintype.card J : ℕ) : ENat) : WithBot ENat) := by
  have sub : Set.range eqs ⊆ (RingHom.ker (eval z) : Set (MvPolynomial T k)) := by
    rintro _ ⟨i,rfl⟩; exact hz i
  apply le_trans (WithBot.coe_le_coe.mpr (evalHeight z))
  have : (RingHom.ker (eval z)).IsPrime := RingHom.ker_isPrime _
  apply le_trans (Ideal.height_le_ringKrullDim_quotient_add_encard _ sub)
  apply add_le_add le_rfl
  exact WithBot.coe_le_coe.mpr (by simpa using Set.encard_image_le (f := eqs) (s := Set.univ))
end RibbonProof

namespace RibbonProof
open MvPolynomial
lemma recoverDim {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) (I : Ideal A) (J : Ideal B)
    (van : ∀ p ∈ I, g p ∈ J.radical)
    (recover : ∀ b : B, ∃ a c : A, b*g c - g a ∈ J.radical ∧
      ∀ P : Ideal B, P.IsPrime → J ≤ P → g c ∉ P) :
    ringKrullDim (B ⧸ J) ≤ ringKrullDim (A ⧸ I) := by
  let pull (Q : PrimeSpectrum (B ⧸ J)) := Ideal.comap (Ideal.Quotient.mk J) Q.asIdeal
  have above (Q) : J ≤ pull Q := fun x hx => by
    unfold pull
    rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  have rad (Q) : J.radical ≤ pull Q :=
    (Ideal.radical_mono (above Q)).trans
      (Ideal.IsPrime.isRadical (inferInstance : (pull Q).IsPrime)).radical.le
  have left (Q) : I ≤ Ideal.comap g (pull Q) := fun x hx => rad Q (van x hx)
  let F (Q : PrimeSpectrum (B ⧸ J)) : PrimeSpectrum (A ⧸ I) :=
    ⟨Ideal.map (Ideal.Quotient.mk I) (Ideal.comap g (pull Q)),
      Ideal.isPrime_map_quotientMk_of_isPrime (left Q)⟩
  apply Order.krullDim_le_of_strictMono F
  intro P Q h
  constructor
  · exact Ideal.map_mono (Ideal.comap_mono (Ideal.comap_mono h.le))
  intro he
  have hr : Ideal.comap g (pull Q) ≤ Ideal.comap g (pull P) := by
    have hm := Ideal.comap_mono (f := Ideal.Quotient.mk I)
      (show (F Q).asIdeal ≤ (F P).asIdeal from he)
    have hcm (W) : Ideal.comap (Ideal.Quotient.mk I) (F W).asIdeal = Ideal.comap g (pull W) := by
      change Ideal.comap _ (Ideal.map _ _) = _
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker,
        sup_eq_left.mpr (left W)]
    rwa [hcm,hcm] at hm
  apply h.not_ge
  intro y hy
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a,c,hb,hc⟩ := recover b
  have hh (W) : b*g c - g a ∈ pull W := rad W hb
  have ha : g a ∈ pull Q := by
    have hm := (pull Q).mul_mem_right (g c) (show b ∈ pull Q from hy)
    simpa using (pull Q).sub_mem hm (hh Q)
  have hap : g a ∈ pull P := hr ha
  have hb' : b*g c ∈ pull P := by simpa using (pull P).add_mem (hh P) hap
  exact (Ideal.IsPrime.mem_or_mem (inferInstance : (pull P).IsPrime) hb').resolve_right
    (hc (pull P) inferInstance (above P))
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T U : Type} [Field k] [IsAlgClosed k] [Finite T]
lemma extensionBound (F : U → MvPolynomial T k) (I : Ideal (MvPolynomial U k))
    (J : Ideal (MvPolynomial T k))
    (van : ∀ p ∈ I, ∀ z ∈ zeroLocus k J, eval (fun i => eval z (F i)) p = 0)
    (readout : ∀ t : T, ∃ a c : MvPolynomial U k, ∀ z ∈ zeroLocus k J,
      z t * eval (fun i => eval z (F i)) c = eval (fun i => eval z (F i)) a ∧
        eval (fun i => eval z (F i)) c ≠ 0) :
    ringKrullDim (MvPolynomial T k ⧸ J) ≤ ringKrullDim (MvPolynomial U k ⧸ I) := by
  let g := aeval (R:=k) F
  have he (z : T → k) (p : MvPolynomial U k) : eval z (g p) = eval (fun i => eval z (F i)) p := by
    have h : (aeval z).comp g = aeval (fun i => eval z (F i)) := by
      ext i; simp [g,aeval_eq_eval]
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h p
  apply recoverDim g.toRingHom I J
  · intro p hp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k) J]
    intro z hz
    rw [aeval_eq_eval]
    exact (he z p).trans (van p hp z hz)
  intro b
  have all (u : MvPolynomial T k) : ∃ a c : MvPolynomial U k, ∀ z ∈ zeroLocus k J,
      eval z u * eval z (g c) = eval z (g a) ∧ eval z (g c) ≠ 0 := by
    induction u using MvPolynomial.induction_on with
    | C r => exact ⟨C r,1,fun _ _ => by simp [g]⟩
    | add p q hp hq =>
      obtain ⟨a,c,hc⟩ := hp
      obtain ⟨b,d,hd⟩ := hq
      refine ⟨a*d+b*c,c*d,fun z hz => ?_⟩
      simp only [map_add,map_mul]
      obtain ⟨ha,hc⟩ := hc z hz
      obtain ⟨hb,hd⟩ := hd z hz
      exact ⟨by rw [← ha,← hb];ring,mul_ne_zero hc hd⟩
    | mul_X p t hp =>
      obtain ⟨a,c,hc⟩ := hp
      obtain ⟨b,d,hd⟩ := readout t
      refine ⟨a*b,c*d,fun z hz => ?_⟩
      simp only [map_mul,eval_X]
      obtain ⟨ha,hc⟩ := hc z hz
      obtain ⟨hb,hd⟩ := hd z hz
      rw [← he] at hd
      rw [← he,← he] at hb
      exact ⟨by rw [← ha,← hb];ring,mul_ne_zero hc hd⟩
  obtain ⟨a,c,hc⟩ := all b
  refine ⟨a,c,?_,?_⟩
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k) J]
    intro z hz
    rw [aeval_eq_eval,map_sub,map_mul]
    exact sub_eq_zero.mpr (hc z hz).1
  intro P hP hJ hin
  obtain ⟨M,hM,hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨z,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  have hz : z ∈ zeroLocus k J := fun p hp => (hJ.trans hPM hp) z (Set.mem_singleton _)
  apply (hc z hz).2
  rw [← aeval_eq_eval]
  exact hPM hin z (Set.mem_singleton _)
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T U D : Type} [Field k] [IsAlgClosed k] [Fintype T] [Fintype D]
lemma openDim (F : U → MvPolynomial T k) (I : Ideal (MvPolynomial U k))
    (eqs : D → MvPolynomial T k) (f : MvPolynomial U k)
    (point : ∃ z : T → k, (∀ d, eval z (eqs d) = 0) ∧ eval (fun i => eval z (F i)) f ≠ 0)
    (van : ∀ p ∈ I, ∀ z : T → k, (∀ d, eval z (eqs d) = 0) →
      eval (fun i => eval z (F i)) f ≠ 0 → eval (fun i => eval z (F i)) p = 0)
    (readout : ∀ t : T, ∃ a c : MvPolynomial U k, ∀ z : T → k,
      (∀ d, eval z (eqs d) = 0) → eval (fun i => eval z (F i)) f ≠ 0 →
      z t * eval (fun i => eval z (F i)) c = eval (fun i => eval z (F i)) a ∧
        eval (fun i => eval z (F i)) c ≠ 0) :
    (↑((Fintype.card T+1 : ℕ) : ENat) : WithBot ENat) ≤
      ringKrullDim (MvPolynomial U k ⧸ I) + (↑((Fintype.card D+1 : ℕ) : ENat) : WithBot ENat) := by
  let H (i : U) := rename (some : T → Option T) (F i)
  let g := aeval (R := k) H
  let rel (d : Option D) : MvPolynomial (Option T) k :=
    d.elim (X none * g f - 1) (fun t => rename some (eqs t))
  let J := Ideal.span (Set.range rel)
  have he (z : Option T → k) : eval z (g f) = eval (fun i => eval (z ∘ some) (F i)) f := by
    have h : (aeval z).comp g = aeval (fun i => eval (z ∘ some) (F i)) := by
      ext i; simp [g,H,aeval_eq_eval,eval_rename]
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h f
  have hh (z : Option T → k) (hz : z ∈ zeroLocus k J) :
      (∀ d, eval (z ∘ some) (eqs d) = 0) ∧
      z none * eval (fun i => eval (z ∘ some) (F i)) f = 1 := by
    have h (d) : eval z (rel d) = 0 := by
      rw [← aeval_eq_eval]
      exact hz _ (Ideal.subset_span (Set.mem_range_self d))
    exact ⟨fun d => by simpa [rel,eval_rename] using h (some d),
      by simpa [rel,he,sub_eq_zero] using h none⟩
  obtain ⟨z,hz,hn⟩ := point
  let y : Option T → k := fun i => i.elim (eval (fun j => eval z (F j)) f)⁻¹ z
  have hy : y ∘ some = z := rfl
  have hrel (i) : eval y (rel i) = 0 := by
    cases i
    · simp only [rel,Option.elim_none,map_sub,map_mul,eval_X,he,hy,map_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hn)
    · simp [rel,eval_rename,hy,hz]
  rw [← Fintype.card_option,← Fintype.card_option]
  apply (equationHeight rel y hrel).trans
  apply add_le_add _ le_rfl
  apply extensionBound H I J
  · intro p hp w hw
    obtain ⟨hw1,hw2⟩ := hh w hw
    simp only [H,eval_rename]
    exact van p hp _ hw1 (right_ne_zero_of_mul_eq_one hw2)
  · rintro (_|t)
    · refine ⟨1,f,fun w hw => ?_⟩
      have h := (hh w hw).2
      simp only [H,eval_rename,map_one]
      exact ⟨h,right_ne_zero_of_mul_eq_one h⟩
    · obtain ⟨a,c,h⟩ := readout t
      refine ⟨a,c,fun w hw => ?_⟩
      simp only [H,eval_rename]
      exact h _ (hh w hw).1 (right_ne_zero_of_mul_eq_one (hh w hw).2)
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k U : Type} [Field k] [Finite U]
lemma separate (V J : Ideal (MvPolynomial U k)) (hj : J ∈ V.minimalPrimes)
    (pivot : MvPolynomial U k) (hp : pivot ∉ J) :
    ∃ f : MvPolynomial U k, f ∉ V ∧ ∀ z : U → k, (∀ u ∈ V, eval z u = 0) →
      eval z f ≠ 0 → eval z pivot ≠ 0 ∧ ∀ p ∈ J, eval z p = 0 := by
  have hcolon : V.colon ({1} : Set (MvPolynomial U k)) = V := by
    ext p; simp [Submodule.mem_colon_singleton]
  obtain ⟨x,hx⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes
    (show J ∈ (V.colon ({1} : Set (MvPolynomial U k))).minimalPrimes by rwa [hcolon])
  refine ⟨pivot*x,fun h => hp (by rw [hx]; exact Submodule.mem_colon_singleton.mpr h),?_⟩
  intro z hz he
  rw [map_mul] at he
  refine ⟨left_ne_zero_of_mul he,fun p h => ?_⟩
  rw [hx,Submodule.mem_colon_singleton] at h
  have e := hz _ h
  rw [smul_eq_mul,map_mul] at e
  exact (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul he)

lemma subtractCount (m : ℕ) (d : WithBot ENat)
    (h : (↑((8*m+1+1 : ℕ) : ENat) : WithBot ENat) ≤
      d + (↑((4*m+1 : ℕ) : ENat) : WithBot ENat)) :
    (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => change (↑((8*m+1+1 : ℕ) : ENat) : WithBot ENat) ≤ ⊥ at h; exact (not_le.mpr (WithBot.bot_lt_coe _) h).elim
  | coe d =>
    rw [← WithBot.coe_add,WithBot.coe_le_coe] at h
    rw [WithBot.coe_le_coe]
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe d =>
      norm_cast at h ⊢
      omega
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
def entire (m : ℕ) (H : DB k) : Prop := H.det = sD k (2*m)
lemma boundedTransfer (hi : Function.Injective inc) (hs : inc PowerSeries.X ≠ 0)
    (m : ℕ) : rawVan inc m (bounded inc m) =
      vIdeal (evalJets m) (fun _ => True) (entire m) := by
  apply rawTransfer inc hi
  · rintro g ⟨hd,hb⟩
    choose H he using fun i j => liftScale inc m (g i j) (hb i j)
    exact ⟨Matrix.of H,fromFrame inc hi m g hd (Matrix.of H) he,he⟩
  · exact fun H h => unscale inc hs m H h

lemma pivotOpen (m q : ℕ) (hq : q ≤ m) :
    X (bp m) ∉ vIdeal (evalJets (k:=k) m) (fun _ => True) (fullLayer m q) := by
  intro h
  obtain ⟨z,hz⟩ := shearPoint k hq
  let w : Option (BParam m) → k := fun t => t.elim 1 z
  have he := (memVan _ _ _ _).mp h (bigB z) hz
    (fun c => makeCol z (bigE m c).1 (bigE m c).2.1 (bigE m c).2.2.val) trivial 1
  rw [eval_X] at he
  have hh := congrFun (bigRealize w) (bp m)
  rw [coneEval] at hh
  have hw : (Matrix.of (fun i j => eval (w ∘ some) (bigGraph k m (bp m i) j))) = 1 := by
    ext i j
    simp [bigPivot,Matrix.one_apply,apply_ite (eval _)]
  rw [hw,Matrix.det_one,mul_one] at hh
  exact one_ne_zero (hh.trans he : (1:k) = 0)
lemma allPrime [Infinite k] (m q : ℕ) (hq : q ≤ m) :
    (vIdeal (evalJets (k:=k) m) (fun _ => True) (fullLayer m q)).IsPrime := by
  let E : Fin (4*m) ≃ Selected (m-q) (2*q) := Fintype.equivOfCardEq (by simp [Selected];omega)
  rw [shearCover,normVan hq,normKernel E (by omega)]
  exact RingHom.ker_isPrime _
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
lemma minPoint [Infinite k] (hi : Function.Injective inc) (hs : inc PowerSeries.X ≠ 0)
    (m : ℕ) (J : Ideal (MvPolynomial (Fin (4*m) → Index (2*m)) k))
    (hj : J ∈ (rawVan inc m (bounded inc m)).minimalPrimes) :
    X (bp m) ∉ J := by
  classical
  have hpart : (⨅ q, ⨅ _ : q ≤ m, rawVan inc m (layer inc m q)) ≤
      rawVan inc m (bounded inc m) := by
    intro f hf
    rw [rawVan,memVan]
    intro g hg
    let ordinary := fun q => ∀ i j, inc PowerSeries.X ^ q * TrivSqZeroExt.fst (g i j) ∈ Set.range inc
    have em : ordinary m := fun i j => (hg.2 i j).1
    have ex : ∃ q, ordinary q := ⟨m,em⟩
    have hq := Nat.find_min' ex em
    have h := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hf (Nat.find ex)) hq
    apply (memVan _ _ _ _).mp h g
    refine ⟨hg,Nat.find_spec ex,?_⟩
    by_cases hz : Nat.find ex = 0
    · exact .inl hz
    · exact .inr (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
  obtain ⟨q,hq,h⟩ := primeMeetsLayer hj.1.1 (fun q => rawVan inc m (layer inc m q)) m
    (hpart.trans hj.1.2)
  have hp : (rawVan inc m (layer inc m q)).IsPrime := by
    rw [innerTransfer inc hi hs m q hq]
    exact allPrime m q hq
  have he : rawVan inc m (bounded inc m) ≤ rawVan inc m (layer inc m q) :=
    vanAnti _ _ (fun _ hx => hx.1)
  intro hx
  have hn := hj.2 ⟨hp,he⟩ h hx
  rw [innerTransfer inc hi hs m q hq] at hn
  exact pivotOpen m q hq hn
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k K : Type} [Field k] [Field K] (inc : PowerSeries k →+* K)
lemma componentLower [IsAlgClosed k]
    (hi : Function.Injective inc) (hs : inc PowerSeries.X ≠ 0)
    (m : ℕ) (hm : m ≠ 0) (J : Ideal (MvPolynomial (Fin (4*m) → Index (2*m)) k))
    (hj : J ∈ (rawVan inc m (bounded inc m)).minimalPrimes) :
    (↑((4*m+1 : ℕ) : ENat) : WithBot ENat) ≤
      ringKrullDim (MvPolynomial (Fin (4*m) → Index (2*m)) k ⧸ J) := by
  classical
  have hnon := minPoint inc hi hs m J hj
  rw [boundedTransfer inc hi hs] at hj
  obtain ⟨f,hf,hsep⟩ := separate _ J hj (X (bp m)) hnon
  let G := bigGraph k m
  let F := conePoly G
  let Eqn (d : Fin 2 × Fin (2*m)) := rename some (bigEqs k m d)
  let point (w : Option (BParam m) → k) := fun i => eval w (F i)
  have eq (w : Option (BParam m) → k) :
      (∀ d, eval w (Eqn d) = 0) ↔ (bigB (w ∘ some)).det = sD k (2*m) := by
    simp only [Eqn,eval_rename]
    exact bigZero _
  have base (H : DB k) (hH : entire m H) (x : Fin (4*m) → Fin 2 → DSeries k) (a : k) :
      ∀ p ∈ vIdeal (evalJets m) (fun _ => True) (entire m),
        eval (evalJets m H x a) p = 0 :=
    fun p hp => (memVan _ _ _ _).mp hp H hH x trivial a
  have valid (w : Option (BParam m) → k) (hw : ∀ d, eval w (Eqn d) = 0) :
      ∀ p ∈ vIdeal (evalJets m) (fun _ => True) (entire m), eval (point w) p = 0 := by
    unfold point F G
    rw [bigRealize]
    exact base _ ((eq w).mp hw) _ _
  have hp : graphPoly G (bp m) = 1 := chartPivot G (bp m) (bigPivot k m)
  apply subtractCount
  rw [show 8*m+1 = Fintype.card (Option (BParam m)) by simp [BParam];omega,
    show 4*m+1 = Fintype.card (Fin 2 × Fin (2*m)) + 1 by simp;omega]
  apply openDim F J Eqn f
  · rw [memVan] at hf
    push Not at hf
    obtain ⟨H,hH,x,_,a,ha⟩ := hf
    have ht := (hsep _ (base H hH x a) ha).1
    rw [eval_X] at ht
    obtain ⟨w,hw,he⟩ := bigCover H x a (Nat.pos_of_ne_zero hm) hH ht
    rw [he] at ha
    exact ⟨w,(eq w).mpr hw,ha⟩
  · exact fun p h w hw hf => (hsep _ (valid w hw) hf).2 p h
  · rintro (_|t)
    · refine ⟨X (bp m),1,fun w _ _ => ?_⟩
      simp [F,conePoly,hp]
    · obtain ⟨r,c,hc⟩ := bigRead k m t
      have hr := chartRead G (bp m) (bigPivot k m) r c
      rw [show G r c = X t from hc] at hr
      refine ⟨X (Function.update (bp m) c r),X (bp m),fun w hw hf => ⟨?_,
        (hsep _ (valid w hw) hf).1⟩⟩
      simp [F,conePoly,hp,hr,mul_comm]
end RibbonProof
end LiuRibbon39
