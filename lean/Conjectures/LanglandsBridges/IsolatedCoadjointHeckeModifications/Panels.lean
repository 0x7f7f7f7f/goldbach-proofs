import Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications.Jets
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {R : Type} [CommRing R] [IsDomain R] [CharZero R]

structure FixedCart (T : D.Mat R) : Prop where
  weight : ∀ i j, T i j ≠ 0 → D.root i = D.root j
  cart : ∀ i p, T i (.inl p) = if i = .inl p then 1 else 0
  slide : ∀ i a, ∃ b, D.x i a * T = T * D.x i b

theorem fixed_one : D.FixedCart (1 : D.Mat R) := by
  refine ⟨fun i j h => ?_,fun _ _ => Matrix.one_apply,fun i a => ⟨a,by simp⟩⟩
  by_cases he : i = j
  · rw [he]
  · exact False.elim (h (by simp [he]))

theorem fixed_pair (law : D.Jacobi) {T : D.Mat R} (ht : D.FixedCart T)
    (q : D.H) (a b c d : R) (hab : a*b = 1) (hcd : c*d = 1) :
    D.FixedCart (D.rep q a b * T * D.rep q c d) := by
  have ha := D.rep_flip law q hab
  have hc := D.rep_flip law q hcd
  constructor
  · intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hu := left_ne_zero_of_mul hl
    rw [Matrix.mul_apply] at hu
    obtain ⟨m,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [hc.weight (right_ne_zero_of_mul hl),← ht.weight m l (right_ne_zero_of_mul hm),
      ha.weight (left_ne_zero_of_mul hm),refl_refl]
  · intro i p
    have h (l) : (D.rep q a b * T) i (.inl l) = D.rep q a b i (.inl l) := by
      simp [Matrix.mul_apply,ht.cart]
    rw [hc.prod_cart,h,h,ha.cart,ha.cart,w_e,Int.cast_ofNat]
    ring
  · intro i z
    obtain ⟨j,hj,w,hw⟩ := D.rep_back law q hab i z
    obtain ⟨v,hv⟩ := ht.slide j w
    obtain ⟨l,hl,u,hu⟩ := D.rep_back law q hcd j v
    have he : l = i := D.root_inj (by rw [hl,hj,refl_refl])
    subst l
    refine ⟨u,?_⟩
    rw [← mul_assoc,← mul_assoc,hw,mul_assoc _ (D.x j w),hv]
    simp only [mul_assoc,hu]

theorem lower_entry {A B : D.Mat R} (ha : D.Lower A) (hb : D.Lower B) (q : D.H) :
    (A*B) (.inl q) (.inr (D.sm q)) =
      A (.inl q) (.inr (D.sm q)) + B (.inl q) (.inr (D.sm q)) := by
  have hs : ∀ i : D.J, A (.inl q) i * B i (.inr (D.sm q)) =
      (if i = .inr (D.sm q) then A (.inl q) (.inr (D.sm q)) else 0) +
      (if i = .inl q then B (.inl q) (.inr (D.sm q)) else 0) := by
    intro i
    by_cases h : i = .inr (D.sm q)
    · subst i; simp [hb.diag]
    by_cases g : i = .inl q
    · subst i; simp [ha.diag]
    rw [if_neg h,if_neg g,add_zero]
    by_contra hn
    have h₁ := (ha.tri (left_ne_zero_of_mul hn)).resolve_left (Ne.symm g)
    have h₂ := (hb.tri (right_ne_zero_of_mul hn)).resolve_left h
    simp only [root_sm,ht_e,root_cart,ht_zero] at h₁ h₂
    omega
  rw [Matrix.mul_apply]
  simp only [hs,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem dn_entry (q : D.H) (t : R) :
    D.x (D.dn q) t (.inl q) (.inr (D.sm q)) = -t := by
  have h := D.x_opp q (D.dn q) (-1) (fun p => by rw [root_dn,cor_neg_e]) t (.inl q)
  simpa [dn] using h

theorem lower_conj (law : D.Jacobi) {A : D.Mat R} (ha : D.Lower A)
    (q : D.H) (h : A (.inl q) (.inr (D.sm q)) = 0) :
    ∃ B : D.Mat R, D.Lower B ∧ A * D.rep q 1 1 = D.rep q 1 1 * B := by
  have hz : ∀ i : D.T, D.root (.inr i) = -D.e q → ∀ p, A (.inr i) (.inl p) = 0 := by
    intro i hi p
    simpa [h] using ha.simple q (D.root_sm q) hi p
  have h₁ := D.rep_flip law q (one_mul (1:R))
  have h₂ := D.rep_flip law q (show (-1:R) * -1 = 1 by simp)
  refine ⟨_,h₂.cross h₁ (D.rep_inv' q 1 1) ha hz,?_⟩
  rw [← mul_assoc,← mul_assoc,rep_inv,one_mul]

theorem through_dn (law : D.Jacobi) {A : D.Mat R} (ha : D.Lower A)
    (q : D.H) (t : R) :
    ∃ v : R, ∃ B : D.Mat R, D.Lower B ∧
      A * D.x (D.dn q) v * D.rep q 1 1 = D.x (D.dn q) t * D.rep q 1 1 * B := by
  let L := D.x (D.dn q) (-t) * A
  have hl : D.Lower L := (D.dn_lower law q _).mul ha
  let v := L (.inl q) (.inr (D.sm q))
  have hz := D.dn_lower law q v
  obtain ⟨B,hb,he⟩ := D.lower_conj law (hl.mul hz) q
    (by rw [D.lower_entry hl hz,dn_entry];exact add_neg_cancel _)
  refine ⟨v,B,hb,?_⟩
  rw [mul_assoc (D.x (D.dn q) t),← he]
  unfold L
  rw [← mul_assoc,← mul_assoc,← mul_assoc,x_inv',one_mul]

theorem from_dn (law : D.Jacobi) {A : D.Mat R} (ha : D.Lower A) (q : D.H) :
    ∃ t : R, ∃ B : D.Mat R, D.Lower B ∧
      A * D.rep q 1 1 = D.x (D.dn q) t * D.rep q 1 1 * B := by
  let z := A (.inl q) (.inr (D.sm q))
  have hz := D.dn_lower law q z
  obtain ⟨B,hb,he⟩ := D.lower_conj law (hz.mul ha) q
    (by rw [D.lower_entry hz ha,dn_entry];exact neg_add_cancel _)
  refine ⟨-z,B,hb,?_⟩
  rw [mul_assoc (D.x (D.dn q) (-z)),← he,← mul_assoc,← mul_assoc,x_inv,one_mul]

end WJS.Data
end

noncomputable section
open scoped Classical
open Polynomial
namespace WJS
variable {J : Type} {k : Type} [Field k] [IsAlgClosed k]

abbrev Coord (J : Type) := MvPolynomial J ℤ
def atPoint (x : J → k) : Coord J →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) x
abbrev Family (J : Type) := ∀ (K : Type), [Field K] → [IsAlgClosed K] → (J → K) → Prop
def SealedSet (P : Family J) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (x : J → K), ¬ P K x →
    ∃ f : Coord J, atPoint x f ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (y : J → L), P L y → atPoint y f = 0

abbrev Incidence (J : Type) := ∀ (K : Type), [Field K] → [IsAlgClosed K] → (J → K) → K → Prop
def Vanishes (P : Incidence J) (F : (Coord J)[X]) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (x : J → K) (a : K),
    P K x a → eval a (F.map (atPoint x)) = 0

omit [IsAlgClosed k] in
theorem minimal_deg (Q : (Coord J)[X] → Prop) (x : J → k) (h : ∃ F, Q F) :
    ∃ F, Q F ∧ ∀ G, Q G → (F.map (atPoint x)).natDegree ≤ (G.map (atPoint x)).natDegree := by
  have he : ∃ d : ℕ, ∃ F, Q F ∧ (F.map (atPoint x)).natDegree = d := by
    obtain ⟨F,hF⟩ := h
    exact ⟨_,F,hF,rfl⟩
  obtain ⟨F,hF,e⟩ := Nat.find_spec he
  exact ⟨F,hF,fun G hG => e.le.trans (Nat.find_min' he ⟨G,hG,rfl⟩)⟩

theorem chart_constant (P : Incidence J) (x : J → k)
    (h : ∀ a : k, ∃ F, Vanishes P F ∧ eval a (F.map (atPoint x)) ≠ 0) :
    ∃ F, Vanishes P F ∧ ∃ c : k, c ≠ 0 ∧ F.map (atPoint x) = C c := by
  have ex : ∃ F, Vanishes P F ∧ F.map (atPoint x) ≠ 0 := by
    obtain ⟨F,hF,h0⟩ := h 0
    exact ⟨F,hF,fun e => h0 (by rw [e,eval_zero])⟩
  obtain ⟨F,⟨hF,hf⟩,hmin⟩ := minimal_deg _ x ex
  let f := F.map (atPoint x)
  by_cases hd : f.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero hd
    exact ⟨F,hF,_,fun hh => hf (e.trans (by rw [hh,map_zero])),e⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by rw [degree_eq_natDegree hf]; exact_mod_cast hd)
  obtain ⟨G,⟨hG,hg⟩,hsmall⟩ := minimal_deg _ x (h a)
  let g := G.map (atPoint x)
  have hg0 : g ≠ 0 := by intro e; exact hg (by change eval a g = 0; rw [e,eval_zero])
  have hl : f.natDegree ≤ g.natDegree := hmin _ ⟨hG,hg0⟩
  let d := g.natDegree - f.natDegree
  let H := C (F.coeff f.natDegree) * G - C (G.coeff g.natDegree) * F * X ^ d
  have hH : Vanishes P H := by
    intro L _ _ y b hb
    simp only [H,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,hF L y b hb,
      hG L y b hb,mul_zero,zero_mul,sub_zero]
  have he : H.map (atPoint x) = C f.leadingCoeff * g - C g.leadingCoeff * f * X ^ d := by
    simp only [H,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
    simp only [f,g,leadingCoeff,coeff_map]
  have hfn := leadingCoeff_ne_zero.mpr hf
  have hgn := leadingCoeff_ne_zero.mpr hg0
  have hev : eval a (H.map (atPoint x)) ≠ 0 := by
    rw [he,eval_sub,eval_mul,eval_C,eval_mul,eval_mul,show eval a f = 0 from ha,
      mul_zero,zero_mul,sub_zero]
    exact mul_ne_zero hfn hg
  have hne : H.map (atPoint x) ≠ 0 := fun e => hev (by rw [e,eval_zero])
  have hlt : (H.map (atPoint x)).degree < g.degree := by
    have l1 : (C f.leadingCoeff * g).degree = g.degree := degree_C_mul hfn
    have l2 : (C g.leadingCoeff * f * X ^ d).degree = g.degree := by
      rw [degree_mul_X_pow,degree_C_mul hgn,degree_eq_natDegree hf,degree_eq_natDegree hg0,
        ← Nat.cast_add,Nat.add_sub_of_le hl]
    have hh := degree_sub_lt_left (l1.trans l2.symm)
      (mul_ne_zero (C_ne_zero.mpr hfn) hg0)
      (by simp [leadingCoeff_mul,mul_comm])
    rwa [he,← l1]
  rw [degree_eq_natDegree hne,degree_eq_natDegree hg0] at hlt
  have := hsmall H ⟨hH,hev⟩
  exact False.elim ((Nat.cast_le.mpr this).not_gt hlt)

end WJS
end

noncomputable section
open scoped Classical
open Polynomial
namespace WJS
variable {J : Type} {k : Type} [Field k] [IsAlgClosed k]

theorem SealedSet.union {P Q : Family J} (hp : SealedSet P) (hq : SealedSet Q) :
    SealedSet (fun K _ _ x => P K x ∨ Q K x) := by
  intro K _ _ x hx
  obtain ⟨f,hf,he⟩ := hp K x (fun h => hx (.inl h))
  obtain ⟨g,hg,hd⟩ := hq K x (fun h => hx (.inr h))
  refine ⟨f*g,by rw [map_mul]; exact mul_ne_zero hf hg,fun L _ _ y h => ?_⟩
  rw [map_mul]
  rcases h with h|h
  · rw [he L y h,zero_mul]
  · rw [hd L y h,mul_zero]

theorem SealedSet.exists_finite {I : Type} [Finite I] (P : I → Family J)
    (hp : ∀ i, SealedSet (P i)) : SealedSet (fun K _ _ x => ∃ i, P i K x) := by
  let := Fintype.ofFinite I
  intro K _ _ x hx
  choose f hf he using fun i => hp i K x (fun h => hx ⟨i,h⟩)
  refine ⟨∏ i, f i,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  · rintro L _ _ y ⟨i,hi⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (he i L y hi)

theorem glued_closed (P Q : Incidence J)
    (hp : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : J → L) (b : L),
      ¬ P L y b → ∃ F, Vanishes P F ∧ eval b (F.map (atPoint y)) ≠ 0)
    (hq : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : J → L) (b : L),
      ¬ Q L y b → ∃ F, Vanishes Q F ∧ eval b (F.map (atPoint y)) ≠ 0)
    (he : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : J → L) (b : L),
      b ≠ 0 → (P L y b ↔ Q L y b⁻¹)) :
    SealedSet (fun K _ _ x => (∃ a, P K x a) ∨ ∃ a, Q K x a) := by
  intro K _ _ x hx
  obtain ⟨F,hF,c,hc,hf⟩ := chart_constant P x fun a => hp K x a (fun h => hx (.inl ⟨a,h⟩))
  obtain ⟨G,hG,d,hd,hg⟩ := chart_constant Q x fun a => hq K x a (fun h => hx (.inr ⟨a,h⟩))
  let n := G.natDegree + 1
  let m := F.natDegree + 1
  let R := F.resultant (G.reflect n) m n
  refine ⟨F.coeff 0 * G.coeff 0 * R,?_,?_⟩
  · rw [map_mul,map_mul,← coeff_map,← coeff_map,hf,hg,coeff_C_zero,coeff_C_zero]
    apply mul_ne_zero (mul_ne_zero hc hd)
    unfold R
    rw [← resultant_map_map,← reflect_map,hf,hg,reflect_C,resultant_C_left,
      coeff_C_mul,coeff_X_pow_self,mul_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hd)) (pow_ne_zero _ hc)
  intro L _ _ y h
  rw [map_mul,map_mul]
  by_cases h0 : P L y 0
  · rw [← coeff_map,coeff_zero_eq_eval_zero,hF L y 0 h0,zero_mul,zero_mul]
  by_cases h1 : Q L y 0
  · rw [← coeff_map,← coeff_map,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,hG L y 0 h1,mul_zero,zero_mul]
  obtain ⟨b,hb,hb'⟩ : ∃ b, b ≠ 0 ∧ P L y b := by
    rcases h with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨a,fun e => h0 (e ▸ ha),ha⟩
    have hn : a ≠ 0 := fun e => h1 (e ▸ ha)
    exact ⟨a⁻¹,inv_ne_zero hn,(he L y _ (inv_ne_zero hn)).mpr (by rwa [inv_inv])⟩
  have hz : eval b ((G.reflect n).map (atPoint y)) = 0 := by
    let := invertibleOfNonzero (inv_ne_zero hb)
    have hn := (eval₂_reflect_eq_zero_iff (atPoint y) b⁻¹ n G (by unfold n; omega)).mpr
      (by rw [← eval_map]; exact hG L y _ ((he L y b hb).mp hb'))
    rwa [invOf_eq_inv,inv_inv,← eval_map] at hn
  have hdeg : (G.reflect n).natDegree ≤ n :=
    natDegree_reflect_le.trans (max_le le_rfl (Nat.le_succ _))
  obtain ⟨p,q,_,_,ee⟩ := exists_mul_add_mul_eq_C_resultant F (G.reflect n)
    (show F.natDegree ≤ m from Nat.le_succ _) hdeg (.inr (Nat.succ_ne_zero _))
  apply mul_eq_zero_of_right
  have h' := congrArg (fun f : (Coord J)[X] => eval b (f.map (atPoint y))) ee
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,hz,
    hF L y _ hb',zero_mul,add_zero] at h'
  exact h'.symm

end WJS
end

noncomputable section
open scoped Classical
namespace WJS.Data

theorem lift_field (k : Type) [Field k] {p : Prop}
    (h : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (φ : R →+* k),
      Function.Surjective φ → HasInverses φ → p) : p := by
  let A := MvPolynomial k ℤ
  let ev : A →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) id
  let P := RingHom.ker ev
  let : P.IsPrime := RingHom.ker_isPrime ev
  let R := Localization.AtPrime P
  let : CharZero R := by
    constructor
    intro m n he
    have he' : (m : A) = n :=
      IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (by simpa using he)
    have hc := congrArg (MvPolynomial.eval (0 : k → ℤ)) he'
    simpa using hc
  have hunit : ∀ y : P.primeCompl, IsUnit (ev y.val) :=
    fun y => isUnit_iff_ne_zero.mpr (show ev y.val ≠ 0 from y.prop)
  let φ : R →+* k := IsLocalization.lift hunit
  have hinv : HasInverses φ := by
    intro w hw
    obtain ⟨⟨x,y⟩,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
    apply isUnit_iff_exists_inv.mp
    apply (IsLocalization.AtPrime.isUnit_mk'_iff R P x y).mpr
    change ev x ≠ 0
    intro he
    apply hw
    change IsLocalization.lift hunit (IsLocalization.mk' R x y) = 0
    rw [IsLocalization.lift_mk',he,zero_mul]
  let F := fun z : k => algebraMap A R (MvPolynomial.X z)
  have hev (z : k) : φ (F z) = z := by
    dsimp only [φ,F]
    rw [IsLocalization.lift_eq]
    exact MvPolynomial.eval₂_X _ _ _
  exact h R φ (fun z => ⟨F z,hev z⟩) hinv

variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R]
def walk (q : D.H) (t : R) := D.x (D.dn q) t * D.rep q 1 1

theorem map_walk {S : Type} [Field S] (φ : R →+* S) (q : D.H) (t : R) :
    φ.mapMatrix (D.walk q t) = D.walk q (φ t) := by
  simp only [walk,rep,map_mul,D.map_x,map_one,map_neg]

def Steady (P : Family D.J) := ∀ (K : Type) [Field K] [IsAlgClosed K]
    (S : Type) [CommRing S] [IsDomain S] [CharZero S] (φ : S →+* K),
    Function.Surjective φ → ∀ x, P K x → ∀ A, D.Lower A ∨ D.FixedCart A →
    P K (Matrix.vecMul x (φ.mapMatrix A))

def sweep (P : Family D.J) (q : D.H) : Family D.J := fun K _ _ x =>
  P K x ∨ ∃ t, P K (Matrix.vecMul x (D.walk q t))

theorem sweep_steady (law : D.Jacobi) {P : Family D.J} (hp : D.Steady P) (q : D.H) :
    D.Steady (D.sweep P q) := by
  intro K _ _ S _ _ _ φ hs x hx A ha
  rcases hx with hx|⟨t,ht⟩
  · exact .inl (hp K S φ hs _ hx A ha)
  obtain ⟨u,rfl⟩ := hs t
  have h : ∃ v : S, ∃ B : D.Mat S, (D.Lower B ∨ D.FixedCart B) ∧
      A * D.walk q v = D.walk q u * B := by
    rcases ha with hl|hz
    · obtain ⟨v,B,hB,hv⟩ := D.through_dn law hl q u
      exact ⟨v,B,.inl hB,by rw [walk,← mul_assoc,hv]; rfl⟩
    obtain ⟨v,hv⟩ := hz.slide (D.dn q) u
    have hB := D.fixed_pair law hz q (-1) (-1) 1 1 (by simp) (by simp)
    refine ⟨v,_,.inr hB,?_⟩
    rw [walk,walk,← mul_assoc,← hv,mul_assoc,mul_assoc (D.x _ u),
      ← mul_assoc (D.rep q 1 1),← mul_assoc (D.rep q 1 1),rep_inv,one_mul]
  obtain ⟨v,B,hB,hv⟩ := h
  right
  refine ⟨φ v,?_⟩
  have hh := hp K S φ hs _ ht B hB
  rw [Matrix.vecMul_vecMul,← D.map_walk,← map_mul,hv,map_mul,D.map_walk,← Matrix.vecMul_vecMul]
  exact hh

variable [IsAlgClosed k]

theorem exchange_rep (law : D.Jacobi) {P : Family D.J} (hp : D.Steady P)
    [IsDomain R] [CharZero R] (φ : R →+* k) (hs : Function.Surjective φ)
    (x : D.J → k) (q : D.H) (a b c d : R) (hab : a*b=1) (hcd : c*d=1) :
    P k (Matrix.vecMul x (φ.mapMatrix (D.rep q a b))) →
    P k (Matrix.vecMul x (φ.mapMatrix (D.rep q c d))) := by
  intro h
  have he := D.fixed_pair law D.fixed_one q (-a) (-b) c d (by rw [neg_mul_neg,hab]) hcd
  rw [mul_one] at he
  have hx := hp k R φ hs _ h _ (.inr he)
  rw [Matrix.vecMul_vecMul,← map_mul,← mul_assoc,rep_inv,one_mul] at hx
  exact hx

theorem chart_overlap (law : D.Jacobi) {P : Family D.J} (hp : D.Steady P)
    (q : D.H) (x : D.J → k) (u : k) (hu : u ≠ 0) :
    P k (Matrix.vecMul x (D.x (D.sm q) u)) ↔
    P k (Matrix.vecMul x (D.walk q u⁻¹)) := by
  apply lift_field k
  intro S _ _ _ φ hs inv
  obtain ⟨a,rfl⟩ := hs u
  obtain ⟨t,ht⟩ := inv a hu
  have hta : t*a=1 := by rw [mul_comm,ht]
  have hv : (φ a)⁻¹ = φ t := inv_eq_of_mul_eq_one_right (by rw [← map_mul,ht,map_one])
  rw [hv,← D.map_walk,← D.map_x]
  have he : D.x (D.sm q) a =
      D.x (D.dn q) t * D.rep q (-t) (-a) * D.x (D.dn q) t := by
    rw [rep,neg_neg,← mul_assoc,← mul_assoc,x_inv',one_mul,mul_assoc,x_inv,mul_one]
  rw [he,walk,map_mul,map_mul,map_mul,← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul]
  have hh : (-t)*(-a)=1 := by rw [neg_mul_neg,hta]
  constructor
  · intro h
    have h1 := hp k S φ hs _ h _ (.inl (D.dn_lower law q (-t)))
    rw [Matrix.vecMul_vecMul,← map_mul,x_inv',map_one,Matrix.vecMul_one] at h1
    exact D.exchange_rep law hp φ hs _ q _ _ _ _ hh (one_mul _) h1
  · intro h
    exact hp k S φ hs _ (D.exchange_rep law hp φ hs _ q _ _ _ _ (one_mul _) hh h)
      _ (.inl (D.dn_lower law q t))

end WJS.Data
end

noncomputable section
open scoped Classical
open Polynomial
namespace WJS.Data
variable (D : Data)

theorem pull_panel {P : Family D.J} (hp : SealedSet P)
    (U : D.Mat ((Coord D.J)[X]))
    (g : ∀ (K : Type), [Field K] → K → D.Mat K)
    (hu : ∀ (K : Type) [Field K] (φ : (Coord D.J)[X] →+* K), φ.mapMatrix U = g K (φ X))
    (k : Type) [Field k] [IsAlgClosed k] (x : D.J → k) (a : k)
    (hx : ¬P k (Matrix.vecMul x (g k a))) :
    ∃ F, Vanishes (fun L _ _ y b => P L (Matrix.vecMul y (g L b))) F ∧
      eval a (F.map (atPoint x)) ≠ 0 := by
  obtain ⟨f,hf,he⟩ := hp k _ hx
  let z := fun i : D.J => C (MvPolynomial.X i : Coord D.J)
  let F := MvPolynomial.eval₂Hom (Int.castRingHom _) (Matrix.vecMul z U) f
  have hh (L : Type) [Field L] (y : D.J → L) (b : L) :
      eval b (F.map (atPoint y)) = atPoint (Matrix.vecMul y (g L b)) f := by
    let φ := eval₂RingHom (atPoint y) b
    have hz : φ ∘ z = y := by
      ext i
      change eval₂ _ _ (C (MvPolynomial.X i)) = _
      rw [eval₂_C]
      exact MvPolynomial.eval₂_X _ _ _
    have hb : φ X = b := eval₂_X _ _
    rw [eval_map]
    change φ (MvPolynomial.eval₂Hom _ _ f) = _
    rw [MvPolynomial.map_eval₂Hom]
    have h : (fun i => φ (Matrix.vecMul z U i)) = Matrix.vecMul y (g L b) := by
      ext i
      rw [RingHom.map_vecMul,hz]
      change Matrix.vecMul y (φ.mapMatrix U) i = _
      rw [hu,hb]
    rw [h,show φ.comp (Int.castRingHom _) = Int.castRingHom L by exact Subsingleton.elim _ _]
    rfl
  exact ⟨F,fun L _ _ y b h => (hh L y b).trans (he L _ h),by rw [hh]; exact hf⟩

theorem sweep_closed (law : D.Jacobi) {P : Family D.J} (hp : D.Steady P) (hc : SealedSet P)
    (q : D.H) : SealedSet (D.sweep P q) := by
  have h := glued_closed
    (fun K _ _ x a => P K (Matrix.vecMul x (D.x (D.sm q) a)))
    (fun K _ _ x a => P K (Matrix.vecMul x (D.walk q a)))
    (D.pull_panel hc (D.x (D.sm q) X) (fun _ _ => D.x (D.sm q))
      (fun _ _ φ => D.map_x φ _ _))
    (D.pull_panel hc (D.walk q X) (fun _ _ => D.walk q) (fun _ _ φ => D.map_walk φ _ _))
    (fun _ _ _ => D.chart_overlap law hp q)
  intro K _ _ x hx
  have hn : ¬ ((∃ a, P K (Matrix.vecMul x (D.x (D.sm q) a))) ∨
      ∃ a, P K (Matrix.vecMul x (D.walk q a))) := by
    rintro (⟨a,ha⟩|ha)
    · by_cases h0 : a = 0
      · rw [h0,x_zero,Matrix.vecMul_one] at ha
        exact hx (.inl ha)
      exact hx (.inr ⟨_,(D.chart_overlap law hp q x a h0).mp ha⟩)
    exact hx (.inr ha)
  obtain ⟨f,hf,he⟩ := h K x hn
  refine ⟨f,hf,?_⟩
  rintro L _ _ y (hy|hy)
  · exact he L y (.inl ⟨0,by rw [x_zero,Matrix.vecMul_one];exact hy⟩)
  · exact he L y (.inr hy)

def reach (P : Family D.J) : ℕ → Family D.J
  | 0 => P
  | n+1 => fun K _ _ x => reach P n K x ∨ ∃ q, D.sweep (reach P n) q K x

theorem reach_closed (law : D.Jacobi) {P : Family D.J} (hp : D.Steady P) (hc : SealedSet P)
    (n : ℕ) : D.Steady (D.reach P n) ∧ SealedSet (D.reach P n) := by
  induction n with
  | zero => exact ⟨hp,hc⟩
  | succ n ih =>
    constructor
    · intro K _ _ R _ _ _ φ hs x hx A ha
      rcases hx with h|⟨q,h⟩
      · exact .inl (ih.1 K R φ hs x h A ha)
      · exact .inr ⟨q,D.sweep_steady law ih.1 q K R φ hs x h A ha⟩
    · exact ih.2.union (SealedSet.exists_finite _ (D.sweep_closed law ih.1 ih.2))

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem simple_off {A : D.Mat R} (ha : D.Lower A) (q p : D.H) (hne : q ≠ p) :
    A (.inl p) (.inr (D.sm q)) = 0 := by
  have he := ha.hEq q (.inr (D.sm q)) (.inl p)
  rw [root_sm,root_cart,w_zero,sub_zero,w_e] at he
  apply (mul_eq_zero.mp (he.trans (show _ = 0 from ?_))).resolve_left (Int.cast_ne_zero.mpr (by decide))
  apply Finset.sum_eq_zero
  intro b hb
  have hneg := (Finset.mem_filter.mp hb).2
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t _
  by_contra h
  have ht := Int.cast_ne_zero.mp (left_ne_zero_of_mul h)
  have hw := D.br_ht _ _ _ ht
  rw [root_cart] at hw
  have hu := congrArg D.ht hw
  rw [ht_zero,ht_add] at hu
  rcases ha.tri (right_ne_zero_of_mul h) with rfl|hlt
  · rw [root_sm] at hw
    have hh : b = .inr (D.dn q) := D.root_unique (by
      rw [root_dn];exact eq_neg_of_add_eq_zero_left hw.symm)
    subst b
    apply ht
    rw [D.br_opp (by simp),root_dn,cor_neg_e,ite_eq_right hne]
  · rw [root_sm,ht_e] at hlt
    omega

def baseFlag : Family D.J := fun _ _ _ x => D.kills x
def faulty (q : D.H) : Family D.J := fun _ _ _ x =>
  D.kills x ∧ x (.inl q) = 0 ∧ x (.inr (D.sm q)) = 0
def bad : Family D.J := fun K _ _ x => ∃ q, D.faulty q K x

theorem base_steady : D.Steady D.baseFlag := by
  intro K _ _ S _ _ _ φ _ x hx A ha j hj
  change D.kills x at hx
  unfold Matrix.vecMul dotProduct
  apply Finset.sum_eq_zero
  intro i _
  by_contra hh
  have he : A i j ≠ 0 := fun e => right_ne_zero_of_mul hh (by simp [e])
  apply left_ne_zero_of_mul hh
  apply hx
  rcases ha with ha|ha
  · rcases ha.tri he with rfl|h
    · exact hj
    · exact h.trans hj
  · rwa [ha.weight i j he]

theorem faulty_steady (q : D.H) : D.Steady (D.faulty q) := by
  rintro K _ _ S _ _ _ φ hs x ⟨hx,hq,he⟩ A ha
  refine ⟨D.base_steady K S φ hs _ hx A ha,?_,?_⟩
  · unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i = .inl q
    · subst i; rw [hq,zero_mul]
    by_cases hu : D.ht (D.root i) < 0
    · rw [hx i hu,zero_mul]
    have ht : A i (.inl q) = 0 := by
      rcases ha with ha|ha
      · rw [ha.cart _ _ (le_of_not_gt hu),ite_eq_right h]
      · rw [ha.cart,ite_eq_right h]
    simp [ht]
  · unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_contra hh
    have ht : A i (.inr (D.sm q)) ≠ 0 := fun e => right_ne_zero_of_mul hh (by simp [e])
    apply left_ne_zero_of_mul hh
    rcases ha with ha|ha
    · rcases ha.tri ht with rfl|h
      · exact he
      rw [root_sm,ht_e] at h
      cases i with
      | inl p =>
        have e : q = p := by_contra (fun hn => ht (D.simple_off ha q p hn))
        rwa [← e]
      | inr i =>
        have := D.ht_ne (D.rt_root i)
        exact hx _ (by omega)
    · rwa [D.root_unique (ha.weight _ _ ht)]

theorem bad_steady : D.Steady D.bad := by
  rintro K _ _ S _ _ _ φ hs x ⟨q,hq⟩ A ha
  exact ⟨q,D.faulty_steady q K S φ hs _ hq A ha⟩

theorem coord_sep {P : Family D.J} [IsAlgClosed k] (x : D.J → k) (j : D.J)
    (hx : x j ≠ 0) (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : D.J → L), P L y → y j = 0) :
    ∃ f, atPoint x f ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (y : D.J → L),
      P L y → atPoint y f = 0 := by
  exact ⟨MvPolynomial.X j,by simpa [atPoint] using hx,
    fun L _ _ y hy => by simpa [atPoint] using h L y hy⟩

theorem base_closed : SealedSet D.baseFlag := by
  intro K _ _ x hx
  change ¬D.kills x at hx
  unfold kills at hx
  push Not at hx
  obtain ⟨j,hj,h⟩ := hx
  exact D.coord_sep x j h (fun L _ _ y hy => hy j hj)

theorem bad_closed : SealedSet D.bad := by
  apply SealedSet.exists_finite D.faulty
  intro q K _ _ x hx
  by_cases hh : D.kills x
  · by_cases hq : x (.inl q) = 0
    · exact D.coord_sep x _ (fun h => hx ⟨hh,hq,h⟩) fun _ _ _ _ h => h.2.2
    · exact D.coord_sep x _ hq fun _ _ _ _ h => h.2.1
  obtain ⟨f,hf,he⟩ := D.base_closed K x hh
  exact ⟨f,hf,fun L _ _ y h => he L y h.1⟩

end WJS.Data
end
