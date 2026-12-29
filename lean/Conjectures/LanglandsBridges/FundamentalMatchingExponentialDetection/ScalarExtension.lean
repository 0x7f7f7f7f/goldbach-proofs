import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.Cubic
import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.Matchings
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   Nondegenerate slice and passage to a complex model for the simultaneous kernel. -/

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    {e f h : Node → Mat E} {P : Big E}
theorem nonsingular (hr : Relations e f h) (he : e ≠ 0) (hp : P*P = P) (hd : P.rank = 26)
    (hc : Compatible P e f) : ∃ T : Mat E, P.mulVec (state T) = state T ∧ T.det ≠ 0 := by
  obtain ⟨sp⟩ := splitting hr he hp hd hc
  obtain ⟨d,hi,hfix,hinj⟩ := get_tensor hr he sp
  have hr' := contra_rel hr
  have hs := (both hr' (contra_nz he)).1
  obtain ⟨z,hz⟩ := perfect hr' hs hi (contracted_ne hinj)
  let T : Mat E := Matrix.of fun i j => d z (i,j)
  refine ⟨T,hfix z,?_⟩
  have heq (x y : Vec E) : contracted d x y z = x ⬝ᵥ T.mulVec y := by
    change tensor x y ⬝ᵥ d z = _
    simp only [dotProduct,mulVec,Fintype.sum_prod_type,tensor_apply,Finset.mul_sum,T,
      Matrix.of_apply,mul_assoc,mul_comm,mul_left_comm]
  have hker : LinearMap.ker T.toLin' = ⊥ := by
    apply bot_unique
    intro v hv
    change T.mulVec v = 0 at hv
    exact hz v (fun y => by
      rw [sym12 hr' hs hi (contracted_ne hinj),heq,hv,dotProduct_zero])
  exact (T.isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker))).ne_zero
theorem exponential {ε : ℝ} (heps : 0 < ε) (heps' : ε < 1/2) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
      (e f h : Node → Mat E) (P : Big E), e ≠ 0 → Relations e f h →
      P*P = P → P.rank = 26 → Compatible P e f → ∀ n r t : ℕ, 2*r ≤ n →
      N ≤ n → (r:ℝ) ≤ (1/2-ε)*n →
        (1-Real.exp (-c*n))*26^n*t ≤ (Module.finrank E (D P n r t):ℝ) := by
  obtain ⟨c,N,hc,h⟩ := lower_bound heps heps'
  refine ⟨c,N,hc,?_⟩
  intro E _ _ _ e f H P he hr hp hd hP n r t hn
  obtain ⟨T,hT,hdet⟩ := nonsingular hr he hp hd hP
  exact h E P n r t (many_of_nonsingular hT hdet hn)
end
end MatchingB

namespace MatchingB
noncomputable section
open Cardinal
open scoped Cardinal
theorem into_complex (K : Type) [Field K] [CharZero K] (hk : #K ≤ ℵ₀) : Nonempty (K →+* ℂ) := by
  let F := FractionRing (MvPolynomial ℂ K)
  let L := AlgebraicClosure F
  have hc : ℵ₀ < #ℂ := by rw [mk_complex];exact aleph0_lt_continuum
  have hf : #F = #ℂ := by
    unfold F
    rw [mk_fractionRing,MvPolynomial.cardinalMk_eq_max,sup_eq_right.mpr (hk.trans hc.le),
      sup_eq_left.mpr hc.le]
  have hl : #L = #ℂ := by
    refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max F L).trans ?_) ?_
    · exact max_le hf.le hc.le
    · rw [← hf]
      exact mk_le_of_injective (algebraMap F L).injective
  obtain ⟨g⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hc (Cardinal.eq.mp hl.symm)
  exact ⟨g.symm.toRingHom.comp ((algebraMap F L).comp
    ((algebraMap (MvPolynomial ℂ K) F).comp MvPolynomial.C))⟩
theorem finite_field {E : Type} [Field E] [CharZero E] (s : Set E) (hs : s.Finite) :
    ∃ K : IntermediateField ℚ E, s ⊆ K ∧ Nonempty (K →+* ℂ) := by
  let K := IntermediateField.adjoin ℚ s
  haveI := hs.fintype
  refine ⟨K,IntermediateField.subset_adjoin _ _,into_complex K ?_⟩
  apply (IntermediateField.cardinalMk_adjoin_le ℚ s).trans
  exact sup_le (sup_le (by simp) (lt_aleph0_of_finite _).le) le_rfl
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped Classical
variable {E K : Type} [Field E] [Field K] {n r t : ℕ}
abbrev Family (E : Type) (n r t : ℕ) := S n r → W n t → E
def total (P : Big E) (w : Family E n r t) : W n t → E :=
  ∑ p, (A P p).mulVec (w p)
theorem as_total {P : Big E} {v : W n t → E} (hv : v ∈ D P n r t) :
    ∃ w : Family E n r t, v = total P w := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,z,rfl⟩ := hy
    refine ⟨Pi.single p z,?_⟩
    rw [total,sum_eq_single p]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  | zero => exact ⟨0,by simp [total]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,by simp [total,Matrix.mulVec_add,sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨a • u,by simp [total,Matrix.mulVec_smul,Finset.smul_sum]⟩
variable (g : E →+* K)
theorem map_a (P : Big E) (p : S n r) :
    (A (t := t) P p).map g = A (P.map g) p := by
  ext x y
  simp only [A,Matrix.map_apply,Matrix.of_apply,map_mul,map_prod]
  split <;> simp
theorem map_d (X : Mat E) : (deriv X).map g = deriv (X.map g) := by
  ext x y; simp only [Matrix.map_apply,deriv_apply,map_add]; split <;> split <;> simp
theorem map_total (P : Big E) (w : Family E n r t) :
    g ∘ total P w = total (P.map g) (fun p => g ∘ w p) := by
  funext x
  simp only [Function.comp_apply,total,Finset.sum_apply,map_sum,RingHom.map_mulVec,map_a]
theorem map_eq {ι κ : Type} (X Y : Matrix ι κ E) : X.map g = Y.map g ↔ X = Y :=
  (Matrix.map_injective g.injective).eq_iff
theorem map_scaled (a : E) (X : Mat E) : (a • X).map g = g a • X.map g := by
  ext;simp [map_mul]
theorem map_diff (X Y : Mat E) : (X-Y).map g = X.map g - Y.map g := by
  ext;simp
theorem map_cartan (i j : Node) : g (cartan E i j) = cartan K i j := by
  unfold cartan;simp [apply_ite g,show g 2 = 2 by rw [show (2:E) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two]]
theorem map_rel (e f h : Node → Mat E) :
    Relations (fun i => (e i).map g) (fun i => (f i).map g) (fun i => (h i).map g)
      ↔ Relations e f h := by
  unfold Relations
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have h0 : (0 : Mat E).map g = 0 := by ext;simp
  have he : (if i = j then (h i).map g else 0) =
      (if i = j then h i else 0).map g := by split <;> simp [h0]
  rw [he,← map_cartan g,← map_neg]
  simp only [← Matrix.map_mul,← map_diff,← map_scaled,map_eq]
theorem map_central (P : Big E) (X : Mat E) :
    Central (P.map g) (X.map g) ↔ Central P X := by
  rw [Central,← map_d,← Matrix.map_mul,← Matrix.map_mul,map_eq];rfl
theorem map_comp (P : Big E) (e f : Node → Mat E) :
    Compatible (P.map g) (fun i => (e i).map g) (fun i => (f i).map g) ↔ Compatible P e f := by
  simp only [Compatible,map_central]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped Classical
variable {E K : Type} [Field E] [Field K] {n r t : ℕ}
def Bad (e f h : Node → Mat E) (L : Incl E) (R : Proj E) (w : Family E n r t) :=
  e ≠ 0 ∧ Relations e f h ∧ R*L = 1 ∧ Compatible (L*R) e f ∧
  total (L*R) w ≠ 0 ∧ ∀ p : S n r, (A (L*R) p).mulVec (total (L*R) w) = 0
theorem map_bad (g : E →+* K) (e f h : Node → Mat E) (L : Incl E) (R : Proj E)
    (w : Family E n r t) :
    Bad (fun i => (e i).map g) (fun i => (f i).map g) (fun i => (h i).map g)
      (L.map g) (R.map g) (fun p => g ∘ w p) ↔ Bad e f h L R w := by
  have he : (fun i => (e i).map g) = 0 ↔ e = 0 := by
    constructor
    · intro hh;funext i;apply (map_eq g _ _).mp
      rw [congrFun hh i];ext;simp
    · rintro rfl;funext i;ext;simp
  have hr : (R*L).map g = 1 ↔ R*L = 1 := by
    rw [← map_eq g (R*L) 1,show (1:Mat E).map g = 1 by ext;simp [Matrix.one_apply]]
  have hz (v : W n t → E) : g ∘ v = 0 ↔ v = 0 := by
    simp only [funext_iff,Function.comp_apply,Pi.zero_apply,map_eq_zero]
  unfold Bad
  rw [← Matrix.map_mul,← Matrix.map_mul,hr,map_comp,map_rel,← map_total,Ne,Ne,hz,he]
  simp only [← map_a]
  have hx (p : S n r) :
      ((A (L*R) p).map g).mulVec (g ∘ total (L*R) w) =
      g ∘ ((A (L*R) p).mulVec (total (L*R) w)) := by
    funext i;exact (RingHom.map_mulVec g _ _ _).symm
  simp only [hx,hz]
theorem reduce_bad [CharZero E] {e f h : Node → Mat E} {L : Incl E} {R : Proj E}
    {w : Family E n r t} (hb : Bad e f h L R w) :
    ∃ (e' f' h' : Node → Mat ℂ) (L' : Incl ℂ) (R' : Proj ℂ) (w' : Family ℂ n r t),
      Bad e' f' h' L' R' w' := by
  let entries := fun (X : Node → Mat E) => Set.range (fun z : Node × Pair => X z.1 z.2.1 z.2.2)
  let s := entries e ∪ (entries f ∪ (entries h ∪
    (Set.range (fun z : Pair × Fin 26 => L z.1 z.2) ∪
    (Set.range (fun z : Fin 26 × Pair => R z.1 z.2) ∪
    Set.range (fun z : S n r × W n t => w z.1 z.2)))))
  obtain ⟨K,hk,⟨g⟩⟩ := finite_field s (by
    unfold s entries;repeat' first | apply Set.Finite.union | apply Set.finite_range)
  let ι : K →+* E := K.subtype
  let e' : Node → Mat K := fun i => Matrix.of fun j k => ⟨e i j k,hk (.inl ⟨(i,j,k),rfl⟩)⟩
  let f' : Node → Mat K := fun i => Matrix.of fun j k => ⟨f i j k,hk (.inr (.inl ⟨(i,j,k),rfl⟩))⟩
  let h' : Node → Mat K := fun i => Matrix.of fun j k => ⟨h i j k,hk (.inr (.inr (.inl ⟨(i,j,k),rfl⟩)))⟩
  let L' : Incl K := Matrix.of fun i j => ⟨L i j,hk (.inr (.inr (.inr (.inl ⟨(i,j),rfl⟩))))⟩
  let R' : Proj K := Matrix.of fun i j => ⟨R i j,hk (.inr (.inr (.inr (.inr (.inl ⟨(i,j),rfl⟩)))))⟩
  let w' : Family K n r t := fun i j => ⟨w i j,hk (.inr (.inr (.inr (.inr (.inr ⟨(i,j),rfl⟩)))))⟩
  exact ⟨_,_,_,_,_,_,(map_bad g e' f' h' L' R' w').mpr
    ((map_bad ι e' f' h' L' R' w').mp hb)⟩
end
end MatchingB
