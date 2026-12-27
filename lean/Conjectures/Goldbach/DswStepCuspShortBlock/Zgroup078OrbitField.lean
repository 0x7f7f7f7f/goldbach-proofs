import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup067OrbitHeights
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup077GeometryModule
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zOrbitField

/-! Every ordinary cyclic trace is bounded above by twice the corresponding twisted surface count. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

theorem compare_surface (hp : P.natDegree=1) (hm : P.Monic) (hq : Q.Monic)
    (hc : IsCoprime Q P) (ho : (2:K)≠0) (hn : 2≤n) (k : ℕ)
    {E : Type} [Field E] [Fintype E] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))] (he : Fintype.card E=Fintype.card K^n) :
    count (cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P n k) ≤
    2 * surface (powerHom κ) (residuePower κ Q) (P.map κ) := by
  have hd : (P.map κ).natDegree=1 := by rw [natDegree_map,hp]
  have hj : Irreducible (P.map κ) := irreducible_of_degree_eq_one
    (by rw [degree_eq_natDegree (hm.map κ).ne_zero,hd];rfl)
  have ht := fixed_coeff (finite_fixed κ (powerHom_apply κ)) P
  have h := cycles_compare κ hq hc hp hm he hn ho (by decide : 0<1) (by decide : 1<2) k
  rw [one_mul,two_surface hj (hm.map κ) hd ht (hq.map κ) ((isCoprime_map κ).mpr hc)
    (residuePower_honors κ Q)] at h
  exact h

theorem overfield (K : Type) [Field K] [Fintype K] (hn : 0<n) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : K →+* E),
      Fintype.card E=Fintype.card K^n := by
  obtain ⟨p,_,_,hp,_⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension K p n
  let _ := Fintype.ofFinite E
  refine ⟨E,inferInstance,inferInstance,algebraMap K E,?_⟩
  rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card]
  exact FiniteField.natCard_extension K p n

end DSWBlock.Cover

end

end zOrbitField

section zGeometryFinite

/-! For points over finite fields a based frame exists over an explicit finite extension. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F]
  {ι : K →+* E} {j : E →+* L} {d n : ℕ} {D : Arr E}

lemma finite_solution (ι : K →+* E) (hm : V.Monic) (hx : X ∣ V) (hD : D ∈ cone E) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (j : E →+* F) (g : SL (AdjoinRoot (V.map (j.comp ι)))),
      On (j.comp ι) hx (D.map j) g := by
  obtain ⟨d,hd,he⟩ := some_degree ι
  let := Plane.fin (hm.map ι).ne_zero
  let m := Fintype.card (SL (AdjoinRoot (V.map ι)))
  have hp : 0 < m := Fintype.card_pos
  obtain ⟨F,_,_,j,hf⟩ := overfield E hp
  let := Plane.fin (hm.map (j.comp ι)).ne_zero
  obtain ⟨e,hh⟩ := upper_side ι j hm he
  have hv := e.commute
  rw [hh] at hv
  refine ⟨F,inferInstance,inferInstance,j,solve_norm hm hx (Nat.mul_pos hd hp) ?_ (cone_lift j hD) ?_⟩
  · rw [hf,he,pow_mul]
  rw [← motion_lift hv hD,← e.quot.product,norm_trivial (residue_period he ι V),send_one]

omit [Fintype E] in
lemma map_pure {D : Arr E} (hd : Pure D) (j : E →+* L) : Pure (D.map j) :=
  ⟨by simpa [tr,Arr.map] using congrArg j hd.1,by rw [det_map,hd.2,dswRoot_map_zero]⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryFinite

section zGeometryTransfer

/-! Transport normalized solutions through arbitrary embeddings of finite fields. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F]
  {ι : K →+* E} {j : E →+* L} {d n : ℕ} {D : Arr E}

lemma transport (hm : V.Monic) {hx : X ∣ V} {g : SL (AdjoinRoot (V.map ι))}
    (hg : On ι hx D g) (j : E →+* L) :
    ∃ h, On (j.comp ι) hx (D.map j) h := by
  obtain ⟨d,_,he⟩ := some_degree ι
  obtain ⟨e,hi⟩ := upper_side ι j hm he
  have hc := e.commute
  rw [hi] at hc
  have hz (x : AdjoinRoot (V.map ι)) :
      atZero (zero_map (j.comp ι) hx) (e.rem x)=j (atZero (zero_map ι hx) x) := by
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    change atZero _ (e.rem (res _ P))=j (atZero _ (res _ P))
    rw [hc,atZero_res,atZero_res,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,coeff_map]
  refine ⟨send e.rem g,map_pure hg.1 j,?_,?_⟩
  · have hh : send (atZero (zero_map (j.comp ι) hx)) (send e.rem g)=
        send j (send (atZero (zero_map ι hx)) g) := by
      apply mat_ext
      apply Arr.ext <;> exact hz _
    rw [hh,hg.2.zero,send_one]
  have hm' : ((straight D).map (res (V.map ι))).map e.rem =
      (straight (D.map j)).map (res (V.map (j.comp ι))) := by
    apply Arr.ext <;> simp only [Arr.map] <;> rw [hc] <;> simp [straight,Arr.map,scalar]
  rw [mat_send,← e.quot.arr,hg.2.equation,Arr.map_mul,hm']

end Geometry
end DSWBlock.Cover

end

end zGeometryTransfer

section zGeometryDescent

/-! Every point on the nilpotent cone over the algebraic closure descends to a finite extension. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F]
  {ι : K →+* E} {j : E →+* L} {d n : ℕ} {D : Arr E}

lemma of_pure {N : Arr E} (hn : Pure N) : N ∈ cone E := mem_filter.mpr ⟨mem_univ _,hn⟩

lemma descend (K : Type) [Field K] [Fintype K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {N : Arr L} (hn : Pure N) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (ι : K →+* E)
      (j : E →+* L) (D : Arr E), j.comp ι=algebraMap K L ∧ D ∈ cone E ∧ D.map j=N := by
  let s : Finset L := {N.a,N.b,N.c,N.d}
  let A := IntermediateField.adjoin K (s:Set L)
  have hf : FiniteDimensional K A :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral
  have : Finite A := Module.finite_of_finite K
  let := Fintype.ofFinite A
  let j := algebraMap A L
  have ht : (s:Set L) ⊆ A := IntermediateField.subset_adjoin K _
  let D : Arr A := ⟨⟨N.a,ht (by simp [s])⟩,⟨N.b,ht (by simp [s])⟩,
    ⟨N.c,ht (by simp [s])⟩,⟨N.d,ht (by simp [s])⟩⟩
  have he : D.map j=N := rfl
  refine ⟨A,_,inferInstance,algebraMap K A,j,D,?_,?_,he⟩
  · exact (IsScalarTower.algebraMap_eq K A L).symm
  apply of_pure
  refine ⟨j.injective ?_,j.injective ?_⟩
  · rw [dswRoot_map_zero,tr,dswRoot_map_add]
    exact hn.1
  rw [← det_map,he,hn.2,dswRoot_map_zero]

end Geometry
end DSWBlock.Cover

end

end zGeometryDescent

section zGeometryFull

/-! All geometric fibers of the normalized Lang cover are nonempty. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F]
  {ι : K →+* E} {j : E →+* L} {d n : ℕ} {D : Arr E}

omit [Fintype E] in
lemma extend_field [IsAlgClosed L] (j : E →+* L) (i : E →+* F) :
    ∃ k : F →+* L, k.comp i=j := by
  let := i.toAlgebra
  let := j.toAlgebra
  let k : F →ₐ[E] L := IsAlgClosed.lift
  exact ⟨k.toRingHom,RingHom.ext (fun x => k.commutes x)⟩

lemma full [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L] (hm : V.Monic)
    (hx : X ∣ V) : Full (algebraMap K L) hx := by
  intro N hn
  obtain ⟨E,_,_,ι,j,D,hκ,hd,he⟩ := descend K hn
  obtain ⟨F,_,_,i,g,hg⟩ := finite_solution ι hm hx hd
  obtain ⟨k,hk⟩ := extend_field j i
  have ht := transport hm hg k
  have h₁ : k.comp (i.comp ι)=algebraMap K L := (congrArg (fun j => j.comp ι) hk).trans hκ
  have h₂ : (D.map i).map k=N := by
    refine Eq.trans ?_ he
    rw [← hk]
    rfl
  rwa [h₁,h₂] at ht

end Geometry
end DSWBlock.Cover

end

end zGeometryFull

section zGeometryPolynomial

/-! Specialization of multivariate polynomial functions in all frame and base coordinates. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

lemma Place.polynomial {J : Type} {P : Place I L} {u : I → J → L} {v : J → L}
    (h : ∀ j, P.holds (fun i => u i j) (v j)) (F : MvPolynomial J L) :
    P.holds (fun i => MvPolynomial.eval (u i) F) (MvPolynomial.eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C];exact P.const _
  | add F G hf hg => simp only [dswRoot_map_add];exact P.add hf hg
  | mul_X F j hf =>
    simp only [dswRoot_map_mul,MvPolynomial.eval_X]
    exact P.mul hf (h j)

inductive Slot4 | a | b | c | d
deriving DecidableEq

instance : Fintype Slot4 := ⟨{.a,.b,.c,.d},by intro x;cases x <;> simp⟩

def read (M : Arr S) : Slot4 → S
  | .a => M.a
  | .b => M.b
  | .c => M.c
  | .d => M.d

lemma Entries.read_coord [Algebra L S] {P : Place I L} {U : I → Arr S} {A : Arr S}
    (h : Entries P U A) (j : Slot4) (ℓ : S →ₗ[L] L) :
    P.holds (fun i => ℓ (read (U i) j)) (ℓ (read A j)) := by
  cases j
  · exact h.a _
  · exact h.b _
  · exact h.c _
  exact h.d _

variable {J : Type} [Algebra L S]

def coords (B : Module.Basis J L S) (N : Arr L) (g : SL S) : Slot4 ⊕ (Slot4 × J) → L
  | .inl j => read N j
  | .inr (j,k) => B.coord k (read (mat g) j)

lemma coordinates (B : Module.Basis J L S) {P : Place I L} {U : I → Arr L}
    {N : Arr L} {h : I → SL S} {g : SL S} (hu : Entries P U N)
    (hh : Entries P (fun i => mat (h i)) (mat g))
    (F : MvPolynomial (Slot4 ⊕ (Slot4 × J)) L) :
    P.holds (fun i => MvPolynomial.eval (coords B (U i) (h i)) F)
      (MvPolynomial.eval (coords B N g) F) := by
  apply Place.polynomial
  rintro (j|⟨j,k⟩)
  · exact hu.read_coord j LinearMap.id
  exact hh.read_coord j (B.coord _)

end Geometry
end DSWBlock.Cover

end

end zGeometryPolynomial

section zGeometryIdem

/-! A polynomial idempotent on the normalized Lang cover has a single value. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

variable {J : Type}

def bit (L : Type) [Field L] (b : Bool) : L := if b then 1 else 0

lemma bit_inj (L : Type) [Field L] : Function.Injective (bit L) := by
  intro a b
  cases a <;> cases b <;> simp [bit]

lemma regular_polynomial (B : Module.Basis J L (AdjoinRoot (V.map κ)))
    (F : MvPolynomial (Slot4 ⊕ (Slot4 × J)) L)
    (hv : ∀ N g, On κ hx N g → MvPolynomial.eval (coords B N g) F=bit L (f N g)) :
    RegularTest κ hx f := by
  intro I P M h N g b hu hg hc he hb
  have ht := coordinates B hc he F
  have hw (i : I) : MvPolynomial.eval (coords B (M i) (h i)) F=bit L b :=
    (hv _ _ (hu i)).trans (congrArg (bit L) (hb i))
  simp only [hw,hv _ _ hg] at ht
  exact bit_inj L (P.unique ht (P.const _))

lemma bit_value {x : L} (h : IsIdempotentElem x) : x=bit L (decide (x=1)) := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp h with rfl|rfl <;> simp [bit]

theorem no_idempotent [IsAlgClosed L] [Infinite L] [Fintype (AdjoinRoot V)]
    (B : Module.Basis J L (AdjoinRoot (V.map κ))) (F : MvPolynomial (Slot4 ⊕ (Slot4 × J)) L)
    (hi : ∀ N g, On κ hx N g → IsIdempotentElem (MvPolynomial.eval (coords B N g) F))
    (hm : V.Monic) (hs : V.Splits) (hk : 3<Fintype.card K) (hu : (2:K)≠0) (h : Full κ hx)
    (hg : On κ hx N g) :
    MvPolynomial.eval (coords B N g) F=MvPolynomial.eval (coords B 0 1) F := by
  let f := fun N g => decide (MvPolynomial.eval (coords B N g) F=1)
  have he : ∀ N g, On κ hx N g → MvPolynomial.eval (coords B N g) F=bit L (f N g) :=
    fun _ _ hh => bit_value (hi _ _ hh)
  have hz : On κ hx 0 1 := (zero_on hx).mpr ⟨send_one _,send_one _⟩
  rw [he _ _ hg,he _ _ hz,(regular_polynomial B F he).constant hm hs hk hu h hg]

end Geometry
end DSWBlock.Cover

end

end zGeometryIdem

section zGeometryClosed

/-! The preimage of the nilpotent cone cannot be partitioned into two nonempty polynomially closed sets. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {N : Arr L} {g : SL (AdjoinRoot (V.map κ))} {hx : X ∣ V}
variable {f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool}

variable {J : Type}

def Vanishes (s : Set (MvPolynomial J L)) (x : J → L) := ∀ P ∈ s, MvPolynomial.eval x P=0

omit [Fintype K] in
lemma closed_transport (B : Module.Basis J L (AdjoinRoot (V.map κ)))
    (s : Set (MvPolynomial (Slot4 ⊕ (Slot4 × J)) L))
    {P : Place I L} {U : I → Arr L} {h : I → SL (AdjoinRoot (V.map κ))}
    (hu : Entries P U N) (hh : Entries P (fun i => mat (h i)) (mat g))
    (hs : ∀ i, Vanishes s (coords B (U i) (h i))) : Vanishes s (coords B N g) := by
  intro F hF
  have he := coordinates B hu hh F
  have ha (i : I) := hs i F hF
  simp only [ha] at he
  exact P.unique he (P.const _)

def Component (κ : K →+* L) (hx : X ∣ V)
    (B : Module.Basis J L (AdjoinRoot (V.map κ)))
    (s : Bool → Set (MvPolynomial (Slot4 ⊕ (Slot4 × J)) L))
    (f : Arr L → SL (AdjoinRoot (V.map κ)) → Bool) :=
  ∀ N g, On κ hx N g → ∀ b, Vanishes (s b) (coords B N g) ↔ f N g=b

lemma Component.regular {B : Module.Basis J L (AdjoinRoot (V.map κ))}
    {s : Bool → Set (MvPolynomial (Slot4 ⊕ (Slot4 × J)) L)}
    (hc : Component κ hx B s f) : RegularTest κ hx f := by
  intro I P M h N g b hu hg he hh hb
  apply (hc _ _ hg b).mp
  exact closed_transport B _ he hh (fun i => (hc _ _ (hu i) b).mpr (hb i))

theorem geometric_connected [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L] [Infinite L]
    [Fintype (AdjoinRoot V)] (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    (hk : 3<Fintype.card K) (hu : (2:K)≠0)
    (B : Module.Basis J L (AdjoinRoot (V.map (algebraMap K L))))
    (s : Bool → Set (MvPolynomial (Slot4 ⊕ (Slot4 × J)) L))
    (hc : ∀ N g, On (algebraMap K L) hx N g → ∃! b, Vanishes (s b) (coords B N g)) :
    ∃ b, ∀ N g, On (algebraMap K L) hx N g → Vanishes (s b) (coords B N g) := by
  let f := fun N g => decide (Vanishes (s true) (coords B N g))
  have ht : Component (algebraMap K L) hx B s f := by
    intro N g hg b
    obtain ⟨a,ha,hh⟩ := hc _ _ hg
    have he (c) : Vanishes (s c) (coords B N g) ↔ c=a :=
      ⟨hh c,fun h => h.symm ▸ ha⟩
    simp only [f,he]
    cases a <;> cases b <;> simp
  exact ⟨f 0 1,fun N g hg => (ht N g hg _).mpr
    (ht.regular.constant hm hs hk hu (full hm hx) hg)⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryClosed

section zWeightPhase

/-! Simultaneous recurrence of finitely many unit complex phases. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
namespace Weights
variable {J : Type} [Fintype J] {z : ℂ}

def ray (z : ℂ) := if z=0 then 1 else z/(‖z‖:ℂ)

lemma ray_norm (z : ℂ) : ‖ray z‖=1 := by
  unfold ray
  split
  · exact norm_one
  rename_i h
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

lemma ray_back (z : ℂ) : (‖z‖:ℂ)*ray z=z := by
  unfold ray
  split
  · rename_i he
    simp [he]
  rename_i he
  exact mul_div_cancel₀ z (by exact_mod_cast norm_ne_zero_iff.mpr he)

lemma nonnegative (z : ℂ) (n : ℕ) (h : ‖1-ray z^n‖<1) : 0 ≤ (z^n).re := by
  have he := (Complex.re_le_norm _).trans_lt h
  rw [Complex.sub_re,Complex.one_re] at he
  have hp : 0 ≤ (ray z^n).re := by linarith
  conv_rhs => rw [← ray_back z,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) hp

lemma close_powers (z : ℂ) {m n : ℕ} (hm : m ≤ n) (h : ‖ray z^m-ray z^n‖<1) :
    0 ≤ (z^(n-m)).re := by
  apply nonnegative
  have hh : ‖ray z^m‖=1 := by rw [norm_pow,ray_norm,one_pow]
  have he : ray z^m - ray z^n=ray z^m*(1-ray z^(n-m)) := by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hm]
  rwa [he,norm_mul,hh,one_mul] at h

end Weights
end DSWBlock.Cover

end

end zWeightPhase

section zWeightReturn

/-! A finite negative trace term is favorable along arbitrarily large degrees, with no restriction on modulus. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}
namespace Weights
variable {J : Type} [Fintype J] {z : ℂ}

lemma recurrence (z : J → ℂ) (k : ℕ) :
    ∃ d ≥ k, ∀ j, 0 ≤ ((z j)^d).re := by
  let u : ℕ → J → ℂ := fun n j => ray (z j)^n
  have hu (n : ℕ) : u n ∈ Metric.closedBall (0:J → ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simp [u,ray_norm]
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp hx) (1/2) (by norm_num)
  let m := φ n+k
  have hnm : n ≤ m := le_trans (hφ.id_le n) (Nat.le_add_right (φ n) k)
  have he := dist_triangle (u (φ n)) x (u (φ m))
  rw [dist_comm x (u (φ m)),dist_eq_norm,dist_eq_norm,dist_eq_norm] at he
  have hv : ‖u (φ n) - u (φ m)‖ < 1 := by
    have hh := hn n le_rfl
    have hi := hn m hnm
    simp only [Function.comp_apply,dist_eq_norm] at hh hi
    linarith
  have hle := show φ n ≤ φ m from hφ.monotone hnm
  have hg : φ n+k ≤ φ m := hφ.id_le m
  refine ⟨φ m-φ n,by omega,fun j => close_powers (z j) hle ?_⟩
  exact (norm_le_pi_norm (u (φ n)-u (φ m)) j).trans_lt hv

lemma trace_lower (z : J → ℂ) (k : ℕ) :
    ∃ d ≥ k, 0 ≤ ∑ j, ((z j)^d).re := by
  obtain ⟨d,hd,hp⟩ := recurrence z k
  exact ⟨d,hd,sum_nonneg (fun j _ => hp j)⟩

end Weights
end DSWBlock.Cover

end

end zWeightReturn
