import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup017LangFree
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup016CoverCut
import Conjectures.Goldbach.DswStepGammaProgression.Characters
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup012CellSum

section zLangMatch

/-! Extending a prescribed bijection of transcendence bases to an automorphism over the constants. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed F] {ι : Type} {x y : ι → F}

theorem match_basis (hx : IsTranscendenceBasis K x) (hy : IsTranscendenceBasis K y) :
    ∃ τ : F ≃+* F, (∀ a : K, τ (algebraMap K F a) = algebraMap K F a) ∧
      ∀ i, τ (x i) = y i := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis y hy
  let e := hx.1.aevalEquiv.symm.trans hy.1.aevalEquiv
  let τ := IsAlgClosure.equivOfEquiv F F e.toRingEquiv
  have he (p : MvPolynomial ι K) :
      τ (MvPolynomial.aeval x p) = MvPolynomial.aeval y p := by
    rw [← hx.1.algebraMap_aevalEquiv p,← hy.1.algebraMap_aevalEquiv p,
      show τ = IsAlgClosure.equivOfEquiv F F e.toRingEquiv from rfl,
      IsAlgClosure.equivOfEquiv_algebraMap]
    change algebraMap _ F (hy.1.aevalEquiv (hx.1.aevalEquiv.symm (hx.1.aevalEquiv p))) = _
    rw [AlgEquiv.symm_apply_apply]
  exact ⟨τ,fun a => by simpa using he (MvPolynomial.C a),
    fun i => by simpa using he (MvPolynomial.X i)⟩

end DSWBlock.Lang

end

end zLangMatch

section zLangNonSquare

/-! A non-square polynomial remains non-square at a generic point of the rational function field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

lemma square_quotient {p r d : F[X]} (hr : r≠0) (he : p^2 = d*r^2) :
    IsSquare d := by
  have hd : r^2 ∣ p^2 := by rw [he]; exact dvd_mul_left _ _
  obtain ⟨s,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp hd
  rw [mul_pow,mul_comm d] at he
  exact ⟨s,(mul_left_cancel₀ (pow_ne_zero 2 hr) he).symm.trans (sq s)⟩

lemma no_square_eval {x a : F} (hx : Transcendental K x)
    (hd : D ∈ lifts (algebraMap K F)) (hn : ¬IsSquare D)
    (ha : a ∈ IntermediateField.adjoin K ({x} : Set F)) :
    a^2 ≠ D.eval x := by
  intro he
  obtain ⟨d,rfl⟩ := (mem_lifts _).mp hd
  rw [eval_map_algebraMap] at he
  have hi := transcendental_iff_injective.mp hx
  obtain ⟨p,r,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K a).mp ha
  have hz : aeval x r ≠ 0 := by
    intro h
    rw [h,div_zero,zero_pow (by decide : (2:ℕ)≠0)] at he
    have h0 : d=0 := hi (by rw [dswRoot_map_zero,he])
    exact hn ⟨0,by rw [h0,Polynomial.map_zero,mul_zero]⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hz)] at he
  have he' : p^2 = d*r^2 := hi (by rw [dswRoot_map_mul,dswRoot_map_pow,dswRoot_map_pow,he])
  have hr : r≠0 := fun h => hz (by rw [h,dswRoot_map_zero])
  obtain ⟨s,h⟩ := square_quotient hr he'
  exact hn ⟨s.map (algebraMap K F),by rw [h,Polynomial.map_mul]⟩

end DSWBlock.Lang

end

end zLangNonSquare

section zLangOneSign

/-! Transitivity on the two possible signs over a normal extension. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

lemma one_sign [Normal K F] {a b : F} {d : K} (ha : a^2=algebraMap K F d)
    (hb : b^2=algebraMap K F d) (hn : ∀ r : K, r^2 ≠ d) :
    ∃ τ : F ≃ₐ[K] F, τ a=b := by
  have hi := irreducible_X_pow_sub_C_of_prime Nat.prime_two hn
  let p := X^2-C d
  have he : aeval b p=0 := by simp [p,hb]
  have hm := minpoly.eq_of_irreducible_of_monic hi he (monic_X_pow_sub_C _ (by decide))
  apply minpoly.exists_algEquiv_of_root (K:=K) (Algebra.IsAlgebraic.isAlgebraic b)
  rw [← hm]
  simp [ha]

lemma map_lifted {τ : F ≃+* F} (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K F a)
    (hd : D ∈ lifts (algebraMap K F)) : D.map τ.toRingHom=D := by
  ext i
  obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts D).mp hd i
  rw [coeff_map,← ha]
  exact hτ a

lemma eval_fixed {τ : F ≃+* F} (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K F a)
    (hd : D ∈ lifts (algebraMap K F)) (x : F) : τ (D.eval x) = D.eval (τ x) := by
  change τ.toRingHom (D.eval x) = D.eval (τ.toRingHom x)
  rw [← eval_map_apply,map_lifted hτ hd]

end DSWBlock.Lang

end

end zLangOneSign

section zLangNormal

/-! Normality above a field containing all generic abscissas, and algebraicity of the other ordinates. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed F] {ι : Type} {x : ι → F}

lemma basis_normal (hx : IsTranscendenceBasis K x) (S : IntermediateField K F)
    (hs : ∀ i, x i ∈ S) : Normal S F := by
  let A := IntermediateField.adjoin K (Set.range x)
  have hAS : A ≤ S := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact hs i)
  let j := (IntermediateField.inclusion hAS).toRingHom
  have hh : Algebra.IsAlgebraic S F := by
    constructor
    intro a
    obtain ⟨p,hp,he⟩ := hx.isAlgebraic_field.1 a
    refine ⟨p.map j,fun e => hp ((Polynomial.map_injective j j.injective)
      (e.trans (Polynomial.map_zero _).symm)),?_⟩
    rw [← eval_map_algebraMap,Polynomial.map_map]
    rw [← eval_map_algebraMap] at he
    exact he
  let _ : IsAlgClosure S F := ⟨inferInstance,hh⟩
  exact IsAlgClosure.normal S F

lemma sign_mem (S : IntermediateField K F) [IsAlgClosed S] {z a : F}
    (hd : D ∈ lifts (algebraMap K F)) (hz : z ∈ Set.range (algebraMap S F))
    (ha : a^2=D.eval z) : a ∈ Set.range (algebraMap S F) := by
  obtain ⟨d,he⟩ := over_eval hz (extend_lift S hd)
  have hp : X^2-C (D.eval z) ∈ lifts (algebraMap S F) :=
    (mem_lifts _).mpr ⟨X^2-C d,by simp [he]⟩
  exact over_root hp (monic_X_pow_sub_C _ (by decide)).ne_zero
    (by rw [eval_sub,eval_pow,eval_X,eval_C,ha,sub_self])

end DSWBlock.Lang

end

end zLangNormal

section zLangChange

/-! Moving a single ordinate while fixing all abscissas and every other ordinate. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed F] {ι : Type} {x y : ι → F}

theorem change_one (hx : IsTranscendenceBasis K x)
    (hd : D ∈ lifts (algebraMap K F)) (hn : ¬IsSquare D)
    (hy : ∀ i, (y i)^2=D.eval (x i)) (i : ι) {a : F} (ha : a^2=D.eval (x i)) :
    ∃ τ : F ≃+* F, (∀ b : K, τ (algebraMap K F b) = algebraMap K F b) ∧
      (∀ j, τ (x j)=x j) ∧ τ a=y i ∧ ∀ j, j ≠ i → τ (y j)=y j := by
  obtain ⟨S,hS,hs,hs'⟩ := separate_parameter hx.1 i
  have ht : Transcendental S (x i) := by
    intro h
    apply hs
    rw [← IntermediateField.mem_bot,← (IsAlgClosed.algebraicClosure_eq_bot_iff S F).mpr hS,
      mem_algebraicClosure_iff]
    exact h
  let A := IntermediateField.adjoin S ({x i} : Set F)
  let T := A.restrictScalars K
  have hST {b : F} (hb : b ∈ Set.range (algebraMap S F)) : b ∈ T := by
    obtain ⟨b,rfl⟩ := hb
    exact A.algebraMap_mem b
  have he (j) : x j ∈ T := by
    by_cases hj : j=i
    · subst j; exact IntermediateField.mem_adjoin_simple_self S (x i)
    exact hST (hs' j hj)
  have := basis_normal hx T he
  have hl := extend_lift S hd
  let d : T := ⟨D.eval (x i), (by
    obtain ⟨b,hb⟩ := over_eval (K:=T) (x:=x i) ⟨⟨x i,he i⟩,rfl⟩ (extend_lift T hd)
    rw [← hb]; exact b.property)⟩
  have hh (r : T) : r^2 ≠ d := by
    intro hr
    apply no_square_eval ht hl hn (a:=(r:F)) r.property
    exact congrArg (fun u : T => (u:F)) hr
  obtain ⟨τ,hτ⟩ := one_sign (d:=d) (a:=a) (b:=y i) ha (hy i) hh
  have hfix (u : F) (hu : u ∈ T) : τ u=u := τ.commutes ⟨u,hu⟩
  exact ⟨τ.toRingEquiv,fun b => hfix _ (T.algebraMap_mem b),fun j => hfix _ (he j),hτ,
    fun j hj => hfix _ (hST (sign_mem S hd (hs' j hj) (hy j)))⟩

end DSWBlock.Lang

end

end zLangChange

section zLangConjugate

/-! Conjugacy over the constants of two generic ordered tuples on the quadratic curve. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed F] {ι : Type} {x y a b : ι → F}

theorem match_subset (hx : IsTranscendenceBasis K x) (hy : IsTranscendenceBasis K y)
    (hd : D ∈ lifts (algebraMap K F)) (hn : ¬IsSquare D)
    (ha : ∀ i, (a i)^2=D.eval (x i)) (hb : ∀ i, (b i)^2=D.eval (y i)) (s : Finset ι) :
    ∃ τ : F ≃+* F, (∀ c : K, τ (algebraMap K F c) = algebraMap K F c) ∧
      (∀ i, τ (x i)=y i) ∧ ∀ i ∈ s, τ (a i)=b i := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨τ,hτ,h⟩ := match_basis hx hy
    exact ⟨τ,hτ,h,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨τ,hτ,h,hs⟩ := ih
    have he : τ (a i)^2 = D.eval (y i) := by
      rw [← dswRoot_map_pow,ha,eval_fixed hτ hd,h]
    obtain ⟨ρ,hρ,hy',ha',hb'⟩ := change_one hy hd hn hb i he
    refine ⟨τ.trans ρ,fun c => by rw [RingEquiv.trans_apply,hτ,hρ],
      fun j => by rw [RingEquiv.trans_apply,h,hy'],?_⟩
    intro j hj
    rw [RingEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ha'
    rw [hs j hj,hb' j (fun e => hi (e ▸ hj))]

theorem match_points [Fintype ι] (hx : IsTranscendenceBasis K x) (hy : IsTranscendenceBasis K y)
    (hd : D ∈ lifts (algebraMap K F)) (hn : ¬IsSquare D)
    (ha : ∀ i, (a i)^2=D.eval (x i)) (hb : ∀ i, (b i)^2=D.eval (y i)) :
    ∃ τ : F ≃+* F, (∀ c : K, τ (algebraMap K F c) = algebraMap K F c) ∧
      (∀ i, τ (x i)=y i) ∧ ∀ i, τ (a i)=b i := by
  obtain ⟨τ,hτ,h,h'⟩ := match_subset hx hy hd hn ha hb Finset.univ
  exact ⟨τ,hτ,h,fun i => h' i (Finset.mem_univ _)⟩

end DSWBlock.Lang

end

end zLangConjugate

section zLangOrdinate

/-! The remaining sign is read off from the ratio of the two coordinates of the norm. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {σ : F →+* F} {u : ℕ} {v : F[X]}

def ordinate (f g : F[X]) (x : F) := f.eval x / g.eval x

lemma Presentation.at_root (p : Presentation σ n u l D U B h v f g L)
    {x : F} (hx : L.eval x=0) : g.eval x ≠ 0 ∧ (ordinate f g x)^2 = D.eval x := by
  have he : f.eval x ^2 = D.eval x * g.eval x ^2 := by
    have hh := congrArg (eval x) p.norm.norm
    rw [eval_sub,eval_pow,eval_mul,eval_pow,eval_mul,hx,mul_zero] at hh
    exact sub_eq_zero.mp hh
  have hg : g.eval x ≠ 0 := by
    intro h
    have hf : f.eval x = 0 := by
      apply (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp
      rw [he,h,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact no_both p.norm.prim hf h
  exact ⟨hg,by rw [ordinate,div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]⟩

lemma ordinate_map (τ : F ≃+* F) (f g : F[X]) (x : F) :
    ordinate (f.map τ.toRingHom) (g.map τ.toRingHom) (τ x) = τ (ordinate f g x) := by
  change ordinate _ _ (τ.toRingHom x)=τ.toRingHom _
  rw [ordinate,eval_map_apply,eval_map_apply,ordinate,dswRoot_map_div₀]

lemma common_branch {ι : Type} [Fintype ι] {x : ι → F} {f' g' : F[X]}
    (hi : Function.Injective x) (hg : ∀ i, g.eval (x i) ≠ 0) (hg' : ∀ i, g'.eval (x i) ≠ 0)
    (he : ∀ i, ordinate f g (x i) = ordinate f' g' (x i)) :
    nodes x ∣ f*g'-f'*g := by
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
  intro i
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_mul,sub_eq_zero]
  exact (div_eq_div_iff (hg i) (hg' i)).mp (he i)

end DSWBlock.Lang

end

end zLangOrdinate

section zLangTransport

/-! Transporting a norm presentation through a field automorphism compatible with Frobenius. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {σ : F →+* F} {u : ℕ} {v : F[X]}

lemma map_flip (τ : F →+* F) (he : ∀ a, σ a=a^q) (f : F[X]) :
    (f.map τ).map σ = (f.map σ).map τ := by
  ext i
  rw [coeff_map,coeff_map,coeff_map,coeff_map,he,he,dswRoot_map_pow]

lemma map_coprime (τ : F →+* F) (hc : IsCoprime f g) :
    IsCoprime (f.map τ) (g.map τ) := (isCoprime_map τ).mpr hc

lemma Presentation.map (p : Presentation σ n u l D U B h v f g L)
    (τ : F →+* F) (he : ∀ a, σ a=a^q) :
    Presentation σ n u l (D.map τ) (U.map τ) (B.map τ) (h.map τ)
      (v.map τ) (f.map τ) (g.map τ) (L.map τ) := by
  have hs := p.signs
  have hr := p.norm
  refine ⟨p.base.map _,by rw [natDegree_map,p.baseDegree],?_,?_,?_,p.top.map _,
    by rw [natDegree_map,p.size],by rw [natDegree_map,natDegree_map]; exact p.small,
    ⟨?_,?_,?_⟩,⟨?_,map_coprime τ hr.prim,?_,?_⟩⟩
  · rw [map_flip τ he]; exact map_coprime τ p.baseSimple
  · rw [map_flip τ he,← Polynomial.map_mul,← Polynomial.map_mul]
    exact map_coprime τ p.baseFixed
  · rw [← Polynomial.map_pow,← Polynomial.map_sub,map_dvd_map']
    exact p.branch
  · rw [← Polynomial.map_mul,← Polynomial.map_sub,map_dvd_map']
    exact hs.fixed
  · rw [← Polynomial.map_neg,← Polynomial.map_mul,← Polynomial.map_sub,map_dvd_map']
    exact hs.first
  · rw [map_flip τ he,map_flip τ he,← Polynomial.map_mul,← Polynomial.map_sub,map_dvd_map']
    exact hs.last
  · rw [map_flip τ he,← Polynomial.map_pow,← Polynomial.map_pow,← Polynomial.map_mul,
      ← Polynomial.map_sub,hr.norm,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul]
  · rw [map_flip τ he,← Polynomial.map_mul,← Polynomial.map_mul]
    exact map_coprime τ hr.separate
  · rw [map_flip τ he,← Polynomial.map_mul,← Polynomial.map_mul]
    exact map_coprime τ hr.away

end DSWBlock.Lang

end

end zLangTransport

section zLangAlign

/-! Aligning the residual factor and its branch while preserving the two moving factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed F] {σ : F →+* F} {u : ℕ}
variable {v f' g' v' : F[X]} {x : Fin n → F} {y y' : Fin (2*l) → F}

omit [IsAlgClosed F] in
lemma Presentation.at_points (p : Presentation σ n u l D U B h v f g (nodes y)) (i : Fin (2*l)) :
    g.eval (y i) ≠ 0 ∧ (ordinate f g (y i))^2=D.eval (y i) :=
  p.at_root ((nodes_root y _).mpr ⟨i,rfl⟩)

theorem align (hd : D ∈ lifts (algebraMap K F)) (hn : ¬IsSquare D) (he : ∀ a, σ a=a^q)
    (p : Presentation σ n u l D U B h v f g (nodes y))
    (p' : Presentation σ n 0 l D 1 0 (nodes x) v' f' g' (nodes y'))
    (hx : AlgebraicIndependent K x) (hy : IsTranscendenceBasis K y)
    (hy' : IsTranscendenceBasis K y') :
    ∃ z : Fin n → F, ∃ w a b : F[X], AlgebraicIndependent K z ∧
      Presentation σ n 0 l D 1 0 (nodes z) w a b (nodes y) ∧
      nodes y ∣ f*b-a*g := by
  obtain ⟨τ,hτ,ht,hs⟩ := match_points hy' hy hd hn
    (a:=ordinate f' g' ∘ y') (b:=ordinate f g ∘ y)
    (fun i => (p'.at_points i).2) (fun i => (p.at_points i).2)
  let j := τ.toRingHom
  let z := j ∘ x
  have hz : AlgebraicIndependent K z :=
    hx.map' (f:=(AlgEquiv.ofRingEquiv hτ).toAlgHom) τ.injective
  have hty : j ∘ y'=y := funext ht
  have hm := p'.map j he
  have hd' : D.map j = D := map_lifted hτ hd
  rw [hd',Polynomial.map_one,Polynomial.map_zero,nodes_map,nodes_map,hty] at hm
  refine ⟨z,v'.map j,f'.map j,g'.map j,hz,hm,
    common_branch hy.1.injective (fun i => (p.at_points i).1)
      (fun i => (hm.at_points i).1) ?_⟩
  intro i
  have ho := ordinate_map τ f' g' (y' i)
  rw [ht] at ho
  exact (hs i).symm.trans ho.symm

end DSWBlock.Lang

end

end zLangAlign

section zLangPair

/-! A pair of norm equations with common free residual divisor and matching signs. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {σ : F →+* F} {u : ℕ}

def Avoids (K : Type) [Field K] [Algebra K F] (h : F[X]) :=
  ∀ T : F[X], T ∈ lifts (algebraMap K F) → T≠0 → IsCoprime h T

structure Pair (K : Type) [Field K] [Algebra K F] (σ : F →+* F) (n u l : ℕ)
    (D U B : F[X]) where
  h : F[X]
  j : F[X]
  L : F[X]
  v : F[X]
  w : F[X]
  f : F[X]
  g : F[X]
  a : F[X]
  b : F[X]
  first : Presentation σ n u l D U B h v f g L
  second : Presentation σ n 0 l D 1 0 j w a b L
  agree : L ∣ f*b-a*g
  away_h : Avoids K (h*h.map σ)
  away_j : Avoids K (j*j.map σ)
  away_L : Avoids K L
  monic : L.Monic
  degree : L.natDegree=2*l

lemma LangSystemData.trivial (s : LangSystemData K σ q n u D U B) : LangSystemData K σ q n 0 D 1 0 := by
  refine ⟨s.odd,s.char,s.large,s.flip,s.pos,s.fixed,s.nonzero,s.degree,monic_one,
    by simp,s.defD,one_mem _,(lifts (algebraMap K F)).zero_mem, -D,by simp,isCoprime_one_left⟩

theorem LangSystemData.pair [IsAlgClosed K] [IsAlgClosed F]
    (s : LangSystemData K σ q n u D U B) (hn : ¬ IsSquare D) (hl : u+n<l)
    {t : Fin (2*l) → F} (ht : IsTranscendenceBasis K t) :
    Nonempty (Pair K σ n u l D U B) := by
  have e : Fintype.card (Seed n (u+l-1) (l-u-n-1)) = Fintype.card (Fin (2*l)) := by
    simp [Seed]; omega
  have e' : Fintype.card (Seed n (l-1) (l-n-1)) = Fintype.card (Fin (2*l)) := by
    simp [Seed]; omega
  obtain ⟨x,v,f,g,y,hx,hy,hp⟩ := s.generate (ht.comp_equiv (Fintype.equivOfCardEq e))
    (l:=l) (by omega) (by omega)
  obtain ⟨z,w,a,b,y',hz,hy',hp'⟩ := s.trivial.generate (ht.comp_equiv (Fintype.equivOfCardEq e'))
    (l:=l) (by omega) (by omega)
  obtain ⟨r,c,A,B',hr,hs,he⟩ := align s.defD hn s.flip hp hp' hz hy hy'
  refine ⟨⟨nodes x,nodes r,nodes y,v,c,f,g,A,B',hp,hs,he,
    fun _ hT h => nodes_away hx σ s.flip s.large hT h,
    fun _ hT h => nodes_away hr σ s.flip s.large hT h,
    fun _ hT h => (nodes_away hy.1 σ s.flip s.large hT h).of_mul_left_left,
    nodes_monic _,by rw [nodes_degree,Fintype.card_fin]⟩⟩

end DSWBlock.Lang

end

end zLangPair

section zLangField

/-! An algebraically closed coefficient field of the required finite transcendence degree. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

abbrev Ambient (K : Type) [Field K] (d : ℕ) :=
  AlgebraicClosure (FractionRing (MvPolynomial (Fin d) K))

def generic (K : Type) [Field K] (d : ℕ) (i : Fin d) : Ambient K d :=
  algebraMap (MvPolynomial (Fin d) K) (Ambient K d) (MvPolynomial.X i)

lemma generic_basis (K : Type) [Field K] (d : ℕ) :
    IsTranscendenceBasis K (generic K d) := by
  let A := MvPolynomial (Fin d) K
  have ha : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have hb : FaithfulSMul A (Ambient K d) := by
    apply (faithfulSMul_iff_algebraMap_injective A (Ambient K d)).mpr
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) (Ambient K d)]
    exact (algebraMap (FractionRing A) (Ambient K d)).injective.comp (IsFractionRing.injective A _)
  have h : Algebra.IsAlgebraic A (Ambient K d) :=
    Algebra.IsAlgebraic.trans A (FractionRing A) (Ambient K d)
  exact (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp

end DSWBlock.Lang

end

end zLangField

section zLangSolved

/-! Solving the two norm equations with a prescribed power at a linear polynomial. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

theorem solve_pair {u : ℕ} [IsAlgClosed K] [IsAlgClosed F] {σ : F →+* F}
    (ho : (2:F)≠0) (hc : (q:F)=0) (hq : 1<q) (he : ∀ a, σ a = a^q)
    (hp : 0<n) (hd : D.map σ = D) (hn : ¬IsSquare D) (hb : D.natDegree ≤ 2*n)
    (hU : U.Monic) (hu : U.natDegree=2*u)
    (ld : D ∈ lifts (algebraMap K F)) (lu : U ∈ lifts (algebraMap K F))
    (lb : B ∈ lifts (algebraMap K F)) (hA : B^2-D=U*A) (ha : IsCoprime U A)
    (hl : u+n<l) {t : Fin (2*l) → F} (ht : IsTranscendenceBasis K t) :
    Nonempty (Pair K σ n u l D U B) := by
  have h0 : D ≠ 0 := fun h => hn ⟨0,by rw [h,mul_zero]⟩
  have s : LangSystemData K σ q n u D U B :=
    ⟨ho,hc,hq,he,hp,hd,h0,hb,hU,hu,ld,lu,lb,A,hA,ha⟩
  exact s.pair hn hl ht

theorem solve_linear_field (K : Type) [Field K] [IsAlgClosed K] [Algebra K F] [IsAlgClosed F] (u n q : ℕ)
    {σ : F →+* F}
    {t : Fin (2*(u+n+1)) → F} (ht : IsTranscendenceBasis K t)
    (ho : (2:K)≠0) (hc : (q:K)=0) (hq : 1<q) (he : ∀ a, σ a = a^q)
    (hp : 0<n) {a : K} {D B A : K[X]}
    (hd : ∀ i, D.coeff i ^ q = D.coeff i) (hb : D.natDegree ≤ 2*n)
    (hA : B^2-D=(X-C a)^(2*u)*A) (ha : IsCoprime (X-C a) A)
    (hn : ¬IsSquare (D.map (algebraMap K F))) :
    let j := algebraMap K F
    Nonempty (Pair K σ n u (u+n+1) (D.map j) ((X-C (j a))^(2*u)) (B.map j)) := by
  intro j
  rw [← map_C,← map_X j,← Polynomial.map_sub,← Polynomial.map_pow]
  apply solve_pair (A:=A.map j) (q:=q) _ _ hq he hp _ hn _ _ _
    ((mem_lifts _).mpr ⟨_,rfl⟩) ((mem_lifts _).mpr ⟨_,rfl⟩)
    ((mem_lifts _).mpr ⟨_,rfl⟩) _ _ (by omega) ht
  · simpa only [map_ofNat] using (map_ne_zero_iff j j.injective).mpr ho
  · simpa using congrArg j hc
  · ext i
    rw [coeff_map,coeff_map,he,← dswRoot_map_pow,hd]
  · rwa [natDegree_map]
  · exact ((monic_X_sub_C a).pow _).map j
  · rw [natDegree_map,natDegree_pow,natDegree_X_sub_C,mul_one]
  · rw [← Polynomial.map_pow,← Polynomial.map_sub,hA,Polynomial.map_mul]
  · exact (isCoprime_map j).mpr ha.pow_left

theorem solve_linear (K : Type) [Field K] [IsAlgClosed K] (u n q : ℕ)
    {σ : Ambient K (2*(u+n+1)) →+* Ambient K (2*(u+n+1))}
    (ho : (2:K)≠0) (hc : (q:K)=0) (hq : 1<q) (he : ∀ a, σ a = a^q)
    (hp : 0<n) {a : K} {D B A : K[X]}
    (hd : ∀ i, D.coeff i ^ q = D.coeff i) (hb : D.natDegree ≤ 2*n)
    (hA : B^2-D=(X-C a)^(2*u)*A) (ha : IsCoprime (X-C a) A)
    (hn : ¬IsSquare (D.map (algebraMap K (Ambient K (2*(u+n+1)))))) :
    let j := algebraMap K (Ambient K (2*(u+n+1)))
    Nonempty (Pair K σ n u (u+n+1) (D.map j) ((X-C (j a))^(2*u)) (B.map j)) := by
  exact solve_linear_field K u n q (generic_basis K _) ho hc hq he hp hd hb hA ha hn

end DSWBlock.Lang

end

end zLangSolved

section zCoverCombo

/-! The product of the two principal endomorphisms and the common denominator. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

abbrev frob (σ : F →+* F) := Polynomial.mapRingHom σ

lemma frob_inj (σ : F →+* F) : Function.Injective (frob σ) :=
  Polynomial.map_injective σ σ.injective

def weight := p.j*p.h
def combo (W : Arr F[X]) := pencil W p.f p.g*pencil W p.a (-p.b)

lemma weight_monic : (weight p).Monic := p.second.base.mul p.first.base

lemma weight_degree : (weight p).natDegree=2*n := by
  rw [weight,natDegree_mul p.second.base.ne_zero p.first.base.ne_zero,
    p.first.baseDegree,p.second.baseDegree]; omega

lemma weight_away (hu : U ∈ lifts (algebraMap K F)) (hn : U≠0) :
    IsCoprime U (weight p*(p.L*frob σ (weight p))) := by
  have hh := (p.away_h U hu hn).symm
  have hj := (p.away_j U hu hn).symm
  rw [weight,dswRoot_map_mul]
  exact (hj.of_mul_right_left.mul_right hh.of_mul_right_left).mul_right
    ((p.away_L U hu hn).symm.mul_right
      (hj.of_mul_right_right.mul_right hh.of_mul_right_right))

lemma weight_separate : IsCoprime p.L (weight p*frob σ (weight p)) := by
  have hh := p.first.norm.separate.of_mul_left_right.symm
  have hj := p.second.norm.separate.of_mul_left_right.symm
  rw [weight,dswRoot_map_mul]
  exact (hj.of_mul_right_left.mul_right hh.of_mul_right_left).mul_right
    (hj.of_mul_right_right.mul_right hh.of_mul_right_right)

lemma combo_det (c : Curve W D) :
    (combo p W).det = weight p*frob σ (weight p)*(p.L*p.L*U) := by
  rw [combo,det_mul,c.pencil_det,c.pencil_det,neg_sq,p.first.norm.norm,
    p.second.norm.norm,weight,dswRoot_map_mul]
  change _ = p.j*p.h*(p.j.map σ*p.h.map σ)*(p.L*p.L*U)
  ring

lemma combo_div (c : Curve W D) : Div p.L (combo p W) := by
  apply coincide c p.first.norm.prim _ p.agree
  rw [p.first.norm.norm]; exact dvd_mul_left _ _

lemma combo_right (c : Curve W D) (hu : U ∣ β^2-D) :
    Div U (pencil W β 1*(combo p W).adj) := endpoint c hu p.first.signs.fixed

lemma combo_comm (W : Arr F[X]) : combo p W*W=W*combo p W := by
  rw [combo,mul_assoc,← pencil_comm,← mul_assoc,← pencil_comm,mul_assoc]

end DSWBlock.Cover

end

end zCoverCombo

section zCoverBridge

/-! A polynomial Frobenius matrix of the prescribed determinant, cutting out the required part of a return. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

structure Bridge (W Z T P : Arr F[X]) : Prop where
  det : T.det=weight p
  inter : T*W=Z*T
  step : P.det=U
  twist : P*Z=Z.map (frob σ)*P
  divisor : Div U (pencil Z β 1*P.adj)
  identity : scalar (frob σ (weight p)*p.L)*(P*T) = T.map (frob σ)*combo p W

theorem bridge (c : Cut D p.h (-p.v) W V A) (d : Cut D p.j p.w V Z B)
    (hw : W.map (frob σ)=W) (hu : U ∈ lifts (algebraMap K F))
    (hn : U≠0) (he : U ∣ β^2-D) : ∃ P, Bridge p W Z (B*A) P := by
  have hi := frob_inj σ
  have ht : (B*A).det=weight p := by rw [det_mul,d.det,c.det,weight]
  have hn' : (B*A).det≠0 := ht ▸ (weight_monic p).ne_zero
  have hz : B*A*W=Z*(B*A) := by rw [mul_assoc,c.inter,← mul_assoc,d.inter,mul_assoc]
  obtain ⟨Y,hy⟩ := twice c d hi hw p.first.baseSimple p.second.baseSimple
    p.first.signs.first p.first.signs.last p.second.signs.first p.second.signs.last
  change Across (frob σ) (combo p W) (B*A) Y at hy
  obtain ⟨P,rfl⟩ := hy.remove (combo_div p c.base) (by rw [ht]; exact weight_separate p)
  refine ⟨P,ht,hz,hy.finish_det hn' hi p.monic.ne_zero (by rw [ht,combo_det p c.base]),
    hy.finish_inter hn' hi p.monic.ne_zero hz (by rw [hw,combo_comm]),
    hy.finish_right hn' hz (combo_right p c.base he) (by rw [ht]; exact weight_away p hu hn),?_⟩
  unfold Across at hy
  rwa [ht,mul_assoc (scalar p.L),merge_scalar] at hy

end DSWBlock.Cover

end

end zCoverBridge

section zCoverArc

/-! Weight shifts and leading matrices without a finiteness assumption on the coefficient field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

abbrev Bound (s t r : ℕ) (A : Arr F[X]) := Shape (t+r) r s 0 A
def tip (s t r : ℕ) (A : Arr F[X]) := edge (t+r) r s 0 A

structure Arc (s t r : ℕ) (A : Arr F[X]) : Prop extends Tight (t+r) r s 0 A

lemma bound_mul (ha : Bound t i r A) (hb : Bound s t k B) : Bound s i (r+k) (A*B) := by
  have h := ha.shift k
  rw [zero_add,add_assoc] at h
  exact h.mul hb

lemma tip_mul (ha : Bound t i r A) (hb : Bound s t k B) :
    tip s i (r+k) (A*B)=tip t i r A*tip s t k B := by
  have he := edge_shift A (i+r) r t 0 k
  have h := ha.shift k
  rw [zero_add,add_assoc] at h he
  rw [tip,edge_mul h hb,he]
  rfl

lemma Arc.mul (ha : Arc t i r A) (hb : Arc s t k B) : Arc s i (r+k) (A*B) := by
  have h := ha.toTight.shift k
  rw [zero_add,add_assoc] at h
  exact ⟨h.mul hb.toTight⟩

lemma Arc.degree (ha : Arc s t r A) : A.det.natDegree+s=t+2*r := by
  have := ha.toTight.deg.2; omega

lemma Arc.reg (ha : Arc s t r A) : A.det≠0 := ha.toTight.deg.1

lemma Arc.head (ha : Arc s t r A) : (tip s t r A).det=A.det.leadingCoeff := by
  rw [tip,edge_det ha.toShape,rim_eq ha.toTight.deg.2]

lemma bound_reflect (ha : Arc s t r A) (hb : Bound s i (k+r) (B*A)) :
    Bound t i k B := by
  have h := hb.reflect ha.toTight
  exact ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma bound_inter (ha : Arc s t r A) (hw : Bound s s n W) (he : A*W=V*A) :
    Bound t t n V := by
  apply bound_reflect ha
  rw [← he,add_comm n]
  exact bound_mul ha.toShape hw

end DSWBlock.Cover

end

end zCoverArc

section zHyperChar

/-! A multiplicative character of a squarefree cubic quotient with
two denominator factors and one numerator factor. -/
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Hyper
variable {K : Type} [Field K] {a b c : K}

def tri (a b c : K) := (X - C a) * (X - C b) * (X - C c)

lemma tri_monic (a b c : K) : (tri a b c).Monic :=
  ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)

lemma tri_degree (a b c : K) : (tri a b c).natDegree = 3 := by
  rw [tri,natDegree_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)).ne_zero
    (monic_X_sub_C c).ne_zero,natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero]
  simp

lemma tri_free (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Squarefree (tri a b c) := by
  have h (x y : K) (hne : x ≠ y) : IsCoprime (X-C x) (X-C y) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  exact ((separable_X_sub_C.mul separable_X_sub_C (h a b hab)).mul separable_X_sub_C
    ((h a c hac).mul_left (h b c hbc))).squarefree

def value (g : K[X]) (a : K) (ha : eval a g=0) : AdjoinRoot g →+* K :=
  AdjoinRoot.lift (RingHom.id K) a (by rwa [eval₂_id])

@[simp] lemma value_mk {g : K[X]} {ha : eval a g=0} (f : K[X]) :
    value g a ha (mk g f) = eval a f := by rw [value,lift_mk,eval₂_id]

def frac (a b c : K) (x : AdjoinRoot (tri a b c)) :=
    value (tri a b c) c (by simp [tri]) x /
      (value (tri a b c) a (by simp [tri]) x * value (tri a b c) b (by simp [tri]) x)

@[simp] lemma frac_mk (a b c : K) (f : K[X]) :
    frac a b c (mk (tri a b c) f) = eval c f / (eval a f * eval b f) := by
  simp [frac]

lemma frac_mul (a b c : K) (x y : AdjoinRoot (tri a b c)) :
    frac a b c (x*y) = frac a b c x * frac a b c y := by
  simp only [frac,map_mul,div_eq_mul_inv,mul_inv]
  ring

lemma frac_unit {x : AdjoinRoot (tri a b c)} (h : frac a b c x ≠ 0) : IsUnit x := by
  obtain ⟨f,rfl⟩ := mk_surjective x
  rw [frac_mk] at h
  have he (a : K) (ha : eval a f ≠ 0) : IsCoprime (X - C a) f :=
    (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ha)
  apply Plane.unit_mk
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_left
    · exact he a (fun hx => h (by simp [hx]))
    · exact he b (fun hx => h (by simp [hx]))
  exact he c (fun hx => h (by simp [hx]))

def triChar (a b c : K) (χ : MulChar K ℂ) : MulChar (AdjoinRoot (tri a b c)) ℂ where
  toFun x := χ (frac a b c x)
  map_one' := by simp [frac]
  map_mul' x y := by rw [frac_mul,map_mul]
  map_nonunit' x hx := by rw [not_ne_iff.mp (mt frac_unit hx),MulChar.map_zero]

lemma triChar_ne {χ : MulChar K ℂ} (hχ : χ ≠ 1) (a b c : K) :
    triChar a b c χ ≠ 1 := by
  intro h
  apply hχ
  apply MulChar.ext
  intro u
  let x := mk (tri a b c) (C (↑u⁻¹:K))
  have hx : IsUnit x := ((u⁻¹).isUnit.map C).map (mk (tri a b c))
  have he : χ (frac a b c x) = 1 :=
    (congrArg (fun f : MulChar (AdjoinRoot (tri a b c)) ℂ => f x) h).trans (MulChar.one_apply hx)
  have hf : frac a b c x = u := by
    rw [show x = _ from rfl,frac_mk,eval_C]
    simp
  rw [hf] at he
  exact he.trans (MulChar.one_apply u.isUnit).symm

end DSWBlock.Hyper

end

end zHyperChar
