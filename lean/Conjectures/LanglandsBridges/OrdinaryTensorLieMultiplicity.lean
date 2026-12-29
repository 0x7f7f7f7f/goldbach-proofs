import Mathlib

/- Proof plan.
   Use the coproduct for which letters, hence brackets of letters, are primitive.
   At a cutoff d, remove one degree-d Lie generator x. Commuting it to the
   right produces only higher-degree brackets (normalizes). This gives a sum
   of the words not using x and words ending in x (decompose_space).
   It is direct: evaluate one coproduct factor against a degree-d coordinate
   dual to x, and descend by degree (descend, direct_sum). This proves exactly
   the dimension recurrence needed, without invoking a PBW theorem.
   Track its logarithmic derivative by finite integer convolutions, and use
   divisor inversion. No bound on the dimension of V is needed beyond finiteness.
-/

noncomputable section
open Classical Finset
namespace WittLift

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev TA (K V : Type) [Field K] [AddCommGroup V] [Module K V] := TensorAlgebra K V
abbrev letters (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (TA K V) := LinearMap.range (ι K)
abbrev grade (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :=
  (letters K V)^n

lemma monomial {n : ℕ} (f : Fin n → V) : tprod K V n f ∈ grade K V n := by
  rw [tprod_apply]
  induction n with
  | zero => simp [grade]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,grade,pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (f 0)) (ih (fun i => f i.succ))

lemma image_grade (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    LinearMap.range (TensorPower.toTensorAlgebra (R := K) (M := V) (n := n)) =
      grade K V n := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [map_smul,TensorPower.toTensorAlgebra_tprod]
      exact Submodule.smul_mem _ r (monomial f)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro x hx
    unfold grade at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨_, TensorPower.toTensorAlgebra_galgebra_toFun r⟩
    | add x y _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mem_mul a ha i x _ hx =>
      obtain ⟨v,rfl⟩ := ha
      obtain ⟨w,rfl⟩ := hx
      have hv : TensorPower.toTensorAlgebra (PiTensorProduct.tprod K (fun _ : Fin 1 => v)) =
          ι K v := by simp [tprod_apply]
      have h := TensorPower.toTensorAlgebra_gMul
        (PiTensorProduct.tprod K (fun _ : Fin 1 => v)) w
      rw [hv] at h
      rw [Nat.succ_eq_add_one,add_comm i]
      exact ⟨_,h⟩

lemma into_inj (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    Function.Injective (TensorPower.toTensorAlgebra (R := K) (M := V) (n := n)) := by
  have e (x : TensorPower K n V) :
      ofDirectSum (DirectSum.of (fun n => TensorPower K n V) n x) =
      TensorPower.toTensorAlgebra x :=
    DirectSum.toAddMonoid_of (fun _ => LinearMap.toAddMonoidHom
      (TensorPower.toTensorAlgebra (R := K) (M := V))) n x
  intro x y h
  rw [← e,← e] at h
  have hh := congrArg TensorAlgebra.toDirectSum h
  rw [toDirectSum_ofDirectSum,toDirectSum_ofDirectSum] at hh
  exact DirectSum.of_injective n hh

theorem dimension [FiniteDimensional K V] (n : ℕ) :
    Module.finrank K ↥(grade K V n) = Module.finrank K V ^ n := by
  rw [← image_grade,LinearMap.finrank_range_of_inj (into_inj K V n)]
  let B := Basis.piTensorProduct (fun _ : Fin n => Module.finBasis K V)
  simpa [Fintype.card_fun] using Module.finrank_eq_card_basis B

theorem finite_grade [FiniteDimensional K V] (n : ℕ) :
    Module.Finite K ↥(grade K V n) := by
  rw [← image_grade]
  have : Module.Finite K (TensorPower K n V) :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun _ : Fin n => Module.finBasis K V))
  exact Module.Finite.range _
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/- We use the concrete Lie subspace, without an abstract presentation. -/
def liePart (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (TA K V) :=
  sInf {W : Submodule K (TA K V) |
    letters K V ≤ W ∧ ∀ x ∈ W, ∀ y ∈ W, x * y - y * x ∈ W}

def piece (K V : Type) [Field K] [AddCommGroup V] [Module K V] (i : ℕ) :
    Submodule K (TA K V) := grade K V i ⊓ liePart K V

lemma piece_finite [FiniteDimensional K V] (i : ℕ) : Module.Finite K ↥(piece K V i) := by
  have _ := finite_grade (K := K) (V := V) i
  exact Submodule.finiteDimensional_of_le (show piece K V i ≤ grade K V i from inf_le_left)

lemma first : letters K V ≤ piece K V 1 := by
  intro x hx
  exact ⟨by simpa [grade] using hx, Submodule.mem_sInf.mpr fun W hW => hW.1 hx⟩

lemma homogeneous_mul {i j : ℕ} {x y : TA K V}
    (hx : x ∈ grade K V i) (hy : y ∈ grade K V j) :
    x*y ∈ grade K V (i+j) := by
  rw [grade,pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma homogeneous_bracket {i j : ℕ} {x y : TA K V}
    (hx : x ∈ piece K V i) (hy : y ∈ piece K V j) :
    x*y-y*x ∈ piece K V (i+j) := by
  refine ⟨Submodule.sub_mem _ (homogeneous_mul hx.1 hy.1) ?_,Submodule.mem_sInf.mpr ?_⟩
  · rw [add_comm]
    exact homogeneous_mul hy.1 hx.1
  · intro W hW
    exact hW.2 x (Submodule.mem_sInf.mp hx.2 W hW) y (Submodule.mem_sInf.mp hy.2 W hW)

abbrev TT (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  TensorProduct K (TA K V) (TA K V)

def twins : TA K V →ₗ[K] TT K V :=
  (Algebra.TensorProduct.includeLeft : TA K V →ₐ[K] TT K V).toLinearMap +
  (Algebra.TensorProduct.includeRight : TA K V →ₐ[K] TT K V).toLinearMap

lemma twins_apply (x : TA K V) :
    twins x = x ⊗ₜ[K] (1 : TA K V) + (1 : TA K V) ⊗ₜ[K] x := rfl

def delta : TA K V →ₐ[K] TT K V := lift K (twins.comp (ι K))

theorem primitive {x : TA K V} (hx : x ∈ liePart K V) :
    delta x = x ⊗ₜ[K] (1 : TA K V) + (1 : TA K V) ⊗ₜ[K] x := by
  let P := LinearMap.ker (delta.toLinearMap - twins : TA K V →ₗ[K] TT K V)
  have criterion (y : TA K V) : y ∈ P ↔
      delta y = y ⊗ₜ[K] (1 : TA K V) + (1 : TA K V) ⊗ₜ[K] y := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  apply (criterion x).mp
  apply Submodule.mem_sInf.mp hx P
  constructor
  · rintro _ ⟨v,rfl⟩
    rw [criterion,delta,lift_ι_apply]
    rfl
  · intro a ha b hb
    rw [criterion, map_sub, map_mul, map_mul, (criterion a).mp ha, (criterion b).mp hb]
    simp only [mul_add,add_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def eps : TA K V →ₐ[K] K := lift K 0

lemma eps_letter (v : V) : eps (ι K v) = 0 := by rw [eps,lift_ι_apply]; rfl

lemma eps_pos {m : ℕ} {a : TA K V} (hm : 0 < m) (ha : a ∈ grade K V m) :
    eps a = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [grade,pow_succ'] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y _
    obtain ⟨v,rfl⟩ := hx
    rw [map_mul,eps_letter,zero_mul]
  · intro x y hx hy; rw [map_add,hx,hy,add_zero]

def evalFirst (φ : TA K V →ₗ[K] K) : TT K V →ₗ[K] TA K V :=
  (TensorProduct.lid K _).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

@[simp] lemma eval_simple (φ : TA K V →ₗ[K] K) (x y : TA K V) :
    evalFirst φ (x ⊗ₜ[K] y) = φ x • y := by
  simp [evalFirst]

def counit : TT K V →ₐ[K] TA K V :=
  Algebra.TensorProduct.lift ((Algebra.ofId K _).comp eps) (AlgHom.id K _)
    (fun x y => Algebra.commutes (eps x) y)

lemma counit_eq (s : TT K V) : evalFirst eps.toLinearMap s = counit s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    rw [eval_simple,Algebra.smul_def]
    exact (Algebra.TensorProduct.lift_tmul ((Algebra.ofId K _).comp eps) (AlgHom.id K _)
      (fun x y => Algebra.commutes (eps x) y) a b).symm
  | add u v hu hv => rw [map_add,map_add,hu,hv]

theorem recover (y : TA K V) : evalFirst eps.toLinearMap (delta y) = y := by
  have h : counit.comp delta = AlgHom.id K (TA K V) := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change counit (delta (ι K v)) = ι K v
    rw [← counit_eq,primitive (first (LinearMap.mem_range_self _ v) |>.2)]
    simp [eps_letter]
  rw [counit_eq,← AlgHom.comp_apply,h]
  rfl
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def focus (d : ℕ) (f : TA K V →ₗ[K] K) : TA K V →ₗ[K] K :=
  f.comp (GradedAlgebra.proj (grade K V) d)

variable {i d : ℕ} {x : TA K V} (f : TA K V →ₗ[K] K)

lemma focus_same (hx : x ∈ grade K V d) : focus d f x = f x := by
  rw [focus, LinearMap.comp_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem _ hx, DirectSum.of_eq_same]

lemma focus_other (hi : i ≠ d) (hx : x ∈ grade K V i) : focus d f x = 0 := by
  rw [focus, LinearMap.comp_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem _ hx, DirectSum.of_eq_of_ne _ _ _ hi.symm]
  exact f.map_zero

lemma focus_one (hd : 0 < d) : focus d f 1 = 0 :=
  focus_other f hd.ne (by simp [grade])

lemma focus_product (hi : d ≤ i) (hx : x ∈ grade K V i) (y : TA K V) :
    focus d f (x*y) = focus d f x * eps y ∧
    focus d f (y*x) = focus d f x * eps y := by
  have hy : y ∈ ⨆ m, grade K V m := by
    rw [(DirectSum.Decomposition.isInternal (grade K V)).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (grade K V) (motive := fun a =>
    focus d f (x*a) = focus d f x * eps a ∧
    focus d f (a*x) = focus d f x * eps a) hy ?_ (by simp) ?_
  · intro m a ha
    by_cases hm : m = 0
    · subst m
      rw [grade,pow_zero,Submodule.mem_one] at ha
      obtain ⟨r,rfl⟩ := ha
      rw [← Algebra.commutes,← Algebra.smul_def,map_smul,AlgHom.commutes,
        Algebra.algebraMap_self_apply,smul_eq_mul,mul_comm]
      exact ⟨rfl,rfl⟩
    · rw [eps_pos (Nat.pos_of_ne_zero hm) ha,mul_zero]
      exact ⟨focus_other f (by omega) (homogeneous_mul hx ha),
        focus_other f (by omega) (homogeneous_mul ha hx)⟩
  · intro a b ha hb
    simp only [mul_add,add_mul,map_add,ha.1,ha.2,hb.1,hb.2,and_self]
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/- Extracting primitive factors of minimal allowed degree. The two identities
   below are only asserted when the indicated factor has degree at least d. -/
def extractOne (d : ℕ) (f : TA K V →ₗ[K] K) : TA K V →ₗ[K] TA K V :=
  (evalFirst (focus d f)).comp delta.toLinearMap

variable {d i : ℕ} {x : TA K V} (f : TA K V →ₗ[K] K)

lemma extract_unit (hd : 0 < d) : extractOne d f 1 = 0 := by
  change evalFirst _ (delta 1) = 0
  rw [map_one,Algebra.TensorProduct.one_def,eval_simple,focus_one f hd,zero_smul]

lemma extract_left (hi : d ≤ i) (hx : x ∈ piece K V i) (y : TA K V) :
    extractOne d f (x*y) = focus d f x • y + x * extractOne d f y := by
  have aux (s : TT K V) : evalFirst (focus d f) (twins x * s) =
      focus d f x • evalFirst eps.toLinearMap s + x * evalFirst (focus d f) s := by
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [twins_apply,add_mul,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,map_add,eval_simple,(focus_product f hi hx.1 a).1,
        AlgHom.toLinearMap_apply,mul_smul,mul_smul_comm]
    | add u v hu hv =>
      rw [mul_add,map_add,hu,hv,map_add,map_add,smul_add,mul_add]
      abel
  change evalFirst (focus d f) (delta (x*y)) = _
  rw [map_mul,primitive hx.2,← twins_apply,aux,recover]
  rfl

lemma extract_right (hi : d ≤ i) (hx : x ∈ piece K V i) (y : TA K V) :
    extractOne d f (y*x) = focus d f x • y + extractOne d f y * x := by
  have aux (s : TT K V) : evalFirst (focus d f) (s * twins x) =
      focus d f x • evalFirst eps.toLinearMap s + evalFirst (focus d f) s * x := by
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [twins_apply,mul_add,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,map_add,eval_simple,(focus_product f hi hx.1 a).2,
        AlgHom.toLinearMap_apply,mul_smul,smul_mul_assoc]
    | add u v hu hv =>
      rw [add_mul,map_add,hu,hv,map_add,map_add,smul_add,add_mul]
      abel
  change evalFirst (focus d f) (delta (y*x)) = _
  rw [map_mul,primitive hx.2,← twins_apply,aux,recover]
  rfl
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/- Keep the subspace U in degree d and all Lie generators in higher degrees. -/
def letterAt (d : ℕ) (U : Submodule K (TA K V)) (i : ℕ) (a : TA K V) : Prop :=
  (i = d ∧ a ∈ U) ∨ (d < i ∧ a ∈ piece K V i)

inductive Word (d : ℕ) (U : Submodule K (TA K V)) : ℕ → TA K V → Prop
  | unit : Word d U 0 1
  | cons {i n : ℕ} {a y : TA K V} (ha : letterAt d U i a) (hy : Word d U n y) :
      Word d U (i+n) (a*y)

def space (d : ℕ) (U : Submodule K (TA K V)) (n : ℕ) : Submodule K (TA K V) :=
  Submodule.span K {y | Word d U n y}

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma weight_bound (ha : letterAt d U i a) : d ≤ i :=
  ha.elim (fun h => h.1.ge) (fun h => h.1.le)

lemma belongs (hu : U ≤ piece K V d) (ha : letterAt d U i a) :
    a ∈ piece K V i := by
  rcases ha with ⟨rfl,ha⟩ | ⟨_,ha⟩
  · exact hu ha
  · exact ha

lemma of_word (h : Word d U n y) : y ∈ space d U n :=
  Submodule.subset_span h

lemma space_le (hu : U ≤ piece K V d) (n : ℕ) : space d U n ≤ grade K V n := by
  apply Submodule.span_le.mpr
  intro y hy
  change Word d U n y at hy
  induction hy with
  | unit => simp [grade]
  | cons ha _ ih => exact homogeneous_mul (belongs hu ha).1 ih

lemma space_finite [FiniteDimensional K V] (hu : U ≤ piece K V d) (n : ℕ) :
    Module.Finite K ↥(space d U n) := by
  have _ := finite_grade (K := K) (V := V) n
  exact Submodule.finiteDimensional_of_le (space_le hu n)

lemma prefix_word (ha : letterAt d U i a) (hy : y ∈ space d U n) :
    a*y ∈ space d U (i+n) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact of_word (Word.cons ha hz)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
  | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb

lemma suffix_word (ha : letterAt d U i a) (hy : y ∈ space d U n) :
    y*a ∈ space d U (n+i) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    change Word d U n z at hz
    induction hz with
    | unit =>
      rw [one_mul,zero_add]
      simpa using (prefix_word ha (of_word (Word.unit (d := d) (U := U))))
    | cons hb _ ih =>
      rw [mul_assoc,add_assoc]
      exact prefix_word hb ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [add_mul]; exact Submodule.add_mem _ hb hc
  | smul r b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hb
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma space_zero (hu : U ≤ piece K V d) : space d U 0 = grade K V 0 := by
  refine le_antisymm (space_le hu 0) ?_
  rw [grade,pow_zero,Submodule.one_le]
  exact of_word Word.unit

lemma space_gap (hn : 0 < n) (hnd : n < d) : space d U n = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  intro z hz
  change Word d U n z at hz
  cases hz with
  | unit => omega
  | cons ha _ => have := weight_bound ha; omega

lemma space_initial (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    space 1 (piece K V 1) n = grade K V n := by
  refine le_antisymm (space_le le_rfl n) ?_
  intro x hx
  unfold grade at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [space_zero le_rfl,grade,pow_zero]
    exact Submodule.mem_one.mpr ⟨r,rfl⟩
  | add x y _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mem_mul a ha j y _ hy =>
    rw [Nat.succ_eq_add_one,add_comm j]
    exact prefix_word (Or.inl ⟨rfl,first ha⟩) hy

lemma space_change {e : ℕ}
    (h : ∀ i a, letterAt d U i a → letterAt e W i a ∨ a = 0) (n : ℕ) :
    space d U n ≤ space e W n := by
  apply Submodule.span_le.mpr
  intro y hy
  change Word d U n y at hy
  induction hy with
  | unit => exact of_word Word.unit
  | cons ha _ ih =>
    rcases h _ _ ha with hb | rfl
    · exact prefix_word hb ih
    · rw [zero_mul]; exact Submodule.zero_mem _

lemma space_mono (h : U ≤ W) (d n : ℕ) : space d U n ≤ space d W n := by
  apply space_change
  rintro i a (⟨rfl,ha⟩ | ha)
  · exact Or.inl (Or.inl ⟨rfl,h ha⟩)
  · exact Or.inl (Or.inr ha)

lemma space_next (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d n : ℕ) :
    space d (⊥ : Submodule K (TA K V)) n = space (d+1) (piece K V (d+1)) n := by
  apply le_antisymm <;> apply space_change
  · rintro i a (⟨_,ha⟩ | ⟨hi,ha⟩)
    · exact Or.inr (by simpa using ha)
    · left
      by_cases h : i = d+1
      · subst i; exact Or.inl ⟨rfl,ha⟩
      · exact Or.inr ⟨by omega,ha⟩
  · rintro i a (⟨rfl,ha⟩ | ⟨hi,ha⟩)
    · exact Or.inl (Or.inr ⟨by omega,ha⟩)
    · exact Or.inl (Or.inr ⟨by omega,ha⟩)
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma normalizes (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (hy : y ∈ space d U n) : x*y-y*x ∈ space d U (d+n) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    change Word d U n z at hz
    induction hz with
    | unit => simp
    | @cons i j a y ha hy ih =>
      have hi := weight_bound ha
      have hb : letterAt d U (d+i) (x*a-a*x) :=
        Or.inr ⟨by omega,homogeneous_bracket hx (belongs hu ha)⟩
      have hs := prefix_word hb (of_word hy)
      have ht := prefix_word ha ih
      rw [add_assoc] at hs
      rw [add_left_comm i d] at ht
      have e : x*(a*y)-a*y*x = (x*a-a*x)*y + a*(x*y-y*x) := by
        rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
        abel
      rw [e]; exact Submodule.add_mem _ hs ht
  | zero => simp
  | add b c _ _ hb hc =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ hb hc
  | smul r b _ hb =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact Submodule.smul_mem _ r hb

def extendBy (U : Submodule K (TA K V)) (x : TA K V) :=
  U ⊔ Submodule.span K {x}

lemma extended (hu : U ≤ piece K V d) (hx : x ∈ piece K V d) :
    extendBy U x ≤ piece K V d := sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)

lemma old_le : U ≤ extendBy U x := le_sup_left

lemma new_mem : x ∈ extendBy U x := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

lemma times_old (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (ha : letterAt d (extendBy U x) i a) (hy : y ∈ space d U n) :
    ∃ b ∈ space d U (i+n), ∃ c ∈ space d (extendBy U x) (i+n-d), a*y = b+c*x := by
  rcases ha with ⟨rfl,ha⟩ | ha
  · obtain ⟨u,hu',w,hw,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨u*y + r • (x*y-y*x),Submodule.add_mem _ (prefix_word (Or.inl ⟨rfl,hu'⟩) hy)
      (Submodule.smul_mem _ r (normalizes hd hu hx hy)),r • y,?_,?_⟩
    · rw [Nat.add_sub_cancel_left]
      exact Submodule.smul_mem _ r (space_mono old_le _ _ hy)
    · rw [add_mul,smul_mul_assoc,smul_mul_assoc,smul_sub]
      abel
  · exact ⟨a*y,prefix_word (Or.inr ha) hy,0,Submodule.zero_mem _,by simp⟩
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma shift_letter {c : TA K V} (ha : letterAt d U i a)
    (hc : c ∈ space d U (n-d)) (hz : n < d → c = 0) :
    a*c ∈ space d U (i+n-d) := by
  by_cases h : n < d
  · simp [hz h]
  · rw [show i+n-d = i+(n-d) by omega]
    exact prefix_word ha hc

lemma decompose_word (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (hy : Word d (extendBy U x) n y) :
    ∃ b ∈ space d U n, ∃ c ∈ space d (extendBy U x) (n-d),
      (n < d → c = 0) ∧ y = b+c*x := by
  induction hy with
  | unit => exact ⟨1,of_word Word.unit,0,Submodule.zero_mem _,fun _ => rfl,by simp⟩
  | @cons i j a y ha _ ih =>
    obtain ⟨b,hb,c,hc,hz,rfl⟩ := ih
    obtain ⟨u,hu',v,hv,e⟩ := times_old hd hu hx ha hb
    have hi := weight_bound ha
    refine ⟨u,hu',v+a*c,Submodule.add_mem _ hv (shift_letter ha hc hz),by omega,?_⟩
    rw [mul_add,e,add_mul,mul_assoc,add_assoc]

lemma decompose_space (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (hy : y ∈ space d (extendBy U x) n) :
    ∃ b ∈ space d U n, ∃ c ∈ space d (extendBy U x) (n-d), y = b+c*x := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,hb,c,hc,_,e⟩ := decompose_word hd hu hx hz
    exact ⟨b,hb,c,hc,e⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨b,hb,c,hc,rfl⟩ := hz
    obtain ⟨u,hu',v,hv,rfl⟩ := hw
    exact ⟨b+u,Submodule.add_mem _ hb hu',c+v,Submodule.add_mem _ hc hv,
      by rw [add_mul,add_add_add_comm]⟩
  | smul r z _ hz =>
    obtain ⟨b,hb,c,hc,rfl⟩ := hz
    exact ⟨r • b,Submodule.smul_mem _ r hb,r • c,Submodule.smul_mem _ r hc,
      by rw [smul_add,smul_mul_assoc]⟩
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma separator (h : x ∉ U) : ∃ f : TA K V →ₗ[K] K, f x = 1 ∧ ∀ a ∈ U, f a = 0 := by
  have hq : U.mkQ x ≠ 0 := fun e => h ((Submodule.Quotient.mk_eq_zero U).mp e)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one K hq
  refine ⟨g.comp U.mkQ,hg,fun a ha => ?_⟩
  have e : U.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ha
  rw [LinearMap.comp_apply,e,map_zero]

variable {f : TA K V →ₗ[K] K}

lemma killed (hd : 0 < d) (hu : U ≤ piece K V d) (hf : ∀ a ∈ U, f a = 0)
    (hy : y ∈ space d U n) : extractOne d f y = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    change Word d U n z at hz
    induction hz with
    | unit => exact extract_unit _ hd
    | @cons i j a y ha _ ih =>
      have h := belongs hu ha
      have he : focus d f a = 0 := by
        rcases ha with ⟨rfl,ha⟩ | ⟨hi,_⟩
        · rw [focus_same f h.1,hf _ ha]
        · exact focus_other f hi.ne' h.1
      rw [extract_left _ (weight_bound ha) h, he,ih,zero_smul,mul_zero,add_zero]
  | zero => rw [map_zero]
  | add u v _ _ h k => rw [map_add,h,k,add_zero]
  | smul r u _ h => rw [map_smul,h,smul_zero]

lemma lowers (hd : 0 < d) (hu : U ≤ piece K V d) (f : TA K V →ₗ[K] K)
    (hy : y ∈ space d U n) :
    extractOne d f y ∈ space d U (n-d) ∧ (n < d → extractOne d f y = 0) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    change Word d U n z at hz
    induction hz with
    | unit => simp [extract_unit _ hd]
    | @cons i j a y ha hy ih =>
      have hi := weight_bound ha
      have h := belongs hu ha
      rw [extract_left _ hi h]
      refine ⟨Submodule.add_mem _ ?_ (shift_letter ha ih.1 ih.2),by omega⟩
      by_cases e : i = d
      · rw [e,Nat.add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (of_word hy)
      · simp [focus_other f e h.1]
  | zero => simp
  | add u v _ _ h k =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ h.1 k.1,fun ht => by rw [h.2 ht,k.2 ht,add_zero]⟩
  | smul r u _ h =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ h.1,fun ht => by rw [h.2 ht,smul_zero]⟩
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

variable [CharZero K]

/- No nonzero vector is killed by m + R_x ∂ for a positive integer m:
   differentiating increases m by one, but decreases the degree. -/
lemma descend (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    {f : TA K V →ₗ[K] K} (hf : f x = 1) (hy : y ∈ space d U n)
    (m : ℕ) (hm : 0 < m) (e : (m : K) • y + extractOne d f y * x = 0) : y = 0 := by
  induction n using Nat.strong_induction_on generalizing y m with
  | ind n ih =>
    have hs := lowers hd hu f hy
    have hz : extractOne d f y = 0 := by
      by_cases hn : n < d
      · exact hs.2 hn
      · apply ih (n-d) (by omega) hs.1 (m+1) (by omega)
        have ee := congrArg (extractOne d f) e
        rw [map_add,map_smul,extract_right _ le_rfl hx,focus_same f hx.1,hf,
          one_smul,map_zero,← add_assoc] at ee
        rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
        exact ee
    rw [hz,zero_mul,add_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem direct_sum (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (h : x ∉ U) {b c : TA K V} {j : ℕ} (hb : b ∈ space d U n)
    (hc : c ∈ space d (extendBy U x) j) (e : b + c*x = 0) :
    b = 0 ∧ c = 0 := by
  obtain ⟨f,hf,hu'⟩ := separator h
  have ee := congrArg (extractOne d f) e
  rw [map_add,killed hd hu hu' hb,zero_add,extract_right _ le_rfl hx,focus_same _ hx.1,
    hf,map_zero] at ee
  have hc0 := descend hd (extended hu hx) hx hf hc 1 (by decide) (by rw [Nat.cast_one]; exact ee)
  exact ⟨by simpa [hc0] using e,hc0⟩
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

def joinMap (d n : ℕ) (U : Submodule K (TA K V)) (x : TA K V) :
    (↥(space d U n) × ↥(space d (extendBy U x) (n-d))) →ₗ[K] TA K V :=
  (space d U n).subtype.coprod
    ((LinearMap.mulRight K x).comp (space d (extendBy U x) (n-d)).subtype)

lemma join_range (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (hn : d ≤ n) : LinearMap.range (joinMap d n U x) = space d (extendBy U x) n := by
  apply le_antisymm
  · rintro _ ⟨⟨b,c⟩,rfl⟩
    have hc := suffix_word (show letterAt d (extendBy U x) d x from Or.inl ⟨rfl,new_mem⟩) c.2
    rw [Nat.sub_add_cancel hn] at hc
    exact Submodule.add_mem _ (space_mono old_le _ _ b.2) hc
  · intro z hz
    obtain ⟨b,hb,c,hc,rfl⟩ := decompose_space hd hu hx hz
    exact ⟨(⟨b,hb⟩,⟨c,hc⟩),rfl⟩

lemma join_injective [CharZero K] (hd : 0 < d) (hu : U ≤ piece K V d)
    (hx : x ∈ piece K V d) (h : x ∉ U) (n : ℕ) :
    Function.Injective (joinMap d n U x) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨b,c⟩ e
  have hs := direct_sum hd hu hx h b.2 c.2 e
  exact Prod.ext (Subtype.ext hs.1) (Subtype.ext hs.2)

def dims (d : ℕ) (U : Submodule K (TA K V)) (n : ℕ) : ℤ :=
  Module.finrank K ↥(space d U n)

variable [FiniteDimensional K V] [CharZero K]

theorem peel (hd : 0 < d) (hu : U ≤ piece K V d) (hx : x ∈ piece K V d)
    (h : x ∉ U) (n : ℕ) :
    dims d U n = dims d (extendBy U x) n -
      if d ≤ n then dims d (extendBy U x) (n-d) else 0 := by
  by_cases hn : d ≤ n
  · have _ := space_finite hu n
    have _ := space_finite (extended hu hx) (n-d)
    have e := LinearMap.finrank_range_of_inj (R := K) (join_injective hd hu hx h n)
    rw [join_range hd hu hx hn,Module.finrank_prod] at e
    rw [ite_eq_left hn,dims,dims,dims,e,Nat.cast_add,add_sub_cancel_right]
  · rw [ite_eq_right hn,sub_zero]
    by_cases hn' : n = 0
    · rw [hn',dims,dims,space_zero hu,space_zero (extended hu hx)]
    · rw [dims,dims,space_gap (Nat.pos_of_ne_zero hn') (not_le.mp hn),
        space_gap (Nat.pos_of_ne_zero hn') (not_le.mp hn)]
end

section
/- Integer coefficient calculus for the graded dimension identity. -/
def conv (C A : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), C i * A (n-i)

def shift (d : ℕ) (A : ℕ → ℤ) (n : ℕ) : ℤ :=
  if d ≤ n then A (n-d) else 0

lemma conv_comm (C A : ℕ → ℤ) : conv C A = conv A C := by
  funext n
  rw [conv,conv,← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega),mul_comm]

lemma conv_sub (C D A : ℕ → ℤ) : conv (C-D) A = conv C A - conv D A := by
  funext n
  simp only [conv,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma conv_shift (d : ℕ) (C A : ℕ → ℤ) :
    conv (shift d C) A = shift d (conv C A) := by
  funext n
  by_cases h : d ≤ n
  · rw [shift,ite_eq_left h,conv,conv,show n+1 = d + (n-d+1) by omega,sum_range_add]
    have z : ∑ i ∈ range d, shift d C i * A (n-i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [shift,ite_eq_right (not_le.mpr (mem_range.mp hi)),zero_mul]
    rw [z,zero_add]
    apply sum_congr rfl
    intro i _
    rw [shift,ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.sub_sub]
  · rw [shift,ite_eq_right h,conv]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [shift,ite_eq_right (by omega),zero_mul]

lemma move_shift (d : ℕ) (C A : ℕ → ℤ) :
    conv C (A - shift d A) = conv (C - shift d C) A := by
  rw [conv_comm,conv_sub,conv_sub,conv_shift,conv_shift,conv_comm A C]

def pulse (d i : ℕ) : ℤ := if 0 < i ∧ d ∣ i then d else 0

lemma pulse_diff {d : ℕ} (hd : 0 < d) (i : ℕ) :
    (pulse d - shift d (pulse d)) i = if i = d then (d : ℤ) else 0 := by
  rw [Pi.sub_apply,shift]
  rcases lt_trichotomy i d with h|rfl|h
  · have hn : ¬ (0 < i ∧ d ∣ i) := fun hi => h.not_ge (Nat.le_of_dvd hi.1 hi.2)
    rw [ite_eq_right h.not_ge,pulse,ite_eq_right hn,ite_eq_right h.ne,sub_zero]
  · simp [pulse,hd]
  · rw [ite_eq_left h.le,ite_eq_right h.ne']
    have e : d ∣ i-d ↔ d ∣ i := by rw [Nat.dvd_sub_self_right,or_iff_left h.not_ge]
    simp only [pulse,h.trans' hd,Nat.sub_pos_of_lt h,e,true_and,sub_self]
end

section
lemma conv_pulse {d : ℕ} (hd : 0 < d) (A : ℕ → ℤ) (n : ℕ) :
    conv (pulse d) (A - shift d A) n = d * shift d A n := by
  rw [move_shift,conv,shift]
  by_cases h : d ≤ n
  · rw [ite_eq_left h,sum_eq_single_of_mem d (mem_range.mpr (by omega))]
    · rw [pulse_diff hd,ite_eq_left rfl]
    · intro i _ hi
      rw [pulse_diff hd,ite_eq_right hi,zero_mul]
  · rw [ite_eq_right h,mul_zero]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [pulse_diff hd,ite_eq_right (by omega),zero_mul]

def Good (A C : ℕ → ℤ) : Prop := ∀ n, conv C A n = n * A n

lemma remove_factor {d : ℕ} (hd : 0 < d) {A C : ℕ → ℤ} (h : Good A C) :
    Good (A - shift d A) (C - pulse d) := by
  intro n
  rw [conv_sub,Pi.sub_apply,conv_pulse hd,move_shift,conv_sub,conv_shift,Pi.sub_apply,h,
    Pi.sub_apply,shift,shift]
  by_cases e : d ≤ n
  · rw [ite_eq_left e,ite_eq_left e,h,Nat.cast_sub e]
    ring
  · rw [ite_eq_right e,ite_eq_right e]; simp

def start (b : ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else b^i

lemma good_start (b : ℤ) : Good (fun i => b^i) (start b) := by
  intro n
  rw [conv,sum_range_succ']
  have h : ∑ i ∈ range n, start b (i+1) * b^(n-(i+1)) = ∑ _i ∈ range n, b^n := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [start,ite_eq_right (by omega),← pow_add,Nat.add_sub_of_le (by omega)]
  rw [h]
  simp [start]

lemma finish {q : ℕ} (hq : 0 < q) {A C : ℕ → ℤ}
    (h : Good A C) (h0 : A 0 = 1) (hz : ∀ n, 0 < n → n ≤ q → A n = 0) :
    C q = 0 := by
  have e := h q
  rw [conv,sum_eq_single_of_mem q (mem_range.mpr (by omega))] at e
  · simpa [h0,hz q hq le_rfl] using e
  · intro i hi he
    have := mem_range.mp hi
    rw [hz _ (by omega) (by omega),mul_zero]
end

section
open TensorAlgebra
open scoped TensorProduct
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {d i n : ℕ} {U W : Submodule K (TA K V)} {a x y : TA K V}

lemma extension_dimension [FiniteDimensional K U] (h : x ∉ U) :
    Module.finrank K ↥(extendBy U x) = Module.finrank K U + 1 := by
  have hx : x ≠ 0 := fun e => h (by rw [e]; exact Submodule.zero_mem _)
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {x})
  rw [(Submodule.disjoint_span_singleton_of_notMem h).eq_bot,finrank_span_singleton hx] at he
  simp only [finrank_bot,Nat.add_zero] at he
  exact he

variable [FiniteDimensional K V] [CharZero K]

lemma strip (hd : 0 < d) (hu : U ≤ piece K V d) (C : ℕ → ℤ) (h : Good (dims d U) C) :
    Good (dims d (⊥ : Submodule K (TA K V))) (fun i =>
      C i - (Module.finrank K U : ℤ) * pulse d i) := by
  have _ := piece_finite (K := K) (V := V) d
  obtain ⟨s,rfl⟩ := Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hu)
  induction s using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.coe_empty,Submodule.span_empty] at h ⊢
    simpa only [finrank_bot,Nat.cast_zero,zero_mul,sub_zero] using h
  | @insert z s _ ih =>
    rw [Finset.coe_insert] at hu h ⊢
    by_cases hz : z ∈ Submodule.span K (s : Set (TA K V))
    · rw [Submodule.span_insert_eq_span hz] at hu h ⊢
      exact ih C hu h
    · let W := Submodule.span K (s : Set (TA K V))
      have eqn : Submodule.span K (insert z (s : Set (TA K V))) = extendBy W z := by
        rw [Submodule.span_insert,sup_comm]
        rfl
      rw [eqn] at hu h ⊢
      have hw : W ≤ piece K V d := le_trans old_le hu
      have he : z ∈ piece K V d := hu new_mem
      have _ := Submodule.finiteDimensional_of_le hw
      have hg := remove_factor hd h
      have ep : dims d W = dims d (extendBy W z) - shift d (dims d (extendBy W z)) :=
        funext (peel hd hw he hz)
      rw [← ep] at hg
      have er : Module.finrank K ↥(extendBy W z) = Module.finrank K W + 1 :=
        extension_dimension hz
      rw [er]
      convert ih _ hw hg using 1
      funext j
      simp only [Nat.cast_add,Nat.cast_one,Pi.sub_apply]
      dsimp [W]
      ring
end

section
variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

def size (i : ℕ) : ℤ := Module.finrank K ↥(piece K V i)

def remaining (q i : ℕ) : ℤ :=
  start (Module.finrank K V) i - ∑ j ∈ Icc 1 q, size K V j * pulse j i

variable [FiniteDimensional K V] [CharZero K]

theorem iterate (q : ℕ) :
    Good (dims (q+1) (piece K V (q+1))) (remaining K V q) := by
  induction q with
  | zero =>
    have e : dims 1 (piece K V 1) = fun i => (Module.finrank K V : ℤ)^i := by
      funext i
      rw [dims,space_initial,dimension,Nat.cast_pow]
    have st : remaining K V 0 = start (Module.finrank K V) := by
      funext i
      simp [remaining]
    rw [Nat.zero_add,e,st]
    exact good_start _
  | succ q ih =>
    have hg := strip (d := q+1) (by omega) le_rfl (remaining K V q) ih
    have hn : dims (q+1) (⊥ : Submodule K (TA K V)) =
        dims (q+1+1) (piece K V (q+1+1)) := by
      funext n
      rw [dims,dims,space_next]
    rw [hn] at hg
    convert hg using 1
    funext i
    rw [remaining,remaining,sum_Icc_succ_top (by omega),sub_add_eq_sub_sub]
    rfl

theorem coefficient {q : ℕ} (hq : 0 < q) : remaining K V q q = 0 := by
  apply finish hq (iterate K V q)
  · rw [dims,space_zero le_rfl,dimension,pow_zero,Nat.cast_one]
  · intro n hn he
    rw [dims,space_gap hn (by omega),finrank_bot,Nat.cast_zero]

theorem divisor_sum {q : ℕ} (hq : 0 < q) :
    ∑ i ∈ q.divisors, (i : ℤ) * size K V i = (Module.finrank K V : ℤ)^q := by
  have e := coefficient K V hq
  rw [remaining,start,ite_eq_right hq.ne',sub_eq_zero] at e
  have eqset : q.divisors = (Icc 1 q).filter (fun j => j ∣ q) := by
    ext j
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq,Nat.le_of_dvd hq h.1⟩,h.1⟩,
      fun h => ⟨h.2,hq.ne'⟩⟩
  rw [e,eqset,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∣ q <;> simp [pulse,hq,h,mul_comm]
end

section
open ArithmeticFunction

lemma moebius_form (i : ℕ) :
    ArithmeticFunction.moebius i =
    if Squarefree i then (-1 : ℤ) ^ i.primeFactors.card else 0 := by
  by_cases hi : Squarefree i
  · rw [ite_eq_left hi,moebius_apply_of_squarefree hi,
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hi.ne_zero).mpr hi,
      cardDistinctFactors_eq_card_primeFactors]
  · rw [ite_eq_right hi,moebius_eq_zero_of_not_squarefree hi]

/-- Ordinary Witt formula, for the subspace generated under commutators
    inside the tensor algebra, over any characteristic-zero field. -/
theorem witt (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [CharZero K] (q : ℕ) (hq : 0 < q) :
    (q : ℤ) * size K V q = ∑ i ∈ q.divisors,
      (if Squarefree i then (-1 : ℤ)^i.primeFactors.card else 0) *
        (Module.finrank K V : ℤ)^(q / i) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i : ℤ) * size K V i)
    (g := fun i => (Module.finrank K V : ℤ)^i)).mp
    (fun _ hn => divisor_sum K V hn) q hq
  simp only [Int.cast_id,moebius_form] at h
  rw [← h]
  exact Nat.sum_divisorsAntidiagonal (fun i j =>
    (if Squarefree i then (-1 : ℤ)^i.primeFactors.card else 0) *
      (Module.finrank K V : ℤ)^j)
end

end WittLift
end

theorem Conjectures.LanglandsBridges.OrdinaryTensorLieMultiplicity : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime],
      let E := AlgebraicClosure (Padic p)
      ∀ (V : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V],
        let b := Module.finrank E V
        let inc : V →ₗ[E] TensorAlgebra E V := TensorAlgebra.ι E
        let L : Submodule E (TensorAlgebra E V) :=
          sInf {W : Submodule E (TensorAlgebra E V) |
            LinearMap.range inc ≤ W ∧
            ∀ x ∈ W, ∀ y ∈ W, x * y - y * x ∈ W}
        let A := fun q : ℕ => (LinearMap.range inc) ^ q ⊓ L
        let μ := fun e : ℕ =>
          if Squarefree e then (-1 : ℤ) ^ e.primeFactors.card else 0
        2 ≤ b →
        ∀ q : ℕ, 0 < q →
          Module.Finite E ↥(A q) ∧
          (q : ℤ) * (Module.finrank E ↥(A q) : ℤ) =
            ∑ e ∈ q.divisors, μ e * (b : ℤ)^(q / e)) := by
  classical
  intro p _ E V _ _ _ b inc L A μ _ q hq
  exact ⟨WittLift.piece_finite (K := E) (V := V) q, WittLift.witt E V q hq⟩