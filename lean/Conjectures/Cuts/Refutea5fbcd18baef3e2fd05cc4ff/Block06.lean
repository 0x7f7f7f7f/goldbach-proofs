import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block05

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.UniformExposure
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Function Finset

def embeddingSuccEquiv (j : ℕ) (A : Type*) :
    (Fin (j+1) ↪ A) ≃ Σ a : A, (Fin j ↪ {x : A // x ≠ a}) where
  toFun f := ⟨f 0, ⟨fun i => ⟨f i.succ, fun h => Fin.succ_ne_zero i (f.injective h)⟩,
    fun i k h => Fin.succ_injective j (f.injective (congrArg Subtype.val h))⟩⟩
  invFun x := ⟨Fin.cases x.1 (fun i => (x.2 i).val), by
    intro i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;> intro h
    · rfl
    · exact False.elim ((x.2 k).property h.symm)
    · exact False.elim ((x.2 i).property h)
    · exact congrArg Fin.succ (x.2.injective (Subtype.ext h))⟩
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  right_inv x := by
    rcases x with ⟨a,f⟩
    change (⟨a,_⟩ : Σ a : A, Fin j ↪ {x : A // x ≠ a}) = ⟨a,f⟩
    apply congrArg (fun q : Fin j ↪ {x : A // x ≠ a} => (⟨a,q⟩ : Σ a : A, Fin j ↪ {x : A // x ≠ a}))
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rfl

theorem card_embedding_fin (j : ℕ) (A : Type*) [Fintype A] :
    Fintype.card (Fin j ↪ A) = (Fintype.card A).descFactorial j := by
  classical
  induction j generalizing A with
  | zero =>
      rw [Nat.descFactorial_zero,Fintype.card_eq_one_iff]
      refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
      intro f
      apply Function.Embedding.ext
      intro i
      exact Fin.elim0 i
  | succ j ih =>
      rw [Fintype.card_congr (embeddingSuccEquiv j A),Fintype.card_sigma]
      simp_rw [ih,show ∀ a : A, Fintype.card {x : A // x ≠ a} = Fintype.card A-1 from
        fun a => by simpa only [Fintype.card_subtype_eq] using
          (Fintype.card_subtype_compl (fun x : A => x=a))]
      simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
      cases h : Fintype.card A with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel,Nat.succ_descFactorial_succ]

def restrictPerm {A : Type*} {j : ℕ} (f : Fin j ↪ A) (σ : Equiv.Perm A) : Fin j ↪ A :=
  f.trans σ.toEmbedding

noncomputable def sameFiber {A : Type*} {j : ℕ} (f g h : Fin j ↪ A) :
    {σ : Equiv.Perm A // restrictPerm f σ=g} ≃
      {σ : Equiv.Perm A // restrictPerm f σ=h} := by
  classical
  let hExt := Equiv.Perm.exists_extending_pair g h g.injective h.injective
  let τ := Classical.choose hExt
  have hτ := Classical.choose_spec hExt
  let e : Equiv.Perm A ≃ Equiv.Perm A :=
    { toFun := fun σ => σ.trans τ
      invFun := fun σ => σ.trans τ.symm
      left_inv := by intro σ; ext a; simp
      right_inv := by intro σ; ext a; simp }
  apply Equiv.subtypeEquiv e
  intro σ
  constructor
  · intro hs
    apply Function.Embedding.ext
    intro i
    change τ (σ (f i))=h i
    rw [show σ (f i)=g i from congrArg (fun k : Fin j ↪ A => k i) hs]
    exact hτ i
  · intro hs
    apply Function.Embedding.ext
    intro i
    apply τ.injective
    change τ (σ (f i))=τ (g i)
    rw [hτ i]
    exact congrArg (fun k : Fin j ↪ A => k i) hs

noncomputable def countFiber {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) : ℕ := by
  classical
  exact Fintype.card {σ : Equiv.Perm A // restrictPerm f σ=f}

open scoped Classical in

theorem restricted_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (T : Finset (Fin j ↪ A)) :
    ((Finset.univ : Finset (Equiv.Perm A)).filter
      (fun σ => restrictPerm f σ∈T)).card=T.card*countFiber f := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (restrictPerm f)]
  apply Finset.sum_const_nat
  intro g hg
  rw [← Fintype.card_subtype (fun σ : Equiv.Perm A => restrictPerm f σ=g)]
  exact Fintype.card_congr (sameFiber f g f)

open scoped Classical in
theorem total_perm_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) :
    Fintype.card (Equiv.Perm A) =
      (Fintype.card A).descFactorial j * countFiber f := by
  classical
  simpa [card_embedding_fin] using restricted_count f (Finset.univ : Finset (Fin j ↪ A))

noncomputable def landingEmbeddings {A : Type*} [Fintype A] {j : ℕ} (U : Finset A) :
    Finset (Fin j ↪ A) := by
  classical
  exact Finset.univ.filter (fun g => ∀ i, g i∈U)

noncomputable def landingEquiv {A : Type*} {j : ℕ} (U : Finset A) :
    {g : Fin j ↪ A // ∀ i, g i∈U} ≃ (Fin j ↪ U) where
  toFun g := ⟨fun i => ⟨g.val i,g.property i⟩,
    fun i k h => g.val.injective (congrArg Subtype.val h)⟩
  invFun g := ⟨g.trans (Function.Embedding.subtype (·∈U)),fun i => (g i).property⟩
  left_inv g := by apply Subtype.ext; apply Function.Embedding.ext; intro i; rfl
  right_inv g := by apply Function.Embedding.ext; intro i; rfl

theorem landing_count {A : Type*} [Fintype A] {j : ℕ} (U : Finset A) :
    (landingEmbeddings (j:=j) U).card=U.card.descFactorial j := by
  classical
  unfold landingEmbeddings
  rw [← Fintype.card_subtype (fun g : Fin j ↪ A => ∀ i, g i∈U),
      Fintype.card_congr (landingEquiv U),card_embedding_fin]
  simp

noncomputable def permLanding {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) : Finset (Equiv.Perm A) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ i, σ (f i)∈U)

theorem perm_landing_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) :
    (permLanding f U).card=U.card.descFactorial j * countFiber f := by
  classical
  have e : permLanding f U = (Finset.univ : Finset (Equiv.Perm A)).filter
      (fun σ => restrictPerm f σ∈landingEmbeddings U) := by
    ext σ
    simp [permLanding,landingEmbeddings,restrictPerm]
  rw [e,restricted_count,landing_count]

open scoped Classical in

theorem perm_landing_ratio {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) :
    (permLanding f U).card*(Fintype.card A)^j ≤
      Fintype.card (Equiv.Perm A)*U.card^j := by
  rw [perm_landing_count,total_perm_count f]
  have h := DoubleCritical.FiniteAvoidance.descending_ratio U.card (Fintype.card A) j
    (Finset.card_le_univ U)
  calc
    _ = (U.card.descFactorial j*(Fintype.card A)^j)*countFiber f := by ac_rfl
    _ ≤ ((Fintype.card A).descFactorial j * U.card^j)*countFiber f :=
      Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.IndependentExposure
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def rectangle {I : Type*} [Fintype I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) : Finset (∀ i, A i) :=
  Fintype.piFinset E

theorem rectangle_ratio {I : Type*} [Fintype I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (d u : I→ℕ)
    (h : ∀ i, (E i).card*d i ≤ Fintype.card (A i)*u i) :
    (rectangle E).card*(∏ i,d i) ≤ Fintype.card (∀ i,A i)*(∏ i,u i) := by
  classical
  rw [rectangle,Fintype.card_piFinset,Fintype.card_pi,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => h i

def selected {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) :
    Finset (∀ i,A i) :=
  rectangle (fun i => if i∈S then E i else Finset.univ)

theorem mem_selected {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) (w : ∀ i,A i) :
    w∈selected E S ↔ ∀ i∈S, w i∈E i := by
  classical
  simp only [selected,rectangle,Fintype.mem_piFinset]
  constructor
  · intro hw i hi
    simpa [hi] using hw i
  · intro hw i
    by_cases hi : i∈S
    · simpa [hi] using hw i hi
    · simp [hi]

theorem selected_ratio {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) (d u : ℕ)
    (h : ∀ i∈S, (E i).card*d ≤ Fintype.card (A i)*u) :
    (selected E S).card*d^S.card ≤ Fintype.card (∀ i,A i)*u^S.card := by
  have hb (i : I) :
      (if i∈S then E i else (Finset.univ : Finset (A i))).card*
          (if i∈S then d else 1) ≤
        Fintype.card (A i)*(if i∈S then u else 1) := by
    by_cases hi : i∈S
    · simpa [hi] using h i hi
    · simp [hi]
  have ht := rectangle_ratio (fun i => if i∈S then E i else Finset.univ)
    (fun i => if i∈S then d else 1) (fun i => if i∈S then u else 1) hb
  simpa [selected,Finset.prod_ite_mem_eq,Finset.prod_const] using ht

theorem union_ratio {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : Finset I) (E : I→Finset Ω) (d u : ℕ)
    (h : ∀ i∈K, (E i).card*d ≤ Fintype.card Ω*u) :
    (K.biUnion E).card*d ≤ K.card * Fintype.card Ω*u := by
  calc
    _ ≤ (∑ i ∈ K,(E i).card)*d := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i∈K,(E i).card*d := by
      classical
      have mulsum (S : Finset I) :
          (∑ i∈S,(E i).card)*d = ∑ i∈S,(E i).card*d := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi,Finset.sum_insert hi,Nat.add_mul,ih]
      exact mulsum K
    _ ≤ ∑ _i∈K,Fintype.card Ω*u := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_assoc]

def atLeast {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k : ℕ) : Finset (∀ i,A i) :=
  Finset.univ.filter (fun w => k ≤ ((Finset.univ : Finset I).filter
    (fun i => w i∈E i)).card)

theorem atLeast_eq_union {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k : ℕ) :
    atLeast E k = ((Finset.univ : Finset I).powersetCard k).biUnion (selected E) := by
  classical
  ext w
  constructor
  · intro hw
    have hc := (Finset.mem_filter.mp hw).2
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
    apply Finset.mem_biUnion.mpr
    refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,?_⟩
    exact (mem_selected E S w).mpr fun i hi => (Finset.mem_filter.mp (hS hi)).2
  · intro hw
    obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp hw
    have hc := (Finset.mem_powersetCard.mp hS).2
    have hsub : S ⊆ ((Finset.univ : Finset I).filter (fun i => w i∈E i)) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_selected E S w).mp hs i hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc ▸ Finset.card_le_card hsub⟩

theorem atLeast_ratio {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k d u : ℕ)
    (h : ∀ i,(E i).card*d ≤ Fintype.card (A i)*u) :
    (atLeast E k).card*d^k ≤
      (Fintype.card I)^k * Fintype.card (∀ i,A i)*u^k := by
  rw [atLeast_eq_union]
  have hU := union_ratio ((Finset.univ : Finset I).powersetCard k)
    (selected E) (d^k) (u^k) (fun S hS => by
      have hc := (Finset.mem_powersetCard.mp hS).2
      simpa [hc] using selected_ratio E S d u (fun i _ => h i))
  calc
    _ ≤ _ := hU
    _ = (Fintype.card I).choose k * Fintype.card (∀ i,A i)*u^k := by
      rw [Finset.card_powersetCard,Finset.card_univ]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

theorem raw_one_position_bound {A : Type*} [Fintype A]
    (f : Fin 1 ↪ A) (U : Finset A) (d u : ℕ)
    (hd : d ≤ Fintype.card A) (hu : U.card ≤ u) :
    (permLanding f U).card*d ≤ Fintype.card (Equiv.Perm A)*u := by
  have hp := perm_landing_ratio f U
  simp only [pow_one] at hp
  exact (Nat.mul_le_mul_left _ hd).trans
    (hp.trans (Nat.mul_le_mul_left _ hu))

theorem phase_match_union_bound {I : Type*} [Fintype I] [DecidableEq I]
    {A : I→Type*} [∀ i,Fintype (A i)] (f : ∀ i,Fin 1 ↪ A i)
    (U : ∀ i,Finset (A i)) (d u : ℕ)
    (hd : ∀ i,d ≤ Fintype.card (A i)) (hu : ∀ i,(U i).card≤u) :
    ((Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f t) (U t)) {i})).card*d ≤
       Fintype.card I * Fintype.card (∀ i,Equiv.Perm (A i))*u := by
  have hb (i : I) :
      (selected (fun t => permLanding (f t) (U t)) {i}).card*d ≤
        Fintype.card (∀ i,Equiv.Perm (A i))*u := by
    simpa using selected_ratio (fun t => permLanding (f t) (U t)) {i} d u
      (fun t _ => raw_one_position_bound (f t) (U t) d u (hd t) (hu t))
  simpa using union_ratio (Finset.univ : Finset I)
    (fun i => selected (fun t => permLanding (f t) (U t)) {i}) d u
    (fun i _ => hb i)

theorem recognition32_conditioned {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]
    {A : B→I→Type*} [∀ b i,Fintype (A b i)]
    (f : ∀ b i,Fin 1 ↪ A b i) (U : ∀ b i,Finset (A b i)) (d : ℕ)
    (hd : ∀ b i,d≤Fintype.card (A b i)) (hu : ∀ b i,(U b i).card≤1) :
    let E (b : B) := (Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f b t) (U b t)) {i})
    (atLeast E 32).card*d^32 ≤
      Fintype.card (∀ b i,Equiv.Perm (A b i)) *
        (Fintype.card B*Fintype.card I)^32 := by
  dsimp
  have hb b := phase_match_union_bound (f b) (U b) d 1 (hd b) (hu b)
  have he := atLeast_ratio
    (fun b => (Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f b t) (U b t)) {i}))
    32 d (Fintype.card I) (fun b => by
      simpa [Nat.mul_comm] using hb b)
  rw [mul_pow]
  exact he.trans_eq (by ac_rfl)

end

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.WitnessExposure
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset DoubleCritical.FiniteAvoidance

noncomputable section
local instance witnessExposurePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev TypeSample (B : Type*) := B→Bool

def witnessRestriction {B : Type*} {q : ℕ} (f : Fin q ↪ B) (w : TypeSample B) :
    BitWord q := fun i => w (f i)

def badWitnessTypes {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B) :
    Finset (TypeSample B) :=
  Finset.univ.filter (fun w => WitnessTypeBad (witnessRestriction f w))

def unusedBlocks {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B) : Finset B :=
  ((Finset.univ : Finset (Fin q)).map f)ᶜ

def assembleTypeSample {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B)
    (w : BitWord q) (z : unusedBlocks f→Bool) : TypeSample B :=
  fun b => if h : ∃ i,f i=b then w (Classical.choose h)
    else z ⟨b,by
      refine Finset.mem_compl.mpr ?_
      intro hb
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
      exact h ⟨i,hi⟩⟩

theorem assemble_recover {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B)
    (w : TypeSample B) :
    assembleTypeSample f (witnessRestriction f w) (fun b => w b.val)=w := by
  funext b
  unfold assembleTypeSample
  split
  · rename_i h
    exact congrArg w (Classical.choose_spec h)
  · rfl

theorem card_prod_explicit_instances {X Y : Type*}
    (xF : Fintype X) (yF : Fintype Y) (pF : Fintype (X × Y)) :
    @Fintype.card (X × Y) pF = @Fintype.card X xF * @Fintype.card Y yF :=
  Eq.trans
    (@Fintype.card_congr (X × Y) (X × Y) pF
      (@instFintypeProd X Y xF yF) (Equiv.refl (X × Y)))
    (@Fintype.card_prod X Y xF yF)

theorem exceptionalCode_card {U : Type*} (q : ℕ) (uF : Fintype U)
    (codeF : Fintype ((Bool × Option (Fin q)) × (U → Bool))) :
    @Fintype.card ((Bool × Option (Fin q)) × (U → Bool)) codeF =
      2*(q+1)*2^(@Fintype.card U uF) := by
  let oF : Fintype (Option (Fin q)) := inferInstance
  let aF : Fintype (Bool × Option (Fin q)) :=
    @instFintypeProd Bool (Option (Fin q)) Bool.fintype oF
  let cF : Fintype (U → Bool) :=
    @Pi.instFintype U (fun _ => Bool) (Classical.decEq U) uF (fun _ => Bool.fintype)
  have hO : @Fintype.card (Option (Fin q)) oF = q + 1 := by
    calc
      _ = @Fintype.card (Fin q) (Fin.fintype q) + 1 :=
        Eq.trans (@Fintype.card_congr _ _ oF _ (Equiv.refl (Option (Fin q))))
          (@Fintype.card_option (Fin q) (Fin.fintype q))
      _ = _ := congrArg (fun n : ℕ => n + 1) (Fintype.card_fin q)
  have hA : @Fintype.card (Bool × Option (Fin q)) aF = 2*(q+1) := by
    calc
      _ = @Fintype.card Bool Bool.fintype * @Fintype.card (Option (Fin q)) oF :=
        @Fintype.card_prod Bool (Option (Fin q)) Bool.fintype oF
      _ = _ := by rw [Fintype.card_bool,hO]
  have hC : @Fintype.card (U → Bool) cF = 2^(@Fintype.card U uF) := by
    calc
      _ = @Fintype.card Bool Bool.fintype ^ @Fintype.card U uF :=
        @Fintype.card_fun U Bool (Classical.decEq U) uF Bool.fintype
      _ = _ := by rw [Fintype.card_bool]
  exact (card_prod_explicit_instances aF cF codeF).trans
    (by rw [hA,hC])

theorem badWitness_type_count {B : Type*} [Fintype B] {q : ℕ}
    (f : Fin q ↪ B) :
    (badWitnessTypes f).card ≤ 2*(q+1)*2^(Fintype.card B-q) := by
  classical
  let code := (Finset.univ : Finset ((Bool×Option (Fin q)) × (unusedBlocks f→Bool)))
  let decode : ((Bool×Option (Fin q)) × (unusedBlocks f→Bool))→TypeSample B :=
    fun a => assembleTypeSample f (exceptionalWord a.1) a.2
  have hs : badWitnessTypes f ⊆ code.image decode := by
    intro w hw
    obtain ⟨a,ha⟩ := witnessBad_has_exception_code (Finset.mem_filter.mp hw).2
    refine Finset.mem_image.mpr ⟨(a,fun b => w b.val),Finset.mem_univ _,?_⟩
    exact (by simpa only [decode,ha] using assemble_recover f w)
  calc
    _ ≤ (code.image decode).card := Finset.card_le_card hs
    _ ≤ code.card := Finset.card_image_le
    _ = _ := by
      rw [show code.card = Fintype.card ((Bool × Option (Fin q)) × (unusedBlocks f → Bool)) from Finset.card_univ]
      let U := unusedBlocks f
      let uF : Fintype U := Finset.fintypeCoeSort U
      have hU : @Fintype.card U uF = Fintype.card B - q := by
        calc
          _ = U.card := @Fintype.card_coe B U uF
          _ = _ := by
            have hcard : (unusedBlocks f).card = Fintype.card B - q := by
              rw [unusedBlocks,Finset.card_compl,Finset.card_map,Finset.card_univ,Fintype.card_fin]
            exact hcard
      exact (exceptionalCode_card q uF
        (inferInstance : Fintype ((Bool × Option (Fin q)) × (unusedBlocks f → Bool)))).trans
        (congrArg (fun n : ℕ => 2*(q+1)*2^n) hU)

theorem badWitness_type_ratio {B : Type*} [Fintype B] {q : ℕ}
    (f : Fin q ↪ B) :
    (badWitnessTypes f).card*2^q ≤ Fintype.card (TypeSample B)* (2*(q+1)) := by
  have hq : q≤Fintype.card B := by
    simpa using Fintype.card_le_of_injective f f.injective
  calc
    _ ≤ (2*(q+1)*2^(Fintype.card B-q))*2^q :=
      Nat.mul_le_mul_right _ (badWitness_type_count f)
    _ = (2*(q+1))*2^Fintype.card B := by
      rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hq]
    _ = _ := by simp [TypeSample,Fintype.card_pi,Nat.mul_comm]

theorem witness_type_union {B I : Type*} [Fintype B] [Fintype I] {q : ℕ}
    (f : I→(Fin q ↪ B)) :
    ((Finset.univ : Finset I).biUnion (fun i => badWitnessTypes (f i))).card*2^q ≤
      Fintype.card I * Fintype.card (TypeSample B) * (2*(q+1)) := by
  simpa using union_ratio (Finset.univ : Finset I) (fun i => badWitnessTypes (f i))
    (2^q) (2*(q+1)) (fun i _ => badWitness_type_ratio (f i))

theorem perm_landing_reciprocal {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) (d : ℕ)
    (hd : d*U.card≤Fintype.card A) :
    (permLanding f U).card*d^j ≤ Fintype.card (Equiv.Perm A) := by
  by_cases hu : U.card=0
  · cases j with
    | zero => simpa using (permLanding f U).card_le_univ
    | succ j =>
      rw [perm_landing_count,hu,Nat.zero_descFactorial_succ]
      simp
  · have hp := perm_landing_ratio f U
    have hpow := Nat.pow_le_pow_left hd j
    rw [mul_pow] at hpow
    have hc : (permLanding f U).card*d^j*U.card^j ≤
        Fintype.card (Equiv.Perm A)*U.card^j := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hpow).trans hp
    exact Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (Nat.pos_of_ne_zero hu))

def embedPositions {A : Type*} (T : Finset A) : Fin T.card ↪ A :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card T=T.card)).symm.toEmbedding.trans
    (Function.Embedding.subtype (·∈T))

def witnessSelections {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (T : ∀ b,Finset (A b)) (J : ℕ) :
    Finset (∀ b,Finset (A b)) :=
  (Fintype.piFinset (fun b => (T b).powerset)).filter (fun S => J≤∑ b,(S b).card)

def selectedLanding {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) :
    Finset (∀ b,Equiv.Perm (A b)) :=
  rectangle (fun b => permLanding (embedPositions (S b)) (U b))

theorem mem_selectedLanding {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) (σ : ∀ b,Equiv.Perm (A b)) :
    σ∈selectedLanding S U ↔ ∀ b,∀ x∈S b,σ b x∈U b := by
  classical
  simp only [selectedLanding,rectangle,Fintype.mem_piFinset,permLanding,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h b x hx
    let y : S b := ⟨x,hx⟩
    let e : S b ≃ Fin (S b).card := Fintype.equivFinOfCardEq (by simp)
    have he : embedPositions (S b) (e y)=x := by
      change (e.symm (e y)).val = x
      simp [y]
    exact he ▸ h b (e y)
  · intro h b i
    exact h b _ ((Fintype.equivFinOfCardEq (by simp :
      Fintype.card (S b)=(S b).card)).symm i).property

theorem selected_landing_ratio {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) (d : ℕ)
    (h : ∀ b,d*(U b).card≤Fintype.card (A b)) :
    (selectedLanding S U).card*d^(∑ b,(S b).card) ≤
      Fintype.card (∀ b,Equiv.Perm (A b)) := by
  have hb b := perm_landing_reciprocal (embedPositions (S b)) (U b) d (h b)
  have ht := rectangle_ratio (fun b => permLanding (embedPositions (S b)) (U b))
    (fun b => d^(S b).card) (fun _ => 1) (fun b => by simpa using hb b)
  simpa [selectedLanding,Finset.prod_pow_eq_pow_sum] using ht

theorem missing_bin_conditioned {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (T U : ∀ b,Finset (A b)) (d J : ℕ)
    (hd : 0<d) (h : ∀ b,d*(U b).card≤Fintype.card (A b)) :
    ((witnessSelections T J).biUnion (fun S => selectedLanding S U)).card*d^J ≤
      2^(∑ b,(T b).card)*Fintype.card (∀ b,Equiv.Perm (A b)) := by
  have hb : ∀ S∈witnessSelections T J,
      (selectedLanding S U).card*d^J ≤ Fintype.card (∀ b,Equiv.Perm (A b))*1 := by
    intro S hS
    have hJ := (Finset.mem_filter.mp hS).2
    simpa using (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hJ)).trans
      (selected_landing_ratio S U d h)
  have hun := union_ratio (witnessSelections T J) (fun S => selectedLanding S U)
    (d^J) 1 hb
  have hsel : (witnessSelections T J).card≤2^(∑ b,(T b).card) := by
    unfold witnessSelections
    have hle := Finset.card_filter_le (Fintype.piFinset (fun b => (T b).powerset))
      (fun S => J≤∑ b,(S b).card)
    simpa only [Fintype.card_piFinset,Finset.card_powerset,Finset.prod_pow_eq_pow_sum] using hle
  have hun' : ((witnessSelections T J).biUnion (fun S => selectedLanding S U)).card*d^J ≤
      (witnessSelections T J).card*Fintype.card (∀ b,Equiv.Perm (A b)) := by
    simpa only [Nat.mul_one] using hun
  exact hun'.trans (Nat.mul_le_mul_right (Fintype.card (∀ b,Equiv.Perm (A b))) hsel)

end

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.SequentialExposure
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def extendHistories {A B : Type*} [DecidableEq A] [DecidableEq B]
    (histories : Finset A) (next : A→Finset B) : Finset (A×B) :=
  histories.biUnion (fun a => (next a).image (fun b => (a,b)))

theorem extend_history_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    [Fintype B] (histories : Finset A) (next : A→Finset B) (d u : ℕ)
    (h : ∀ a∈histories,(next a).card*d≤Fintype.card B*u) :
    (extendHistories histories next).card*d ≤ histories.card*Fintype.card B*u := by
  calc
    _ ≤ (∑ a∈histories, ((next a).image (fun b => (a,b))).card)*d :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ (∑ a∈histories,(next a).card)*d := Nat.mul_le_mul_right _
      (Finset.sum_le_sum fun a _ => Finset.card_image_le)
    _ = ∑ a∈histories,(next a).card*d := Finset.sum_mul _ _ _
    _ ≤ ∑ _a∈histories,Fintype.card B*u := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_assoc]

universe vHist

def History (Ω : ℕ→Type vHist) : ℕ→Type vHist
  | 0 => PUnit.{vHist+1}
  | n+1 => History Ω n × Ω n

instance historyFintype (Ω : ℕ→Type vHist) [∀ n,Fintype (Ω n)] (n : ℕ) :
    Fintype (History Ω n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit.{vHist+1})
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (History Ω n × Ω n))

def keptHistories (Ω : ℕ→Type vHist) [∀ n,Fintype (Ω n)]
    (test : ∀ n,History Ω n→Finset (Ω n)) : ∀ n,Finset (History Ω n)
  | 0 => {PUnit.unit}
  | n+1 => extendHistories (keptHistories Ω test n) (test n)

theorem sequential_exposure {Ω : ℕ→Type vHist} [∀ n,Fintype (Ω n)]
    (test : ∀ n,History Ω n→Finset (Ω n)) (d u : ℕ→ℕ)
    (h : ∀ n a,a∈keptHistories Ω test n →
      (test n a).card*d n≤Fintype.card (Ω n)*u n) (n : ℕ) :
    (keptHistories Ω test n).card*(∏ k∈Finset.range n,d k) ≤
      Fintype.card (History Ω n)*(∏ k∈Finset.range n,u k) := by
  induction n with
  | zero =>
    have hc : Fintype.card (History Ω 0) = 1 :=
      @Fintype.card_unique PUnit.{vHist+1} inferInstance (historyFintype Ω 0)
    simp [keptHistories,hc]
    exact (Finset.card_singleton (PUnit.unit : History Ω 0)).le
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    have hb := extend_history_count (keptHistories Ω test n) (test n) (d n) (u n) (h n)
    have hc : Fintype.card (History Ω (n+1)) =
        Fintype.card (History Ω n)*Fintype.card (Ω n) := by
      change Fintype.card (History Ω n × Ω n)=_
      simp
    rw [hc]
    calc
      _ = ((extendHistories (keptHistories Ω test n) (test n)).card*d n)*
          (∏ k∈Finset.range n,d k) := by
        rw [keptHistories]
        ac_rfl
      _ ≤ (keptHistories Ω test n).card*Fintype.card (Ω n)*u n*
          (∏ k∈Finset.range n,d k) := Nat.mul_le_mul_right _ hb
      _ = ((keptHistories Ω test n).card*(∏ k∈Finset.range n,d k))*
            (Fintype.card (Ω n)*u n) := by ac_rfl
      _ ≤ (Fintype.card (History Ω n)*(∏ k∈Finset.range n,u k))*
            (Fintype.card (Ω n)*u n) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem matched_phase_lower_bound {I V : Type*} [DecidableEq V] [DecidableEq I]
    (predecessors : Finset V) (phases : Finset I) (hitSets : I→Finset V)
    (hall : predecessors⊆phases.biUnion hitSets)
    (hcap : ∀ t∈phases,(hitSets t).card≤31) :
    predecessors.card≤31*phases.card := by
  calc
    _ ≤ (phases.biUnion hitSets).card := Finset.card_le_card hall
    _ ≤ ∑ t∈phases,(hitSets t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t∈phases,31 := Finset.sum_le_sum hcap
    _ = _ := by simp [Nat.mul_comm]

def requiredPhaseCount (i : ℕ) : ℕ := (i+30)/31

theorem recognition_required_sum :
    640≤∑ i∈Finset.range 200,requiredPhaseCount i := by
  have h20 : (∑ i∈Finset.range 20,requiredPhaseCount i)=19 := by decide
  have h40 : (∑ i∈Finset.range 40,requiredPhaseCount i)=47 := by
    calc
      _ = (∑ i∈Finset.range 20,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (20+i)) :=
        Finset.sum_range_add requiredPhaseCount 20 20
      _ = 47 := by rw [h20]; decide
  have h60 : (∑ i∈Finset.range 60,requiredPhaseCount i)=87 := by
    calc
      _ = (∑ i∈Finset.range 40,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (40+i)) :=
        Finset.sum_range_add requiredPhaseCount 40 20
      _ = 87 := by rw [h40]; decide
  have h80 : (∑ i∈Finset.range 80,requiredPhaseCount i)=144 := by
    calc
      _ = (∑ i∈Finset.range 60,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (60+i)) :=
        Finset.sum_range_add requiredPhaseCount 60 20
      _ = 144 := by rw [h60]; decide
  have h100 : (∑ i∈Finset.range 100,requiredPhaseCount i)=210 := by
    calc
      _ = (∑ i∈Finset.range 80,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (80+i)) :=
        Finset.sum_range_add requiredPhaseCount 80 20
      _ = 210 := by rw [h80]; decide
  have h120 : (∑ i∈Finset.range 120,requiredPhaseCount i)=290 := by
    calc
      _ = (∑ i∈Finset.range 100,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (100+i)) :=
        Finset.sum_range_add requiredPhaseCount 100 20
      _ = 290 := by rw [h100]; decide
  have h140 : (∑ i∈Finset.range 140,requiredPhaseCount i)=385 := by
    calc
      _ = (∑ i∈Finset.range 120,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (120+i)) :=
        Finset.sum_range_add requiredPhaseCount 120 20
      _ = 385 := by rw [h120]; decide
  have h160 : (∑ i∈Finset.range 160,requiredPhaseCount i)=489 := by
    calc
      _ = (∑ i∈Finset.range 140,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (140+i)) :=
        Finset.sum_range_add requiredPhaseCount 140 20
      _ = 489 := by rw [h140]; decide
  have h180 : (∑ i∈Finset.range 180,requiredPhaseCount i)=609 := by
    calc
      _ = (∑ i∈Finset.range 160,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (160+i)) :=
        Finset.sum_range_add requiredPhaseCount 160 20
      _ = 609 := by rw [h160]; decide
  have h200 : (∑ i∈Finset.range 200,requiredPhaseCount i)=742 := by
    calc
      _ = (∑ i∈Finset.range 180,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (180+i)) :=
        Finset.sum_range_add requiredPhaseCount 180 20
      _ = 742 := by rw [h180]; decide
  rw [h200]
  decide

end

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.PaletteBinPacking
section
namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev BinName (p : ℕ) := Fin 9×Fin p

noncomputable def ordinarySet (π : Phases B d) (b : B) : Finset (TernaryWord d) := by
  classical
  exact Finset.univ.filter (fun x=>(b,x)∉A.special π)

omit [Fintype B] in
theorem ordinary_mem (π : Phases B d) (b : B) (x : TernaryWord d) :
    x∈ordinarySet A π b ↔ (b,x)∉A.special π := by
  classical
  simp [ordinarySet]

theorem ternary_word_card (hd : 1≤d) :
    Fintype.card (TernaryWord d)=3*3^(d-1) := by
  rw [Fintype.card_fun,Fintype.card_fin,ternary_card,← pow_succ']
  congr 1
  omega

omit [Fintype B] in
theorem ordinary_card (hd : 1≤d) (π : Phases B d) (b : B) :
    (ordinarySet A π b).card=if b=π.1 then 2*3^(d-1) else 3*3^(d-1) := by
  classical
  by_cases hb:b=π.1
  · have he : ordinarySet A π b=Finset.univ \ A.localSet b π.2 := by
      ext x
      rw [ordinary_mem,Finset.mem_sdiff,SpecialSetCertificate.special,global_membership]
      simp [hb]
    rw [he,ite_eq_left hb,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ternary_word_card hd,A.localSize]
    omega
  · have he : ordinarySet A π b=Finset.univ := by
      ext x
      rw [ordinary_mem,SpecialSetCertificate.special,global_membership]
      simp [hb]
    rw [he,ite_eq_right hb,Finset.card_univ,ternary_word_card hd]

def paletteNames (p : ℕ) (G : Finset (Fin 9)) : Finset (BinName p) :=
    G.product Finset.univ

theorem palette_names_card (p : ℕ) (G : Finset (Fin 9)) :
    (paletteNames p G).card=G.card*p := by simp [paletteNames,Finset.card_product]

variable (palettes : Phases B d→B→Finset (BinName (3^(d-1))))

abbrev Bijections (A : SpecialSetCertificate b₀ M C h) (palettes : Phases B d→B→Finset (BinName (3^(d-1)))) :=
    ∀ π b,(ordinarySet A π b) ≃ (palettes π b)

noncomputable def chooseBijections (hd : 1≤d)
    (hpalettes : ∀ π b,(palettes π b).card=if b=π.1 then
      2*3^(d-1) else 3*3^(d-1)) :
    Bijections A palettes :=
  fun π b=>Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,ordinary_card A hd,hpalettes])

variable (e : Bijections A palettes)

noncomputable def packedBin (π : Phases B d) (n : BinName (3^(d-1))) : Finset (Vertices B d) := by
  classical
  exact Finset.univ.filter (fun v => ∃ x : ordinarySet A π v.1,x.val=v.2 ∧ (e π v.1 x).val=n)

theorem mem_packedBin (π : Phases B d) (n : BinName (3^(d-1))) (v : Vertices B d) :
    v∈packedBin A palettes e π n ↔ ∃ x : ordinarySet A π v.1,x.val=v.2 ∧ (e π v.1 x).val=n := by
  classical
  simp [packedBin]

theorem packed_bin_ordinary {π : Phases B d} {n : BinName (3^(d-1))} {v : Vertices B d}
    (hv : v∈packedBin A palettes e π n) : v∉A.special π := by
  obtain ⟨x,hx,_⟩ := (mem_packedBin A palettes e π n v).mp hv
  exact (ordinary_mem A π v.1 v.2).mp (hx ▸ x.property)

theorem packed_bin_palette {π : Phases B d} {n : BinName (3^(d-1))} {v : Vertices B d}
    (hv : v∈packedBin A palettes e π n) : n∈palettes π v.1 := by
  obtain ⟨x,_,he⟩ := (mem_packedBin A palettes e π n v).mp hv
  have hmem := (e π v.1 x).property
  rw [he] at hmem
  exact hmem

theorem packed_bin_local_injective (π : Phases B d) (n : BinName (3^(d-1)))
    {v w : Vertices B d} (hv : v∈packedBin A palettes e π n)
    (hw : w∈packedBin A palettes e π n) (he : v.1=w.1) : v=w := by
  rcases v with ⟨b,x⟩
  rcases w with ⟨c,y⟩
  change b=c at he
  subst c
  obtain ⟨u,hu,hu'⟩ := (mem_packedBin A palettes e π n (b,x)).mp hv
  obtain ⟨z,hz,hz'⟩ := (mem_packedBin A palettes e π n (b,y)).mp hw
  have heq := congrArg Subtype.val ((e π b).injective (Subtype.ext (hu'.trans hz'.symm)))
  exact Prod.ext rfl (hu.symm.trans (heq.trans hz))

theorem packed_bin_names_disjoint (π : Phases B d) {n n' : BinName (3^(d-1))}
    (hne : n≠n') : Disjoint (packedBin A palettes e π n) (packedBin A palettes e π n') := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨u,hu,hu'⟩ := (mem_packedBin A palettes e π n v).mp hv
  obtain ⟨z,hz,hz'⟩ := (mem_packedBin A palettes e π n' v).mp hw
  have he : u=z := Subtype.ext (hu.trans hz.symm)
  exact hne (hu'.symm.trans (he.symm ▸ hz'))

theorem packed_partition (π : Phases B d) (v : Vertices B d) :
    v∈A.special π ∨ ∃ n,v∈packedBin A palettes e π n := by
  classical
  by_cases hv:v∈A.special π
  · exact Or.inl hv
  · let x : ordinarySet A π v.1 := ⟨v.2,(ordinary_mem A π v.1 v.2).mpr hv⟩
    exact Or.inr ⟨(e π v.1 x).val,(mem_packedBin A palettes e π _ v).mpr ⟨x,rfl,rfl⟩⟩

noncomputable def packedBijections : SpecialSetCertificate.BinPacking A (BinName (3^(d-1))) where
  bin:=packedBin A palettes e
  onePerBlock:=fun π n _ _ hv hw he => packed_bin_local_injective A palettes e π n hv hw he
  specialDisjoint:=fun _ _=>Finset.disjoint_left.mpr (fun _ hs hb=>packed_bin_ordinary A palettes e hb hs)
  binDisjoint:=fun π _ _ hn=>packed_bin_names_disjoint A palettes e π hn
  covers:=packed_partition A palettes e

noncomputable def namedVertex (π : Phases B d) (b : B) (n : BinName (3^(d-1)))
    (hn : n∈palettes π b) : Vertices B d :=
    (b,((e π b).symm ⟨n,hn⟩).val)

theorem namedVertex_in_bin (π : Phases B d) (b : B) (n : BinName (3^(d-1))) (hn : n∈palettes π b) :
    namedVertex A palettes e π b n hn∈packedBin A palettes e π n := by
  let x := (e π b).symm ⟨n,hn⟩
  refine (mem_packedBin A palettes e π n _).mpr ⟨x,rfl,?_⟩
  change ((e π b) x).val=n
  exact congrArg Subtype.val ((e π b).apply_symm_apply ⟨n,hn⟩)

theorem palette_disjoint_no_common_bin (π : Phases B d) {v w : Vertices B d}
    (hd : Disjoint (palettes π v.1) (palettes π w.1)) (n : BinName (3^(d-1))) :
    ¬(v∈packedBin A palettes e π n ∧ w∈packedBin A palettes e π n) := by
  intro hmem
  exact Finset.disjoint_left.mp hd (packed_bin_palette A palettes e hmem.1) (packed_bin_palette A palettes e hmem.2)

end DoubleCritical.SpecialForms
end

-- DoubleCritical.PermutedWitnessPalettes
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)

noncomputable def levelIndex (d : ℕ) : TernaryLevel d ≃ Fin (6*d+3) :=
    Fintype.equivOfCardEq (by rw [phase_count_per_root,Fintype.card_fin])

noncomputable def indexedPhase (π : Phases (Block E m) d) : AllocatedPhase E m (6*d+3) :=
    (π.1,levelIndex d π.2)

omit [Field E] [Fintype E] [DecidableEq E] in
theorem indexedPhase_injective :
    Function.Injective (indexedPhase (E:=E) (m:=m) (d:=d)) := by
  intro π ρ he
  have hb := congrArg (fun v : AllocatedPhase E m (6*d+3) => v.1) he
  have hl := congrArg (fun v : AllocatedPhase E m (6*d+3) => v.2) he
  change π.1=ρ.1 at hb
  change levelIndex d π.2=levelIndex d ρ.2 at hl
  exact Prod.ext hb ((levelIndex d).injective hl)

variable (σ : Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1))))

noncomputable def initialPalette (π : Phases (Block E m) d) (b : Block E m) :
    Finset (BinName (3^(d-1))) :=
    paletteNames (3^(d-1)) ((globalPalette hc hroom (indexedPhase π)).groups b)

noncomputable def permutedPalettes (π : Phases (Block E m) d) (b : Block E m) :
    Finset (BinName (3^(d-1))) :=
    (initialPalette hc hroom π b).map (σ π b.1).toEmbedding

theorem permuted_palette_card (π : Phases (Block E m) d) (b : Block E m) :
    (permutedPalettes hc hroom σ π b).card=if b=π.1 then
      2*3^(d-1) else 3*3^(d-1) := by
  classical
  unfold permutedPalettes initialPalette
  rw [Finset.card_map,palette_names_card]
  by_cases hb:b=π.1
  · rw [ite_eq_left hb,hb,show π.1=(indexedPhase π).1 from rfl,
      (globalPalette hc hroom (indexedPhase π)).root_exact,root_palette_card]
  · rw [ite_eq_right hb,(globalPalette hc hroom (indexedPhase π)).ordinary_card b hb]

noncomputable def witnessGroup (π : Phases (Block E m) d) (n : BinName (3^(d-1))) : Fin 3 :=
    Classical.choose (ExistsUnique.exists (assigned_palette_partition ((σ π π.1.1).symm n).1))

omit [Field E] [Fintype E] [DecidableEq E] in
theorem witnessGroup_mem (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((σ π π.1.1).symm n).1∈assignedPalette (witnessGroup σ π n) :=
    Classical.choose_spec (ExistsUnique.exists (assigned_palette_partition ((σ π π.1.1).symm n).1))

noncomputable def witnessBlock (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) : Block E m :=
    phaseAllocation hc hroom (indexedPhase π) (witnessGroup σ π n,j)

theorem witness_block_edge (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    blockEdge π.1 (witnessBlock hc hroom σ π n j) :=
    phase_allocation_edge hc hroom (indexedPhase π) (witnessGroup σ π n,j)

theorem witness_block_injective (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Function.Injective (witnessBlock hc hroom σ π n) := by
  intro i j he
  exact congrArg Prod.snd ((phaseAllocation hc hroom (indexedPhase π)).injective he)

theorem witness_block_ne_root (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    witnessBlock hc hroom σ π n j≠π.1 :=
  fun he=>block_edge_cross _ _ (witness_block_edge hc hroom σ π n j) (congrArg blockSide he.symm)

theorem witness_name_in_palette (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    n∈permutedPalettes hc hroom σ π (witnessBlock hc hroom σ π n j) := by
  classical
  have hcopy : π.1.1=(witnessBlock hc hroom σ π n j).1 :=
    (witness_block_edge hc hroom σ π n j).1
  rw [permutedPalettes,Finset.mem_map_equiv,← hcopy]
  unfold initialPalette paletteNames
  apply Finset.mem_product.mpr
  refine ⟨?_,Finset.mem_univ _⟩
  change ((σ π π.1.1).symm n).1∈(globalPalette hc hroom (indexedPhase π)).groups
    (phaseAllocation hc hroom (indexedPhase π) (witnessGroup σ π n,j))
  rw [(globalPalette hc hroom (indexedPhase π)).assigned_exact]
  exact witnessGroup_mem σ π n

theorem witness_other_phase_palette (π ρ : Phases (Block E m) d) (hne : π≠ρ)
    (n : BinName (3^(d-1))) (j : Fin q) :
    Disjoint (permutedPalettes hc hroom σ ρ π.1)
      (permutedPalettes hc hroom σ ρ (witnessBlock hc hroom σ π n j)) := by
  classical
  have hcopy := (witness_block_edge hc hroom σ π n j).1
  unfold permutedPalettes
  simp only [← hcopy]
  apply (Finset.disjoint_map _).mpr
  have hd := witness_edge_other_phase_disjoint hc hroom (indexedPhase π) (indexedPhase ρ)
    (fun he=>hne (indexedPhase_injective he)) (witnessGroup σ π n,j)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1

end DoubleCritical.SpecialForms
end

-- DoubleCritical.NamedWitnesses
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (σ : Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1))))
variable (e : Bijections A (permutedPalettes hc hroom σ))

noncomputable def witnessVertex (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    Vertices (Block E m) d :=
    namedVertex A (permutedPalettes hc hroom σ) e π (witnessBlock hc hroom σ π n j) n
      (witness_name_in_palette hc hroom σ π n j)

theorem witness_vertex_block (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    (witnessVertex hc hroom A σ e π n j).1=witnessBlock hc hroom σ π n j := rfl

theorem witness_vertex_injective_block (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Function.Injective (fun j => (witnessVertex hc hroom A σ e π n j).1) :=
    witness_block_injective hc hroom σ π n

noncomputable def witnessList (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Finset (Vertices (Block E m) d) := by
  classical
  exact Finset.univ.image (witnessVertex hc hroom A σ e π n)

theorem witness_list_card (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    (witnessList hc hroom A σ e π n).card=q := by
  classical
  rw [witnessList,Finset.card_image_of_injective _ (fun i j he=>
      witness_vertex_injective_block hc hroom A σ e π n (congrArg Prod.fst he)),Finset.card_univ,Fintype.card_fin]

theorem witness_list_subset_bin (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    witnessList hc hroom A σ e π n⊆packedBin A (permutedPalettes hc hroom σ) e π n := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  exact namedVertex_in_bin A (permutedPalettes hc hroom σ) e π _ n _

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def witnessPhaseData :
    PhaseData (Vertices (Block E m) d) (Phases (Block E m) d) (BinName (3^(d-1))) (Block E m) :=
    A.toPhaseData G hclique (packedBijections A (permutedPalettes hc hroom σ) e)

theorem witness_adjacency (π : Phases (Block E m) d) (n : BinName (3^(d-1)))
    {v w : Vertices (Block E m) d} (hv : v∈witnessList hc hroom A σ e π n) (hw : w∈A.special π) :
    (witnessPhaseData hc hroom A σ e G hclique).graph.Adj v w := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have hroot := A.special_root π hw
  have hblock : (witnessVertex hc hroom A σ e π n j).1≠w.1 := by
    rw [witness_vertex_block,hroot]
    exact witness_block_ne_root hc hroom σ π n j
  have hne : witnessVertex hc hroom A σ e π n j≠w := fun he=>hblock (congrArg Prod.fst he)
  have hm : ¬(witnessVertex hc hroom A σ e π n j∈A.globalMarks ∧ w∈A.globalMarks) :=
    fun he=>hblock (A.global_marks_same_block he.1 he.2)
  apply ((witnessPhaseData hc hroom A σ e G hclique).adj_unmarked_pair_iff hm).mpr
  refine ⟨hne,?_⟩
  intro ρ b hbin
  by_cases he : ρ=π
  · subst ρ
    exact packed_bin_ordinary A (permutedPalettes hc hroom σ) e hbin.2 hw
  · have hd : Disjoint (permutedPalettes hc hroom σ ρ (witnessVertex hc hroom A σ e π n j).1)
        (permutedPalettes hc hroom σ ρ w.1) := by
      rw [witness_vertex_block,hroot]
      exact (witness_other_phase_palette hc hroom σ π ρ (fun h => he h.symm) n j).symm
    exact palette_disjoint_no_common_bin A (permutedPalettes hc hroom σ) e ρ hd b hbin

theorem witness_list_block_card (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((witnessList hc hroom A σ e π n).image Prod.fst).card=q := by
  classical
  have hi : Function.Injective (Prod.fst ∘ witnessVertex hc hroom A σ e π n) :=
    witness_vertex_injective_block hc hroom A σ e π n
  rw [witnessList,Finset.image_image,Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_fin]

end DoubleCritical.SpecialForms
end

-- DoubleCritical.PhaseSampleSpace
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev GroupSamples (E : Type u) (m d : ℕ) :=
  Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1)))

abbrev LocalSamples (A : SpecialSetCertificate b₀ M C h) :=
  ∀ π : Phases (Block E m) d,∀ b : Block E m,Equiv.Perm (ordinarySet A π b)

abbrev TypeSamples (E : Type u) (m : ℕ) := Block E m→Bool

abbrev PhaseSamples (A : SpecialSetCertificate b₀ M C h) :=
  GroupSamples E m d × LocalSamples A × TypeSamples E m

omit [Field E] [Fintype E] in
theorem phase_samples_nonempty : Nonempty (PhaseSamples A) :=
  ⟨(fun _ _=>Equiv.refl _,fun _ _=>Equiv.refl _,fun _=>false)⟩

omit [Field E] in

noncomputable instance phaseSamplesFintype
    (A : SpecialSetCertificate b₀ M C h) : Fintype (PhaseSamples A) := by
  classical
  let fg : Fintype (GroupSamples E m d) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun _ => Fin m → Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
      (fun _ => @Pi.instFintype (Fin m) (fun _ => Equiv.Perm (BinName (3^(d-1))))
        inferInstance inferInstance
        (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
          inferInstance inferInstance inferInstance inferInstance))
  let fl : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
          inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let ft : Fintype (TypeSamples E m) :=
    @Pi.instFintype (Block E m) (fun _ => Bool) inferInstance inferInstance
      (fun _ => inferInstance)
  exact @instFintypeProd (GroupSamples E m d) (LocalSamples A × TypeSamples E m)
    fg (@instFintypeProd (LocalSamples A) (TypeSamples E m) fl ft)

open scoped Classical in
omit [Field E] in
theorem phase_samples_card_pos : 0<Fintype.card (PhaseSamples A) := by
  classical
  exact Fintype.card_pos_iff.mpr (phase_samples_nonempty A)

variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

noncomputable def initialBijections : Bijections A (initialPalette hc hroom) :=
  chooseBijections A (initialPalette hc hroom) hd (by
    intro π b
    have he := permuted_palette_card hc hroom (fun _ _=>Equiv.refl _) π b
    simpa [permutedPalettes] using he)

noncomputable def paletteTransport (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m) :
    (initialPalette hc hroom π b) ≃ (permutedPalettes hc hroom σ π b) where
  toFun x := ⟨σ π b.1 x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  invFun y := ⟨(σ π b.1).symm y.val,by
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp y.property
    rw [←he]
    simpa using hx⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

noncomputable def baseBijections (σ : GroupSamples E m d) :
    Bijections A (permutedPalettes hc hroom σ) :=
    fun π b => (initialBijections A hc hroom hd π b).trans (paletteTransport hc hroom σ π b)

noncomputable def chosenBijections (ω : PhaseSamples A) :
    Bijections A (permutedPalettes hc hroom ω.1) :=
    fun π b => (ω.2.1 π b).trans (baseBijections A hc hroom hd ω.1 π b)

theorem chosen_name_formula (ω : PhaseSamples A) (π : Phases (Block E m) d)
    (b : Block E m) (x : ordinarySet A π b) :
    (chosenBijections A hc hroom hd ω π b x).val =
      ω.1 π b.1 ((initialBijections A hc hroom hd π b (ω.2.1 π b x)).val) := rfl

noncomputable def localBijectionEquiv (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m) :
    Equiv.Perm (ordinarySet A π b) ≃
      ((ordinarySet A π b) ≃ (permutedPalettes hc hroom σ π b)) where
  toFun f := f.trans (baseBijections A hc hroom hd σ π b)
  invFun g := g.trans (baseBijections A hc hroom hd σ π b).symm
  left_inv f := by ext x; simp
  right_inv g := by
    apply Equiv.ext
    intro x
    change baseBijections A hc hroom hd σ π b ((baseBijections A hc hroom hd σ π b).symm (g x)) = g x
    exact (baseBijections A hc hroom hd σ π b).apply_symm_apply (g x)

noncomputable def localFamilyEquiv (σ : GroupSamples E m d) :
    LocalSamples A ≃ Bijections A (permutedPalettes hc hroom σ) where
  toFun e := fun π b => localBijectionEquiv A hc hroom hd σ π b (e π b)
  invFun e := fun π b => (localBijectionEquiv A hc hroom hd σ π b).symm (e π b)
  left_inv e := by funext π b; exact (localBijectionEquiv A hc hroom hd σ π b).left_inv (e π b)
  right_inv e := by funext π b; exact (localBijectionEquiv A hc hroom hd σ π b).right_inv (e π b)

theorem chosen_bijections_uniform_fiber (σ : GroupSamples E m d)
    (e : Bijections A (permutedPalettes hc hroom σ)) :
    ∃! θ : LocalSamples A,localFamilyEquiv A hc hroom hd σ θ=e := by
  exact ⟨(localFamilyEquiv A hc hroom hd σ).symm e,
    (localFamilyEquiv A hc hroom hd σ).apply_symm_apply e,
    fun θ hθ => (localFamilyEquiv A hc hroom hd σ).injective
      (hθ.trans ((localFamilyEquiv A hc hroom hd σ).apply_symm_apply e).symm)⟩

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def sampleGraph (ω : PhaseSamples A) :
    PhaseData (Vertices (Block E m) d) (Phases (Block E m) d) (BinName (3^(d-1))) (Block E m) :=
    witnessPhaseData hc hroom A ω.1 (chosenBijections A hc hroom hd ω) G hclique

noncomputable def sampleWitnesses (ω : PhaseSamples A) :
    Phases (Block E m) d→BinName (3^(d-1))→Finset (Vertices (Block E m) d) :=
    witnessList hc hroom A ω.1 (chosenBijections A hc hroom hd ω)

def sampleType (ω : PhaseSamples A) (v : Vertices (Block E m) d) : Bool := ω.2.2 v.1

theorem sample_witness_card (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    (sampleWitnesses A hc hroom hd ω π n).card=q :=
    witness_list_card hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_distinct_blocks (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((sampleWitnesses A hc hroom hd ω π n).image Prod.fst).card=q :=
    witness_list_block_card hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_subset (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    sampleWitnesses A hc hroom hd ω π n⊆(sampleGraph A hc hroom hd G hclique ω).bin π n :=
    witness_list_subset_bin hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_adjacent (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1)))
    {v w : Vertices (Block E m) d}
    (hv : v∈sampleWitnesses A hc hroom hd ω π n) (hw : w∈(sampleGraph A hc hroom hd G hclique ω).special π) :
    (sampleGraph A hc hroom hd G hclique ω).graph.Adj v w :=
    witness_adjacency hc hroom A ω.1 (chosenBijections A hc hroom hd ω) G hclique π n hv hw

end DoubleCritical.SpecialForms
end

-- DoubleCritical.SpecialPhaseSeparators
section
namespace DoubleCritical.SpecialForms

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

namespace SpecialSetCertificate

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

variable (Q : BinPacking A N)

omit [DecidableEq N] in
theorem toSeparators (hd : 4≤d) (hmin : 1≤h) (hpos : h<3^(d-1))
    {s q : ℕ} (H : (A.toPhaseData G hclique Q).Conditions (3^(d-1)) s q h) :
    (A.toPhaseData G hclique Q).Separators H where
  hpos := hmin
  specialTwice := A.special_twice hd
  separateTwice := fun _ _ hne=>A.separate_twice hd hne
  overlap := fun _ _ hne=>A.special_sparse hpos hne

end SpecialSetCertificate

end DoubleCritical.SpecialForms
end

-- DoubleCritical.RecognitionFromBadEvents
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def sharesOtherPhase (π : P) (v u : V) : Prop :=
    ∃ ρ : P,ρ≠π ∧ ∃ b : B,v∈D.bin ρ b ∧ u∈D.bin ρ b

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def matchingPoints (π : P) (b : B) (v : V) : Finset V := by
  classical
  exact (D.bin π b).filter (fun u => D.block u≠D.block v ∧ D.sharesOtherPhase π v u)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def BadRecognition32 : Prop :=
    ∃ π b v,32≤(D.matchingPoints π b v).card

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def BadDiffuse200 : Prop :=
    ∃ S : Finset V,S.card=200 ∧ Disjoint S D.marks ∧ D.Stable S ∧
      ∀ π b,(S∩D.bin π b).card≤31

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem no_bad_cross_bin (hgood : ¬D.BadRecognition32) {π ρ : P} (hne : π≠ρ) (a b : B) :
    (D.bin π a∩D.bin ρ b).card≤32 := by
  classical
  by_contra hn
  let U := D.bin π a∩D.bin ρ b
  have hU : 33≤U.card := by
    change ¬ U.card ≤ 32 at hn
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<U.card by omega)
  have hs : U.erase v⊆D.matchingPoints π a v := by
    intro u hu
    have hvu := Finset.mem_erase.mp hu
    have hu' := Finset.mem_inter.mp hvu.2
    have hv' := Finset.mem_inter.mp hv
    have hb : D.block u≠D.block v :=
      fun he=>hvu.1 (D.binAtMostOnePerBlock π a u v hu'.1 hv'.1 he)
    exact Finset.mem_filter.mpr ⟨hu'.1,hb,ρ,Ne.symm hne,b,hv'.2,hu'.2⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hv] at hcard
  exact hgood ⟨π,a,v,by omega⟩

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem stable_pair_different_blocks (S : Finset V) (hS : D.Stable S)
    {u v : V} (hu : u∈S) (hv : v∈S) (huMark : u∉D.marks) (hne : u≠v) :
    D.block u≠D.block v := by
  intro he
  apply hS u hu v hv
  apply (D.adj_unmarked_pair_iff (fun h=>huMark h.1)).mpr
  refine ⟨hne,?_⟩
  intro π b hbin
  exact hne (D.binAtMostOnePerBlock π b u v hbin.1 hbin.2 he)

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem stable_pair_shares_bin (S : Finset V) (hS : D.Stable S)
    {u v : V} (hu : u∈S) (hv : v∈S) (huMark : u∉D.marks) (hne : u≠v) :
    ∃ ρ b,v∈D.bin ρ b ∧ u∈D.bin ρ b := by
  classical
  by_contra hnom
  apply hS u hu v hv
  apply (D.adj_unmarked_pair_iff (fun h=>huMark h.1)).mpr
  exact ⟨hne,fun ρ b hbin=>hnom ⟨ρ,b,hbin.2,hbin.1⟩⟩

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem stable_anchor_forces_bin (hgood : ¬D.BadRecognition32)
    (S : Finset V) (hS : D.Stable S) (π : P) (b : B)
    (h32 : 32≤((S \ D.marks)∩D.bin π b).card) :
    S⊆D.bin π b := by
  classical
  intro v hv
  by_contra hn
  have hs : (S \ D.marks)∩D.bin π b⊆D.matchingPoints π b v := by
    intro u hu
    have hU := Finset.mem_inter.mp hu
    have huS := Finset.mem_sdiff.mp hU.1
    have hne : u≠v := fun he=>hn (he ▸ hU.2)
    have hb := D.stable_pair_different_blocks S hS huS.1 hv huS.2 hne
    obtain ⟨ρ,c,hvc,huc⟩ := D.stable_pair_shares_bin S hS huS.1 hv huS.2 hne
    have hρ : ρ≠π := by
      intro he
      subst ρ
      have hcb : c=b := by
        by_contra hd
        exact Finset.disjoint_left.mp (D.binsDisjoint π c b hd) huc hU.2
      exact hn (hcb ▸ hvc)
    exact Finset.mem_filter.mpr ⟨hU.2,hb,ρ,hρ,c,hvc,huc⟩
  exact hgood ⟨π,b,v,h32.trans (Finset.card_le_card hs)⟩

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem recognize_from_no_bad (hgood : ¬D.BadRecognition32) (hdiffuse : ¬D.BadDiffuse200)
    (S : Finset V) (hS : D.Stable S) (hl : D.large S) :
    ∃! i : P×B,S⊆D.bin i.1 i.2 := by
  classical
  have hlarge : 200≤(S \ D.marks).card := hl
  have hcard : 200≤S.card := hlarge.trans (Finset.card_le_card Finset.sdiff_subset)
  have hanchor : ∃ π b,32≤((S \ D.marks)∩D.bin π b).card := by
    by_contra hn
    obtain ⟨U,hU,hUcard⟩ := Finset.exists_subset_card_eq hlarge
    have hUS : U⊆S := hU.trans Finset.sdiff_subset
    have hUM : Disjoint U D.marks := Finset.disjoint_left.mpr (fun x hx hm=>(Finset.mem_sdiff.mp (hU hx)).2 hm)
    have hstable : D.Stable U := fun x hx y hy=>hS x (hUS hx) y (hUS hy)
    have hsmall (π : P) (b : B) : (U∩D.bin π b).card≤31 := by
      have hsub : U∩D.bin π b⊆(S \ D.marks)∩D.bin π b :=
        fun x hx=>Finset.mem_inter.mpr ⟨hU (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩
      have hcards := Finset.card_le_card hsub
      have hlt : ¬32≤((S \ D.marks)∩D.bin π b).card := fun h=>hn ⟨π,b,h⟩
      omega
    exact hdiffuse ⟨U,hUcard,hUM,hstable,hsmall⟩
  obtain ⟨π,b,h32⟩ := hanchor
  have hb := D.stable_anchor_forces_bin hgood S hS π b h32
  refine ⟨(π,b),hb,?_⟩
  intro j hj
  rcases j with ⟨ρ,c⟩
  by_cases hρ : ρ=π
  · subst ρ
    have hc : c=b := by
      by_contra hne
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<S.card by omega)
      exact Finset.disjoint_left.mp (D.binsDisjoint π c b hne) (hj hv) (hb hv)
    exact Prod.ext rfl hc
  · have hsub : S⊆D.bin π b∩D.bin ρ c := fun v hv=>Finset.mem_inter.mpr ⟨hb hv,hj hv⟩
    have hs := Finset.card_le_card hsub
    have hc := D.no_bad_cross_bin hgood (Ne.symm hρ) b c
    omega

end DoubleCritical.PhaseData
end

-- DoubleCritical.SampleAvoidanceBridge
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)


def badType (ω : PhaseSamples A) : Prop :=
    ∃ π : (Phases (Block E m) d),∃ b : (BinName (3^(d-1))),∃ i : Bool,
      ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x=i)).card≤1

def badCoverage (ω : PhaseSamples A) : Prop :=
    ∃ I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1)))),I.card≤10*(3^(d-1)) ∧
      (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*(3^(d-1)) ∧
      ∀ π : (Phases (Block E m) d),4*(I.filter (fun i => i.1=π)).card+(3^(d-1))≤4*(9*(3^(d-1)))

def badMissing (ω : PhaseSamples A) : Prop :=
    ∃ (π : (Phases (Block E m) d)) (U : Finset (BinName (3^(d-1)))) (I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))),
      1≤U.card ∧ 4*U.card≤(3^(d-1)) ∧ I.card≤U.card ∧
      (∀ i∈I,i.1≠π) ∧
      (q-200-h)*U.card≤
        (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
          (sampleWitnesses A hc hroom hd ω) π U)∩
          (sampleGraph A hc hroom hd G hclique ω).unionBins I).card

def badEvent (i : Fin 5) (ω : PhaseSamples A) : Prop :=
    match i.val with
    | 0 => badType hc hroom A hd ω
    | 1 => (sampleGraph A hc hroom hd G hclique ω).BadRecognition32
    | 2 => (sampleGraph A hc hroom hd G hclique ω).BadDiffuse200
    | 3 => badCoverage hc hroom A hd G hclique ω
    | _ => badMissing hc hroom A hd G hclique ω

noncomputable def badSets (i : Fin 5) : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (badEvent hc hroom A hd G hclique i)

theorem not_bad_of_not_mem (ω : PhaseSamples A) (i : Fin 5)
    (h : ω∉badSets hc hroom A hd G hclique i) :
    ¬badEvent hc hroom A hd G hclique i ω := by
  classical
  intro he
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

theorem sample_conditions_of_avoidance (ω : PhaseSamples A) (hM : M.card≤h)
    (hparam : 2*h≤10*(3^(d-1)) ∧ 200+h<q)
    (good : ∀ i : Fin 5, ω∉badSets hc hroom A hd G hclique i) :
    Nonempty ((sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*(3^(d-1))) q h) := by
  classical
  let D := sampleGraph A hc hroom hd G hclique ω
  let W := sampleWitnesses A hc hroom hd ω
  have hrec : ¬D.BadRecognition32 := not_bad_of_not_mem hc hroom A hd G hclique ω 1 (good 1)
  have hdiff : ¬D.BadDiffuse200 := not_bad_of_not_mem hc hroom A hd G hclique ω 2 (good 2)
  have hcov : ¬badCoverage hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 3 (good 3)
  have hmiss : ¬badMissing hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 4 (good 4)
  refine ⟨{
    specialCard:=A.special_card,binCount:=by simp [BinName,Fintype.card_prod],
    markedCard:=by change A.globalMarks.card≤h; rw [A.global_marks_card]; exact hM,
    largeParameters:=hparam,witness:=W,witnessCard:=sample_witness_card A hc hroom hd ω,
    witnessSubset:=sample_witness_subset A hc hroom hd G hclique ω,
    witnessSpecial:=fun π b _ _ hv hw => sample_witness_adjacent A hc hroom hd G hclique ω π b hv hw,
    crossBinIntersection:=fun π ρ b c hne=>D.no_bad_cross_bin hrec hne b c,
    recognize:=fun S hs hl=>D.recognize_from_no_bad hrec hdiff S hs hl,
    coverage:=?_,missing:=?_}⟩
  · intro I hi hu
    by_contra hn
    exact hcov ⟨I,hi,hu,fun π=>le_of_not_gt (fun he=>hn ⟨π,he⟩)⟩
  · intro π U I h₁ h₂ h₃ h₄
    by_contra hn
    exact hmiss ⟨π,U,I,h₁,h₂,h₃,h₄,le_of_not_gt hn⟩

theorem sample_conditions_exact_witness (ω : PhaseSamples A) (hM : M.card≤h)
    (hparam : 2*h≤10*(3^(d-1)) ∧ 200+h<q)
    (good : ∀ i : Fin 5,ω∉badSets hc hroom A hd G hclique i) :
    ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*(3^(d-1))) q h,
      H.witness=sampleWitnesses A hc hroom hd ω := by
  classical
  let D := sampleGraph A hc hroom hd G hclique ω
  let W := sampleWitnesses A hc hroom hd ω
  have hrec : ¬D.BadRecognition32 := not_bad_of_not_mem hc hroom A hd G hclique ω 1 (good 1)
  have hdiff : ¬D.BadDiffuse200 := not_bad_of_not_mem hc hroom A hd G hclique ω 2 (good 2)
  have hcov : ¬badCoverage hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 3 (good 3)
  have hmiss : ¬badMissing hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 4 (good 4)
  let H : D.Conditions (3^(d-1)) (9*(3^(d-1))) q h := {
    specialCard:=A.special_card,binCount:=by simp [BinName,Fintype.card_prod],
    markedCard:=by change A.globalMarks.card≤h; rw [A.global_marks_card]; exact hM,
    largeParameters:=hparam,witness:=W,witnessCard:=sample_witness_card A hc hroom hd ω,
    witnessSubset:=sample_witness_subset A hc hroom hd G hclique ω,
    witnessSpecial:=fun π b _ _ hv hw => sample_witness_adjacent A hc hroom hd G hclique ω π b hv hw,
    crossBinIntersection:=fun π ρ b c hne=>D.no_bad_cross_bin hrec hne b c,
    recognize:=fun S hs hl=>D.recognize_from_no_bad hrec hdiff S hs hl,
    coverage:=by intro I hi hu; by_contra hn; exact hcov ⟨I,hi,hu,fun π=>le_of_not_gt (fun he=>hn ⟨π,he⟩)⟩,
    missing:=by intro π U I h₁ h₂ h₃ h₄; by_contra hn; exact hmiss ⟨π,U,I,h₁,h₂,h₃,h₄,le_of_not_gt hn⟩ }
  exact ⟨H,rfl⟩

theorem sample_with_all_conditions (hd4 : 4≤d) (hp : 2≤(3^(d-1))) (hmin : 1≤h) (hpos : h<(3^(d-1)))
    (hM : M.card≤h) (hparam : 2*h≤10*(3^(d-1)) ∧ 200+h<q)
    (small : ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤Fintype.card (PhaseSamples A)) :
    ∃ ω : PhaseSamples A,∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*(3^(d-1))) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  classical
  let _ : Nonempty (PhaseSamples A) := phase_samples_nonempty A
  obtain ⟨ω,good⟩ := FiniteAvoidance.five_small_bad_sets (badSets hc hroom A hd G hclique) small
  obtain ⟨H,hW⟩ := sample_conditions_exact_witness hc hroom A hd G hclique ω hM hparam good
  have htype : ¬badType hc hroom A hd ω := not_bad_of_not_mem hc hroom A hd G hclique ω 0 (good 0)
  refine ⟨ω,H,⟨{blockType:=ω.2.2,witnessesBoth:=?_,eachVertexSpecial:=?_,specialAtLeastTwo:=hp}⟩,?_⟩
  · intro π b i
    rw [hW]
    change 2 ≤ ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x = i)).card
    by_contra hn
    exact htype ⟨π,b,i,by omega⟩
  · intro v
    obtain ⟨π,_,_,hv,_⟩ := A.special_twice hd4 v
    exact ⟨π,hv⟩
  · exact ⟨A.toSeparators G hclique
      (packedBijections A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω))
      hd4 hmin hpos H⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.PhaseTypeExposure
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure DoubleCritical.FiniteAvoidance
open scoped BigOperators

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)


noncomputable def typeWitnessEmbedding (σ : GroupSamples E m d) (i : ((Phases (Block E m) d)×(BinName (3^(d-1))))) :
    Fin q ↪ Block E m :=
  ⟨witnessBlock hc hroom σ i.1 i.2, witness_block_injective hc hroom σ i.1 i.2⟩

theorem sample_witness_type_count (ω : PhaseSamples A) (π : (Phases (Block E m) d)) (n : (BinName (3^(d-1)))) (i : Bool) :
    ((sampleWitnesses A hc hroom hd ω π n).filter (fun x => sampleType A ω x=i)).card =
      ((Finset.univ : Finset (Fin q)).filter (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j)=i)).card := by
  classical
  unfold sampleWitnesses witnessList
  rw [Finset.filter_image,Finset.card_image_of_injective _ (fun j k he =>
    witness_vertex_injective_block hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n (congrArg Prod.fst he))]
  rfl

noncomputable def typeBadFiber (σ : GroupSamples E m d) : Finset (TypeSamples E m) := by
  classical
  exact (Finset.univ : Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))).biUnion (fun i => badWitnessTypes (typeWitnessEmbedding hc hroom σ i))

theorem actual_bad_type_mem (ω : PhaseSamples A)
    (hb : badType hc hroom A hd ω) : ω.2.2 ∈ typeBadFiber hc hroom ω.1 := by
  classical
  obtain ⟨π,n,i,hi⟩ := hb
  rw [sample_witness_type_count hc hroom A hd ω π n i] at hi
  unfold typeBadFiber
  refine Finset.mem_biUnion.mpr ⟨(π,n),Finset.mem_univ _,?_⟩
  simp only [badWitnessTypes,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨!i,?_⟩
  change ((Finset.univ : Finset (Fin q)).filter
    (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j) ≠ !i)).card≤1
  have hs : (Finset.univ : Finset (Fin q)).filter
        (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j) ≠ !i) =
      Finset.univ.filter (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j)=i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases i <;> cases (ω.2.2 (witnessBlock hc hroom ω.1 π n j)) <;> decide
  rw [hs]
  exact hi

theorem actual_type_fiber_count (σ : GroupSamples E m d) :
    (typeBadFiber hc hroom σ).card * 2^q ≤
      Fintype.card (TypeSamples E m) * (Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1)))) * (2*(q+1))) := by
  classical
  have h := witness_type_union (typeWitnessEmbedding hc hroom σ)
  simpa [typeBadFiber,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem actual_bad_type_count :
    (badSets hc hroom A hd G hclique 0).card * 2^q ≤
      Fintype.card (PhaseSamples A) * (Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1)))) * (2*(q+1))) := by
  classical
  let historyEmbed : (GroupSamples E m d × LocalSamples A) → PhaseSamples A :=
    fun z => (z.1,z.2,fun _ => false)
  have historyEmbed_injective : Function.Injective historyEmbed := by
    intro z w he
    exact Prod.ext (congrArg (fun v : PhaseSamples A => v.1) he)
      (congrArg (fun v : PhaseSamples A => v.2.1) he)
  let historyF : Fintype (GroupSamples E m d × LocalSamples A) :=
    @Fintype.ofInjective _ _ (phaseSamplesFintype A) historyEmbed historyEmbed_injective
  let histories : Finset (GroupSamples E m d × LocalSamples A) := Finset.univ
  let next : (GroupSamples E m d × LocalSamples A) → Finset (TypeSamples E m) :=
    fun z => typeBadFiber hc hroom z.1
  let X := extendHistories histories next
  let reassemble : ((GroupSamples E m d × LocalSamples A) × (TypeSamples E m)) → PhaseSamples A :=
    fun z => (z.1.1,z.1.2,z.2)
  have hsub : badSets hc hroom A hd G hclique 0 ⊆ X.image reassemble := by
    intro ω hω
    have hb : badType hc hroom A hd ω := by
      change ω ∈ Finset.univ.filter (badEvent hc hroom A hd G hclique 0) at hω
      simpa [badEvent] using (Finset.mem_filter.mp hω).2
    refine Finset.mem_image.mpr ⟨((ω.1,ω.2.1),ω.2.2),?_,?_⟩
    · change ((ω.1,ω.2.1),ω.2.2) ∈ histories.biUnion
          (fun z => (next z).image (fun a => (z,a)))
      apply Finset.mem_biUnion.mpr
      refine ⟨(ω.1,ω.2.1),?_,?_⟩
      · simp only [histories,Finset.mem_univ]
      · exact Finset.mem_image.mpr ⟨ω.2.2,actual_bad_type_mem hc hroom A hd ω hb,rfl⟩
    · rfl
  have hcount := extend_history_count histories next (2^q)
    (Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1))))*(2*(q+1))) (fun a _ => actual_type_fiber_count hc hroom a.1)
  calc
    _ ≤ (X.image reassemble).card * 2^q := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ X.card * 2^q := Nat.mul_le_mul_right _ Finset.card_image_le
    _ ≤ histories.card * Fintype.card (TypeSamples E m) * (Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1))))*(2*(q+1))) := hcount
    _ = _ := by
      have hhist : histories.card = @Fintype.card (GroupSamples E m d × LocalSamples A) historyF :=
        Finset.card_univ
      let typeF : Fintype (TypeSamples E m) := inferInstance
      let productF : Fintype ((GroupSamples E m d × LocalSamples A) × (TypeSamples E m)) :=
        @instFintypeProd _ _ historyF typeF
      have hprod : histories.card * Fintype.card (TypeSamples E m) = Fintype.card (PhaseSamples A) := by
        rw [hhist]
        calc
          _ = @Fintype.card ((GroupSamples E m d × LocalSamples A) × (TypeSamples E m)) productF :=
            (card_prod_explicit_instances historyF typeF productF).symm
          _ = _ := @Fintype.card_congr _ _ productF _
            (Equiv.prodAssoc (GroupSamples E m d) (LocalSamples A) (TypeSamples E m))
      exact congrArg (fun n : ℕ => n * (Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1)))) * (2*(q+1)))) hprod

theorem actual_bad_type_small
    (hnum : 16*(Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1))))*(2*(q+1)))≤2^q) :
    16*(badSets hc hroom A hd G hclique 0).card≤Fintype.card (PhaseSamples A) := by
  apply Nat.le_of_mul_le_mul_right (c := 2^q) _ (Nat.pow_pos_iff.mpr (Or.inl (by decide)))
  calc
    _ = 16*((badSets hc hroom A hd G hclique 0).card*2^q) := by rw [Nat.mul_assoc]
    _ ≤ 16*(Fintype.card (PhaseSamples A)*(Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1))))*(2*(q+1)))) :=
      Nat.mul_le_mul_left _ (actual_bad_type_count hc hroom A hd G hclique)
    _ = Fintype.card (PhaseSamples A)*(16*(Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1))))*(2*(q+1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hnum

omit [Field E] [DecidableEq E] in

theorem type_list_count :
    Fintype.card ((Phases (Block E m) d)×(BinName (3^(d-1)))) = (Fintype.card (Block E m)*(6*d+3))*(9*3^(d-1)) := by
  rw [Fintype.card_prod,SpecialSetCertificate.global_phase_count]
  simp [BinName,Fintype.card_prod]

theorem actual_bad_type_small96
    (hd96 : d=96) (hq96 : q=ExplicitConstants.q96)
    (hm96 : Fintype.card (Block E m)=ExplicitConstants.m96) :
    16*(badSets hc hroom A hd G hclique 0).card≤Fintype.card (PhaseSamples A) := by
  apply actual_bad_type_small hc hroom A hd G hclique
  rw [type_list_count (E:=E) (m:=m) (d:=d),hm96,hd96,hq96]
  have h9 := le_of_lt ExplicitConstants.appendixA_bound9_num
  simpa [ExplicitConstants.P96,ExplicitConstants.f96,ExplicitConstants.s96,
    ExplicitConstants.p96,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm] using h9

end DoubleCritical.SpecialForms
end

