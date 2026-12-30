import YesMetaZFC.Model.SetTheory.CountableSyntax
import YesMetaZFC.Model.SetTheory.Reflection.RankSatisfaction
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangSatTheoryTransport
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangNamedQueryColour

/-
Lemma 4.31, S1: the first expanded-Chang atom family.

The common language of the Chang levels has, besides membership, one unary
predicate for each level.  We represent that predicate by the actual internal
level family `levels`: `P_index(x)` says that the row `levels(index)` is a set
in the supplied codomain bound and contains `x`.  The translation below is
therefore pure membership with extra predicate data; it does not add a new
primitive to `Satisfies_d`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Logic Logic.FirstOrder Automation.SyntaxNatCoding
  FirstOrder.Completeness.Henkin

universe u
variable {M : Structure.{u}}

/-- A finite fragment of the expanded Chang language.  Variable zero is the
newest variable.  `level index x` is the `index`-th Chang-level predicate. -/
inductive Jrw_chang_formula : Nat → Type
  | mem {n : Nat} (i j : Fin n) : Jrw_chang_formula n
  | level {n : Nat} (index x : Fin n) : Jrw_chang_formula n
  | conj {n : Nat} (φ ψ : Jrw_chang_formula n) : Jrw_chang_formula n
  | imply {n : Nat} (φ ψ : Jrw_chang_formula n) : Jrw_chang_formula n
  | existsMem {n : Nat} (set : Fin n) (φ : Jrw_chang_formula (n + 1)) :
      Jrw_chang_formula n
  | existsE {n : Nat} (φ : Jrw_chang_formula (n + 1)) : Jrw_chang_formula n

/-- Countable input coding.  Tags are external natural numbers; the objects
to which the translated formulas are applied remain actual internal sets. -/
noncomputable def jrw_chang_formula_encode {n : Nat} : Jrw_chang_formula n → Nat
  | .mem i j => NatPairing.pair 0 (NatPairing.pair i.val j.val)
  | .level i j => NatPairing.pair 1 (NatPairing.pair i.val j.val)
  | .conj φ ψ => NatPairing.pair 2
      (NatPairing.pair (jrw_chang_formula_encode φ) (jrw_chang_formula_encode ψ))
  | .imply φ ψ => NatPairing.pair 3
      (NatPairing.pair (jrw_chang_formula_encode φ) (jrw_chang_formula_encode ψ))
  | .existsMem i φ => NatPairing.pair 4
      (NatPairing.pair i.val (jrw_chang_formula_encode φ))
  | .existsE φ => NatPairing.pair 5 (jrw_chang_formula_encode φ)

theoremₛ jrw_chang_formula_encode_injective {n : Nat} :
    Function.Injective (jrw_chang_formula_encode (n := n)) := by
  intro φ
  induction φ with
  | mem i j =>
      intro ψ h
      cases ψ with
      | mem i' j' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have hc := NatPairing.pair_eq_pair_iff.mp h'.2
          have hi : i = i' := Fin.ext hc.1
          have hj : j = j' := Fin.ext hc.2
          subst i'
          subst j'
          rfl
      | level i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | conj φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | imply φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsMem i' φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsE φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
  | level i j =>
      intro ψ h
      cases ψ with
      | mem i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | level i' j' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have hc := NatPairing.pair_eq_pair_iff.mp h'.2
          have hi : i = i' := Fin.ext hc.1
          have hj : j = j' := Fin.ext hc.2
          subst i'
          subst j'
          rfl
      | conj φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | imply φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsMem i' φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsE φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
  | conj φ ψ ihφ ihψ =>
      intro ψ' h
      cases ψ' with
      | mem i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | level i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | conj φ' ψ' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have hc := NatPairing.pair_eq_pair_iff.mp h'.2
          have eφ : φ = φ' := ihφ hc.1
          have eψ : ψ = ψ' := ihψ hc.2
          subst φ'
          subst ψ'
          rfl
      | imply φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsMem i' φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsE φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
  | imply φ ψ ihφ ihψ =>
      intro ψ' h
      cases ψ' with
      | mem i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | level i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | conj φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | imply φ' ψ' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have hc := NatPairing.pair_eq_pair_iff.mp h'.2
          have eφ : φ = φ' := ihφ hc.1
          have eψ : ψ = ψ' := ihψ hc.2
          subst φ'
          subst ψ'
          rfl
      | existsMem i' φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsE φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
  | existsMem i φ ih =>
      intro ψ h
      cases ψ with
      | mem i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | level i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | conj φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | imply φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsMem i' φ' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have hc := NatPairing.pair_eq_pair_iff.mp h'.2
          have hi : i = i' := Fin.ext hc.1
          have eφ : φ = φ' := ih hc.2
          subst i'
          subst φ'
          rfl
      | existsE φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
  | existsE φ ih =>
      intro ψ h
      cases ψ with
      | mem i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | level i' j' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | conj φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | imply φ' ψ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsMem i' φ' => simp_all [jrw_chang_formula_encode, NatPairing.pair_eq_pair_iff]
      | existsE φ' =>
          have h' := NatPairing.pair_eq_pair_iff.mp h
          have eφ : φ = φ' := ih h'.2
          subst φ'
          rfl

noncomputable def jrw_chang_formula_coding (n : Nat) : NatCoding (Jrw_chang_formula n) where
  encode := jrw_chang_formula_encode
  injective := jrw_chang_formula_encode_injective

/-- Translate with arbitrary internal terms for the level family, its
codomain bound, and the free variables. -/
noncomputable def Jrw_chang_formula.translate {n N : Nat}
    (levels bound : Term N) (vars : Fin n → Term N) :
    Jrw_chang_formula n → Formula 1 N
  | .mem i j => .mem (vars i) (vars j)
  | .level index x => .existsMem bound
      (.conj (rd_entry0_m (vars index).weaken .newest levels.weaken)
        (.mem (vars x).weaken .newest))
  | .conj φ ψ => .conj
      (φ.translate levels bound vars) (ψ.translate levels bound vars)
  | .imply φ ψ => .imp
      (φ.translate levels bound vars) (ψ.translate levels bound vars)
  | .existsMem set φ => .existsMem (vars set)
      (φ.translate levels.weaken bound.weaken
        (Fin.cases .newest (fun i => (vars i).weaken) :
          Fin (n + 1) → Term (N + 1)))
  | .existsE φ => .existsE
      (φ.translate levels.weaken bound.weaken
        (Fin.cases .newest (fun i => (vars i).weaken) :
          Fin (n + 1) → Term (N + 1)))

/-- Direct semantics over actual internal sets.  The level family is a
function graph. -/
noncomputable def Jrw_chang_formula.denote {n : Nat}
    (levels bound : M.Domain) (σ : Fin n → M.Domain) :
    Jrw_chang_formula n → Prop
  | .mem i j => M.mem (σ i) (σ j)
  | .level index x => ∃ L, M.mem L bound ∧
      Rd_entry_d (σ index) L levels ∧ M.mem (σ x) L
  | .conj φ ψ => φ.denote levels bound σ ∧ ψ.denote levels bound σ
  | .imply φ ψ => φ.denote levels bound σ → ψ.denote levels bound σ
  | .existsMem set φ => ∃ y, M.mem y (σ set) ∧
      φ.denote levels bound (Fin.cases y σ)
  | .existsE φ => ∃ y, φ.denote levels bound (Fin.cases y σ)

private theoremₛ jrw_chang_translate_vars_push_l
    {n N : Nat} (vars : Fin n → Term N) (ρ : Env M N) (y : M.Domain) :
    (fun i => ((Fin.cases .newest (fun i => (vars i).weaken) :
        Fin (n + 1) → Term (N + 1)) i).eval (ρ.push y)) =
      Fin.cases y (fun i => (vars i).eval ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, Definitional.Term.eval_newest]
  · simp only [Fin.cases_succ, Definitional.Term.eval_weaken]

/-- The pure-membership translation has exactly the expanded-language
semantics. -/
theoremₛ jrw_chang_formula_translate_sat_l {n : Nat}
    (Z : M.Models ZF) (φ : Jrw_chang_formula n) :
    ∀ N (levels bound : Term N) (vars : Fin n → Term N) (ρ : Env M N),
      Formula.satisfies ρ (φ.translate levels bound vars) ↔
        φ.denote (levels.eval ρ) (bound.eval ρ) (fun i => (vars i).eval ρ) := by
  induction φ with
  | mem i j =>
      intro N levels bound vars ρ
      simp [Jrw_chang_formula.translate, Jrw_chang_formula.denote, Formula.satisfies_mem_iff]
  | level index x =>
      intro N levels bound vars ρ
      simp only [Jrw_chang_formula.translate, Jrw_chang_formula.denote,
        Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest, Definitional.Term.eval_weaken] <;> rfl
  | conj φ ψ ihφ ihψ =>
      intro N levels bound vars ρ
      simp only [Jrw_chang_formula.translate, Jrw_chang_formula.denote,
        Formula.satisfies_conj_iff, ihφ, ihψ]
  | imply φ ψ ihφ ihψ =>
      intro N levels bound vars ρ
      simp only [Jrw_chang_formula.translate, Jrw_chang_formula.denote,
        Formula.satisfies_imp_iff, ihφ, ihψ]
  | existsMem set φ ih =>
      intro N levels bound vars ρ
      simp only [Jrw_chang_formula.translate, Jrw_chang_formula.denote,
        Formula.satisfies_existsMem_iff]
      constructor
      · rintro ⟨y, hy, hφ⟩
        refine ⟨y, hy, ?_⟩
        have h := (ih (N + 1) levels.weaken bound.weaken
          (Fin.cases .newest (fun i => (vars i).weaken)) (ρ.push y)).mp hφ
        simpa only [jrw_chang_translate_vars_push_l,
          Definitional.Term.eval_weaken] using h
      · rintro ⟨y, hy, hφ⟩
        refine ⟨y, hy, ?_⟩
        apply (ih (N + 1) levels.weaken bound.weaken
          (Fin.cases .newest (fun i => (vars i).weaken)) (ρ.push y)).mpr
        simpa only [jrw_chang_translate_vars_push_l,
          Definitional.Term.eval_weaken] using hφ
  | existsE φ ih =>
      intro N levels bound vars ρ
      simp only [Jrw_chang_formula.translate, Jrw_chang_formula.denote,
        Formula.satisfies_exists_iff]
      constructor
      · rintro ⟨y, hφ⟩
        refine ⟨y, ?_⟩
        have h := (ih (N + 1) levels.weaken bound.weaken
          (Fin.cases .newest (fun i => (vars i).weaken)) (ρ.push y)).mp hφ
        simpa only [jrw_chang_translate_vars_push_l,
          Definitional.Term.eval_weaken] using h
      · rintro ⟨y, hφ⟩
        refine ⟨y, ?_⟩
        apply (ih (N + 1) levels.weaken bound.weaken
          (Fin.cases .newest (fun i => (vars i).weaken)) (ρ.push y)).mpr
        simpa only [jrw_chang_translate_vars_push_l,
          Definitional.Term.eval_weaken] using hφ

/-- The bounded fragment is Δ⁰ after translation.  Unbounded existential
blocks are intentionally not given this property. -/
def Jrw_chang_formula.IsBounded {n : Nat} : Jrw_chang_formula n → Prop
  | .mem _ _ => True
  | .level _ _ => True
  | .conj φ ψ => φ.IsBounded ∧ ψ.IsBounded
  | .imply φ ψ => φ.IsBounded ∧ ψ.IsBounded
  | .existsMem _ φ => φ.IsBounded
  | .existsE _ => False

theoremₛ jrw_chang_formula_translate_delta0_l {n : Nat}
    (φ : Jrw_chang_formula n) :
    φ.IsBounded → ∀ N (levels bound : Term N) (vars : Fin n → Term N),
      (φ.translate levels bound vars).IsDelta0 := by
  induction φ with
  | mem i j =>
      intro _ N levels bound vars
      exact .mem _ _
  | level index x =>
      intro _ N levels bound vars
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))
  | conj φ ψ ihφ ihψ =>
      intro h N levels bound vars
      exact .conj (ihφ h.1 N levels bound vars) (ihψ h.2 N levels bound vars)
  | imply φ ψ ihφ ihψ =>
      intro h N levels bound vars
      exact .imp (ihφ h.1 N levels bound vars) (ihψ h.2 N levels bound vars)
  | existsMem set φ ih =>
      intro h N levels bound vars
      exact .existsMem _ (ih h (N + 1) levels.weaken bound.weaken
        (Fin.cases .newest (fun i => (vars i).weaken)))
  | existsE φ ih =>
      intro h N levels bound vars
      exact h.elim

/-- The single terminal formula for the first non-membership atom family. -/
noncomputable def jrw_chang_level_atom_m {N : Nat}
    (levels bound index x : Term N) : Formula 1 N :=
  .existsMem bound
    (.conj (rd_entry0_m index.weaken .newest levels.weaken)
      (.mem x.weaken .newest))

theoremₛ jrw_chang_level_atom_as_translate_l {N : Nat}
    (levels bound index x : Term N) :
    jrw_chang_level_atom_m levels bound index x =
      Jrw_chang_formula.translate levels bound
        (Fin.cases index (fun _ => x) : Fin 2 → Term N) (.level 0 1) := rfl

/-- The named level query computed by the terminal formula. -/
noncomputable def Jrw_chang_level_query_d
    (levels bound index x : M.Domain) : Prop :=
  ∃ L, M.mem L bound ∧ Rd_entry_d index L levels ∧ M.mem x L

theoremₛ jrw_chang_level_atom_sat_l
    (Z : M.Models ZF) {N : Nat} (levels bound index x : Term N) (ρ : Env M N) :
    Formula.satisfies ρ (jrw_chang_level_atom_m levels bound index x) ↔
      Jrw_chang_level_query_d (levels.eval ρ) (bound.eval ρ)
        (index.eval ρ) (x.eval ρ) := by
  simp only [jrw_chang_level_atom_m, Jrw_chang_level_query_d,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken] <;> rfl

/-- The same atom packaged for the existing `UnarySchema` API. -/
noncomputable def jrw_chang_level_atom_schema : UnarySchema 3 :=
  { code := closedₛ[by
      simp -implicitDefEqProofs [jrw_chang_level_atom_m,
        rd_entry0_m,
        Definitional.Formula.FreeClosed]]
      (jrw_chang_level_atom_m (.bound 1) (.bound 2) (.bound 3) .newest) }

theoremₛ jrw_chang_level_atom_schema_sat_l
    (Z : M.Models ZF) (ρ : Env M 3) (x : M.Domain) :
    jrw_chang_level_atom_schema.denote ρ x ↔
      Jrw_chang_level_query_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) x := by
  simp only [jrw_chang_level_atom_schema, schema_eval, jrw_chang_level_atom_m,
    Jrw_chang_level_query_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
    Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

theoremₛ jrw_chang_level_atom_schema_delta0_l :
    Formula.IsDelta0 jrw_chang_level_atom_schema.code.erase := by
  simp only [jrw_chang_level_atom_schema, schema_read, jrw_chang_level_atom_m]
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))

/-- Exact internal-code obligation for the level atom.  The supplied term
`a` must be an actual `Satisfies_d` formula code, and `x` is its actual internal
assignment graph. -/
noncomputable def Jrw_chang_level_atom_internal_code_d
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω c a zero x L : M.Domain) : Prop :=
  ∀ v, Rd_entry_d zero v x → (Satisfies_d I ω c a x ↔ M.mem v L)

section NamedQuery

variable (Z : M.Models ZF)

/-- The existing named satisfaction query computes the translated level atom
as soon as its actual internal formula code has the displayed denotation. -/
theoremₛ jrw_chang_level_atom_named_query_l
    {ω c U z a f zero index L x Ω C bound levels : M.Domain}
    (hf : Fn0_d ω ω f) (hz : Fn0_d ω U z) (hx : Fn0_d ω U x)
    (hcomp : Cp0_d ω ω U f z x) (hzero : M.mem zero ω)
    (hLevels : Fn0_d Ω C levels) (hLbound : M.mem L bound)
    (hrow : Rd_entry_d index L levels)
    (hcode : Jrw_chang_level_atom_internal_code_d (kp_pair_l (ZF.modelsKP Z)) ω c a zero x L) :
    Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP Z)) ω c U z a f ↔
      ∃ v L', Rd_entry_d zero v x ∧ M.mem L' bound ∧
        Rd_entry_d index L' levels ∧ M.mem v L' := by
  rw [jrw_chang_named_query_eval_l Z hf hz hx hcomp]
  constructor
  · intro hsat
    obtain_dep ⟨v, _hvU, hv⟩ := hx.2.1 zero hzero
    exact ⟨v, L, hv, hLbound, hrow, (hcode v hv).mp hsat⟩
  · rintro ⟨v, L', hv, hL', hrow', hvL'⟩
    have hEq : L' = L :=
      (fn0_function_l (ZF.modelsKP Z) hLevels).1.2 index L' L hrow' hrow
    subst L'
    exact (hcode v hv).mpr hvL'

end NamedQuery

/-- Actual proof consumer: source separation forms the internal set on which
the named level query is true. -/
theoremₛ jrw_chang_level_atom_separate_l
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω source X Src levels bound index D : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d I source X Src) (theory : Sc_theory_d I ω X Src)
    (hLevels : M.mem levels X) (hBound : M.mem bound X)
    (hIndex : M.mem index X) (hD : M.mem D X) :
    ∃ A, M.mem A X ∧ ∀ x, M.mem x A ↔ M.mem x D ∧
      Jrw_chang_level_query_d levels bound index x := by
  let ρ : Env M 3 :=
    ⟨Fin.cases levels (Fin.cases bound (fun _ => index)), fun _ => D⟩
  have hρ : ∀ i, M.mem (ρ.bound i) X := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change M.mem levels X
      exact hLevels
    · refine Fin.cases ?_ (fun _ => ?_) j
      · change M.mem bound X
        exact hBound
      · change M.mem index X
        exact hIndex
  obtain_dep ⟨A, hA, spec⟩ := sc_separate_source_l I hZF hω hX hm theory
    jrw_chang_level_atom_schema jrw_chang_level_atom_schema_delta0_l ρ hρ hD
  refine ⟨A, hA, fun x => (spec x).trans ?_⟩
  exact and_congr_right fun _ =>
    jrw_chang_level_atom_schema_sat_l hZF ρ x

/-- The existing terminal bridge for arbitrary internal `Satisfies_d` data.
This is the precise representation theorem used when a formula code, rather
than a level atom, is the query input. -/
theoremₛ jrw_chang_satisfaction_terminal_l
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {d : Nat} (ρ : Env M d)
    (Y ω X R F n r f : Term d)
    {ν μ c a} (hω : M.IsOmega (ω.eval ρ)) (hV : V_d I ν (X.eval ρ))
    (hW : V_d I μ (Y.eval ρ)) (hs : M.SuccessorOf μ ν)
    (hων : M.MemberSubset (ω.eval ρ) ν)
    (hc : Smdl_d (fp_interpretation_l (ZF.models_kpi_l hZF)) c (X.eval ρ) (R.eval ρ))
    (ha : Sformula_d (fp_interpretation_l (ZF.models_kpi_l hZF)) (ω.eval ρ) a
      (n.eval ρ) (F.eval ρ) (r.eval ρ))
    (hf : M.IsSetFunctionFromTo (fp_interpretation_l (ZF.models_kpi_l hZF))
      (f.eval ρ) (ω.eval ρ) (X.eval ρ)) :
    Formula.satisfies ρ (ft_local_m Y ω X R F n r f) ↔
      Satisfies_d (fp_interpretation_l (ZF.models_kpi_l hZF)) (ω.eval ρ) c a
        (f.eval ρ) := by
  exact ft_rank_satisfaction_l I hZF ρ Y ω X R F n r f hω hV hW hs hων hc ha hf

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
