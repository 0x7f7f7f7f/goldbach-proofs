import YesMetaZFC.SetTheory.Replacement
import YesMetaZFC.SetTheory.Kuratowski

namespace Reinhardt.SetTheory.NBG.Henkin
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project

universe u
variable {M : Structure.{u}} {m n : Nat}

abbrev TuplePred (M : Structure.{u}) (n : Nat) := (Fin n → M.Domain) → Prop

def unary (P : M.Domain → Prop) : TuplePred M 1 := fun t => P (t 0)

def binary (R : M.Domain → M.Domain → Prop) : TuplePred M 2 := fun t => R (t 0) (t 1)

def Definable (P : TuplePred M n) : Prop :=
  ∃ (k : Nat) (a : Fin k → M.Domain),
    ∀ {d : Nat} (v : Fin n → Fin d) (s : Fin k → Fin d),
      ∃ φ : Formula 1 d, φ.FreeClosed ∧
        ∀ ρ : Env M d, (∀ i, ρ.bound (s i) = a i) →
          (Formula.satisfies ρ φ ↔ P (ρ.bound ∘ v))

namespace Definable

variable {P Q : TuplePred M n}

theorem reindex (h : Definable P) (f : Fin n → Fin m) :
    Definable (fun t => P (t ∘ f)) := by
  obtain ⟨k, a, h⟩ := h
  exact ⟨k, a, fun v s => h (v ∘ f) s⟩

theorem mem (i j : Fin n) : Definable (M := M) (fun t => M.mem (t i) (t j)) :=
  ⟨0, Fin.elim0, fun v _ =>
    ⟨.mem (.bound (v i)) (.bound (v j)), ⟨rfl, rfl⟩, fun ρ _ =>
      Formula.satisfies_mem_iff ρ _ _⟩⟩

theorem eqParam (he : Extensional M) (i : Fin n) (a : M.Domain) :
    Definable (M := M) (fun t => t i = a) := by
  refine ⟨1, fun _ => a, fun v s =>
    ⟨Formula.extensionalEq (.bound (v i)) (.bound (s 0)), ?_, ?_⟩⟩
  · exact (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩
  · intro ρ h
    rw [Formula.satisfies_extensionalEq_iff_eq he, Term.eval_bound, Term.eval_bound, h 0]
    rfl

theorem memParam (i : Fin n) (a : M.Domain) :
    Definable (M := M) (fun t => M.mem (t i) a) := by
  refine ⟨1, fun _ => a, fun v s =>
    ⟨.mem (.bound (v i)) (.bound (s 0)), ⟨rfl,rfl⟩, ?_⟩⟩
  intro ρ h
  rw [Formula.satisfies_mem_iff, Term.eval_bound, Term.eval_bound, h 0]
  rfl

theorem kpair (he : Extensional M) (p i j : Fin n) :
    Definable (M := M) (fun t => KPair_d M (t p) (t i) (t j)) := by
  refine ⟨0, Fin.elim0, fun v _ =>
    ⟨kpair_m (.bound (v p)) (.bound (v i)) (.bound (v j)), ?_, ?_⟩⟩
  · exact kpair_m_freeClosed _ _ _ rfl rfl rfl
  · intro ρ _
    exact kpair_sat_l M he ρ _ _ _

theorem neg (h : Definable P) : Definable (fun t => ¬ P t) := by
  obtain ⟨k, a, h⟩ := h
  refine ⟨k, a, ?_⟩
  intro d v s
  obtain ⟨φ, c, uφ⟩ := h v s
  exact ⟨.neg φ, c, fun ρ hs => (Formula.satisfies_neg_iff ρ φ).trans (not_congr (uφ ρ hs))⟩

private theorem connective (op : Prop → Prop → Prop)
    (mk : ∀ {d}, Formula 1 d → Formula 1 d → Formula 1 d)
    (hc : ∀ {d} (φ ψ : Formula 1 d), φ.FreeClosed → ψ.FreeClosed → (mk φ ψ).FreeClosed)
    (hs : ∀ {d} (ρ : Env M d) (φ ψ : Formula 1 d), Formula.satisfies ρ (mk φ ψ) ↔
      op (Formula.satisfies ρ φ) (Formula.satisfies ρ ψ))
    (hp : Definable P) (hq : Definable Q) : Definable (fun t => op (P t) (Q t)) := by
  obtain ⟨k, a, hp⟩ := hp
  obtain ⟨l, b, hq⟩ := hq
  let ab : Fin (k+l) → M.Domain := Fin.addCases (motive := fun _ => M.Domain) a b
  refine ⟨k+l, ab, ?_⟩
  intro d v s
  obtain ⟨φ, c, hφ⟩ := hp v (fun i => s (Fin.castAdd l i))
  obtain ⟨ψ, c', hψ⟩ := hq v (fun i => s (Fin.natAdd k i))
  refine ⟨mk φ ψ, hc φ ψ c c', ?_⟩
  intro ρ h
  have ha (i : Fin k) : ρ.bound (s (Fin.castAdd l i)) = a i :=
    (h _).trans (Fin.addCases_left (motive := fun _ => M.Domain) (left := a) (right := b) i)
  have hb (i : Fin l) : ρ.bound (s (Fin.natAdd k i)) = b i :=
    (h _).trans (Fin.addCases_right (motive := fun _ => M.Domain) (left := a) (right := b) i)
  rw [hs, hφ ρ ha, hψ ρ hb]

theorem conj (hp : Definable P) (hq : Definable Q) : Definable (fun t => P t ∧ Q t) :=
  connective And (fun p q => .conj p q) (fun _ _ h k => ⟨h,k⟩)
    Formula.satisfies_conj_iff hp hq

theorem disj (hp : Definable P) (hq : Definable Q) : Definable (fun t => P t ∨ Q t) :=
  connective Or (fun p q => .disj p q) (fun _ _ h k => ⟨h,k⟩)
    Formula.satisfies_disj_iff hp hq

theorem imp (hp : Definable P) (hq : Definable Q) : Definable (fun t => P t → Q t) :=
  connective (fun p q => p → q) (fun p q => .imp p q) (fun _ _ h k => ⟨h,k⟩)
    Formula.satisfies_imp_iff hp hq

theorem iff (hp : Definable P) (hq : Definable Q) : Definable (fun t => P t ↔ Q t) :=
  connective Iff (fun p q => .iff p q) (fun _ _ h k => ⟨h,k⟩)
    Formula.satisfies_iff_iff hp hq

private theorem underBinder {R : TuplePred M (n+1)}
    (h : Definable R) :
    ∃ (k : Nat) (a : Fin k → M.Domain),
      ∀ {d : Nat} (v : Fin n → Fin d) (s : Fin k → Fin d),
        ∃ φ : Formula 1 (d+1), φ.FreeClosed ∧
          ∀ ρ : Env M d, (∀ i, ρ.bound (s i) = a i) → ∀ x,
            (Formula.satisfies (ρ.push x) φ ↔ R (fin_cases x (ρ.bound ∘ v))) := by
  obtain ⟨k, a, h⟩ := h
  refine ⟨k, a, ?_⟩
  intro d v s
  obtain ⟨φ, c, hφ⟩ := h (BoundEmbedding.lift v) (fun i => (s i).succ)
  refine ⟨φ,c,fun ρ hs x => ?_⟩
  have h' := hφ (ρ.push x) (fun i => hs i)
  have he : (ρ.push x).bound ∘ BoundEmbedding.lift v = fin_cases x (ρ.bound ∘ v) :=
    congrArg Env.bound (Env.reindex_push_lift ρ x v)
  exact h'.trans (iff_of_eq (congrArg R he))

theorem ex {R : TuplePred M (n+1)} (h : Definable R) :
    Definable (fun t => ∃ x, R (fin_cases x t)) := by
  obtain ⟨k, a, h⟩ := underBinder h
  refine ⟨k, a, ?_⟩
  intro d v s
  obtain ⟨φ, c, hφ⟩ := h v s
  exact ⟨.existsE φ, c, fun ρ hs =>
    (Formula.satisfies_exists_iff ρ φ).trans (exists_congr (hφ ρ hs))⟩

theorem all {R : TuplePred M (n+1)} (h : Definable R) :
    Definable (fun t => ∀ x, R (fin_cases x t)) := by
  obtain ⟨k, a, h⟩ := underBinder h
  refine ⟨k, a, ?_⟩
  intro d v s
  obtain ⟨φ, c, hφ⟩ := h v s
  exact ⟨.forallE φ, c, fun ρ hs =>
    (Formula.satisfies_forall_iff ρ φ).trans ⟨fun h x => (hφ ρ hs x).mp (h x), fun h x => (hφ ρ hs x).mpr (h x)⟩⟩

theorem separate {P : M.Domain → Prop} (z : M.Models ZF)
    (h : Definable (unary P)) (A : M.Domain) :
    ∃ S, ∀ x, M.mem x S ↔ M.mem x A ∧ P x := by
  obtain ⟨k, a, h⟩ := h
  obtain ⟨φ, c, e⟩ := h (d := k+1) (fun _ => 0) Fin.succ
  let code : UnarySchema k := ⟨Definitional.ClosedFormula.of_open φ c⟩
  let ρ : Env M k := ⟨a, fun _ => A⟩
  obtain ⟨S, hS⟩ := ZF.separation_exists_d z code ρ A
  refine ⟨S, fun x => ?_⟩
  rw [hS, UnarySchema.denote_iff]
  simp only [code, Definitional.ClosedFormula.erase_of_open]
  exact and_congr_right fun _ => e (ρ.push x) (fun _ => rfl)

theorem collect {R : M.Domain → M.Domain → Prop} (z : M.Models ZF)
    (h : Definable (binary R)) (A : M.Domain)
    (ht : ∀ x, M.mem x A → ∃ y, R x y) :
    ∃ B, ∀ x, M.mem x A → ∃ y, M.mem y B ∧ R x y := by
  obtain ⟨k, a, h⟩ := h
  let v : Fin 2 → Fin (k+2) := fin_cases 1 (fun _ => 0)
  obtain ⟨φ, c, e⟩ := h v (fun i => i.succ.succ)
  let code : BinarySchema k := ⟨Definitional.ClosedFormula.of_open φ c⟩
  let ρ : Env M k := ⟨a, fun _ => A⟩
  have he (x y : M.Domain) : code.denote ρ x y ↔ R x y := by
    rw [BinarySchema.denote_iff]
    simp only [code, Definitional.ClosedFormula.erase_of_open]
    exact e ((ρ.push x).push y) (fun _ => rfl)
  obtain ⟨B, hB⟩ := ZF.collection_exists_d z code ρ A (by
    intro x hx
    obtain ⟨y, hy⟩ := ht x hx
    exact ⟨y, (he x y).mpr hy⟩)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hB x hx
  exact ⟨y, hy, (he x y).mp hxy⟩

end Definable

end Reinhardt.SetTheory.NBG.Henkin

namespace Reinhardt.SetTheory.NBG
open YesMetaZFC.SetTheory Henkin

universe u
variable {M : Structure.{u}}

structure ClassPart (M : Structure.{u}) where
  has : ∀ {n : Nat}, TuplePred M n → Prop
  ofDef : ∀ {n} {P : TuplePred M n}, Definable P → has P
  reindex : ∀ {m n} {P : TuplePred M n}, has P → ∀ f : Fin n → Fin m, has (fun t => P (t ∘ f))
  neg : ∀ {n} {P : TuplePred M n}, has P → has (fun t => ¬ P t)
  conj : ∀ {n} {P Q : TuplePred M n}, has P → has Q → has (fun t => P t ∧ Q t)
  disj : ∀ {n} {P Q : TuplePred M n}, has P → has Q → has (fun t => P t ∨ Q t)
  imp : ∀ {n} {P Q : TuplePred M n}, has P → has Q → has (fun t => P t → Q t)
  iff : ∀ {n} {P Q : TuplePred M n}, has P → has Q → has (fun t => P t ↔ Q t)
  ex : ∀ {n} {P : TuplePred M (n+1)}, has P → has (fun t => ∃ x, P (fin_cases x t))
  all : ∀ {n} {P : TuplePred M (n+1)}, has P → has (fun t => ∀ x, P (fin_cases x t))

namespace ClassPart

def definable (M : Structure.{u}) : ClassPart M where
  has := Definable
  ofDef h := h
  reindex h f := h.reindex f
  neg h := h.neg
  conj h k := h.conj k
  disj h k := h.disj k
  imp h k := h.imp k
  iff h k := h.iff k
  ex h := h.ex
  all h := h.all

variable (X : ClassPart M) {n : Nat}

def Contains (P : M.Domain → Prop) : Prop := X.has (unary P)

def Relates (R : M.Domain → M.Domain → Prop) : Prop := X.has (binary R)

theorem congr {P Q : TuplePred M n} (hp : X.has P) (he : ∀ t, P t ↔ Q t) : X.has Q :=
  (funext fun t => propext (he t) : P = Q) ▸ hp

theorem unaryAt {P : M.Domain → Prop} (h : X.Contains P) (i : Fin n) :
    X.has (fun t => P (t i)) :=
  X.reindex (P := unary P) h (fun _ => i)

theorem binaryAt {R : M.Domain → M.Domain → Prop} (h : X.Relates R) (i j : Fin n) :
    X.has (fun t => R (t i) (t j)) :=
  X.reindex (P := binary R) h (fin_cases i (fun _ => j))

theorem set (a : M.Domain) : X.Contains (fun x => M.mem x a) :=
  X.ofDef (Definable.memParam (0 : Fin 1) a)

theorem imagePredicate {R : M.Domain → M.Domain → Prop} (h : X.Relates R) (a : M.Domain) :
    X.Contains (fun y => ∃ x, M.mem x a ∧ R x y) := by
  apply X.congr (X.ex (n := 1) (X.conj (X.unaryAt (X.set a) 0) (X.binaryAt h 0 1)))
  intro t
  rfl

end ClassPart

end Reinhardt.SetTheory.NBG
