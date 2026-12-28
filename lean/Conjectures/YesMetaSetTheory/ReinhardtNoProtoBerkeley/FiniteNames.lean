import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Axioms
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Single

namespace Bk.Audit

variable {α β V : Type}

def names : {α : Type} → Formula α → List α
  | _, .eq i j => [i, j]
  | _, .mem i j => [i, j]
  | _, .neg a => names a
  | _, .and a b => names a ++ names b
  | _, .all a => (names a).filterMap id

theorem compress (xs : List α) (v : α → V) (P : V → Prop)
    (hv : ∀ i, P (v i)) (d : V) (hd : P d) :
    ∃ (n : Nat) (r : α → Fin n) (w : Fin n → V),
      (∀ i, i ∈ xs → w (r i) = v i) ∧ (∀ i, P (w i)) := by
  classical
  let r := fun i =>
    if h : xs.idxOf i < xs.length then (Fin.mk (xs.idxOf i) h).succ
    else (0 : Fin (xs.length + 1))
  let w := Fin.cases (motive := fun _ : Fin (xs.length + 1) => V)
    d (fun i => v (xs.get i))
  refine ⟨_, r, w, ?_, ?_⟩
  · intro i hi
    have h := List.idxOf_lt_length_iff.mpr hi
    rw [show r i = (Fin.mk (xs.idxOf i) h).succ by unfold r; rw [dite_eq_left h]]
    change v xs[xs.idxOf i] = v i
    rw [List.getElem_idxOf h]
  · intro i
    refine Fin.cases (motive := fun i => P (w i)) hd ?_ i
    exact fun i => hv _

theorem holds_ren_names [Membership V V] (φ : Formula α)
    {v : α → V} {w : β → V} (f : α → β)
    (e : ∀ i, i ∈ names φ → w (f i) = v i) :
    (φ.ren f).holds w ↔ φ.holds v := by
  induction φ generalizing β with
  | eq i j => simp only [Formula.ren, Formula.holds, e i (by simp [names]), e j (by simp [names])]
  | mem i j => simp only [Formula.ren, Formula.holds, e i (by simp [names]), e j (by simp [names])]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik =>
    exact and_congr (ih _ (fun i h => e i (List.mem_append.mpr (.inl h))))
      (ik _ (fun i h => e i (List.mem_append.mpr (.inr h))))
  | all φ ih =>
    simp only [Formula.ren, Formula.holds]
    apply forall_congr'
    intro x
    apply ih
    intro i hi
    cases i with
    | none => rfl
    | some i => exact e i (List.mem_filterMap.mpr ⟨some i, hi, rfl⟩)

def FinZF (V : Type) [Membership V V] : Prop :=
  ∀ (n : Nat) (φ : Formula (Fin n)), ZFAxiom φ → ∀ v : Fin n → V, φ.holds v

theorem finite_iff_ZF [Membership V V] :
    FinZF V ↔ ModelsZFAxioms V := by
  refine ⟨?_, fun z _ φ h v => z φ h v⟩
  intro z α φ h v
  obtain ⟨d, _⟩ := (ZFFormula.holds_empty (Fin.elim0 : Fin 0 → V)).mp
    (z 0 _ .empty Fin.elim0)
  obtain ⟨n,r,w,e,_⟩ := compress (names φ) v (fun _ => True)
    (fun _ => trivial) d trivial
  exact (holds_ren_names φ r e).mp (z n _ (h.ren r) w)

variable [ZF V] {M j d : V}

theorem sat_ren_names (M : V) (φ : Formula α)
    {v : α → V} {w : β → V} (f : α → β)
    (e : ∀ i, i ∈ names φ → w (f i) = v i) :
    (φ.ren f).sat M w ↔ φ.sat M v := by
  induction φ generalizing β with
  | eq i j => simp only [Formula.ren, Formula.sat, e i (by simp [names]), e j (by simp [names])]
  | mem i j => simp only [Formula.ren, Formula.sat, e i (by simp [names]), e j (by simp [names])]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik =>
    exact and_congr (ih _ (fun i h => e i (List.mem_append.mpr (.inl h))))
      (ik _ (fun i h => e i (List.mem_append.mpr (.inr h))))
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih
    intro i hi
    cases i with
    | none => rfl
    | some i => exact e i (List.mem_filterMap.mpr ⟨some i, hi, rfl⟩)

def Preserves (M j : V) (φ : Formula α) : Prop :=
  ∀ v : α → V, (∀ i, v i ∈ M) → (φ.sat M v ↔ φ.sat M (fun i => app j (v i)))

def FinElementary (M j : V) : Prop :=
  IsFun j M M ∧ ∀ (n : Nat) (φ : Formula (Fin n)), Preserves M j φ

theorem finite_iff_elementary (hd : d ∈ M) :
    FinElementary M j ↔ Elementary M j := by
  refine ⟨?_, fun e => ⟨e.1, fun _ φ => e.2 φ⟩⟩
  intro e
  refine ⟨e.1, ?_⟩
  intro α φ v hv
  obtain ⟨n, r, w, hw, hM⟩ := compress (names φ) v (fun u => u ∈ M) hv d hd
  have moved : ∀ i, i ∈ names φ → app j (w (r i)) = app j (v i) :=
    fun i hi => congrArg (app j) (hw i hi)
  exact (sat_ren_names M φ r hw).symm.trans
    ((e.2 n _ w hM).trans (sat_ren_names M φ r moved))

def topSentence : Formula Unit := .all (.neg (.mem (some ()) none))

def Four (M j : V) : Prop :=
  IsFun j M M ∧ Preserves M j (.mem true false) ∧ Preserves M j (.eq true false) ∧
    Preserves M j topSentence ∧ Preserves M j pairSentence

theorem four_of_elementary (e : Elementary M j) : Four M j :=
  ⟨e.1, e.2 _, e.2 _, e.2 _, e.2 _⟩

theorem fragment_of_four (e : Four M j) (h : TransSet M) : Fragment M j := by
  refine ⟨e.1, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact e.2.1 _ (env2_in hx hy)
  · intro x y hx hy
    exact e.2.2.1 _ (env2_in hx hy)
  · intro x hx ht
    exact (e.2.2.2.1 (fun _ => x) (fun _ => hx)).mp ht
  · intro x y hu
    obtain ⟨hx,hy⟩ := up_parts h hu
    let v := extendEnv (env2 x y) (up x y)
    have hv : ∀ i, v i ∈ M := by
      intro i
      cases i with
      | none => exact hu
      | some i => exact env2_in hx hy i
    have img := (pairSentence_spec _).mp ((e.2.2.2.2 v hv).mp
      ((pairSentence_spec _).mpr fun _ _ => mem_up))
    apply ext
    intro z
    rw [mem_up]
    by_cases hz : z ∈ M
    · exact img z hz
    · constructor
      · exact fun hz' => (hz (h _ (e.1.app hu) z hz')).elim
      · rintro (rfl|rfl)
        · exact (hz (e.1.app hx)).elim
        · exact (hz (e.1.app hy)).elim

def relativize : {α β : Type} → Formula α → β → (α → β) → Formula β
  | _, _, .eq i j, _, r => .eq (r i) (r j)
  | _, _, .mem i j, _, r => .mem (r i) (r j)
  | _, _, .neg a, m, r => .neg (relativize a m r)
  | _, _, .and a b, m, r => .and (relativize a m r) (relativize b m r)
  | _, _, .all a, m, r => .all ((Formula.mem none (some m)).imp
      (relativize a (some m) (Option.map r)))

theorem holds_relativize (φ : Formula α) {v : α → V} {w : β → V}
    (m : β) (r : α → β) (em : w m = M) (er : ∀ a, w (r a) = v a) :
    (relativize φ m r).holds w ↔ φ.sat M v := by
  induction φ generalizing β with
  | eq i j => simp only [relativize, Formula.holds, Formula.sat, er]
  | mem i j => simp only [relativize, Formula.holds, Formula.sat, er]
  | neg φ ih => exact not_congr (ih _ _ em er)
  | and φ ψ ih ik => exact and_congr (ih _ _ em er) (ik _ _ em er)
  | all φ ih =>
    simp only [relativize, Formula.holds, Formula.holds_imp, Formula.sat, extendEnv, em]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih (w := extendEnv w x) (some m) (Option.map r) em
    intro i
    cases i with
    | none => rfl
    | some i => exact er i

def KeepsRel (M j : V) (φ : Formula α) : Prop :=
  ∀ v : α → V, (∀ i, v i ∈ M) →
    ((relativize φ none some).holds (extendEnv v M) ↔
      (relativize φ none some).holds (extendEnv (fun i => app j (v i)) M))

theorem keepsRel_iff (φ : Formula α) : KeepsRel M j φ ↔ Preserves M j φ := by
  have e (v : α → V) :
      (relativize φ none some).holds (extendEnv v M) ↔ φ.sat M v :=
    holds_relativize _ _ _ rfl (fun _ => rfl)
  unfold KeepsRel Preserves
  simp only [e]

def RelFour (M j : V) : Prop :=
  IsFun j M M ∧ KeepsRel M j (.mem true false) ∧ KeepsRel M j (.eq true false) ∧
    KeepsRel M j topSentence ∧ KeepsRel M j pairSentence

theorem relFour_iff : RelFour M j ↔ Four M j := by
  simp only [RelFour, Four, keepsRel_iff]

def ProtoWith (test : V → V → Prop) (δ : V) : Prop :=
  Ord δ ∧ ∀ A, TransSet A → δ ∈ A →
    ∃ f c, test A f ∧ CriticalAt f c ∧ c ∈ δ

theorem finite_iff_proto : ProtoWith FinElementary d ↔ ProtoBerkeley d := by
  refine and_congr_right fun _ => forall_congr' fun A => imp_congr_right fun _ =>
    imp_congr_right fun hd => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (finite_iff_elementary hd) Iff.rfl

theorem four_to_protoF {v : α → V} {i : α} (p : ProtoWith Four (v i)) :
    (Test.protoF i).holds v := by
  apply Test.holds_proto.mpr
  refine ⟨p.1, ?_⟩
  intro A hA hd
  obtain ⟨f,c,t,cp,hc⟩ := p.2 A hA hd
  exact ⟨f,c,fragment_of_four t hA,cp,hc,trivial⟩

theorem reduction {U : Type} [Membership U U] (m : FinZF U)
    (h : (Formula.all ((Test.protoF none).neg)).holds (Empty.elim : Empty → U)) :
    letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
    ¬ ∃ δ : U, ProtoWith Four δ := by
  letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
  rintro ⟨δ,hδ⟩
  rw [Formula.holds] at h
  exact h δ (four_to_protoF (v := extendEnv (Empty.elim : Empty → U) δ) (i := none) hδ)

theorem reduction_rel {U : Type} [Membership U U] (m : FinZF U)
    (h : (Formula.all ((Test.protoF none).neg)).holds (Empty.elim : Empty → U)) :
    letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
    ¬ ∃ δ : U, ProtoWith RelFour δ := by
  letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
  have e : (RelFour (V := U)) = Four :=
    funext fun _ => funext fun _ => propext relFour_iff
  rw [e]
  exact reduction m h

theorem finiteZF_no_relFour {U : Type} [Membership U U] (m : FinZF U) :
    letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
    ¬ ∃ δ : U, ProtoWith RelFour δ :=
  reduction_rel m (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).single_obstruction

theorem finiteZF_no_proto {U : Type} [Membership U U] (m : FinZF U) :
    letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
    ¬ ∃ δ : U, ProtoWith FinElementary δ := by
  letI := (ModelsZFAxioms.modelsZF (finite_iff_ZF.mp m)).interface
  rintro ⟨δ,p⟩
  apply finiteZF_no_relFour m
  refine ⟨δ,p.1,?_⟩
  intro A hA hd
  obtain ⟨f,c,t,cp,hc⟩ := p.2 A hA hd
  exact ⟨f,c,relFour_iff.mpr (four_of_elementary ((finite_iff_elementary hd).mp t)),cp,hc⟩

end Bk.Audit
