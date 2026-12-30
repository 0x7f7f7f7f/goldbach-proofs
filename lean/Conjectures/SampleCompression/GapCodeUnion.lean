import Mathlib

namespace G9dSCUnion
open Finset
open scoped Classical

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X
variable {X : Type} {A B : Set (Row X)} {S T U : Sample X}
  {D E : Learner X} {k b : ℕ}

def Fits (f : Row X) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Real (A : Set (Row X)) (S : Sample X) : Prop := ∃ f ∈ A, Fits f S
def Proper (A : Set (Row X)) (D : Learner X) : Prop :=
  ∀ S, Real A S → D S ∈ A ∧ Fits (D S) S
def Exact (A : Set (Row X)) (D : Learner X) (k : ℕ) : Prop :=
  Proper A D ∧ ∀ S, Real A S → ∃ T ⊆ S, T.card ≤ k ∧ Fits (D T) S

lemma subfit {f : Row X} (h : Fits f S) (s : T ⊆ S) : Fits f T :=
  fun p hp => h p (s hp)

lemma subreal (h : Real A S) (s : T ⊆ S) : Real A T := by
  obtain ⟨f,hf,ok⟩ := h
  exact ⟨f,hf,subfit ok s⟩

theorem complete (A : Set (Row X)) (D : Learner X) (b : ℕ)
    (cover : ∀ S, Real A S → b < S.card →
      ∃ U ⊆ S, U.card ≤ b ∧ D U ∈ A ∧ Fits (D U) S) :
    ∃ L : Learner X, Exact A L b := by
  let L : Learner X := fun U =>
    if D U ∈ A ∧ Fits (D U) U then D U
    else if h : Real A U then h.choose else fun _ => false
  have ok : Proper A L := by
    intro U hu
    unfold L
    split
    · assumption
    · exact hu.choose_spec
  refine ⟨L,ok,?_⟩
  intro S hs
  by_cases small : S.card ≤ b
  · exact ⟨S,Subset.refl _,small,(ok S hs).2⟩
  obtain ⟨U,us,sz,m,f⟩ := cover S hs (by omega)
  exact ⟨U,us,sz,by unfold L; rw [ite_eq_left (And.intro m (subfit f us))]; exact f⟩

theorem merge (first : Exact A D k) 
    (le : k ≤ b) (select : Learner X)
    (extension : ∀ S, Real B S → ¬ Real A S → b < S.card →
      ∃ U ⊆ S, k < U.card ∧ U.card ≤ b ∧ select U ∈ B ∧ Fits (select U) S) :
    ∃ L : Learner X, Exact (A ∪ B) L b := by
  let F : Learner X := fun U => if U.card ≤ k then D U else select U
  apply complete _ F b
  intro S hS big
  by_cases ha : Real A S
  · obtain ⟨T,ts,sz,good⟩ := first.2 S ha
    refine ⟨T,ts,sz.trans le,?_⟩
    unfold F
    rw [ite_eq_left sz]
    exact ⟨Or.inl (first.1 T (subreal ha ts)).1,good⟩
  obtain ⟨f,hf,fit⟩ := hS
  have hb : Real B S := ⟨f,Or.resolve_left hf (fun mem => ha ⟨f,mem,fit⟩),fit⟩
  obtain ⟨U,us,lo,hi,m,ok⟩ := extension S hb ha big
  refine ⟨U,us,hi,?_⟩
  unfold F
  rw [ite_eq_right lo.not_ge]
  exact ⟨Or.inr m,ok⟩

end G9dSCUnion
namespace G9dSCUnion
open Finset
open scoped Classical
variable {P X : Type} {T F S : Finset P} {k r g : ℕ}

def before (idx : P → ℕ) (T : Finset P) (p : P) : ℕ :=
  (T.filter fun x => idx x < idx p).card

theorem before_add (idx : P → ℕ) (dis : Disjoint T F) (p : P) :
    before idx (T ∪ F) p = before idx T p + before idx F p := by
  unfold before
  rw [filter_union,card_union_of_disjoint
    (dis.mono (filter_subset ..) (filter_subset ..))]

theorem before_mono {idx : P → ℕ} {x y : P} (le : idx x ≤ idx y) (T : Finset P) :
    before idx T x ≤ before idx T y := by
  apply card_le_card
  intro a ha
  obtain ⟨m,lt⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨m,lt.trans_le le⟩

theorem before_strict {idx : P → ℕ} {x y : P} (lt : idx x < idx y) (mem : x ∈ T) :
    before idx T x < before idx T y := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨m,l⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨m,l.trans lt⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem,lt⟩))).2

def strip (idx : P → ℕ) (g n : ℕ) (U : Finset P) : Finset P :=
  U.filter fun p => before idx U p < g ∨ g+n ≤ before idx U p

theorem strip_gap (idx : P → ℕ) (inj : Function.Injective idx)
    (dis : Disjoint T F) (same : ∀ p ∈ F, before idx T p = g) :
    strip idx g F.card (T ∪ F) = T := by
  ext p
  simp only [strip,mem_filter,mem_union,before_add idx dis]
  constructor
  · rintro ⟨hp,cond⟩
    rcases hp with h|h
    · exact h
    have b : before idx F p < F.card := by
      apply card_lt_card
      exact ⟨filter_subset _ _,fun u => lt_irrefl _ (mem_filter.mp (u h)).2⟩
    have a := same p h
    omega
  intro hp
  refine ⟨Or.inl hp,?_⟩
  by_cases lo : before idx T p < g
  · left
    have z : before idx F p = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨qf,lt⟩ := mem_filter.mp hq
      have b := before_mono lt.le T
      rw [same q qf] at b
      omega
    omega
  right
  have eq : before idx F p = F.card := by
    apply card_filter_eq_iff.mpr
    intro q qf
    rcases lt_trichotomy (idx q) (idx p) with h|h|h
    · exact h
    · exact (disjoint_left.mp dis hp (inj h ▸ qf)).elim
    · have b := before_strict h hp
      rw [same q qf] at b
      omega
  omega

def padSize (k r j g : ℕ) := k+1 + r*j + g
def bound (k r : ℕ) := r + (r+1) * (k+1 + r*(r+1))
def parse (idx : P → ℕ) (k r : ℕ) (U : Finset P) : Finset P :=
  let z := U.card - (k+1)
  strip idx (z % (r+1)) (U.card - z/(r+1)) U

theorem parse_gap (idx : P → ℕ) (inj : Function.Injective idx) (dis : Disjoint T F)
    (same : ∀ p ∈ F, before idx T p = g)
    (sz : F.card = padSize k r T.card g) (hg : g ≤ r) :
    parse idx k r (T ∪ F) = T := by
  have eq : (T ∪ F).card = k + 1 + (g + (r+1)*T.card) := by
    rw [card_union_of_disjoint dis,sz]
    unfold padSize
    ring
  have hl : g < r+1 := by omega
  have div : ((T ∪ F).card - (k+1))/(r+1) = T.card := by
    rw [eq,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hl,zero_add]
  have md : ((T ∪ F).card - (k+1))%(r+1) = g := by
    rw [eq,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  simp only [parse,div,md]
  rw [show (T ∪ F).card - T.card = F.card by rw [card_union_of_disjoint dis,Nat.add_sub_cancel_left]]
  exact strip_gap idx inj dis same

theorem encode_long (idx : P → ℕ) (inj : Function.Injective idx)
    (sub : T ⊆ S) (sz : T.card ≤ r) (large : bound k r < S.card) :
    ∃ U ⊆ S, k < U.card ∧ U.card ≤ bound k r ∧ parse idx k r U = T := by
  let n := k+1+r*(r+1)
  have maps : ∀ p ∈ S \ T, before idx T p ∈ range (r+1) := by
    intro p _
    exact mem_range.mpr (lt_of_le_of_lt ((card_filter_le ..).trans sz) (by omega))
  have big : (range (r+1)).card * n < (S \ T).card := by
    rw [card_range,card_sdiff_of_subset sub]
    unfold bound at large
    unfold n
    omega
  obtain ⟨g,hg,fiber⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  have gBound := mem_range.mp hg
  have le : padSize k r T.card g ≤ n := by
    unfold padSize n
    rw [mul_add r r 1,mul_one]
    have hi := Nat.mul_le_mul_left r sz
    omega
  obtain ⟨F,_,fs,fcard⟩ := exists_subsuperset_card_eq (empty_subset _)
    (show (∅ : Finset P).card ≤ padSize k r T.card g by simp) (le.trans fiber.le)
  have dis : Disjoint T F := by
    exact disjoint_left.mpr fun p hp hf => (mem_sdiff.mp (mem_filter.mp (fs hf)).1).2 hp
  have same : ∀ p ∈ F, before idx T p = g := fun _ hf => (mem_filter.mp (fs hf)).2
  have incl : F ⊆ S := fun _ hf => (mem_sdiff.mp (mem_filter.mp (fs hf)).1).1
  refine ⟨T ∪ F,union_subset sub incl,?_,?_,parse_gap idx inj dis same fcard (by omega)⟩
  · rw [card_union_of_disjoint dis,fcard]
    unfold padSize
    omega
  · rw [card_union_of_disjoint dis,fcard]
    exact Nat.add_le_add sz (le.trans (Nat.le_mul_of_pos_left n (by omega)))

theorem cubicMerge [Finite X] {A B : Set (Row X)} {D E : Learner X}
    (first : Exact A D k) (second : Exact B E r) :
    ∃ L : Learner X, Exact (A ∪ B) L (bound k r) := by
  let _ := Fintype.ofFinite (X × Bool)
  let idx (p : X × Bool) := (Fintype.equivFin (X × Bool) p).val
  have inj : Function.Injective idx :=
    fun _ _ e => (Fintype.equivFin (X × Bool)).injective (Fin.ext e)
  have le : k ≤ bound k r := by
    have aux := Nat.le_mul_of_pos_left (k+1+r*(r+1)) (by omega : 0 < r+1)
    unfold bound
    omega
  apply merge first le (fun U => E (parse idx k r U))
  intro S real _ big
  obtain ⟨T,ts,tcard,fit⟩ := second.2 S real
  obtain ⟨U,us,lo,hi,h⟩ := encode_long idx inj ts tcard big
  refine ⟨U,us,lo,hi,?_⟩
  rw [h]
  exact ⟨(second.1 _ (subreal real ts)).1,fit⟩

theorem equalBudget (k : ℕ) : bound k k = k+(k+1)^3 := by unfold bound; ring
end G9dSCUnion

theorem Conjectures.SampleCompression.GapCodeUnion : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  exact ∀ (X : Type) [Finite X] (A B : Set (X → Bool)) (k r : ℕ),
    has A k → has B r → has (A ∪ B) (r + (r+1) * (k+1 + r*(r+1)))) := by
  dsimp only
  intro X inst A B k r hA hB
  obtain ⟨D,d⟩ := hA
  obtain ⟨E,t⟩ := hB
  exact G9dSCUnion.cubicMerge (D := D) (E := E) (A := A) (B := B) (k := k) (r := r) d t
