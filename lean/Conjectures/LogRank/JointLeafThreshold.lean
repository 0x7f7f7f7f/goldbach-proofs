import Mathlib
import Conjectures.LogRank.MobiusPatternMaximum

/-!
# Exact sparsity with joint leaf and depth budgets

Use nonempty monomial supports, with arbitrary real coefficients.
LeafExtension constructs a Boolean function on the full cube, first
keeping signed occurrences. RealLeaf collects the coefficients and
uses the approved exact pattern bound to obstruct cheap encodings
of a table of all subsets. ColorLeaf meets all three caps at once.

Problem context: the total AND extension and protocol questions
on the Goldbach log-rank desk. For the relation of patterns to
one-way complexity, see Mande, Sanyal and Sherif, STACS 2022.
The imported theorem supplies the sharp finite pattern estimate.
-/

noncomputable section

open Finset

namespace LeafExtension

variable {ι X Y : Type} [DecidableEq ι]

/-- A monomial on the Boolean cube. -/
def bit (S T : Finset ι) : ℝ := if S ⊆ T then 1 else 0

theorem bit_val (S T : Finset ι) : bit S T = 0 ∨ bit S T = 1 := by
  unfold bit
  split <;> simp

theorem bit_yes {S T : Finset ι} (h : S ⊆ T) : bit S T = 1 :=
  ite_eq_left h

theorem bit_no {S T : Finset ι} (h : ¬ S ⊆ T) : bit S T = 0 :=
  ite_eq_right h

theorem bit_join (A B T : Finset ι) :
    bit (A ∪ B) T = bit A T * bit B T := by
  simp only [bit, Finset.union_subset_iff]
  by_cases h : A ⊆ T <;> simp [h]

def tally (P : List (Finset ι)) (T : Finset ι) : ℝ :=
  (P.map fun S => bit S T).sum

theorem tally_mul (U : Finset ι) (P : List (Finset ι)) (T : Finset ι) :
    tally (P.map fun S => U ∪ S) T = bit U T * tally P T := by
  induction P with
  | nil => simp [tally]
  | cons S P ih =>
    simp only [tally, List.map_cons, List.sum_cons, mul_add, bit_join] at *
    rw [ih]

theorem tally_add (P Q : List (Finset ι)) (T : Finset ι) :
    tally (P ++ Q) T = tally P T + tally Q T := by
  simp [tally]

/-- Repeated terms are counted, so this bounds the coefficient one-norm
as well as the support. -/
def Cost (p : ℕ) (f : Finset ι → ℝ) : Prop :=
  ∃ P N : List (Finset ι), P.length = p ∧ N.length + 1 = p ∧
    ∀ T, f T = tally P T - tally N T

theorem Cost.mul {p : ℕ} {f : Finset ι → ℝ} (h : Cost p f) (U : Finset ι) :
    Cost p (fun T => bit U T * f T) := by
  obtain ⟨P,N,hP,hN,hf⟩ := h
  refine ⟨P.map (U ∪ ·), N.map (U ∪ ·), by simpa, by simpa, fun T => ?_⟩
  dsimp only
  rw [hf, mul_sub, tally_mul, tally_mul]

theorem Cost.merge {p q : ℕ} {f g : Finset ι → ℝ} (hf : Cost p f) (hg : Cost q g)
    (A B C : Finset ι) :
    Cost (p+q) (fun T => bit A T * f T + bit B T * g T - bit B T * bit A T * bit C T) := by
  obtain ⟨P,N,hP,hN,u⟩ := hf.mul A
  obtain ⟨Q,K,hQ,hK,v⟩ := hg.mul B
  refine ⟨P ++ Q, (N ++ K) ++ [B ∪ A ∪ C], by simp [hP,hQ], ?_, fun T => ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · have hu := u T
    have hv := v T
    dsimp only at hu hv ⊢
    rw [hu,hv,tally_add,tally_add,tally_add]
    simp only [tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bit_join]
    ring

/-- Agreement with a restricted assignment. -/
def Same (D T A : Finset ι) : Prop :=
  ∀ t ∈ D, t ∈ T ↔ t ∈ A

omit [DecidableEq ι] in
theorem Same.full {D T : Finset ι} (h : Same D T D) : D ⊆ T :=
  fun t ht => (h t ht).mpr ht

/-- Data carried by a subtree. The two boundary values are monomials
even for assignments which do not come from an input. -/
structure Model (I : Finset ι) (M : X → Y → ℝ) (p : ℕ) where
  U : Finset ι
  V : Finset ι
  us : U ⊆ I
  vs : V ⊆ I
  sep : Disjoint U V
  W : Finset ι
  Z : Finset ι
  ws : W ⊆ U
  zs : Z ⊆ V
  row : X → Finset ι
  col : Y → Finset ι
  f : Finset ι → ℝ
  cost : Cost p f
  binary : ∀ T, f T = 0 ∨ f T = 1
  topRow : ∀ T, U ⊆ T → f T = bit Z T
  topCol : ∀ T, V ⊆ T → f T = bit W T
  run : ∀ i j T, Same U T (row i) → Same V T (col j) → f T = M i j

variable {I J : Finset ι} {p q : ℕ} {A B : X → Y → ℝ}

def Model.swap (L : Model I A p) : Model I (fun j i => A i j) p where
  U := L.V
  V := L.U
  us := L.vs
  vs := L.us
  sep := L.sep.symm
  W := L.Z
  Z := L.W
  ws := L.zs
  zs := L.ws
  row := L.col
  col := L.row
  f := L.f
  cost := L.cost
  binary := L.binary
  topRow := L.topCol
  topCol := L.topRow
  run j i T h k := L.run i j T k h

def ones (I : Finset ι) (X Y : Type) : Model I (fun (_ : X) (_ : Y) => 1) 1 where
  U := ∅
  V := ∅
  us := empty_subset _
  vs := empty_subset _
  sep := by simp
  W := ∅
  Z := ∅
  ws := empty_subset _
  zs := empty_subset _
  row := fun _ => ∅
  col := fun _ => ∅
  f := fun _ => 1
  cost := ⟨[∅], [], rfl, rfl, by simp [tally, bit]⟩
  binary _ := Or.inr rfl
  topRow _ _ := (bit_yes (empty_subset _)).symm
  topCol _ _ := (bit_yes (empty_subset _)).symm
  run _ _ _ _ _ := rfl

/-- Drop an always-zero branch at a cost of one new bit and no new term. -/
def Model.guard (L : Model I A p) (b : X → Bool) {z : ι} (hz : z ∉ I) :
    Model (insert z I) (fun i j => if b i then A i j else 0) p where
  U := insert z L.U
  V := L.V
  us := insert_subset_insert z L.us
  vs := L.vs.trans (subset_insert _ _)
  sep := disjoint_insert_left.mpr ⟨fun h => hz (L.vs h), L.sep⟩
  W := insert z L.W
  Z := L.Z
  ws := insert_subset_insert z L.ws
  zs := L.zs
  row := fun i => if b i then insert z (L.row i) else (L.row i).erase z
  col := L.col
  f := fun T => bit {z} T * L.f T
  cost := L.cost.mul _
  binary := by
    intro T
    rcases bit_val {z} T with h|h <;> simp [h, L.binary T]
  topRow := by
    intro T h
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp h
    rw [bit_yes (singleton_subset_iff.mpr ha), one_mul,L.topRow T hb]
  topCol := by
    intro T h
    rw [L.topCol T h, ← bit_join]
    simp
  run := by
    intro i j T ht hk
    have e := ht z (mem_insert_self _ _)
    by_cases h : b i = true
    · simp [h] at e ht ⊢
      rw [bit_yes (singleton_subset_iff.mpr e), one_mul]
      refine L.run i j T ?_ hk
      intro t tU
      have ne : t ≠ z := fun he => hz (he ▸ L.us tU)
      simpa [ne] using ht t (mem_insert_of_mem tU)
    · simp [h] at e ⊢
      rw [bit_no (by simpa using e : ¬ ({z} : Finset ι) ⊆ T)]
      exact Or.inl rfl

def Model.weaken {J : Finset ι} (L : Model I A p) (h : I ⊆ J) :
    Model J A p :=
  { L with us := L.us.trans h, vs := L.vs.trans h }

/-- Combine two assignments on disjoint blocks. -/
def patch (I J a b : Finset ι) := I ∩ a ∪ J ∩ b

theorem patch_iff {t : ι} {a b : Finset ι} (d : Disjoint I J) (h : t ∈ I) :
    t ∈ patch I J a b ↔ t ∈ a := by
  simp [patch,h,disjoint_left.mp d h]

theorem Same.split {a b T : Finset ι} (d : Disjoint I J)
    (h : Same (I ∪ J) T (patch I J a b)) :
    Same I T a ∧ Same J T b := by
  constructor
  · exact fun t ht => (h t (mem_union_left _ ht)).trans (patch_iff d ht)
  · intro t ht
    rw [h _ (mem_union_right _ ht)]
    simp [patch,ht,disjoint_left.mp d.symm ht]

theorem Same.without {a T : Finset ι} {z : ι} (hz : z ∉ I)
    (h : Same (insert z I) T (insert z a)) : z ∈ T ∧ Same I T a := by
  refine ⟨(h _ (mem_insert_self _ _)).mpr (mem_insert_self _ _), ?_⟩
  intro t ht
  have ne : t ≠ z := fun e => hz (e ▸ ht)
  simpa [ne] using h t (mem_insert_of_mem ht)

theorem Same.noBit {a b T : Finset ι} {z : ι} (hz : z ∉ I ∪ J)
    (h : Same (insert z (I ∪ J)) T (patch I J a b)) :
    z ∉ T ∧ Same (I ∪ J) T (patch I J a b) := by
  refine ⟨?_, fun t ht => h t (mem_insert_of_mem ht)⟩
  rw [h z (mem_insert_self _ _)]
  simp only [patch,mem_union,mem_inter] at *
  tauto

variable (L : Model I A p) (R : Model J B q)

/-- If the new bit and all left row bits are on, we can replace
the entire left subtree by its boundary value. -/
def gate (z : ι) (T : Finset ι) : ℝ :=
  bit R.W T * L.f T + bit (insert z L.U) T * R.f T -
    bit (insert z L.U) T * bit R.W T * bit L.Z T

theorem gate_on {z : ι} {T : Finset ι} (h : insert z L.U ⊆ T) :
    gate L R z T = R.f T := by
  rw [gate, bit_yes h, L.topRow T (insert_subset_iff.mp h).2]
  ring

theorem gate_off {z : ι} {T : Finset ι} (h : ¬insert z L.U ⊆ T) :
    gate L R z T = bit R.W T * L.f T := by
  simp [gate, bit_no h]

theorem gate_binary (z : ι) (T : Finset ι) :
    gate L R z T = 0 ∨ gate L R z T = 1 := by
  by_cases h : insert z L.U ⊆ T
  · rw [gate_on L R h]
    exact R.binary _
  · rw [gate_off L R h]
    rcases bit_val R.W T with a|a <;> simp [a, L.binary T]

theorem gate_top_col {z : ι} {T : Finset ι} (h : L.V ∪ R.V ⊆ T) :
    gate L R z T = bit (R.W ∪ L.W) T := by
  obtain ⟨hl,hr⟩ := union_subset_iff.mp h
  rw [gate, L.topCol T hl, R.topCol T hr, bit_yes (L.zs.trans hl), bit_join]
  ring

/-- A binary row decision between two subtrees which both have
accepting leaves costs a single negative monomial. -/
def Model.join (b : X → Bool) (d : Disjoint I J) {z : ι} (hz : z ∉ I ∪ J) :
    Model (insert z (I ∪ J)) (fun i j => if b i then B i j else A i j) (p+q) := by
  have us : L.U ∪ R.U ⊆ I ∪ J := union_subset_union L.us R.us
  have vs : L.V ∪ R.V ⊆ I ∪ J := union_subset_union L.vs R.vs
  have dz : z ∉ L.U ∪ R.U := fun h => hz (us h)
  have du : Disjoint L.U R.U := d.mono L.us R.us
  have dv : Disjoint L.V R.V := d.mono L.vs R.vs
  refine {
    U := insert z (L.U ∪ R.U)
    V := L.V ∪ R.V
    us := insert_subset_insert _ us
    vs := vs.trans (subset_insert _ _)
    sep := ?_
    W := R.W ∪ L.W
    Z := R.Z
    ws := ?_
    zs := R.zs.trans (subset_union_right)
    row := fun i => if b i then insert z (patch L.U R.U L.U (R.row i))
                    else patch L.U R.U (L.row i) R.U
    col := fun j => patch L.V R.V (L.col j) (R.col j)
    f := gate L R z
    cost := L.cost.merge R.cost _ _ _
    binary := gate_binary L R z
    topRow := ?_
    topCol := fun _ h => gate_top_col L R h
    run := ?_ }
  · refine disjoint_insert_left.mpr ⟨fun h => hz (vs h), ?_⟩
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨L.sep, d.mono L.us R.vs⟩, ⟨d.symm.mono R.us L.vs,R.sep⟩⟩
  · rw [union_comm R.W]
    exact (union_subset_union L.ws R.ws).trans (subset_insert _ _)
  · intro T ht
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp ht
    obtain ⟨hl,hr⟩ := union_subset_iff.mp hb
    rw [gate_on L R (insert_subset_iff.mpr ⟨ha,hl⟩), R.topRow T hr]
  · intro i j T hrow hcol
    obtain ⟨cl,cr⟩ := Same.split dv hcol
    by_cases h : b i = true
    · rw [ite_eq_left h] at hrow ⊢
      obtain ⟨ht,hr⟩ := Same.without dz hrow
      obtain ⟨hl,hy⟩ := Same.split du hr
      rw [gate_on L R (insert_subset_iff.mpr ⟨ht,hl.full⟩)]
      exact R.run i j T hy cr
    · rw [ite_eq_right h] at hrow ⊢
      obtain ⟨ht,hr⟩ := Same.noBit dz hrow
      obtain ⟨hl,hy⟩ := Same.split du hr
      have no : ¬ insert z L.U ⊆ T := fun e => ht (e (mem_insert_self _ _))
      rw [gate_off L R no, bit_yes (R.ws.trans hy.full), one_mul]
      exact L.run i j T hl cl

/-- The empty positive set is handled separately. -/
def Represents (I : Finset ι) (A : X → Y → ℝ) (p : ℕ) : Prop :=
  (p = 0 ∧ ∀ i j, A i j = 0) ∨ Nonempty (Model I A p)

theorem Represents.swap (h : Represents I A p) :
    Represents I (fun j i => A i j) p := by
  rcases h with ⟨hp,h⟩|L
  · exact Or.inl ⟨hp,fun j i => h i j⟩
  · exact Or.inr ⟨(Classical.choice L).swap⟩

theorem Represents.branch (h : Represents I A p) (k : Represents J B q)
    (d : Disjoint I J) {z : ι} (hz : z ∉ I ∪ J) (b : X → Bool) :
    Represents (insert z (I ∪ J)) (fun i j => if b i then B i j else A i j) (p+q) := by
  rcases h with ⟨rfl,h⟩|l <;> rcases k with ⟨rfl,k⟩|r
  · exact Or.inl ⟨rfl,fun i j => by simp [h,k]⟩
  · have hx : z ∉ J := fun e => hz (mem_union_right _ e)
    simp only [zero_add,h]
    exact Or.inr ⟨((Classical.choice r).guard b hx).weaken (insert_subset_insert _ subset_union_right)⟩
  · have hx : z ∉ I := fun e => hz (mem_union_left _ e)
    have eq : (fun i j => if b i then B i j else A i j) =
        (fun i j => if (!b i) then A i j else 0) := by
      funext i j
      cases b i <;> simp [k]
    rw [eq]
    exact Or.inr ⟨((Classical.choice l).guard (fun i => !b i) hx).weaken (insert_subset_insert _ subset_union_left)⟩
  · exact Or.inr ⟨(Classical.choice l).join (Classical.choice r) b d hz⟩

/-- Split an available block into the test node and the two subtrees. -/
theorem split_block {k l : ℕ} (h : k+l+1 ≤ I.card) :
    ∃ (z : ι) (P Q : Finset ι), Disjoint P Q ∧ z ∉ P ∪ Q ∧ k ≤ P.card ∧ l ≤ Q.card ∧
      I = insert z (P ∪ Q) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < I.card by omega)
  have hc : (I.erase z).card = I.card - 1 := card_erase_of_mem hz
  obtain ⟨P,hP,hk⟩ := exists_subset_card_eq (show k ≤ (I.erase z).card by omega)
  refine ⟨z,P,I.erase z \ P,disjoint_sdiff,?_,hk.ge,?_,?_⟩
  · rw [union_sdiff_of_subset hP]
    exact notMem_erase _ _
  · rw [card_sdiff_of_subset hP]
    omega
  · rw [union_sdiff_of_subset hP,insert_erase hz]

/-- Heap addresses let test and leaf labels be shared with depth-bounded
protocols. Nil is a leaf and each node has two subtrees. -/
abbrev Shape := BinaryTree Unit

def marks (out : ℕ → Bool) : Shape → ℕ → ℕ :=
  BinaryTree.rec (motive := fun _ => ℕ → ℕ)
    (fun v => if out v then 1 else 0)
    (fun _ _ _ l r v => l (2*v) + r (2*v+1))

def play (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool)
    (out : ℕ → Bool) : Shape → ℕ → X → Y → ℝ :=
  BinaryTree.rec (motive := fun _ => ℕ → X → Y → ℝ)
    (fun v _ _ => if out v then 1 else 0)
    (fun _ _ _ l r v i j =>
      if (if owner v then row v i else col v j)
      then r (2*v+1) i j else l (2*v) i j)

theorem realize (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape) (v : ℕ) (h : t.numNodes ≤ I.card) :
    Represents I (play owner row col out t v) (marks out t v) := by
  induction t generalizing I v with
  | nil =>
    simp only [play,marks]
    by_cases e : out v = true
    · simp only [e, ↓reduceIte]
      exact Or.inr ⟨ones I X Y⟩
    · simp only [e]
      exact Or.inl ⟨rfl,fun _ _ => rfl⟩
  | node _ l r il ir =>
    have hl : l.numNodes + r.numNodes + 1 ≤ I.card := by
      simp only [BinaryTree.numNodes] at h
      omega
    obtain ⟨z,P,Q,hd,hz,hP,hQ,rfl⟩ := split_block hl
    have u := il (2*v) hP
    have w := ir (2*v+1) hQ
    by_cases e : owner v = true
    · simpa only [play,marks,e, ↓reduceIte] using u.branch w hd hz (row v)
    · simpa [play,marks,e] using
        (u.swap.branch w.swap hd hz (col v)).swap

/-- Labels occupy the full cube. At a coordinate owned by one party,
the other party supplies a one independently of its input. -/
def labels [Fintype ι] (U : Finset ι) (x : Finset ι) := x ∪ Uᶜ

theorem labels_run [Fintype ι] (i : X) (j : Y) :
    L.f (labels L.U (L.row i) ∩ labels L.V (L.col j)) = A i j := by
  apply L.run
  · intro t ht
    have no : t ∉ L.V := disjoint_left.mp L.sep ht
    simp [labels,ht,no]
  · intro t ht
    have no : t ∉ L.U := disjoint_left.mp L.sep.symm ht
    simp [labels,ht,no]

def Lift (ι : Type) [DecidableEq ι] (A : X → Y → ℝ) (p : ℕ) : Prop :=
  ∃ (x : X → Finset ι) (y : Y → Finset ι) (P N : List (Finset ι)),
    let f := fun T => tally P T - tally N T
    P.length = p ∧ N.length = p-1 ∧
    (∀ z, (∀ i, z ∈ x i) ∨ (∀ j, z ∈ y j)) ∧
    (∀ T, f T = 0 ∨ f T = 1) ∧ ∀ i j, A i j = f (x i ∩ y j)

theorem Represents.lift [Fintype ι] (h : Represents I A p) : Lift ι A p := by
  rcases h with ⟨rfl,h⟩|h
  · exact ⟨fun _ => univ,fun _ => univ,[],[], by simp [tally,h]⟩
  let M := Classical.choice h
  obtain ⟨P,N,hP,hN,he⟩ := M.cost
  refine ⟨fun i => labels M.U (M.row i),fun j => labels M.V (M.col j), P,N,
    hP,by omega,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ M.U
    · exact Or.inr (fun j => mem_union_right _ (mem_compl.mpr (disjoint_left.mp M.sep hz)))
    · exact Or.inl (fun i => mem_union_right _ (mem_compl.mpr hz))
  · intro T
    simpa only [← he] using M.binary T
  · intro i j
    exact (labels_run M i j).symm.trans (he _)

/-- The signed expansion has exactly one positive term per accepting leaf
and, when this number is positive, exactly one fewer negative term. -/
theorem leaf_bound (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape) (v : ℕ) :
    Lift (Fin t.numNodes) (play owner row col out t v) (marks out t v) :=
  (realize (I := @Finset.univ (Fin t.numNodes) _) owner row col out t v (by simp)).lift

/-- A row asks for one bit of the entire column word. -/
def index (r : ℕ) (i : Fin r) (j : Finset (Fin r)) : ℝ :=
  if i ∈ j then 1 else 0

end LeafExtension

namespace LeafConsumer

open Finset LeafExtension
variable {ι X Y : Type} [DecidableEq ι]

/-- Group equal supports while preserving the evaluation at every input. -/
theorem group_count (P : List (Finset ι)) (T : Finset ι) :
    (∑ S ∈ T.powerset, (P.count S : ℝ)) = tally P T := by
  induction P with
  | nil => simp [tally]
  | cons U P ih =>
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_powerset, ih]
    simp [tally,bit,add_comm]

def coef (P N : List (Finset ι)) (S : Finset ι) : ℝ :=
  (P.count S : ℝ) - N.count S

theorem recover (P N : List (Finset ι)) (T : Finset ι) :
    ∑ S ∈ T.powerset, coef P N S = tally P T - tally N T := by
  simp only [coef,Finset.sum_sub_distrib,group_count]

theorem support_card [Fintype ι] (P N : List (Finset ι)) :
    (univ.filter (fun S : Finset ι => S ≠ ∅ ∧ coef P N S ≠ 0)).card ≤
        P.length + N.length := by
  have h : univ.filter (fun S : Finset ι => S ≠ ∅ ∧ coef P N S ≠ 0) ⊆
      (P ++ N).toFinset := by
    intro S hs
    by_contra e
    simp only [List.mem_toFinset,List.mem_append,not_or] at e
    exact (mem_filter.mp hs).2.2 (by simp [coef, List.count_eq_zero_of_not_mem e.1,
      List.count_eq_zero_of_not_mem e.2])
  exact (card_le_card h).trans (by simpa using List.toFinset_card_le (l := P ++ N))

end LeafConsumer

namespace RealLeaf

open Finset LeafExtension LeafConsumer

variable {ι X Y : Type} [DecidableEq ι]

def value (a : Finset ι → ℝ) (T : Finset ι) := ∑ S ∈ T.powerset, a S

def terms [Fintype ι] (a : Finset ι → ℝ) :=
  univ.filter (fun S => S ≠ ∅ ∧ a S ≠ 0)

def lit [Fintype ι] (a : Finset ι → ℝ) (U : Finset ι) :=
  (terms a).filter fun S => S ⊆ U

/-- Cost of the extension is measured after cancellations, with
arbitrary real coefficients, arbitrary dimension and free constant. -/
def HasSize (M : X → Y → ℝ) (n : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Finset (Fin k) → ℝ)
    (x : X → Finset (Fin k)) (y : Y → Finset (Fin k)),
    (∀ T, value a T = 0 ∨ value a T = 1) ∧
    (∀ i j, M i j = value a (x i ∩ y j)) ∧ (terms a).card ≤ n

/-- For any fixed column label, the pattern distinguishes every possible
column output. The dimension need not be comparable to sparsity. -/
theorem activate [Fintype ι] (a : Finset ι → ℝ) (U : Finset ι) :
    (∑ S ∈ lit a U, a S) + a ∅ = value a U := by
  have es : insert ∅ (lit a U) ⊆ U.powerset := by
    intro S hs
    rcases mem_insert.mp hs with rfl|h
    · exact mem_powerset.mpr (empty_subset _)
    exact mem_powerset.mpr (mem_filter.mp h).2
  have h : (∅ : Finset ι) ∉ lit a U := by simp [lit,terms]
  rw [add_comm,← sum_insert h]
  refine sum_subset es ?_
  intro S hs hn
  simp only [mem_insert,lit,terms,mem_filter,mem_univ,true_and,mem_powerset.mp hs,
    and_true,not_or] at hn
  by_contra e
  exact hn.2 ⟨hn.1,e⟩

theorem light_inter [Fintype ι] (a : Finset ι → ℝ) (x y : Finset ι) :
    lit a (x ∩ y) = (lit a y).filter (· ⊆ x) := by
  ext S
  simp only [lit,mem_filter,subset_inter_iff]
  tauto

theorem same [Fintype ι] {a : Finset ι → ℝ} {y z : Finset ι}
    (e : lit a y = lit a z) (x : Finset ι) :
    value a (x ∩ y) = value a (x ∩ z) := by
  rw [← activate,← activate,light_inter,light_inter,e]

def limit (n : ℕ) : ℕ := 2^((n+1)/2) + 2^(n/2)

def PatternLimit : Prop :=
  ∀ (I X : Type) [DecidableEq I] [Fintype X] [DecidableEq X]
    (S : Finset I) (m : I → Finset X) (w : I → ℝ),
    Set.InjOn m (↑S : Set I) →
    (∀ i ∈ S, w i ≠ 0) →
    (∀ T : Finset X, (∑ i ∈ S.filter (fun i => m i ⊆ T), w i) = 0 ∨
      (∑ i ∈ S.filter (fun i => m i ⊆ T), w i) = 1) →
    (univ.image (fun T : Finset X => S.filter (fun i => m i ⊆ T))).card < limit S.card

theorem pattern_cap (h : PatternLimit) [Fintype ι] (a : Finset ι → ℝ)
    (b : ∀ T, value a T = 0 ∨ value a T = 1) :
    (univ.image (lit a)).card < limit (terms a).card := by
  have nz : ∀ S ∈ terms a, a S ≠ 0 := fun _ hs => (mem_filter.mp hs).2.2
  have base : a ∅ = 0 ∨ a ∅ = 1 := by simpa [value] using b ∅
  rcases base with hc|hc
  · refine h _ _ (terms a) id a (Set.injOn_id _) nz ?_
    intro T
    have e := activate a T
    rw [hc, add_zero] at e
    change (∑ i ∈ lit a T, a i) = 0 ∨ (∑ i ∈ lit a T, a i) = 1
    rw [e]
    exact b T
  · refine h _ _ (terms a) id (fun S => -a S) (Set.injOn_id _)
      (fun S hs => neg_ne_zero.mpr (nz _ hs)) ?_
    intro T
    change (∑ i ∈ lit a T, -a i) = 0 ∨ (∑ i ∈ lit a T, -a i) = 1
    rw [sum_neg_distrib]
    have e := activate a T
    rw [hc] at e
    rcases b T with r|r
    · right; linarith
    · left; linarith

/-- Distinct columns need distinct patterns. -/
theorem column_bound (h : PatternLimit) [Fintype Y] [Fintype ι]
    {M : X → Y → ℝ} (diff : ∀ j k, (∀ i, M i j = M i k) → j = k)
    (a : Finset ι → ℝ) (x : X → Finset ι) (y : Y → Finset ι)
    (hb : ∀ T, value a T = 0 ∨ value a T = 1)
    (he : ∀ i j, M i j = value a (x i ∩ y j)) :
    Fintype.card Y < limit (terms a).card := by
  have inj : Function.Injective (fun j => lit a (y j)) := by
    intro j k h
    apply diff
    intro i
    rw [he,he,same h]
  have sub : univ.image (fun j => lit a (y j)) ⊆ univ.image (lit a) := by
    intro T hT
    obtain ⟨j,_,rfl⟩ := mem_image.mp hT
    exact mem_image_of_mem _ (mem_univ _)
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at c
  exact lt_of_le_of_lt c (pattern_cap h a hb)

theorem exact_lower (h : PatternLimit) (p n : ℕ) (hp : HasSize (index p) n) :
    2*p-1 ≤ n := by
  obtain ⟨k,a,x,y,hb,he,hn⟩ := hp
  have hc := column_bound (M := index p) h (by
    intro u v huv
    ext i
    have f := huv i
    by_cases hi : i ∈ u <;> by_cases hj : i ∈ v <;> simp [index,hi,hj] at f ⊢) a x y hb he
  rw [Fintype.card_finset,Fintype.card_fin] at hc
  by_contra! bad
  have left := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show ((terms a).card+1)/2 ≤ p-1 by omega)
  have right := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show (terms a).card/2 ≤ p-1 by omega)
  have eu : 2^p = 2^(p-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega)]
  unfold limit at hc
  omega

theorem universal (p n : ℕ) (bound : 2*p-1 ≤ n)
    (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape) (he : marks out t 1 ≤ p) :
    HasSize (play owner row col out t 1) n := by
  obtain ⟨x,y,P,N,hp,hn,_,hb,hm⟩ := leaf_bound owner row col out t 1
  refine ⟨t.numNodes,coef P N,x,y,?_,?_,(support_card P N).trans (by omega)⟩
  · intro T
    simpa only [value,recover] using hb T
  · intro i j
    exact (hm i j).trans (recover P N _).symm

end RealLeaf

/-!
# The joint depth and two-colour tradeoff

The estimate treats both colours symmetrically. A balanced tree on an
arbitrary positive number of addresses realizes the exact threshold.
-/

namespace ColorLeaf

open Finset LeafExtension RealLeaf

variable {X Y : Type}

def flipOut (out : ℕ → Bool) (v : ℕ) := !(out v)

theorem split_mass (out : ℕ → Bool) (t : Shape) (v : ℕ) :
    marks out t v + marks (flipOut out) t v = t.numLeaves := by
  induction t generalizing v with
  | nil => cases h : out v <;> simp [marks,flipOut,h,BinaryTree.numLeaves]
  | node z l r a b =>
    rw [BinaryTree.numLeaves,← a (2*v),← b (2*v+1)]
    simp only [marks]
    omega

theorem total (t : Shape) : t.numLeaves ≤ 2^t.height := by
  induction t with
  | nil => exact le_rfl
  | node z l r a b =>
    rw [BinaryTree.numLeaves,BinaryTree.height,pow_succ,mul_two]
    exact Nat.add_le_add (a.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (b.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem flip_play (o : ℕ → Bool) (x : ℕ → X → Bool) (y : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape) (v : ℕ) (i : X) (j : Y) :
    play o x y (flipOut out) t v i j = 1 - play o x y out t v i j := by
  induction t generalizing v with
  | nil => cases h : out v <;> simp [play,flipOut,h]
  | node z l r a b =>
    cases h : (if o v then x v i else y v j) <;>
      simp only [play,h,Bool.false_eq_true,↓reduceIte]
    · exact a _
    · exact b _

/-- Constants carry no cost. -/
theorem complement {M : X → Y → ℝ} {n : ℕ}
    (h : HasSize (fun i j => 1 - M i j) n) : HasSize M n := by
  classical
  obtain ⟨k,a,x,y,ok,eval,small⟩ := h
  let b := fun S => (if (∅ : Finset (Fin k)) = S then (1 : ℝ) else 0) - a S
  have flip (T) : value b T = 1 - value a T := by
    simp [value,b,sum_sub_distrib]
  refine ⟨k,b,x,y,?_,?_,?_⟩
  · intro T
    rcases ok T with e|e <;> simp [flip,e]
  · intro i j
    rw [flip,← eval]
    ring
  · have eq : terms b = terms a := by
      ext S
      by_cases e : S = ∅
      · simp [terms,e]
      · simp [terms,b,e,Ne.symm e]
    exact eq ▸ small

theorem produce (o : ℕ → Bool) (x : ℕ → X → Bool) (y : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape) {b p q n : ℕ}
    (h : t.height ≤ b+1) (P : marks out t 1 ≤ p) (Q : marks (flipOut out) t 1 ≤ q)
    (ok : 2 * min (min p q) (2^b) - 1 ≤ n) : HasSize (play o x y out t 1) n := by
  have c := (split_mass out t 1).le.trans
    ((total t).trans (Nat.pow_le_pow_right (by decide) h))
  rw [pow_succ] at c
  by_cases small : marks out t 1 ≤ min (min p q) (2^b)
  · exact universal _ _ ok o x y out t small
  · have hc := universal _ _ ok o x y (flipOut out) t (by omega)
    have u : play o x y (flipOut out) t 1 = fun i j => 1 - play o x y out t 1 i j :=
      funext fun i => funext fun j => flip_play o x y out t 1 i j
    rw [u] at hc
    exact complement hc

/-- Split a nontrivial set as evenly as possible. -/
def half {r : ℕ} (S : Finset (Fin r)) :=
  Classical.choose (exists_subset_card_eq (Nat.div_le_self S.card 2) (s := S))

def rest {r : ℕ} (S : Finset (Fin r)) := S \ half S

theorem spec {r : ℕ} (S : Finset (Fin r)) :
    half S ⊆ S ∧ (half S).card = S.card/2 :=
  Classical.choose_spec (exists_subset_card_eq (Nat.div_le_self S.card 2) (s := S))

/-- Recursive labels of heap addresses. -/
def bucket (r : ℕ) (v : ℕ) : Finset (Fin r) :=
  if h : v ≤ 1 then univ else
    if v % 2 = 0 then half (bucket r (v/2)) else rest (bucket r (v/2))
termination_by v
decreasing_by all_goals omega

theorem children (r v : ℕ) (hv : 0 < v) :
    bucket r (2*v) = half (bucket r v) ∧
    bucket r (2*v+1) = rest (bucket r v) := by
  constructor
  · rw [bucket, dite_eq_right (by omega), ite_eq_left (by omega), show 2*v/2=v by omega]
  · rw [bucket, dite_eq_right (by omega), ite_eq_right (by omega), show (2*v+1)/2=v by omega]

def shape (r : ℕ) : ℕ → ℕ → Shape
  | 0, _ => .node () .nil .nil
  | d+1, v =>
    if (bucket r v).card ≤ 1 then .node () .nil .nil
    else .node () (shape r d (2*v)) (shape r d (2*v+1))

theorem tall (r d v : ℕ) : (shape r d v).height ≤ d+1 := by
  induction d generalizing v with
  | zero => exact le_rfl
  | succ d ih =>
    rw [shape]
    split
    · exact show 1 ≤ d+1+1 by omega
    · rw [BinaryTree.height]
      exact Nat.succ_le_succ (max_le (ih _) (ih _))

def tag (v : ℕ) := decide (v % 2 = 1)
def owner (r v : ℕ) := decide (1 < (bucket r v).card)
def test (r v : ℕ) (x : Fin r) := decide (x ∉ half (bucket r v))
def read (r v : ℕ) (y : Finset (Fin r)) := decide (bucket r v ⊆ y)

def Good (r v : ℕ) (t : Shape) : Prop :=
  marks tag t v = (bucket r v).card ∧ marks (flipOut tag) t v = (bucket r v).card ∧
    ∀ x ∈ bucket r v, ∀ y, play (owner r) (test r) (read r) tag t v x y = index r x y

theorem single (r v : ℕ) (one : (bucket r v).card = 1) : Good r v (.node () .nil .nil) := by
  have z : tag (2*v) = false := decide_eq_false (by omega : ¬ 2*v % 2 = 1)
  have w : tag (2*v+1) = true := decide_eq_true (by omega : (2*v+1) % 2 = 1)
  refine ⟨by simp [marks,z,w,one],by simp [marks,flipOut,z,w,one],?_⟩
  intro x hx y
  have b : bucket r v = {x} := by
    obtain ⟨u,hu⟩ := card_eq_one.mp one
    rw [hu] at hx
    rw [hu,mem_singleton.mp hx]
  have a : owner r v = false := by simp [owner,one]
  simp [play,a,read,b,z,w,index]

theorem merge (r v : ℕ) (hv : 0 < v) (many : 1 < (bucket r v).card)
    (l h : Shape) (a : Good r (2*v) l) (b : Good r (2*v+1) h) :
    Good r v (.node () l h) := by
  obtain ⟨hl,hr⟩ := children r v hv
  have sum : (bucket r (2*v)).card + (bucket r (2*v+1)).card = (bucket r v).card := by
    rw [hl,hr,rest,card_sdiff_of_subset (spec _).1]
    have := (spec (bucket r v)).2
    omega
  refine ⟨(congrArg₂ Nat.add a.1 b.1).trans sum,
    (congrArg₂ Nat.add a.2.1 b.2.1).trans sum,?_⟩
  intro x hx y
  have who : owner r v = true := decide_eq_true many
  by_cases q : x ∈ half (bucket r v)
  · have j : test r v x = false := decide_eq_false (not_not.mpr q)
    simp only [play,who,↓reduceIte,j,Bool.false_eq_true]
    exact a.2.2 x (hl.symm ▸ q) y
  · have j : test r v x = true := decide_eq_true q
    simp only [play,who,↓reduceIte,j]
    exact b.2.2 x (by rw [hr]; exact mem_sdiff.mpr ⟨hx,q⟩) y

theorem balanced (r d v : ℕ) (hv : 0 < v)
    (a : 0 < (bucket r v).card) (b : (bucket r v).card ≤ 2^d) :
    Good r v (shape r d v) := by
  induction d generalizing v with
  | zero =>
    rw [shape]
    exact single r v (le_antisymm b a)
  | succ d ih =>
    rw [shape]
    split
    · rename_i h
      exact single r v (le_antisymm h a)
    · rename_i h
      rw [pow_succ] at b
      obtain ⟨hl,hr⟩ := children r v hv
      obtain ⟨incl,half_sz⟩ := spec (bucket r v)
      have x : (bucket r (2*v)).card = (bucket r v).card/2 := by rw [hl,half_sz]
      have y : (bucket r (2*v+1)).card = (bucket r v).card - (bucket r v).card/2 := by
        rw [hr,rest,card_sdiff_of_subset incl,half_sz]
      exact merge r v hv (by omega) _ _
        (ih _ (by omega) (by omega) (by omega))
        (ih _ (by omega) (by omega) (by omega))

/-- A lookup table with r bits of column data has a protocol with
exactly r leaves of each colour, even when r is not a power of two. -/
theorem lookup (r d : ℕ) (pos : 0 < r) (small : r ≤ 2^d) :
    ∃ t : Shape, t.height ≤ d+1 ∧ marks tag t 1 = r ∧ marks (flipOut tag) t 1 = r ∧
      play (owner r) (test r) (read r) tag t 1 = index r := by
  have start : bucket r 1 = univ := by rw [bucket,dite_eq_left le_rfl]
  have sz : (bucket r 1).card = r := by rw [start,card_univ,Fintype.card_fin]
  obtain ⟨p,q,e⟩ := balanced r d 1 one_pos (sz.symm ▸ pos) (sz.symm ▸ small)
  exact ⟨_,tall r d 1,p.trans sz,q.trans sz,
    funext fun x => funext fun y => e x (by rw [start]; exact mem_univ _) y⟩

def LookupBound : Prop := ∀ r n : ℕ, HasSize (index r) n → 2*r-1 ≤ n

def budget (p q b n : ℕ) : Prop :=
  ∀ (X Y : Type) (o : ℕ → Bool) (x : ℕ → X → Bool) (y : ℕ → Y → Bool)
    (out : ℕ → Bool) (t : Shape), t.height ≤ b+1 →
    marks out t 1 ≤ p → marks (flipOut out) t 1 ≤ q → HasSize (play o x y out t 1) n

/-- Neither dummy addresses nor padding leaves are needed at a nonpower
of two. Both colour budgets and the depth budget can be active. -/
theorem sharp_using (lb : LookupBound) (p q b n : ℕ) :
    budget p q b n ↔ 2 * min (min p q) (2^b) - 1 ≤ n := by
  constructor
  · intro good
    let r := min (min p q) (2^b)
    by_cases z : r = 0
    · change 2*r-1 ≤ n
      simp [z]
    obtain ⟨t,h,P,Q,e⟩ := lookup r b (Nat.pos_of_ne_zero z) (min_le_right _ _)
    have ok := good _ _ (owner r) (test r) (read r) tag t h
      (P.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (Q.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [e] at ok
    exact lb r n ok
  · intro h X Y o x y out t ht a b
    exact produce o x y out t ht a b h

theorem sharp (p q b n : ℕ) :
    budget p q b n ↔ 2 * min (min p q) (2^b) - 1 ≤ n := by
  apply sharp_using _ p q b n
  intro r s h
  refine exact_lower ?_ r s h
  intro I X di fx dx S m w hi hn hb
  have pos : 0 < RealLeaf.limit S.card := by unfold RealLeaf.limit; positivity
  have u := (Conjectures.LogRank.MobiusPatternMaximum S.card (RealLeaf.limit S.card - 1)).mpr
    (by change RealLeaf.limit S.card ≤ _; omega)
  exact lt_of_le_of_lt (u I X S m w rfl hi hn hb) (Nat.sub_lt pos (by decide))

end ColorLeaf

end

theorem Conjectures.LogRank.JointLeafThreshold : (by
  classical
  let marks := fun (out : ℕ → Bool) =>
    BinaryTree.rec (motive := fun _ : BinaryTree Unit => ℕ → ℕ)
      (fun v => if out v then 1 else 0)
      (fun _ _ _ l r v => l (2*v) + r (2*v+1))
  exact ∀ p q b n : ℕ,
    (∀ (X Y : Type) (o : ℕ → Bool) (x : ℕ → X → Bool) (y : ℕ → Y → Bool)
        (out : ℕ → Bool) (t : BinaryTree Unit),
      t.height ≤ b+1 → marks out t 1 ≤ p → marks (fun v => !(out v)) t 1 ≤ q →
      let M := BinaryTree.rec (motive := fun _ : BinaryTree Unit => ℕ → X → Y → ℝ)
        (fun v _ _ => if out v then 1 else 0)
        (fun _ _ _ l r v i j =>
          if (if o v then x v i else y v j) then r (2*v+1) i j else l (2*v) i j) t 1
      ∃ (k : ℕ) (a : Finset (Fin k) → ℝ)
        (u : X → Finset (Fin k)) (w : Y → Finset (Fin k)),
        let f := fun T : Finset (Fin k) => ∑ S ∈ T.powerset, a S
        (∀ T, f T = 0 ∨ f T = 1) ∧
        (∀ i j, M i j = f (u i ∩ w j)) ∧
        (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)).card ≤ n)
      ↔ 2 * min (min p q) (2^b) - 1 ≤ n) := by
  exact ColorLeaf.sharp
