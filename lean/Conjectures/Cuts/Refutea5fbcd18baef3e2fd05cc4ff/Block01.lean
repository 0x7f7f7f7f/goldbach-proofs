import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.Basic
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

noncomputable def chi (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

def deleteVertices (G : SimpleGraph V) (X : Set V) : SimpleGraph (Xᶜ : Set V) :=
  G.induce Xᶜ

noncomputable def loss (G : SimpleGraph V) (X : Set V) : ℕ :=
  chi G - chi (deleteVertices G X)

def VertexCritical (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ x : V, chi (deleteVertices G {x}) + 1 = chi G

def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y : V, G.Adj x y →
    chi (deleteVertices G {x, y}) + 2 = chi G

def kStar : ℕ := 10 * 2 ^ 100 * 3 ^ 95 + 1

def CounterexampleAt (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = k

def MainCounterexampleClaim : Prop :=
  (∀ k : ℕ, kStar ≤ k → CounterexampleAt k) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar ∧
      ∀ x : Fin n, ¬ G.IsUniversal x) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar + 1 ∧
      ∃! x : Fin n, G.IsUniversal x)

theorem colorable_chi (G : SimpleGraph V) [Finite V] : G.Colorable (chi G) :=
  G.colorable_chromaticNumber_of_fintype

theorem chromaticNumber_ne_top (G : SimpleGraph V) [Finite V] :
    G.chromaticNumber ≠ ⊤ := by
  exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨chi G, colorable_chi G⟩

theorem natCast_chi (G : SimpleGraph V) [Finite V] :
    (chi G : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (chromaticNumber_ne_top G)

theorem chi_le_iff_colorable (G : SimpleGraph V) [Finite V] (n : ℕ) :
    chi G ≤ n ↔ G.Colorable n := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← natCast_chi G]
  exact ENat.natCast_le_natCast.symm

theorem chi_le_of_coloring (G : SimpleGraph V) [Finite V]
    {α : Type*} [Fintype α] (C : G.Coloring α) :
    chi G ≤ Fintype.card α :=
  (chi_le_iff_colorable G _).mpr C.colorable

theorem chi_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (f : G →g H) : chi G ≤ chi H :=
  (chi_le_iff_colorable G _).mpr ((colorable_chi H).of_hom f)

theorem chi_congr {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (f : G ≃g H) : chi G = chi H :=
  le_antisymm (chi_le_of_hom f.toHom) (chi_le_of_hom f.symm.toHom)

theorem chi_empty (G : SimpleGraph V) [IsEmpty V] : chi G = 0 := by
  simp [chi, SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]

theorem chi_induce_le (G : SimpleGraph V) [Finite V] (X : Set V) :
    chi (G.induce X) ≤ chi G := by
  apply chi_le_of_hom
  exact ⟨Subtype.val, fun h => h⟩

theorem chi_induce_mono (G : SimpleGraph V) [Finite V] {X Y : Set V}
    (hXY : X ⊆ Y) : chi (G.induce X) ≤ chi (G.induce Y) :=
  chi_le_of_hom (G.induceHomOfLE hXY).toHom

theorem chi_le_used_palette (G : SimpleGraph V) [Fintype V]
    {α : Type*} [DecidableEq α] (C : G.Coloring α) :
    chi G ≤ (Finset.univ.image C).card := by
  let A : Finset α := Finset.univ.image C
  let D : G.Coloring A := SimpleGraph.Coloring.mk
    (fun x => ⟨C x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩)
    (fun h he => C.valid h (congrArg Subtype.val he))
  have h := chi_le_of_coloring G D
  simpa [A] using h

theorem chi_partition_le (G : SimpleGraph V) [Finite V] (X : Set V) :
    chi G ≤ chi (G.induce X) + chi (deleteVertices G X) := by
  classical
  obtain ⟨CX⟩ := colorable_chi (G.induce X)
  obtain ⟨CY⟩ := colorable_chi (deleteVertices G X)
  let col : V → Fin (chi (G.induce X)) ⊕ Fin (chi (deleteVertices G X)) :=
    fun x => if h : x ∈ X then Sum.inl (CX ⟨x, h⟩)
      else Sum.inr (CY ⟨x, h⟩)
  let C : G.Coloring (Fin (chi (G.induce X)) ⊕ Fin (chi (deleteVertices G X))) :=
    SimpleGraph.Coloring.mk col (by
      intro x y hadj he
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
      · exact CX.valid (show (G.induce X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
          (Sum.inl.inj (by simpa only [col, dite_eq_left hx, dite_eq_left hy] using he))
      · simp [col, hx, hy] at he
      · simp [col, hx, hy] at he
      · exact CY.valid (show (deleteVertices G X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
          (Sum.inr.inj (by simpa only [col, dite_eq_right hx, dite_eq_right hy] using he)))
  simpa using chi_le_of_coloring G C

theorem loss_le_chi (G : SimpleGraph V) [Finite V] (X : Set V) :
    loss G X ≤ chi (G.induce X) := by
  have h := chi_partition_le G X
  unfold loss
  omega

theorem loss_add_deleted_chi (G : SimpleGraph V) [Finite V] (X : Set V) :
    loss G X + chi (deleteVertices G X) = chi G := by
  have h := chi_induce_le G Xᶜ
  unfold loss deleteVertices
  omega

theorem chi_induce_singleton_le (G : SimpleGraph V) [Finite V] (x : V) :
    chi (G.induce {x}) ≤ 1 := by
  let C : (G.induce {x}).Coloring (Fin 1) :=
    SimpleGraph.Coloring.mk (fun _ => 0) (by
      intro u v hadj
      have hu : u.val = x := u.property
      have hv : v.val = x := v.property
      change G.Adj u.val v.val at hadj
      rw [hu, hv] at hadj
      exact (G.loopless.irrefl x hadj).elim)
  simpa using chi_le_of_coloring (G.induce {x}) C

theorem chi_delete_singleton_bound (G : SimpleGraph V) [Finite V] (x : V) :
    chi G ≤ chi (deleteVertices G {x}) + 1 := by
  have h := chi_partition_le G ({x} : Set V)
  have h' := chi_induce_singleton_le G x
  omega

theorem chi_induce_pair_le (G : SimpleGraph V) [Finite V] (x y : V) :
    chi (G.induce {x, y}) ≤ 2 := by
  classical
  let C : (G.induce {x, y}).Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v => if v.val = x then 0 else 1) (by
      intro a b hadj he
      have ha : a.val = x ∨ a.val = y := by
        rcases Set.mem_insert_iff.mp a.property with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      have hb : b.val = x ∨ b.val = y := by
        rcases Set.mem_insert_iff.mp b.property with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      change G.Adj a.val b.val at hadj
      by_cases hax : a.val = x <;> by_cases hbx : b.val = x
      · rw [hax, hbx] at hadj
        exact G.loopless.irrefl x hadj
      · simp [hax, hbx] at he
      · simp [hax, hbx] at he
      · rw [ha.resolve_left hax, hb.resolve_left hbx] at hadj
        exact G.loopless.irrefl y hadj)
  simpa using chi_le_of_coloring (G.induce {x, y}) C

theorem chi_delete_pair_bound (G : SimpleGraph V) [Finite V] (x y : V) :
    chi G ≤ chi (deleteVertices G {x, y}) + 2 := by
  have h := chi_partition_le G ({x, y} : Set V)
  have h' := chi_induce_pair_le G x y
  omega

theorem endpoint_critical_of_colorable (G : SimpleGraph V) [Finite V]
    {x y : V} {k : ℕ} (hk : chi G = k + 2)
    (C : (deleteVertices G {x, y}).Colorable k) :
    chi (deleteVertices G {x, y}) + 2 = chi G := by
  have h := (chi_le_iff_colorable (deleteVertices G {x, y}) k).mpr C
  have h' := chi_delete_pair_bound G x y
  omega

end DoubleCritical
end

-- DoubleCritical.PhaseGraph
section
namespace DoubleCritical

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [DecidableEq V]

structure PhaseData (V : Type u) (P : Type v) (B : Type w) (K : Type z)
    [DecidableEq V] where
  block : V → K
  root : P → K
  marks : Finset V
  markedGraph : SimpleGraph V
  special : P → Finset V
  bin : P → B → Finset V
  specialRoot : ∀ π x, x ∈ special π → block x = root π
  marksSameBlock : ∀ x y, x ∈ marks → y ∈ marks → block x = block y
  binAtMostOnePerBlock : ∀ π b x y, x ∈ bin π b → y ∈ bin π b → block x = block y → x = y
  specialBinDisjoint : ∀ π b, Disjoint (special π) (bin π b)
  binsDisjoint : ∀ π b c, b ≠ c → Disjoint (bin π b) (bin π c)
  partition : ∀ π x, x ∈ special π ∨ ∃ b, x ∈ bin π b
  marksSpecialClique : ∀ π x y, x ∈ marks → y ∈ marks → x ∈ special π →
    y ∈ special π → x ≠ y → markedGraph.Adj x y

namespace PhaseData

variable (D : PhaseData V P B K)

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧
    ((x ∈ D.marks ∧ y ∈ D.marks → D.markedGraph.Adj x y) ∧
     (¬(x ∈ D.marks ∧ y ∈ D.marks) → ∀ π b, ¬ (x ∈ D.bin π b ∧ y ∈ D.bin π b)))
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_, ?_⟩
    · intro hm
      exact D.markedGraph.adj_symm (h.2.1 ⟨hm.2, hm.1⟩)
    · intro hm π b he
      exact h.2.2 (fun h' => hm ⟨h'.2,h'.1⟩) π b ⟨he.2,he.1⟩
  loopless := by
    constructor
    intro x hx
    exact hx.1 rfl

theorem adj_marked_iff {x y : V} (hx : x ∈ D.marks) (hy : y ∈ D.marks) :
    D.graph.Adj x y ↔ D.markedGraph.Adj x y := by
  constructor
  · intro h
    exact h.2.1 ⟨hx,hy⟩
  · intro h
    exact ⟨D.markedGraph.ne_of_adj h, fun _ => h, fun hh => (hh ⟨hx,hy⟩).elim⟩

theorem adj_unmarked_pair_iff {x y : V} (h : ¬(x ∈ D.marks ∧ y ∈ D.marks)) :
    D.graph.Adj x y ↔ x ≠ y ∧ ∀ π b, ¬(x ∈ D.bin π b ∧ y ∈ D.bin π b) := by
  constructor
  · intro he
    exact ⟨he.1,he.2.2 h⟩
  · intro he
    exact ⟨he.1,fun hm => (h hm).elim,fun _ => he.2⟩

def Stable (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬D.graph.Adj x y

theorem bin_stable (π : P) (b : B) : D.Stable (D.bin π b) := by
  intro x hx y hy h
  by_cases hm : x ∈ D.marks ∧ y ∈ D.marks
  · exact h.1 (D.binAtMostOnePerBlock π b x y hx hy (D.marksSameBlock x y hm.1 hm.2))
  · exact h.2.2 hm π b ⟨hx,hy⟩

theorem special_clique (π : P) {x y : V}
    (hx : x ∈ D.special π) (hy : y ∈ D.special π) (hne : x ≠ y) : D.graph.Adj x y := by
  refine ⟨hne, ?_, ?_⟩
  · intro hm
    exact D.marksSpecialClique π x y hm.1 hm.2 hx hy hne
  · intro _ ρ b h
    exact hne (D.binAtMostOnePerBlock ρ b x y h.1 h.2
      ((D.specialRoot π x hx).trans (D.specialRoot π y hy).symm))

theorem unique_bin_of_ordinary (π : P) {x : V} (hx : x ∉ D.special π) :
    ∃! b, x ∈ D.bin π b := by
  obtain hs | ⟨b,hb⟩ := D.partition π x
  · exact (hx hs).elim
  · refine ⟨b,hb,?_⟩
    intro c hc
    by_contra hne
    exact Finset.disjoint_left.mp (D.binsDisjoint π c b hne) hc hb

noncomputable def displayedColoring (π : P) :
    D.graph.Coloring ((D.special π) ⊕ B) := by
  classical
  let col : V → (D.special π) ⊕ B :=
    fun x => if h : x ∈ D.special π then Sum.inl ⟨x,h⟩
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  by_cases hx : x ∈ D.special π <;> by_cases hy : y ∈ D.special π
  · have hs : (Sum.inl (⟨x,hx⟩ : ↥(D.special π)) : (D.special π) ⊕ B) =
        Sum.inl (⟨y,hy⟩ : ↥(D.special π)) := by
      simpa only [col,dite_eq_left hx,dite_eq_left hy] using he
    have hxy : (⟨x,hx⟩ : ↥(D.special π)) = ⟨y,hy⟩ := Sum.inl.inj hs
    exact hadj.1 (congrArg (fun z : ↥(D.special π) => z.val) hxy)
  · simp [col,hx,hy] at he
  · simp [col,hx,hy] at he
  · have hs : (Sum.inr (Classical.choose (ExistsUnique.exists
        (D.unique_bin_of_ordinary π hx))) : (D.special π) ⊕ B) =
        Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))) := by
      simpa only [col,dite_eq_right hx,dite_eq_right hy] using he
    have hi : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hx)) =
        Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy)) :=
      Sum.inr.inj hs
    have hb₁ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hx))
    have hb₂ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))
    rw [← hi] at hb₂
    exact D.bin_stable π _ x hb₁ y hb₂ hadj

theorem displayed_chi_le [Finite V] [Fintype B] (π : P) :
    chi D.graph ≤ (D.special π).card + Fintype.card B := by
  simpa using chi_le_of_coloring D.graph (D.displayedColoring π)

end PhaseData
end DoubleCritical
end

-- DoubleCritical.RecognitionConditions
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

variable (D : PhaseData V P B K)

noncomputable def unionBins (I : Finset (P × B)) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i ∈ I, x ∈ D.bin i.1 i.2)

noncomputable def unionWitnesses (_D : PhaseData V P B K) (W : P → B → Finset V) (π : P) (U : Finset B) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ b ∈ U, x ∈ W π b)

def large (S : Finset V) : Prop := 200 ≤ (S \ D.marks).card

noncomputable def recognitionCount (X : Finset V) : ℕ :=
  Finset.univ.sup (fun π : P => (X ∩ D.special π).card)

structure Conditions (p s q h : ℕ) where
  specialCard : ∀ π, (D.special π).card = p
  binCount : Fintype.card B = s
  markedCard : D.marks.card ≤ h
  largeParameters : 2*h ≤ 10*p ∧ 200+h < q
  witness : P → B → Finset V
  witnessCard : ∀ π b, (witness π b).card = q
  witnessSubset : ∀ π b, witness π b ⊆ D.bin π b
  witnessSpecial : ∀ π b x y, x ∈ witness π b → y ∈ D.special π → D.graph.Adj x y
  crossBinIntersection : ∀ π ρ b c, π ≠ ρ → ((D.bin π b) ∩ (D.bin ρ c)).card ≤ 32
  recognize : ∀ S : Finset V, D.Stable S → D.large S →
    ∃! i : P × B, S ⊆ D.bin i.1 i.2
  coverage : ∀ I : Finset (P × B), I.card ≤ 10*p →
    (Finset.univ \ D.unionBins I).card ≤ 2000*p →
    ∃ π : P, 4*(I.filter (fun i => i.1 = π)).card + p > 4*s
  missing : ∀ (π : P) (U : Finset B) (I : Finset (P × B)),
    1 ≤ U.card → 4*U.card ≤ p → I.card ≤ U.card →
    (∀ i ∈ I, i.1 ≠ π) →
    ((D.unionWitnesses witness π U) ∩ D.unionBins I).card < (q-200-h)*U.card

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in

theorem bin_marked_card_le_one (π : P) (b : B) :
    ((D.bin π b) ∩ D.marks).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact D.binAtMostOnePerBlock π b x y (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
    (D.marksSameBlock x y (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in

noncomputable def displayedDeletionColoring (π : P) (X : Finset V) :
    (deleteVertices D.graph (X : Set V)).Coloring (↥(D.special π \ X : Finset V) ⊕ B) := by
  classical
  let col : ((X : Set V)ᶜ : Set V) → ↥(D.special π \ X : Finset V) ⊕ B :=
    fun x => if h : x.val ∈ D.special π then
      Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨h,x.property⟩⟩
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  change D.graph.Adj x.val y.val at hadj
  by_cases hx : x.val ∈ D.special π <;> by_cases hy : y.val ∈ D.special π
  · have hs : (Sum.inl (⟨x.val,Finset.mem_sdiff.mpr ⟨hx,x.property⟩⟩ :
        ↥(D.special π \ X : Finset V)) : ↥(D.special π \ X : Finset V) ⊕ B) =
        Sum.inl (⟨y.val,Finset.mem_sdiff.mpr ⟨hy,y.property⟩⟩ :
          ↥(D.special π \ X : Finset V)) := by
      simpa only [col,dite_eq_left hx,dite_eq_left hy] using he
    have hxy : (⟨x.val,Finset.mem_sdiff.mpr ⟨hx,x.property⟩⟩ :
        ↥(D.special π \ X : Finset V)) = ⟨y.val,Finset.mem_sdiff.mpr ⟨hy,y.property⟩⟩ :=
      Sum.inl.inj hs
    exact hadj.1 (congrArg (fun z : ↥(D.special π \ X : Finset V) => z.val) hxy)
  · simp [col,hx,hy] at he
  · simp [col,hx,hy] at he
  · have hs : (Sum.inr (Classical.choose (ExistsUnique.exists
        (D.unique_bin_of_ordinary π hx))) : ↥(D.special π \ X : Finset V) ⊕ B) =
        Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))) := by
      simpa only [col,dite_eq_right hx,dite_eq_right hy] using he
    have hi : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hx)) =
        Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hy)) :=
      Sum.inr.inj hs
    have hb₁ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hx))
    have hb₂ := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hy))
    rw [← hi] at hb₂
    exact D.bin_stable π _ x.val hb₁ y.val hb₂ hadj

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem deletion_chi_le_displayed (π : P) (X : Finset V) :
    chi (deleteVertices D.graph (X : Set V)) ≤ (D.special π \ X).card + Fintype.card B := by
  have hc := chi_le_of_coloring (deleteVertices D.graph (X : Set V))
    (D.displayedDeletionColoring π X)
  rw [Fintype.card_sum, Fintype.card_coe (D.special π \ X)] at hc
  exact hc

end DoubleCritical.PhaseData
end

-- DoubleCritical.ClassArithmetic
section
namespace DoubleCritical.ClassArithmetic

theorem uncovered_le (p h colors ordinaryOutside markedOutside deleted : ℕ)
    (hc : colors ≤ 10*p) (ho : ordinaryOutside ≤ 199*colors)
    (hm : markedOutside ≤ h) (hd : deleted ≤ h) (hh : 2*h ≤ 10*p) :
    ordinaryOutside + markedOutside + deleted ≤ 2000*p := by
  omega

theorem missing_count_lt (p s represented u : ℕ)
    (hr : represented + u = s) (hc : 4*represented + p > 4*s) :
    4*u < p := by omega

theorem spare_class_count (p s r u represented special remaining total : ℕ)
    (hr : r ≤ p) (hu : u ≤ s)
    (hrep : s-u ≤ represented) (hsp : p-r ≤ special)
    (hparts : represented+special+remaining ≤ total)
    (ht : total ≤ p+s-r) : remaining ≤ u := by omega

theorem forced_foreign_witnesses (q h u small foreign : ℕ)
    (hs : small ≤ 199*u)
    (hcount : (q-1-h)*u ≤ small+foreign) :
    (q-200-h)*u ≤ foreign := by
  have he : q-200-h = q-1-h-199 := by omega
  rw [he, Nat.sub_mul]
  omega

theorem missing_bin_contradiction (q h u small foreign : ℕ)
    (hs : small ≤ 199*u)
    (hcount : (q-1-h)*u ≤ small+foreign)
    (hmissing : foreign < (q-200-h)*u) : False :=
  (Nat.not_lt_of_ge (forced_foreign_witnesses q h u small foreign hs hcount)) hmissing

theorem exact_total_at_no_missing (p s r represented special total : ℕ)
    (hr : r ≤ p) (hrep : s ≤ represented) (hsp : p-r ≤ special)
    (hparts : represented+special ≤ total)
    (ht : total ≤ p+s-r) : total = p+s-r := by omega

end DoubleCritical.ClassArithmetic
end

-- DoubleCritical.LargeClassAssignment
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def classVertices (c : Fin k) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ hx : x ∉ X, C ⟨x,hx⟩ = c)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem mem_classVertices_iff (c : Fin k) (x : V) :
    x ∈ D.classVertices C c ↔ ∃ hx : x ∉ X, C ⟨x,hx⟩ = c := by
  classical
  simp [classVertices]

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem classVertices_stable (c : Fin k) :
    D.Stable (D.classVertices C c) := by
  intro x hx y hy hadj
  obtain ⟨h1,e1⟩ := (D.mem_classVertices_iff C c x).mp hx
  obtain ⟨h2,e2⟩ := (D.mem_classVertices_iff C c y).mp hy
  exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj ⟨x,h1⟩ ⟨y,h2⟩ from hadj) (e1.trans e2.symm)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem survivor_in_class (x : ((X : Set V)ᶜ : Set V)) :
    x.val ∈ D.classVertices C (C x) :=
  (D.mem_classVertices_iff C (C x) x.val).mpr ⟨x.property,rfl⟩

abbrev LargeColors (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k)) :=
  {c : Fin k // D.large (D.classVertices C c)}

noncomputable def assignBin (H : D.Conditions p s q h) (c : D.LargeColors C) : P × B :=
  Classical.choose (ExistsUnique.exists (H.recognize _ (D.classVertices_stable C c.val) c.property))

omit [Fintype P] [DecidableEq B] in
theorem class_subset_assigned (H : D.Conditions p s q h) (c : D.LargeColors C) :
    D.classVertices C c.val ⊆ D.bin (D.assignBin C H c).1 (D.assignBin C H c).2 :=
  Classical.choose_spec (ExistsUnique.exists (H.recognize _ (D.classVertices_stable C c.val) c.property))

noncomputable def assignedBins (H : D.Conditions p s q h) : Finset (P × B) := by
  classical
  exact Finset.univ.image (D.assignBin C H)

omit [Fintype P] in
theorem assignedBins_card_le (H : D.Conditions p s q h) :
    (D.assignedBins C H).card ≤ k := by
  classical
  unfold assignedBins
  exact Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le (fun c : Fin k => D.large (D.classVertices C c))).trans (by simp))

noncomputable def smallColors : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun c => ¬D.large (D.classVertices C c))

noncomputable def smallUnmarkedUnion : Finset V := by
  classical
  exact (D.smallColors C).biUnion (fun c => D.classVertices C c \ D.marks)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem smallUnmarkedUnion_card_le : (D.smallUnmarkedUnion C).card ≤ 199*k := by
  classical
  have hu : (D.smallColors C).card ≤ k := by
    simpa using (D.smallColors C).card_le_univ
  have ha : (D.smallUnmarkedUnion C).card ≤ (D.smallColors C).card*199 :=
    Finset.card_biUnion_le_card_mul _ _ _ (by
      intro c hc
      have hsmall : ¬D.large (D.classVertices C c) := (Finset.mem_filter.mp hc).2
      unfold large at hsmall
      omega)
  omega

omit [Fintype P] in

theorem uncovered_subset (H : D.Conditions p s q h) :
    (Finset.univ \ D.unionBins (D.assignedBins C H)) ⊆
      D.smallUnmarkedUnion C ∪ D.marks ∪ X := by
  classical
  intro x hx
  by_cases hX : x ∈ X
  · exact Finset.mem_union_right _ hX
  · by_cases hm : x ∈ D.marks
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    · let v : ((X : Set V)ᶜ : Set V) := ⟨x,hX⟩
      let c := C v
      have hc : x ∈ D.classVertices C c := D.survivor_in_class C v
      have hsmall : ¬D.large (D.classVertices C c) := by
        intro hl
        let a : D.LargeColors C := ⟨c,hl⟩
        have hbin : x ∈ D.bin (D.assignBin C H a).1 (D.assignBin C H a).2 :=
          D.class_subset_assigned C H a hc
        have hmemb : D.assignBin C H a ∈ D.assignedBins C H := by
          exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
        have hcovered : x ∈ D.unionBins (D.assignedBins C H) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.assignBin C H a,hmemb,hbin⟩⟩
        exact (Finset.mem_sdiff.mp hx).2 hcovered
      have hs : c ∈ D.smallColors C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsmall⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨c,hs,Finset.mem_sdiff.mpr ⟨hc,hm⟩⟩))

omit [Fintype P] in
theorem uncovered_card_le (H : D.Conditions p s q h) (hk : k ≤ 10*p) (hX : X.card ≤ h) :
    (Finset.univ \ D.unionBins (D.assignedBins C H)).card ≤ 2000*p := by
  have hu := Finset.card_le_card (D.uncovered_subset C H)
  have h₁ := Finset.card_union_le (D.smallUnmarkedUnion C) D.marks
  have h₂ := Finset.card_union_le (D.smallUnmarkedUnion C ∪ D.marks) X
  have h₃ := ClassArithmetic.uncovered_le p h k (D.smallUnmarkedUnion C).card D.marks.card X.card
    hk (D.smallUnmarkedUnion_card_le C) H.markedCard hX H.largeParameters.1
  omega

omit [Fintype P] in

theorem represented_phase (H : D.Conditions p s q h) (hk : k ≤ 10*p) (hX : X.card ≤ h) :
    ∃ π : P, 4*((D.assignedBins C H).filter (fun i => i.1 = π)).card+p > 4*s :=
  H.coverage _ ((D.assignedBins_card_le C H).trans hk) (D.uncovered_card_le C H hk hX)

end DoubleCritical.PhaseData
end

-- DoubleCritical.RepresentedClasses
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] [DecidableEq B] in
noncomputable def phaseLargeColors : Finset (D.LargeColors C) := by
  classical
  exact Finset.univ.filter (fun c => (D.assignBin C H c).1 = π)

omit [Fintype P] [DecidableEq B] in
noncomputable def representedColors : Finset (Fin k) := by
  classical
  exact (D.phaseLargeColors C H π).image Subtype.val

omit [Fintype P] in
noncomputable def representedBins : Finset (P × B) :=
  (D.assignedBins C H).filter (fun i => i.1 = π)

omit [Fintype P] in
theorem representedBins_eq_image :
    D.representedBins C H π = (D.phaseLargeColors C H π).image (D.assignBin C H) := by
  classical
  ext i
  constructor
  · intro hi
    have h₁ := (Finset.mem_filter.mp hi).1
    have h₂ := (Finset.mem_filter.mp hi).2
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h₁
    exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hc] using h₂⟩,hc⟩
  · intro hi
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,he⟩,?_⟩
    exact he ▸ (Finset.mem_filter.mp hc).2

omit [Fintype P] in
theorem representedBins_card_le_colors :
    (D.representedBins C H π).card ≤ (D.representedColors C H π).card := by
  classical
  rw [D.representedBins_eq_image C H π, representedColors,
    Finset.card_image_of_injective _ Subtype.val_injective]
  exact Finset.card_image_le

omit [Fintype P] in
theorem representedBins_card_le_total :
    (D.representedBins C H π).card ≤ s := by
  classical
  let f : P × B → B := Prod.snd
  have hinj : Set.InjOn f (D.representedBins C H π : Set (P × B)) := by
    intro a ha b hb hab
    have h₁ : a.1 = π := (Finset.mem_filter.mp ha).2
    have h₂ : b.1 = π := (Finset.mem_filter.mp hb).2
    exact Prod.ext (h₁.trans h₂.symm) hab
  have he := Finset.card_image_iff.mpr hinj
  rw [← he]
  exact le_trans ((D.representedBins C H π).image f).card_le_univ (le_of_eq H.binCount)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def survivingSpecialColors : Finset (Fin k) := by
  classical
  exact (Finset.univ : Finset (↥(D.special π \ X : Finset V))).image
    (fun a => C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem specialColoring_injective :
    Function.Injective (fun a : ↥(D.special π \ X : Finset V) => C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩) := by
  intro a b he
  apply Subtype.ext
  by_contra hne
  exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj
    ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ ⟨b.val,(Finset.mem_sdiff.mp b.property).2⟩ from
    D.special_clique π (Finset.mem_sdiff.mp a.property).1 (Finset.mem_sdiff.mp b.property).1 hne) he

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem survivingSpecialColors_card :
    (D.survivingSpecialColors C π).card = (D.special π \ X).card := by
  classical
  unfold survivingSpecialColors
  rw [Finset.card_image_of_injective _ (D.specialColoring_injective C π)]
  rw [Finset.card_univ, Fintype.card_coe (D.special π \ X)]

omit [Fintype P] [DecidableEq B] in
theorem represented_special_disjoint :
    Disjoint (D.representedColors C H π) (D.survivingSpecialColors C π) := by
  classical
  apply Finset.disjoint_left.mpr
  intro d hd hs
  obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hd
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
  have hphase : (D.assignBin C H c).1 = π := (Finset.mem_filter.mp hc).2
  have hmem : a.val ∈ D.classVertices C c.val :=
    (D.mem_classVertices_iff C c.val a.val).mpr ⟨(Finset.mem_sdiff.mp a.property).2,ha.trans hce.symm⟩
  have hbin := D.class_subset_assigned C H c hmem
  rw [hphase] at hbin
  exact Finset.disjoint_left.mp (D.specialBinDisjoint π (D.assignBin C H c).2)
    (Finset.mem_sdiff.mp a.property).1 hbin

omit [Fintype P] [DecidableEq B] in
noncomputable def spareColors : Finset (Fin k) :=
  Finset.univ \ (D.representedColors C H π ∪ D.survivingSpecialColors C π)

omit [Fintype P] [DecidableEq B] in
theorem spareColors_card_add :
    (D.spareColors C H π).card + (D.representedColors C H π).card +
      (D.survivingSpecialColors C π).card = k := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (D.representedColors C H π ∪ D.survivingSpecialColors C π))
  rw [Finset.card_union_of_disjoint (D.represented_special_disjoint C H π)] at hc
  change (D.spareColors C H π).card + _ = _ at hc
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

end DoubleCritical.PhaseData
end

-- DoubleCritical.MissingWitnesses
section
open scoped BigOperators
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] in
noncomputable def presentNames : Finset B :=
  (D.representedBins C H π).image Prod.snd

omit [Fintype P] in
noncomputable def missingNames : Finset B := Finset.univ \ D.presentNames C H π

omit [Fintype P] in
theorem presentNames_card :
    (D.presentNames C H π).card = (D.representedBins C H π).card := by
  classical
  unfold presentNames
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he

omit [Fintype P] in
theorem missingNames_card_add :
    (D.missingNames C H π).card + (D.representedBins C H π).card = s := by
  have ha := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D.presentNames C H π))
  change (D.missingNames C H π).card + _ = _ at ha
  simpa [D.presentNames_card C H π,H.binCount] using ha

omit [Fintype P] [DecidableEq B] in
def survivingWitnesses (b : B) : Finset V := (H.witness π b \ D.marks) \ X

omit [Fintype P] [DecidableEq B] in
theorem survivingWitnesses_card_ge (hX : X.card ≤ h) (b : B) :
    q-1-h ≤ (D.survivingWitnesses (X:=X) H π b).card := by
  have hc : (D.marks ∩ H.witness π b).card ≤ 1 := by
    rw [Finset.inter_comm]
    exact (Finset.card_le_card (fun x hx =>
      Finset.mem_inter.mpr ⟨H.witnessSubset π b (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩)).trans
      (D.bin_marked_card_le_one π b)
  have h₁ := Finset.card_sdiff (s:=D.marks) (t:=H.witness π b)
  rw [H.witnessCard π b] at h₁
  have h₂ := Finset.card_le_card_sdiff_add_card (s:=H.witness π b \ D.marks) (t:=X)
  change q-1-h ≤ ((H.witness π b \ D.marks) \ X).card
  omega

omit [Fintype P] in
theorem survivingWitnesses_pairwise :
    (D.missingNames C H π : Set B).PairwiseDisjoint (D.survivingWitnesses (X:=X) H π) := by
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hxb : x ∈ D.bin π b := H.witnessSubset π b (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hxc : x ∈ D.bin π c := H.witnessSubset π c (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
  exact Finset.disjoint_left.mp (D.binsDisjoint π b c hbc) hxb hxc

omit [Fintype P] in
noncomputable def allMissingWitnesses : Finset V :=
  (D.missingNames C H π).biUnion (D.survivingWitnesses (X:=X) H π)

omit [Fintype P] in
theorem allMissingWitnesses_card_ge (hX : X.card ≤ h) :
    (q-1-h)*(D.missingNames C H π).card ≤ (D.allMissingWitnesses C H π).card := by
  classical
  rw [allMissingWitnesses,Finset.card_biUnion (D.survivingWitnesses_pairwise C H π)]
  calc
    _ = ∑ b ∈ D.missingNames C H π, (q-1-h) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => D.survivingWitnesses_card_ge H π hX b)

omit [Fintype P] in

theorem missing_witness_spare (b : B) (hb : b ∈ D.missingNames C H π)
    {x : V} (hx : x ∈ D.survivingWitnesses (X:=X) H π b) :
    C ⟨x,(Finset.mem_sdiff.mp hx).2⟩ ∈ D.spareColors C H π := by
  classical
  let v : ((X : Set V)ᶜ : Set V) := ⟨x,(Finset.mem_sdiff.mp hx).2⟩
  have hw : x ∈ H.witness π b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hbin : x ∈ D.bin π b := H.witnessSubset π b hw
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hm
  rcases Finset.mem_union.mp hm with hrep | hspecial
  · obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hrep
    have hphase : (D.assignBin C H c).1 = π := (Finset.mem_filter.mp hc).2
    have hmem : x ∈ D.classVertices C c.val :=
      (D.mem_classVertices_iff C c.val x).mpr ⟨v.property,hce.symm⟩
    have hbin' := D.class_subset_assigned C H c hmem
    rw [hphase] at hbin'
    have he : b = (D.assignBin C H c).2 := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint π b _ hn) hbin hbin'
    have ha : D.assignBin C H c ∈ D.assignedBins C H :=
      Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
    have ha' : D.assignBin C H c ∈ D.representedBins C H π :=
      Finset.mem_filter.mpr ⟨ha,hphase⟩
    have hpres : b ∈ D.presentNames C H π := Finset.mem_image.mpr ⟨_,ha',he.symm⟩
    exact (Finset.mem_sdiff.mp hb).2 hpres
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hspecial
    exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj v
      ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ from
      H.witnessSpecial π b x a.val hw (Finset.mem_sdiff.mp a.property).1) ha.symm

end DoubleCritical.PhaseData
end

-- DoubleCritical.MissingContradiction
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] [DecidableEq B] in
noncomputable def spareSmall : Finset (Fin k) := by
  classical
  exact (D.spareColors C H π).filter (fun c => ¬D.large (D.classVertices C c))

omit [Fintype P] [DecidableEq B] in
noncomputable def spareSmallUnion : Finset V := by
  classical
  exact (D.spareSmall C H π).biUnion (fun c => D.classVertices C c \ D.marks)

omit [Fintype P] [DecidableEq B] in
theorem spareSmallUnion_card_le :
    (D.spareSmallUnion C H π).card ≤ 199*(D.spareColors C H π).card := by
  classical
  have hc : (D.spareSmall C H π).card ≤ (D.spareColors C H π).card :=
    Finset.card_filter_le _ _
  have ha : (D.spareSmallUnion C H π).card ≤ (D.spareSmall C H π).card*199 :=
    Finset.card_biUnion_le_card_mul _ _ _ (by
      intro c hc
      have hsmall : ¬D.large (D.classVertices C c) := (Finset.mem_filter.mp hc).2
      unfold large at hsmall
      omega)
  omega

omit [Fintype P] [DecidableEq B] in
noncomputable def spareLarge : Finset (D.LargeColors C) := by
  classical
  exact Finset.univ.filter (fun c => c.val ∈ D.spareColors C H π)

omit [Fintype P] in
noncomputable def foreignBins : Finset (P × B) := by
  classical
  exact (D.spareLarge C H π).image (D.assignBin C H)

omit [Fintype P] [DecidableEq B] in
theorem spareLarge_card_le :
    (D.spareLarge C H π).card ≤ (D.spareColors C H π).card := by
  classical
  calc
    _ = ((D.spareLarge C H π).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card (by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp ha).2)

omit [Fintype P] in
theorem foreignBins_card_le :
    (D.foreignBins C H π).card ≤ (D.spareColors C H π).card :=
  Finset.card_image_le.trans (D.spareLarge_card_le C H π)

omit [Fintype P] in
theorem foreignBins_ne_phase (i : P × B) (hi : i ∈ D.foreignBins C H π) :
    i.1 ≠ π := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
  intro hphase
  have hp : a ∈ D.phaseLargeColors C H π :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,hphase]⟩
  have hr : a.val ∈ D.representedColors C H π :=
    Finset.mem_image.mpr ⟨a,hp,rfl⟩
  have hs : a.val ∈ D.spareColors C H π := (Finset.mem_filter.mp ha).2
  exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hr)

omit [Fintype P] in
theorem allMissingWitnesses_subset :
    D.allMissingWitnesses C H π ⊆ D.spareSmallUnion C H π ∪
      (D.unionWitnesses H.witness π (D.missingNames C H π) ∩ D.unionBins (D.foreignBins C H π)) := by
  classical
  intro x hx
  obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp hx
  let v : ((X : Set V)ᶜ : Set V) := ⟨x,(Finset.mem_sdiff.mp hx').2⟩
  let d := C v
  have hsp : d ∈ D.spareColors C H π := D.missing_witness_spare C H π b hb hx'
  have hm : x ∈ D.classVertices C d := D.survivor_in_class C v
  have hmark : x ∉ D.marks := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2
  by_cases hl : D.large (D.classVertices C d)
  · let a : D.LargeColors C := ⟨d,hl⟩
    have ha : a ∈ D.spareLarge C H π := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsp⟩
    have ha' : D.assignBin C H a ∈ D.foreignBins C H π := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hbin : x ∈ D.bin (D.assignBin C H a).1 (D.assignBin C H a).2 :=
      D.class_subset_assigned C H a hm
    have hw : x ∈ H.witness π b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).1
    have hu : x ∈ D.unionWitnesses H.witness π (D.missingNames C H π) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,hb,hw⟩⟩
    have hf : x ∈ D.unionBins (D.foreignBins C H π) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.assignBin C H a,ha',hbin⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,hf⟩)
  · have hd : d ∈ D.spareSmall C H π := Finset.mem_filter.mpr ⟨hsp,hl⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨d,hd,Finset.mem_sdiff.mpr ⟨hm,hmark⟩⟩)

omit [Fintype P] in
theorem missing_zero_of_spare_bound (hX : X.card ≤ h)
    (hfrac : 4*(D.missingNames C H π).card ≤ p)
    (hsp : (D.spareColors C H π).card ≤ (D.missingNames C H π).card) :
    (D.missingNames C H π).card = 0 := by
  classical
  by_contra hne
  let u := (D.missingNames C H π).card
  let foreign := ((D.unionWitnesses H.witness π (D.missingNames C H π)) ∩
      D.unionBins (D.foreignBins C H π)).card
  have hpos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hne
  have hs : (D.spareSmallUnion C H π).card ≤ 199*u :=
    (D.spareSmallUnion_card_le C H π).trans (by omega)
  have hu := Finset.card_le_card (D.allMissingWitnesses_subset C H π)
  have hU := Finset.card_union_le (D.spareSmallUnion C H π)
    ((D.unionWitnesses H.witness π (D.missingNames C H π)) ∩ D.unionBins (D.foreignBins C H π))
  have hl := D.allMissingWitnesses_card_ge C H π hX
  have hcount : (q-1-h)*u ≤ (D.spareSmallUnion C H π).card+foreign := by
    exact hl.trans (hu.trans hU)
  have hforeign := H.missing π (D.missingNames C H π) (D.foreignBins C H π)
    hpos hfrac ((D.foreignBins_card_le C H π).trans hsp) (D.foreignBins_ne_phase C H π)
  exact ClassArithmetic.missing_bin_contradiction q h u _ foreign hs hcount hforeign

end DoubleCritical.PhaseData
end

-- DoubleCritical.Join
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact H.adj_symm h
  loopless := by
    constructor
    intro x
    cases x with
    | inl a => exact G.loopless.irrefl a
    | inr b => exact H.loopless.irrefl b

@[simp] theorem join_adj_inl (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) :
    (join G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem join_adj_inr (G : SimpleGraph V) (H : SimpleGraph W) (x y : W) :
    (join G H).Adj (.inr x) (.inr y) ↔ H.Adj x y := Iff.rfl

@[simp] theorem join_adj_cross (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    (join G H).Adj (.inl x) (.inr y) := True.intro

@[simp] theorem join_adj_cross_rev (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    (join G H).Adj (.inr y) (.inl x) := True.intro

theorem join_connected (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] : (join G H).Connected := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl v, ?_⟩
  intro x
  cases x with
  | inl u =>
    exact (join_adj_cross G H v w).reachable.trans (join_adj_cross_rev G H u w).reachable
  | inr z => exact (join_adj_cross G H v z).reachable

def restrictJoinLeft {G : SimpleGraph V} {H : SimpleGraph W} {α : Type*}
    (C : (join G H).Coloring α) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (fun h => C.valid h)

def restrictJoinRight {G : SimpleGraph V} {H : SimpleGraph W} {α : Type*}
    (C : (join G H).Coloring α) : H.Coloring α :=
  SimpleGraph.Coloring.mk (fun y => C (Sum.inr y)) (fun h => C.valid h)

theorem join_palettes_disjoint {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] {α : Type*} [DecidableEq α]
    (C : (join G H).Coloring α) :
    Disjoint (Finset.univ.image (restrictJoinLeft C))
      (Finset.univ.image (restrictJoinRight C)) := by
  apply Finset.disjoint_left.mpr
  intro c hL hR
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hL
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hR
  exact C.valid (join_adj_cross G H x y) (hx.trans hy.symm)

theorem chi_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] : chi (join G H) = chi G + chi H := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨CG⟩ := colorable_chi G
    obtain ⟨CH⟩ := colorable_chi H
    let C : (join G H).Coloring (Fin (chi G) ⊕ Fin (chi H)) :=
      SimpleGraph.Coloring.mk
        (Sum.elim (fun x => Sum.inl (CG x)) (fun y => Sum.inr (CH y))) (by
          intro x y hadj he
          cases x with
          | inl x =>
            cases y with
            | inl y => exact CG.valid hadj (Sum.inl.inj he)
            | inr y => cases he
          | inr x =>
            cases y with
            | inl y => cases he
            | inr y => exact CH.valid hadj (Sum.inr.inj he))
    simpa using chi_le_of_coloring (join G H) C
  · obtain ⟨C⟩ := colorable_chi (join G H)
    let A := Finset.univ.image (restrictJoinLeft C)
    let B := Finset.univ.image (restrictJoinRight C)
    have hA : chi G ≤ A.card := chi_le_used_palette G (restrictJoinLeft C)
    have hB : chi H ≤ B.card := chi_le_used_palette H (restrictJoinRight C)
    have hd : Disjoint A B := join_palettes_disjoint C
    have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
    have hle : (A ∪ B).card ≤ chi (join G H) := by
      simpa using (A ∪ B).card_le_univ
    omega

def cone (G : SimpleGraph V) : SimpleGraph (V ⊕ PUnit) :=
  join G (⊥ : SimpleGraph PUnit)

theorem chi_cone (G : SimpleGraph V) [Finite V] : chi (cone G) = chi G + 1 := by
  rw [cone, chi_join]
  simp [chi, SimpleGraph.chromaticNumber_bot]

theorem cone_connected (G : SimpleGraph V) : (cone G).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inr PUnit.unit, ?_⟩
  intro x
  cases x with
  | inl u => exact (join_adj_cross_rev G (⊥ : SimpleGraph PUnit) u PUnit.unit).reachable
  | inr z =>
    have hz : z = PUnit.unit := Subsingleton.elim _ _
    rw [hz]

end DoubleCritical
end

-- DoubleCritical.DeletionJoin
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

def joinVertexSet (X : Set V) (Y : Set W) : Set (V ⊕ W) :=
  {z | match z with
    | Sum.inl x => x ∈ X
    | Sum.inr y => y ∈ Y}

def deleteJoinIso (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Set V) (Y : Set W) :
    deleteVertices (join G H) (joinVertexSet X Y) ≃g
      join (deleteVertices G X) (deleteVertices H Y) where
  toEquiv := @Equiv.subtypeSum V W (fun z => z ∈ (joinVertexSet X Y)ᶜ)
  map_rel_iff' := by
    rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> rfl

theorem chi_delete_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (X : Set V) (Y : Set W) :
    chi (deleteVertices (join G H) (joinVertexSet X Y)) =
      chi (deleteVertices G X) + chi (deleteVertices H Y) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite ↥(Xᶜ : Set V)
  let _ := Fintype.ofFinite ↥(Yᶜ : Set W)
  rw [chi_congr (deleteJoinIso G H X Y), chi_join]

theorem loss_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (X : Set V) (Y : Set W) :
    loss (join G H) (joinVertexSet X Y) = loss G X + loss H Y := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hG := loss_add_deleted_chi G X
  have hH := loss_add_deleted_chi H Y
  have hJ := loss_add_deleted_chi (join G H) (joinVertexSet X Y)
  rw [chi_delete_join, chi_join] at hJ
  omega

theorem chi_delete_empty (G : SimpleGraph V) [Finite V] :
    chi (deleteVertices G ∅) = chi G := by
  have he : (∅ : Set V)ᶜ = Set.univ := by
    ext x
    change (¬ x ∈ (∅ : Set V)) ↔ x ∈ (Set.univ : Set V)
    simp
  rw [deleteVertices, he]
  exact chi_congr (G.induceUnivIso)

theorem chi_delete_univ (G : SimpleGraph V) [Finite V] :
    chi (deleteVertices G Set.univ) = 0 := by
  let _ : IsEmpty (Set.univᶜ : Set V) := ⟨fun x => x.property (Set.mem_univ _)⟩
  exact chi_empty (deleteVertices G Set.univ)

theorem chi_delete_join_pair_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x y : V) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W), Sum.inl y}) =
      chi (deleteVertices G {x, y}) + chi H := by
  have hset : ({Sum.inl x, Sum.inl y} : Set (V ⊕ W)) =
      joinVertexSet {x, y} ∅ := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_pair_right (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x y : W) :
    chi (deleteVertices (join G H) {(Sum.inr x : V ⊕ W), Sum.inr y}) =
      chi G + chi (deleteVertices H {x, y}) := by
  have hset : ({Sum.inr x, Sum.inr y} : Set (V ⊕ W)) =
      joinVertexSet ∅ {x, y} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_pair_cross (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : V) (y : W) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W), Sum.inr y}) =
      chi (deleteVertices G {x}) + chi (deleteVertices H {y}) := by
  have hset : ({Sum.inl x, Sum.inr y} : Set (V ⊕ W)) =
      joinVertexSet {x} {y} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join]

theorem chi_delete_join_singleton_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : V) :
    chi (deleteVertices (join G H) {(Sum.inl x : V ⊕ W)}) =
      chi (deleteVertices G {x}) + chi H := by
  have hset : ({Sum.inl x} : Set (V ⊕ W)) = joinVertexSet {x} ∅ := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem chi_delete_join_singleton_right (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (x : W) :
    chi (deleteVertices (join G H) {(Sum.inr x : V ⊕ W)}) =
      chi G + chi (deleteVertices H {x}) := by
  have hset : ({Sum.inr x} : Set (V ⊕ W)) = joinVertexSet ∅ {x} := by
    ext z
    cases z <;> simp [joinVertexSet]
  rw [hset, chi_delete_join, chi_delete_empty]

theorem join_complete_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    join G H = ⊤ ↔ G = ⊤ ∧ H = ⊤ := by
  constructor
  · intro h
    constructor
    · ext x y
      have h' := congrArg (fun J : SimpleGraph (V ⊕ W) => J.Adj (Sum.inl x) (Sum.inl y)) h
      simpa using Iff.of_eq h'
    · ext x y
      have h' := congrArg (fun J : SimpleGraph (V ⊕ W) => J.Adj (Sum.inr x) (Sum.inr y)) h
      simpa using Iff.of_eq h'
  · rintro ⟨rfl, rfl⟩
    ext x y
    cases x <;> cases y <;> simp [join]

end DoubleCritical
end

-- DoubleCritical.DeterministicLoss
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ}

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem recognitionCount_ge (X : Finset V) (π : P) :
    (X ∩ D.special π).card ≤ D.recognitionCount X := by
  unfold recognitionCount
  exact Finset.le_sup (f := fun ρ : P => (X ∩ D.special ρ).card) (Finset.mem_univ π)

omit [DecidableEq B] in
theorem recognitionCount_le (H : D.Conditions p s q h) (X : Finset V) : D.recognitionCount X ≤ p := by
  unfold recognitionCount
  apply Finset.sup_le
  intro π _
  exact (Finset.card_le_card Finset.inter_subset_right).trans (by rw [H.specialCard])

omit [Fintype P] [DecidableEq B] in
theorem displayedDeletionCard (H : D.Conditions p s q h) (π : P) (X : Finset V) :
    (D.special π \ X).card = p - (X ∩ D.special π).card := by
  rw [Finset.card_sdiff,H.specialCard]

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem exists_max_phase [Nonempty P] (X : Finset V) :
    ∃ π : P, D.recognitionCount X = (X ∩ D.special π).card := by
  classical
  obtain ⟨π,_,he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P)
    Finset.univ_nonempty (fun π => (X ∩ D.special π).card)
  exact ⟨π,he⟩

omit [DecidableEq B] in
theorem deletion_chi_upper (H : D.Conditions p s q h) [Nonempty P] (X : Finset V) :
    chi (deleteVertices D.graph (X : Set V)) ≤ p+s-D.recognitionCount X := by
  obtain ⟨π,hπ⟩ := D.exists_max_phase X
  have hc := D.deletion_chi_le_displayed π X
  rw [D.displayedDeletionCard H π X,H.binCount,← hπ] at hc
  have hr := D.recognitionCount_le H X
  omega

theorem deletion_chi_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) (X : Finset V) (hX : X.card ≤ h) :
    chi (deleteVertices D.graph (X : Set V)) = p+s-D.recognitionCount X := by
  classical
  let k := chi (deleteVertices D.graph (X : Set V))
  obtain ⟨C⟩ := colorable_chi (deleteVertices D.graph (X : Set V))
  have hk : k ≤ p+s-D.recognitionCount X := D.deletion_chi_upper H X
  have hk10 : k ≤ 10*p := by omega
  obtain ⟨π,hπ⟩ := D.represented_phase C H hk10 hX
  let r := D.recognitionCount X
  let u := (D.missingNames C H π).card
  let represented := (D.representedColors C H π).card
  let special := (D.survivingSpecialColors C π).card
  let spare := (D.spareColors C H π).card
  have hr : r ≤ p := D.recognitionCount_le H X
  have huadd : u + (D.representedBins C H π).card = s := D.missingNames_card_add C H π
  have hu : u ≤ s := by omega
  have hrep : s-u ≤ represented := by
    have he : (D.representedBins C H π).card ≤ represented :=
      D.representedBins_card_le_colors C H π
    omega
  have hfrac : 4*u ≤ p := by
    change 4*(D.representedBins C H π).card+p>4*s at hπ
    omega
  have hspecial : p-r ≤ special := by
    rw [show special = (D.survivingSpecialColors C π).card from rfl,
      D.survivingSpecialColors_card C π,D.displayedDeletionCard H π X]
    exact Nat.sub_le_sub_left (D.recognitionCount_ge X π) _
  have hparts : spare+represented+special = k := D.spareColors_card_add C H π
  have hspare : spare ≤ u :=
    ClassArithmetic.spare_class_count p s r u represented special spare k
      hr hu hrep hspecial (by omega) hk
  have hu0 : u=0 := D.missing_zero_of_spare_bound C H π hX hfrac hspare
  exact ClassArithmetic.exact_total_at_no_missing p s r represented special k hr
    (by omega) hspecial (by omega) hk

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem recognitionCount_empty : D.recognitionCount (∅ : Finset V) = 0 := by
  simp [recognitionCount]

theorem chi_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) : chi D.graph = p+s := by
  have he : ((∅ : Finset V) : Set V) = (∅ : Set V) := Finset.coe_empty
  have hc : chi (deleteVertices D.graph ((∅ : Finset V) : Set V)) =
      chi (deleteVertices D.graph (∅ : Set V)) :=
    congrArg (fun X : Set V => chi (deleteVertices D.graph X)) he
  calc
    chi D.graph = chi (deleteVertices D.graph (∅ : Set V)) :=
      (chi_delete_empty D.graph).symm
    _ = chi (deleteVertices D.graph ((∅ : Finset V) : Set V)) := hc.symm
    _ = p+s-D.recognitionCount (∅ : Finset V) := D.deletion_chi_exact H hs ∅ (by simp)
    _ = p+s := by rw [D.recognitionCount_empty,Nat.sub_zero]

theorem loss_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) (X : Finset V) (hX : X.card ≤ h) :
    loss D.graph (X : Set V) = D.recognitionCount X := by
  rw [loss,D.chi_exact H hs,D.deletion_chi_exact H hs X hX]
  have hr := D.recognitionCount_le H X
  omega

end DoubleCritical.PhaseData
end

-- DoubleCritical.OptimalPhase
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in
theorem optimal_phase_no_spare (hs : s=9*p) (hk : k=p+s) :
    ∃ π : P, (D.missingNames C H π).card=0 ∧ (D.spareColors C H π).card=0 ∧
      (D.representedColors C H π).card=s ∧ (D.survivingSpecialColors C π).card=p := by
  classical
  have hk10 : k ≤ 10*p := by omega
  obtain ⟨π,hπ⟩ := D.represented_phase C H hk10 (by simp)
  let u := (D.missingNames C H π).card
  let represented := (D.representedColors C H π).card
  let special := (D.survivingSpecialColors C π).card
  let spare := (D.spareColors C H π).card
  have hU : u+(D.representedBins C H π).card=s := D.missingNames_card_add C H π
  have hrep : s-u≤represented := by
    have he : (D.representedBins C H π).card ≤ represented :=
      D.representedBins_card_le_colors C H π
    omega
  have hfrac : 4*u ≤ p := by
    change 4*(D.representedBins C H π).card+p>4*s at hπ
    omega
  have hspecial : special=p := by
    rw [show special=(D.survivingSpecialColors C π).card from rfl,
      D.survivingSpecialColors_card C π]
    simp [H.specialCard]
  have hparts : spare+represented+special=k := D.spareColors_card_add C H π
  have hspare : spare≤u := by omega
  have hu0 : u=0 := D.missing_zero_of_spare_bound C H π (by simp) hfrac hspare
  exact ⟨π,hu0,by omega,by omega,hspecial⟩

omit [Fintype P] [DecidableEq B] in

theorem witness_uses_own_bin (π : P)
    (hsp : (D.spareColors C H π).card=0)
    (b : B) {x : V} (hw : x ∈ H.witness π b) :
    ∃ c : D.LargeColors C, c.val=C ⟨x,by simp⟩ ∧
      D.assignBin C H c=(π,b) := by
  classical
  let v : (((∅ : Finset V) : Set V)ᶜ : Set V) := ⟨x,by simp⟩
  let d := C v
  have hnos : d ∉ D.spareColors C H π := by
    intro hd
    have hp := Finset.card_pos.mpr (show (D.spareColors C H π).Nonempty from ⟨d,hd⟩)
    omega
  have hcol : d ∈ D.representedColors C H π ∪ D.survivingSpecialColors C π := by
    by_contra hn
    exact hnos (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  rcases Finset.mem_union.mp hcol with hrep | hspecial
  · obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hrep
    have hphase : (D.assignBin C H c).1=π := (Finset.mem_filter.mp hc).2
    have hmem : x ∈ D.classVertices C c.val := (D.mem_classVertices_iff C c.val x).mpr ⟨v.property,hce.symm⟩
    have hbin := D.class_subset_assigned C H c hmem
    rw [hphase] at hbin
    have hb : (D.assignBin C H c).2=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint π _ b hn) hbin (H.witnessSubset π b hw)
    exact ⟨c,hce,Prod.ext hphase hb⟩
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hspecial
    exact (C.valid
      (show (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj v
        ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ from
        H.witnessSpecial π b x a.val hw (Finset.mem_sdiff.mp a.property).1) ha.symm).elim

end DoubleCritical.PhaseData
end

-- DoubleCritical.UniqueOptimalClasses
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in
theorem unique_color_assigned_bin (π : P)
    (hmissing : (D.missingNames C H π).card=0)
    (hrep : (D.representedColors C H π).card=s) (b : B) :
    ∃! c : D.LargeColors C, D.assignBin C H c=(π,b) := by
  classical
  have hb : b ∈ D.presentNames C H π := by
    by_contra hn
    have hmem : b ∈ D.missingNames C H π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
    have hp := Finset.card_pos.mpr (show (D.missingNames C H π).Nonempty from ⟨b,hmem⟩)
    omega
  obtain ⟨i,hi,hib⟩ := Finset.mem_image.mp hb
  have hip : i.1=π := (Finset.mem_filter.mp hi).2
  have he : i=(π,b) := Prod.ext hip hib
  rw [D.representedBins_eq_image C H π] at hi
  obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hi
  have hbin : (D.representedBins C H π).card=s := by
    have h := D.missingNames_card_add C H π
    omega
  have hcolor : (D.phaseLargeColors C H π).card=s := by
    calc
      _ = (D.representedColors C H π).card := by
        rw [representedColors,Finset.card_image_of_injective _ Subtype.val_injective]
      _ = s := hrep
  have hcard : ((D.phaseLargeColors C H π).image (D.assignBin C H)).card =
      (D.phaseLargeColors C H π).card := by
    rw [← D.representedBins_eq_image C H π,hbin,hcolor]
  have hinj : Set.InjOn (D.assignBin C H) (D.phaseLargeColors C H π : Set (D.LargeColors C)) :=
    Finset.card_image_iff.mp hcard
  refine ⟨c,hce.trans he,?_⟩
  intro a ha
  have hm : a ∈ D.phaseLargeColors C H π :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ha]⟩
  exact hinj hm hc (ha.trans (hce.trans he).symm)

omit [Fintype P] in

theorem exact_optimal_bin_class (π : P)
    (hmissing : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s) (b : B) :
    ∃ c : Fin k, D.classVertices C c ⊆ D.bin π b ∧ H.witness π b ⊆ D.classVertices C c := by
  obtain ⟨c,hc,huniq⟩ := D.unique_color_assigned_bin H C π hmissing hrep b
  refine ⟨c.val,?_,?_⟩
  · have h := D.class_subset_assigned C H c
    simpa [hc] using h
  · intro x hx
    obtain ⟨a,ha,he⟩ := D.witness_uses_own_bin H C π hsp b hx
    have hsame : a=c := huniq a he
    exact (D.mem_classVertices_iff C c.val x).mpr ⟨by simp,by rw [← hsame,ha]⟩

omit [Fintype P] [DecidableEq B] in

theorem every_nonbin_color_has_special (π : P)
    (hsp : (D.spareColors C H π).card=0) (c : Fin k)
    (hn : c ∉ D.representedColors C H π) :
    ∃ a : ↥(D.special π \ (∅ : Finset V) : Finset V),
      C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩=c := by
  classical
  have hs : c ∈ D.survivingSpecialColors C π := by
    by_contra hnot
    have hc : c ∈ D.spareColors C H π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hu =>
        (Finset.mem_union.mp hu).elim hn hnot⟩
    have hp := Finset.card_pos.mpr (show (D.spareColors C H π).Nonempty from ⟨c,hc⟩)
    omega
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
  exact ⟨a,ha⟩

end DoubleCritical.PhaseData
end

-- DoubleCritical.TypeWitnesses
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

structure Types where
  blockType : K → Bool
  witnessesBoth : ∀ π b i, 2 ≤ ((H.witness π b).filter (fun x => blockType (D.block x)=i)).card
  eachVertexSpecial : ∀ x : V, ∃ π, x ∈ D.special π
  specialAtLeastTwo : 2 ≤ p

variable (T : D.Types H) {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in

theorem root_type_meets_every_color (hs : s=9*p) (hk : k=p+s) :
    ∃ i : Bool, ∀ c : Fin k, ∃ x : V, T.blockType (D.block x)=i ∧ C ⟨x,by simp⟩=c := by
  classical
  obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C hs hk
  refine ⟨T.blockType (D.root π),?_⟩
  intro c
  by_cases hc : c ∈ D.representedColors C H π
  · obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
    have hphase : (D.assignBin C H a).1=π := (Finset.mem_filter.mp ha).2
    let b := (D.assignBin C H a).2
    have hw := T.witnessesBoth π b (T.blockType (D.root π))
    have hne : ((H.witness π b).filter (fun x => T.blockType (D.block x)=T.blockType (D.root π))).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := hne
    have hxw := (Finset.mem_filter.mp hx).1
    have hxt := (Finset.mem_filter.mp hx).2
    obtain ⟨a',ha',hea'⟩ := D.witness_uses_own_bin H C π hsp b hxw
    obtain ⟨u,hu,huniq⟩ := D.unique_color_assigned_bin H C π hm hrep b
    have hea : D.assignBin C H a=(π,b) := Prod.ext hphase rfl
    have hsame : a'=a := (huniq a' hea').trans (huniq a hea).symm
    exact ⟨x,hxt,ha'.symm.trans ((congrArg Subtype.val hsame).trans hac)⟩
  · obtain ⟨a,ha⟩ := D.every_nonbin_color_has_special H C π hsp c hc
    have hroot : D.block a.val=D.root π := D.specialRoot π a.val (Finset.mem_sdiff.mp a.property).1
    exact ⟨a.val,congrArg T.blockType hroot,ha⟩

omit [Fintype P] [DecidableEq B] in

theorem another_special_same_type (z : V) :
    ∃ π w, z ∈ D.special π ∧ w ∈ D.special π ∧ z ≠ w ∧
      T.blockType (D.block z)=T.blockType (D.block w) := by
  obtain ⟨π,hz⟩ := T.eachVertexSpecial z
  classical
  have hp : 2 ≤ (D.special π).card := by rw [H.specialCard]; exact T.specialAtLeastTwo
  have hc : 0 < ((D.special π).erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hc
  have hw' := Finset.mem_erase.mp hw
  exact ⟨π,w,hz,hw'.2,Ne.symm hw'.1,congrArg T.blockType
    ((D.specialRoot π z hz).trans (D.specialRoot π w hw'.2).symm)⟩

end DoubleCritical.PhaseData
end

-- DoubleCritical.RequestLabels
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (ρ : P) (X : Finset V)

def ordinaryTarget : Finset V := X \ D.special ρ

noncomputable def relevantBins : Finset B := by
  classical
  exact Finset.univ.filter (fun b => ((D.bin ρ b) ∩ D.ordinaryTarget ρ X).Nonempty)

noncomputable def remainders : Finset (Finset V) := by
  classical
  exact (D.relevantBins ρ X).image (fun b => D.bin ρ b \ X)

def singletonLabels (_D : PhaseData V P B K) : Finset (Finset V) :=
  Finset.univ.image (fun x : V => ({x} : Finset V))

noncomputable def allowedLabels : Finset (Finset V) :=
  D.singletonLabels ∪ D.remainders ρ X

noncomputable def badSpecials : Finset V := by
  classical
  exact (D.special ρ \ X).filter
    (fun v => ∃ y ∈ D.ordinaryTarget ρ X, ¬D.graph.Adj v y)

noncomputable def targetRequests : Finset (Finset V) :=
  D.remainders ρ X ∪ (D.badSpecials ρ X).image (fun v => ({v} : Finset V))

def outsideSingletons (π : P) : Finset (Finset V) :=
  (Finset.univ \ D.special π).image (fun v => ({v} : Finset V))

noncomputable def otherObstruction (π : P) : Finset (Finset V) := by
  classical
  exact D.outsideSingletons π ∪ (D.remainders ρ X).filter (fun L => Disjoint L (D.special π))

def targetObstruction (L : Finset V) : Finset (Finset V) :=
  D.outsideSingletons ρ ∪ {L}

def singletonsOf (_D : PhaseData V P B K) (S : Finset V) : Finset (Finset V) := S.image (fun x => ({x} : Finset V))

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem remainder_in_label {b : B} (hb : b ∈ D.relevantBins ρ X) :
    D.bin ρ b \ X ∈ D.allowedLabels ρ X :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem label_meets_block_once {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hblock : D.block x=D.block y) : x=y := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    exact D.binAtMostOnePerBlock ρ b x y (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hblock

omit [Fintype P] [DecidableEq B] in
include H in

theorem remainder_card_ge (hX : X.card ≤ h) {L : Finset V} (hL : L ∈ D.remainders ρ X) :
    q-h ≤ L.card := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hL
  have hq : q ≤ (D.bin ρ b).card :=
    (H.witnessCard ρ b).symm.le.trans (Finset.card_le_card (H.witnessSubset ρ b))
  have hc := Finset.card_le_card_sdiff_add_card (s:=D.bin ρ b) (t:=X)
  omega

omit [Fintype P] [DecidableEq P] [DecidableEq B] in

theorem targetRequests_allowed :
    D.targetRequests ρ X ⊆ D.allowedLabels ρ X := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact Finset.mem_union_right _ h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem outsideSingletons_allowed (π : P) :
    D.outsideSingletons π ⊆ D.allowedLabels ρ X := by
  intro L hL
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hL
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem otherObstruction_allowed (π : P) :
    D.otherObstruction ρ X π ⊆ D.allowedLabels ρ X := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact D.outsideSingletons_allowed ρ X π h
  · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem targetObstruction_allowed {L : Finset V} (hL : L ∈ D.targetRequests ρ X) :
    D.targetObstruction ρ L ⊆ D.allowedLabels ρ X := by
  intro M hm
  rcases Finset.mem_union.mp hm with h | h
  · exact D.outsideSingletons_allowed ρ X ρ h
  · rw [Finset.mem_singleton.mp h]
    exact D.targetRequests_allowed ρ X hL

omit [Fintype P] [DecidableEq B] in
include H in

theorem exists_surviving_outside (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ v ∈ D.special ρ \ X, v ∉ D.special π := by
  classical
  have hsurv : p-h ≤ (D.special ρ \ X).card := by
    have hc := Finset.card_le_card_sdiff_add_card (s:=D.special ρ) (t:=X)
    rw [H.specialCard] at hc
    omega
  by_contra hn
  have hsub : D.special ρ \ X ⊆ D.special π ∩ D.special ρ := by
    intro v hv
    have hmem : v ∈ D.special π := by
      by_contra hno
      exact hn ⟨v,hv,hno⟩
    exact Finset.mem_inter.mpr ⟨hmem,(Finset.mem_sdiff.mp hv).1⟩
  exact (Nat.not_lt_of_ge (hsurv.trans (Finset.card_le_card hsub))) hsep

omit [Fintype P] [DecidableEq B] in
include H in

theorem target_hits_other_obstruction (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ L, L ∈ D.singletonsOf (D.special ρ \ X) ∧ L ∈ D.otherObstruction ρ X π := by
  obtain ⟨v,hv,hno⟩ := D.exists_surviving_outside H ρ X hX π hsep
  refine ⟨{v}, Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hno⟩,rfl⟩)

end DoubleCritical.PhaseData
end

-- DoubleCritical.RequestBounds
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (ρ : P) (X : Finset V)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem relevantBins_card_le_target :
    (D.relevantBins ρ X).card ≤ (D.ordinaryTarget ρ X).card := by
  classical
  let f : ↥(D.relevantBins ρ X : Finset B) → ↥(D.ordinaryTarget ρ X : Finset V) := fun b =>
    ⟨Classical.choose (Finset.mem_filter.mp b.property).2,
      (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp b.property).2)).2⟩
  have hinj : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    by_contra hne
    have h1 := (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp b.property).2)).1
    have h2 := (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp c.property).2)).1
    have hh := congrArg (fun x : ↥(D.ordinaryTarget ρ X : Finset V) => x.val) he
    change (f b).val ∈ D.bin ρ b.val at h1
    change (f c).val ∈ D.bin ρ c.val at h2
    rw [←hh] at h2
    exact Finset.disjoint_left.mp (D.binsDisjoint ρ b.val c.val hne) h1 h2
  simpa using Fintype.card_le_of_injective f hinj

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem remainder_count_le (hX : X.card ≤ h) :
    (D.remainders ρ X).card ≤ h :=
  Finset.card_image_le.trans ((D.relevantBins_card_le_target ρ X).trans
    ((Finset.card_le_card (Finset.sdiff_subset (s:=X) (t:=D.special ρ))).trans hX))

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem allowedLabels_count_le (hX : X.card ≤ h) :
    (D.allowedLabels ρ X).card ≤ Fintype.card V+h := by
  have hs : D.singletonLabels.card ≤ Fintype.card V := by
    exact Finset.card_image_le.trans (by simp)
  have hu := Finset.card_union_le D.singletonLabels (D.remainders ρ X)
  have hr := D.remainder_count_le ρ X hX
  change (D.singletonLabels ∪ D.remainders ρ X).card ≤ _
  omega

noncomputable def sharedSpecialsInPhase (θ : P) (y : V) : Finset V := by
  classical
  exact (D.special ρ).filter (fun v => ∃ b, v ∈ D.bin θ b ∧ y ∈ D.bin θ b)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem sharedSpecialsInPhase_card_le_one (θ : P) (y : V) :
    (D.sharedSpecialsInPhase ρ θ y).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have hvs := (Finset.mem_filter.mp hv).1
  have hws := (Finset.mem_filter.mp hw).1
  obtain ⟨b,hvb,hyb⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨c,hwc,hyc⟩ := (Finset.mem_filter.mp hw).2
  have he : b=c := by
    by_contra hn
    exact Finset.disjoint_left.mp (D.binsDisjoint θ b c hn) hyb hyc
  subst c
  exact D.binAtMostOnePerBlock θ b v w hvb hwc
    ((D.specialRoot ρ v hvs).trans (D.specialRoot ρ w hws).symm)

noncomputable def badForVertex (y : V) : Finset V := by
  classical
  exact (D.special ρ \ X).filter (fun v => ¬D.graph.Adj v y)

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem badForVertex_subset {y : V} (hy : y ∈ D.ordinaryTarget ρ X) :
    D.badForVertex ρ X y ⊆ D.marks ∪
      (Finset.univ : Finset P).biUnion (fun θ => D.sharedSpecialsInPhase ρ θ y) := by
  classical
  intro v hv
  have hvs : v ∈ D.special ρ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have hna : ¬D.graph.Adj v y := (Finset.mem_filter.mp hv).2
  have hne : v ≠ y := fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ hvs)
  by_cases hm : v ∈ D.marks
  · exact Finset.mem_union_left _ hm
  · have he := D.adj_unmarked_pair_iff (x:=v) (y:=y) (fun h' => hm h'.1)
    have hh : ∃ θ b, v ∈ D.bin θ b ∧ y ∈ D.bin θ b := by
      by_contra hn
      exact hna (he.mpr ⟨hne,fun θ b hx => hn ⟨θ,b,hx⟩⟩)
    obtain ⟨θ,b,hvb,hyb⟩ := hh
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨θ,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hvs,⟨b,hvb,hyb⟩⟩⟩)

omit [DecidableEq B] in
include H in
theorem badForVertex_card_le {y : V} (hy : y ∈ D.ordinaryTarget ρ X) :
    (D.badForVertex ρ X y).card ≤ Fintype.card P+h := by
  classical
  have hu : ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y).card ≤ Fintype.card P := by
    simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset P)
      (fun θ => D.sharedSpecialsInPhase ρ θ y) 1 (fun θ _ => D.sharedSpecialsInPhase_card_le_one ρ θ y))
  have hs := Finset.card_le_card (D.badForVertex_subset ρ X hy)
  have hc := Finset.card_union_le D.marks ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y)
  have hm := H.markedCard
  omega

omit [DecidableEq B] in
include H in
theorem badSpecials_card_le (hX : X.card ≤ h) :
    (D.badSpecials ρ X).card ≤ h*(Fintype.card P+h) := by
  classical
  have hsub : D.badSpecials ρ X ⊆ (D.ordinaryTarget ρ X).biUnion (D.badForVertex ρ X) := by
    intro v hv
    obtain ⟨y,hy,hna⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hna⟩⟩
  have hY : (D.ordinaryTarget ρ X).card ≤ h := (Finset.card_le_card Finset.sdiff_subset).trans hX
  calc
    _ ≤ ((D.ordinaryTarget ρ X).biUnion (D.badForVertex ρ X)).card := Finset.card_le_card hsub
    _ ≤ (D.ordinaryTarget ρ X).card*(Fintype.card P+h) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun y hy => D.badForVertex_card_le H ρ X hy)
    _ ≤ _ := Nat.mul_le_mul_right _ hY

omit [DecidableEq B] in
include H in
theorem targetRequests_count_le (hX : X.card ≤ h) :
    (D.targetRequests ρ X).card ≤ h+h*(Fintype.card P+h) := by
  have hr := D.remainder_count_le ρ X hX
  have hb := D.badSpecials_card_le H ρ X hX
  have hi : ((D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤
      (D.badSpecials ρ X).card := Finset.card_image_le
  have hu := Finset.card_union_le (D.remainders ρ X) ((D.badSpecials ρ X).image (fun v => ({v}:Finset V)))
  change (D.remainders ρ X ∪ (D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤ _
  omega

noncomputable def allObstructions : Finset (Finset (Finset V)) :=
  ((Finset.univ.erase ρ).image (D.otherObstruction ρ X)) ∪
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))

omit [DecidableEq B] in
include H in
theorem obstruction_count_le (hX : X.card ≤ h) :
    (D.allObstructions ρ X).card ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  have ho : ((Finset.univ.erase ρ).image (D.otherObstruction ρ X)).card ≤ Fintype.card P :=
    Finset.card_image_le.trans (by simp)
  have ht : ((D.targetRequests ρ X).image (D.targetObstruction ρ)).card ≤ h+h*(Fintype.card P+h) :=
    Finset.card_image_le.trans (D.targetRequests_count_le H ρ X hX)
  have hu := Finset.card_union_le ((Finset.univ.erase ρ).image (D.otherObstruction ρ X))
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))
  change (((Finset.univ.erase ρ).image (D.otherObstruction ρ X)) ∪
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))).card ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  omega

end DoubleCritical.PhaseData
end

-- DoubleCritical.RequestTransversals
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

structure Separators (conditions : D.Conditions p s q h) where
  hpos : 1 ≤ h
  specialTwice : ∀ z : V, ∃ π θ, π ≠ θ ∧ z ∈ D.special π ∧ z ∈ D.special θ
  separateTwice : ∀ z w : V, z ≠ w → ∃ π θ, π ≠ θ ∧
    z ∈ D.special π ∧ w ∉ D.special π ∧ z ∈ D.special θ ∧ w ∉ D.special θ
  overlap : ∀ π θ, π ≠ θ → ((D.special π) ∩ (D.special θ)).card < p-h

variable (S : D.Separators H) (ρ : P) (X : Finset V)

def Hits (A B : Finset (Finset V)) : Prop := ∃ L, L ∈ A ∧ L ∈ B

noncomputable def targetTransversal :
    Finset (Finset V) := D.remainders ρ X ∪ D.singletonsOf (D.special ρ \ X)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem targetTransversal_contains_A :
    D.targetRequests ρ X ⊆ D.targetTransversal ρ X := by
  classical
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,rfl⟩)

omit [DecidableEq B] in
include H S in
theorem targetTransversal_hits (hX : X.card ≤ h) :
    ∀ A ∈ D.allObstructions ρ X, Hits (D.targetTransversal ρ X) A := by
  classical
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp h
    have hne := (Finset.mem_erase.mp hπ).1
    obtain ⟨L,hL,hB⟩ := D.target_hits_other_obstruction H ρ X hX π (S.overlap π ρ hne)
    exact ⟨L,Finset.mem_union_right _ hL,hB⟩
  · obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp h
    exact ⟨L,D.targetTransversal_contains_A ρ X hL,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩

omit [Fintype P] [DecidableEq B] in
include H S in

theorem choose_phase_avoiding_label {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) := by
  classical
  by_cases hex : ∃ w ∈ L, D.block w=D.block z
  · obtain ⟨w,hw,hwz⟩ := hex
    have hne : z≠w := fun he => hz (he.symm ▸ hw)
    obtain ⟨π,θ,hπθ,hzπ,hwπ,hzθ,hwθ⟩ := S.separateTwice z w hne
    have avoid (τ : P) (hzτ : z ∈ D.special τ) (hwτ : w ∉ D.special τ) :
        Disjoint L (D.special τ) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      have hvz : D.block v = D.block z :=
        (D.specialRoot τ v hvs).trans (D.specialRoot τ z hzτ).symm
      have he := D.label_meets_block_once ρ X hL hv hw (hvz.trans hwz.symm)
      exact hwτ (he ▸ hvs)
    by_cases hπ : π=ρ
    · exact ⟨θ,fun e => hπθ (hπ.trans e.symm),hzθ,avoid θ hzθ hwθ⟩
    · exact ⟨π,hπ,hzπ,avoid π hzπ hwπ⟩
  · obtain ⟨π,θ,hπθ,hzπ,hzθ⟩ := S.specialTwice z
    have avoid (τ : P) (hzτ : z ∈ D.special τ) : Disjoint L (D.special τ) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact hex ⟨v,hv,(D.specialRoot τ v hvs).trans (D.specialRoot τ z hzτ).symm⟩
    by_cases hπ : π=ρ
    · exact ⟨θ,fun e => hπθ (hπ.trans e.symm),hzθ,avoid θ hzθ⟩
    · exact ⟨π,hπ,hzπ,avoid π hzπ⟩

omit [Fintype P] [DecidableEq P] [DecidableEq B] in

theorem label_hits_own_phase {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (π : P) (hd : Disjoint L (D.special π)) : L ∈ D.otherObstruction ρ X π := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    have hn : v ∉ D.special π := fun hp => Finset.disjoint_left.mp hd (Finset.mem_singleton.mpr rfl) hp
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hd⟩)

noncomputable def incidenceTransversal (L : Finset V) (z : V) (π : P) :
    Finset (Finset V) := insert L (D.singletonsOf (D.special π \ {z}))

omit [DecidableEq B] in
include H S in
theorem incidenceTransversal_hits {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) ∧
      ∀ A ∈ D.allObstructions ρ X, Hits (D.incidenceTransversal L z π) A := by
  classical
  obtain ⟨π,hπ,hzπ,hd⟩ := D.choose_phase_avoiding_label H S ρ X hL z hz
  refine ⟨π,hπ,hzπ,hd,?_⟩
  intro A hA
  have hdel : ({z} : Finset V).card ≤ h := by simpa using S.hpos
  rcases Finset.mem_union.mp hA with ha | ha
  · obtain ⟨θ,hθ,rfl⟩ := Finset.mem_image.mp ha
    by_cases he : θ=π
    · subst θ
      exact ⟨L,Finset.mem_insert_self _ _,D.label_hits_own_phase ρ X hL π hd⟩
    · obtain ⟨w,hw,houtside⟩ := D.exists_surviving_outside H π {z} hdel θ (S.overlap θ π he)
      have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
        Finset.mem_image.mpr ⟨w,hw,rfl⟩
      have hB : ({w}:Finset V) ∈ D.outsideSingletons θ :=
        Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
      exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩
  · obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,houtside⟩ := D.exists_surviving_outside H π {z} hdel ρ (S.overlap ρ π hπ.symm)
    have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
      Finset.mem_image.mpr ⟨w,hw,rfl⟩
    have hB : ({w}:Finset V) ∈ D.outsideSingletons ρ :=
      Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
    exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩

end DoubleCritical.PhaseData
end

-- DoubleCritical.ObstructionFailure
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

def ServesLabel (L : Finset V) : Prop :=
  ∃ c : Fin k, (D.classVertices C c).Nonempty ∧ D.classVertices C c ⊆ L

omit [Fintype P] in
theorem represented_class_witnesses (π : P)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {c : Fin k} (hc : c ∈ D.representedColors C H π) :
    ∃ b : B, D.classVertices C c ⊆ D.bin π b ∧ H.witness π b ⊆ D.classVertices C c := by
  classical
  obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
  let b := (D.assignBin C H a).2
  have hphase : (D.assignBin C H a).1=π := (Finset.mem_filter.mp ha).2
  have hpair : D.assignBin C H a=(π,b) := Prod.ext hphase rfl
  refine ⟨b,?_,?_⟩
  · have hsub := D.class_subset_assigned C H a
    simpa [hac,hpair] using hsub
  · intro x hx
    obtain ⟨a',ha',hp'⟩ := D.witness_uses_own_bin H C π hsp b hx
    obtain ⟨u,_,hu⟩ := D.unique_color_assigned_bin H C π hm hrep b
    have he : a'=a := (hu a' hp').trans (hu a hpair).symm
    exact (D.mem_classVertices_iff C c x).mpr
      ⟨by simp,ha'.symm.trans ((congrArg Subtype.val he).trans hac)⟩

omit [Fintype P] [DecidableEq B] in
theorem nonrepresented_has_special (π : P) (hsp : (D.spareColors C H π).card=0)
    {c : Fin k} (hc : c ∉ D.representedColors C H π) :
    ∃ x ∈ D.special π, x ∈ D.classVertices C c := by
  obtain ⟨a,ha⟩ := D.every_nonbin_color_has_special H C π hsp c hc
  exact ⟨a.val,(Finset.mem_sdiff.mp a.property).1,
    (D.mem_classVertices_iff C c a.val).mpr ⟨(Finset.mem_sdiff.mp a.property).2,ha⟩⟩

omit [Fintype P] in
theorem outside_singleton_unserved (π : P)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {z : V} (hz : z ∉ D.special π) :
    ¬ D.ServesLabel C {z} := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c ∈ D.representedColors C H π
  · obtain ⟨b,_,hw⟩ := D.represented_class_witnesses H C π hm hsp hrep hc
    have hcard := Finset.card_le_card (hw.trans hsub)
    rw [H.witnessCard π b, Finset.card_singleton] at hcard
    have hq := H.largeParameters.2
    omega
  · obtain ⟨x,hx,hm⟩ := D.nonrepresented_has_special H C π hsp hc
    have he := Finset.mem_singleton.mp (hsub hm)
    exact hz (he ▸ hx)

omit [Fintype P] in
theorem foreign_remainder_unserved (ρ π : P) (X : Finset V)
    (hne : π ≠ ρ)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {L : Finset V} (hL : L ∈ D.remainders ρ X) (hd : Disjoint L (D.special π)) :
    ¬ D.ServesLabel C L := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c ∈ D.representedColors C H π
  · obtain ⟨b,hbin,hw⟩ := D.represented_class_witnesses H C π hm hsp hrep hc
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hL
    have hi : H.witness π b ⊆ D.bin π b ∩ D.bin ρ a := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨hbin (hw hx),?_⟩
      have he := hsub (hw hx)
      rw [← ha] at he
      exact (Finset.mem_sdiff.mp he).1
    have hcard := (Finset.card_le_card hi).trans (H.crossBinIntersection π ρ b a hne)
    rw [H.witnessCard π b] at hcard
    have hq := H.largeParameters.2
    omega
  · obtain ⟨x,hx,hm⟩ := D.nonrepresented_has_special H C π hsp hc
    exact Finset.disjoint_left.mp hd (hsub hm) hx

omit [Fintype P] in

theorem other_obstruction_unserved (ρ π : P) (X : Finset V)
    (hne : π ≠ ρ)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {L : Finset V} (hL : L ∈ D.otherObstruction ρ X π) :
    ¬D.ServesLabel C L := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact D.outside_singleton_unserved H C π hm hsp hrep (Finset.mem_sdiff.mp hz).2
  · exact D.foreign_remainder_unserved H C ρ π X hne hm hsp hrep
      (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2

end DoubleCritical.PhaseData
end

-- DoubleCritical.TargetObstruction
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))
variable (ρ : P) (X : Finset V)

def colorOn (x : V) : Fin k := C ⟨x,by simp⟩

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem class_emptyDeletion_iff (x : V) (c : Fin k) :
    x ∈ D.classVertices C c ↔ D.colorOn C x=c := by
  rw [D.mem_classVertices_iff C c x]
  constructor
  · rintro ⟨_,he⟩
    exact he
  · intro he
    exact ⟨by simp,he⟩

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem not_adj_same_color {x y : V} (h : D.colorOn C x=D.colorOn C y) :
    ¬D.graph.Adj x y :=
  fun ha => C.valid (show (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj
    ⟨x,by simp⟩ ⟨y,by simp⟩ from ha) h

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem serves_singleton_forces_own_class {z : V} (hs : D.ServesLabel C {z}) :
    D.classVertices C (D.colorOn C z) ⊆ {z} := by
  obtain ⟨c,⟨v,hv⟩,hsub⟩ := hs
  have he : v=z := Finset.mem_singleton.mp (hsub hv)
  subst v
  rw [(D.class_emptyDeletion_iff C z c).mp hv]
  exact hsub

omit [Fintype P] in

theorem served_remainder_color_assigned (b : B)
    (_hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (_hrep : (D.representedColors C H ρ).card=s)
    (hs : D.ServesLabel C (D.bin ρ b \ X)) :
    ∃ a : D.LargeColors C, D.assignBin C H a=(ρ,b) ∧
      D.classVertices C a.val ⊆ D.bin ρ b \ X := by
  classical
  obtain ⟨c,⟨v,hv⟩,hsub⟩ := hs
  by_cases hc : c ∈ D.representedColors C H ρ
  · obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
    have hphase : (D.assignBin C H a).1=ρ := (Finset.mem_filter.mp ha).2
    have hv' : v ∈ D.classVertices C a.val := hac.symm ▸ hv
    have hbin := D.class_subset_assigned C H a hv'
    rw [hphase] at hbin
    have hb : (D.assignBin C H a).2=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint ρ _ b hn) hbin (Finset.mem_sdiff.mp (hsub hv)).1
    exact ⟨a,Prod.ext hphase hb,by simpa [hac] using hsub⟩
  · obtain ⟨w,hw,hwc⟩ := D.nonrepresented_has_special H C ρ hsp hc
    exact (Finset.disjoint_left.mp (D.specialBinDisjoint ρ b) hw (Finset.mem_sdiff.mp (hsub hwc)).1).elim

omit [Fintype P] in

theorem ordinary_target_not_bin_color (y : V) (hy : y ∈ D.ordinaryTarget ρ X)
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L) :
    D.colorOn C y ∉ D.representedColors C H ρ := by
  classical
  intro hcol
  obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hcol
  have hphase : (D.assignBin C H a).1=ρ := (Finset.mem_filter.mp ha).2
  let b := (D.assignBin C H a).2
  have hpair : D.assignBin C H a=(ρ,b) := Prod.ext hphase rfl
  have hymem : y ∈ D.classVertices C a.val := (D.class_emptyDeletion_iff C y a.val).mpr hac.symm
  have hyb : y ∈ D.bin ρ b := by
    have h := D.class_subset_assigned C H a hymem
    simpa [hpair] using h
  have hrel : b ∈ D.relevantBins ρ X := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨y,Finset.mem_inter.mpr ⟨hyb,hy⟩⟩⟩
  have hrem : D.bin ρ b \ X ∈ D.targetRequests ρ X :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,hrel,rfl⟩)
  obtain ⟨c,hc,hsub⟩ := D.served_remainder_color_assigned H C ρ X b hm hsp hrep (hall _ hrem)
  obtain ⟨u,_,hu⟩ := D.unique_color_assigned_bin H C ρ hm hrep b
  have he : a=c := (hu a hpair).trans (hu c hc).symm
  have hyrem : y ∈ D.bin ρ b \ X := hsub (he ▸ hymem)
  exact (Finset.mem_sdiff.mp hyrem).2 (Finset.mem_sdiff.mp hy).1

omit [Fintype P] in

theorem target_representative_in_X (y : V) (hy : y ∈ X)
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L) :
    ∃ a ∈ X ∩ D.special ρ, D.colorOn C y=D.colorOn C a := by
  classical
  by_cases hys : y ∈ D.special ρ
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hys⟩,rfl⟩
  · have hyY : y ∈ D.ordinaryTarget ρ X := Finset.mem_sdiff.mpr ⟨hy,hys⟩
    have hno := D.ordinary_target_not_bin_color H C ρ X y hyY hm hsp hrep hall
    obtain ⟨a,has,hac⟩ := D.nonrepresented_has_special H C ρ hsp hno
    have hsame : D.colorOn C y=D.colorOn C a := ((D.class_emptyDeletion_iff C a _).mp hac).symm
    have haX : a ∈ X := by
      by_contra hn
      have hbad : a ∈ D.badSpecials ρ X := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨has,hn⟩,⟨y,hyY,D.not_adj_same_color C hsame.symm⟩⟩
      have hreq : ({a}:Finset V) ∈ D.targetRequests ρ X :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,hbad,rfl⟩)
      have hsub := D.serves_singleton_forces_own_class C (hall _ hreq)
      have hymem := (D.class_emptyDeletion_iff C y (D.colorOn C a)).mpr hsame
      exact hys (Finset.mem_singleton.mp (hsub hymem) ▸ has)
    exact ⟨a,Finset.mem_inter.mpr ⟨haX,has⟩,hsame⟩

omit [Fintype P] in
theorem target_phase_some_request_fails
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hdef : chi (D.graph.induce (X : Set V)) > (X ∩ D.special ρ).card) :
    ∃ L ∈ D.targetRequests ρ X, ¬D.ServesLabel C L := by
  classical
  by_contra hn
  have hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L := by
    intro L hL
    by_contra hno
    exact hn ⟨L,hL,hno⟩
  let A := (X ∩ D.special ρ).image (D.colorOn C)
  let E : (D.graph.induce (X : Set V)).Coloring A := SimpleGraph.Coloring.mk
    (fun y => ⟨D.colorOn C y.val,by
      obtain ⟨a,ha,he⟩ := D.target_representative_in_X H C ρ X y.val y.property hm hsp hrep hall
      exact Finset.mem_image.mpr ⟨a,ha,he.symm⟩⟩)
    (fun hadj he => D.not_adj_same_color C (congrArg Subtype.val he) hadj)
  have hupper : chi (D.graph.induce (X : Set V)) ≤ A.card := by
    simpa using chi_le_of_coloring (D.graph.induce (X : Set V)) E
  exact (Nat.not_lt_of_ge (hupper.trans Finset.card_image_le)) hdef

end DoubleCritical.PhaseData
end

