import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block01

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.Criticality
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

theorem chi_delete_singleton_le_pair (G : SimpleGraph V) [Finite V] (x y : V) :
    chi (deleteVertices G {x}) ≤ chi (deleteVertices G {x, y}) + 1 := by
  classical
  obtain ⟨C⟩ := colorable_chi (deleteVertices G {x, y})
  let col : ({x}ᶜ : Set V) → Fin (chi (deleteVertices G {x, y})) ⊕ Fin 1 :=
    fun a => if h : a.val = y then Sum.inr 0
      else Sum.inl (C ⟨a.val, by
        have ha : a.val ≠ x := fun he => a.property (Set.mem_singleton_iff.mpr he)
        simp [ha, h]⟩)
  let D : (deleteVertices G {x}).Coloring (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 1) :=
    SimpleGraph.Coloring.mk col (by
      intro a b hadj he
      have ha : a.val ≠ x := fun he => a.property (Set.mem_singleton_iff.mpr he)
      have hb : b.val ≠ x := fun he => b.property (Set.mem_singleton_iff.mpr he)
      change G.Adj a.val b.val at hadj
      by_cases hay : a.val = y <;> by_cases hby : b.val = y
      · rw [hay, hby] at hadj
        exact G.irrefl hadj
      · simp [col, hay, hby] at he
      · simp [col, hay, hby] at he
      · apply C.valid (v := ⟨a.val, by simp [ha, hay]⟩)
          (w := ⟨b.val, by simp [hb, hby]⟩) hadj
        exact Sum.inl.inj (by simpa only [col, dite_eq_right hay, dite_eq_right hby] using he))
  simpa using chi_le_of_coloring (deleteVertices G {x}) D

theorem chi_pos (G : SimpleGraph V) [Finite V] [Nonempty V] :
    0 < chi G := by
  apply Nat.pos_of_ne_zero
  intro h
  have hc : G.Colorable 0 := h ▸ colorable_chi G
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (SimpleGraph.colorable_zero_iff.mp hc).false v

theorem vertexCritical_of_doubleCritical (G : SimpleGraph V) [Finite V]
    (h : IsDoubleCritical G) : VertexCritical G := by
  refine ⟨h.1.nonempty, ?_⟩
  intro x
  have hlow := chi_delete_singleton_bound G x
  by_cases he : ∃ y : V, y ≠ x
  · obtain ⟨y, hy⟩ := he
    obtain ⟨z, hz⟩ := (h.1 x y).nonempty_neighborSet_left hy.symm
    have hpair := h.2 x z hz
    have hupper := chi_delete_singleton_le_pair G x z
    omega
  · have hall : ∀ y : V, y = x := by
      intro y
      by_contra hy
      exact he ⟨y, hy⟩
    let _ : IsEmpty ({x}ᶜ : Set V) := ⟨fun a =>
      a.property (by simp [hall a.val])⟩
    have hd : chi (deleteVertices G {x}) = 0 := chi_empty _
    let _ : Nonempty V := h.1.nonempty
    have hpos := chi_pos G
    omega

theorem chi_partition_le_max (G : SimpleGraph V) [Finite V] (X : Set V)
    (hcross : ∀ x ∈ X, ∀ y ∉ X, ¬G.Adj x y) :
    chi G ≤ max (chi (G.induce X)) (chi (deleteVertices G X)) := by
  classical
  let n := max (chi (G.induce X)) (chi (deleteVertices G X))
  obtain ⟨CX⟩ := (colorable_chi (G.induce X)).mono (show chi (G.induce X) ≤ n from le_max_left _ _)
  obtain ⟨CY⟩ := (colorable_chi (deleteVertices G X)).mono
    (show chi (deleteVertices G X) ≤ n from le_max_right _ _)
  let col : V → Fin n := fun x => if h : x ∈ X then CX ⟨x, h⟩ else CY ⟨x, h⟩
  let C : G.Coloring (Fin n) := SimpleGraph.Coloring.mk col (by
    intro x y hadj he
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · exact CX.valid (show (G.induce X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
        (by simpa only [col, dite_eq_left hx, dite_eq_left hy] using he)
    · exact hcross x hx y hy hadj
    · exact hcross y hy x hx hadj.symm
    · exact CY.valid (show (deleteVertices G X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
        (by simpa only [col, dite_eq_right hx, dite_eq_right hy] using he))
  apply (chi_le_iff_colorable G n).mpr
  exact ⟨C⟩

theorem vertexCritical_connected (G : SimpleGraph V) [Finite V]
    (h : VertexCritical G) : G.Connected := by
  obtain ⟨x⟩ := h.1
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨x, ?_⟩
  intro y
  by_contra hxy
  let X : Set V := {z | G.Reachable x z}
  have hx : x ∈ X := SimpleGraph.Reachable.rfl
  have hy : y ∉ X := hxy
  have hcross : ∀ a ∈ X, ∀ b ∉ X, ¬G.Adj a b := by
    intro a ha b hb hab
    exact hb ((show G.Reachable x a from ha).trans hab.reachable)
  have hs : X ⊆ ({y}ᶜ : Set V) := by
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hay
    exact hy (hay ▸ ha)
  have ht : Xᶜ ⊆ ({x}ᶜ : Set V) := by
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hax
    exact ha (by simpa [hax] using hx)
  have hL := chi_induce_mono G hs
  have hR := chi_induce_mono G ht
  have hmax := chi_partition_le_max G X hcross
  have hycrit := h.2 y
  have hxcrit := h.2 x
  change chi (G.induce X) ≤ chi (deleteVertices G {y}) at hL
  change chi (deleteVertices G X) ≤ chi (deleteVertices G {x}) at hR
  omega

theorem vertexCritical_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (hG : VertexCritical G) (hH : VertexCritical H) :
    VertexCritical (join G H) := by
  obtain ⟨v⟩ := hG.1
  refine ⟨⟨Sum.inl v⟩, ?_⟩
  intro z
  rw [chi_join]
  cases z with
  | inl x =>
    rw [chi_delete_join_singleton_left]
    have h := hG.2 x
    omega
  | inr y =>
    rw [chi_delete_join_singleton_right]
    have h := hH.2 y
    omega

theorem doubleCritical_join (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (hG : IsDoubleCritical G) (hH : IsDoubleCritical H) :
    IsDoubleCritical (join G H) := by
  let _ := hG.1.nonempty
  let _ := hH.1.nonempty
  have hvG := vertexCritical_of_doubleCritical G hG
  have hvH := vertexCritical_of_doubleCritical H hH
  refine ⟨join_connected G H, ?_⟩
  intro a b hab
  rw [chi_join]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [chi_delete_join_pair_left]
      have h := hG.2 a b hab
      omega
    | inr b =>
      rw [chi_delete_join_pair_cross]
      have h1 := hvG.2 a
      have h2 := hvH.2 b
      omega
  | inr a =>
    cases b with
    | inl b =>
      have hset : ({Sum.inr a, Sum.inl b} : Set (V ⊕ W)) =
          {Sum.inl b, Sum.inr a} := by ext z; simp [or_comm]
      rw [hset, chi_delete_join_pair_cross]
      have h1 := hvG.2 b
      have h2 := hvH.2 a
      omega
    | inr b =>
      rw [chi_delete_join_pair_right]
      have h := hH.2 a b hab
      omega

theorem doubleCritical_one : IsDoubleCritical (⊥ : SimpleGraph PUnit) := by
  exact ⟨SimpleGraph.Connected.of_subsingleton, fun _ _ h => False.elim h⟩

theorem doubleCritical_cone_iff (G : SimpleGraph V) [Finite V] [Nonempty V] :
    IsDoubleCritical (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) ↔ IsDoubleCritical G := by
  constructor
  · intro h
    have hvc : VertexCritical G := by
      refine ⟨inferInstance, ?_⟩
      intro x
      have hh := h.2 (Sum.inl x) (Sum.inr PUnit.unit)
        (join_adj_cross G (⊥ : SimpleGraph PUnit.{v+1}) x PUnit.unit)
      change chi (deleteVertices (join G (⊥ : SimpleGraph PUnit.{v+1}))
        {Sum.inl x, Sum.inr PUnit.unit}) + 2 = chi (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) at hh
      rw [chi_delete_join_pair_cross, chi_cone] at hh
      have hs : ({PUnit.unit} : Set PUnit.{v+1}) = Set.univ := by
        ext z
        simp
      rw [hs, chi_delete_univ] at hh
      omega
    refine ⟨vertexCritical_connected G hvc, ?_⟩
    intro x y hab
    have hh := h.2 (Sum.inl x) (Sum.inl y) hab
    change chi (deleteVertices (join G (⊥ : SimpleGraph PUnit.{v+1}))
      {Sum.inl x, Sum.inl y}) + 2 = chi (cone G : SimpleGraph (V ⊕ PUnit.{v+1})) at hh
    rw [chi_delete_join_pair_left, chi_cone] at hh
    have h1 : chi (⊥ : SimpleGraph PUnit.{v+1}) = 1 := by
      simp [chi, SimpleGraph.chromaticNumber_bot]
    omega
  · intro h
    exact doubleCritical_join G (⊥ : SimpleGraph PUnit.{v+1}) h doubleCritical_one

theorem cone_complete_iff (G : SimpleGraph V) : cone G = ⊤ ↔ G = ⊤ := by
  rw [cone, join_complete_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    ext x y
    have hxy : x = y := Subsingleton.elim _ _
    simp [hxy]

end DoubleCritical
end

-- DoubleCritical.Optimal
section
namespace DoubleCritical

universe u v
variable {V : Type u}

def SingletonClass {G : SimpleGraph V} {α : Type v} (C : G.Coloring α) (x : V) : Prop :=
  ∀ w : V, C w = C x → w = x

theorem optimal_surjective (G : SimpleGraph V) [Finite V] (C : G.Coloring (Fin (chi G))) :
    Function.Surjective C :=
  (SimpleGraph.chromaticNumber_eq_iff_forall_surjective (colorable_chi G)).mp
    (natCast_chi G).symm C

theorem endpoint_critical_of_singletonClasses (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y) (C : G.Coloring (Fin (chi G)))
    (hx : SingletonClass C x) (hy : SingletonClass C y) :
    chi (deleteVertices G {x, y}) + 2 = chi G := by
  classical
  have hxy : C x ≠ C y := C.valid hadj
  let A : Finset (Fin (chi G)) := (Finset.univ.erase (C x)).erase (C y)
  have hmem (z : ({x, y}ᶜ : Set V)) : C z.val ∈ A := by
    have hz : z.val ≠ x ∧ z.val ≠ y := by
      constructor
      · intro he
        exact z.property (Set.mem_insert_iff.mpr (Or.inl he))
      · intro he
        exact z.property (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr he)))
    have h1 : C z.val ≠ C x := fun he => hz.1 (hx _ he)
    have h2 : C z.val ≠ C y := fun he => hz.2 (hy _ he)
    simp [A, h1, h2]
  let D : (deleteVertices G {x, y}).Coloring A := SimpleGraph.Coloring.mk
    (fun z => ⟨C z.val, hmem z⟩) (fun h he => C.valid h (congrArg Subtype.val he))
  have hcard : A.card = chi G - 1 - 1 := by
    have hymem : C y ∈ (Finset.univ : Finset (Fin (chi G))).erase (C x) := by
      simp [hxy.symm]
    simp [A, Finset.card_erase_of_mem hymem, Finset.card_erase_of_mem (Finset.mem_univ (C x))]
  have hupper : chi (deleteVertices G {x, y}) ≤ A.card := by
    simpa using chi_le_of_coloring (deleteVertices G {x, y}) D
  have hlow := chi_delete_pair_bound G x y
  have htwo : 2 ≤ chi G := by
    have h := G.two_le_chromaticNumber_of_adj hadj
    rw [← natCast_chi G] at h
    exact_mod_cast h
  omega

theorem exists_singletonClasses_of_endpoint_critical (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y)
    (h : chi (deleteVertices G {x, y}) + 2 = chi G) :
    ∃ C : G.Coloring (Fin (chi G)), SingletonClass C x ∧ SingletonClass C y := by
  classical
  have hxy : x ≠ y := G.ne_of_adj hadj
  obtain ⟨C⟩ := colorable_chi (deleteVertices G {x, y})
  let col : V → Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2 :=
    fun z => if hx : z = x then Sum.inr 0
      else if hy : z = y then Sum.inr 1
      else Sum.inl (C ⟨z, by simp [hx, hy]⟩)
  have col_x : col x = Sum.inr 0 := by simp [col]
  have col_y : col y = Sum.inr 1 := by simp [col, hxy.symm]
  have col_other (z : V) (hzx : z ≠ x) (hzy : z ≠ y) :
      col z = Sum.inl (C ⟨z, by simp [hzx, hzy]⟩) := by
    simp only [col, dite_eq_right hzx, dite_eq_right hzy]
  let D : G.Coloring (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2) :=
    SimpleGraph.Coloring.mk col (by
      intro a b hab he
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact G.ne_of_adj hab (hax.trans hbx.symm)
      · by_cases hby : b = y
        · rw [hax, hby, col_x, col_y] at he
          exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj he)
        · rw [hax, col_x, col_other b hbx hby] at he
          cases he
      · by_cases hay : a = y
        · rw [hay, hbx, col_y, col_x] at he
          exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj he)
        · rw [hbx, col_x, col_other a hax hay] at he
          cases he
      · by_cases hay : a = y <;> by_cases hby : b = y
        · exact G.ne_of_adj hab (hay.trans hby.symm)
        · rw [hay, col_y, col_other b hbx hby] at he
          cases he
        · rw [hby, col_y, col_other a hax hay] at he
          cases he
        · apply C.valid (v := ⟨a, by simp [hax, hay]⟩)
            (w := ⟨b, by simp [hbx, hby]⟩) hab
          exact Sum.inl.inj (by
            simpa only [col, dite_eq_right hax, dite_eq_right hbx, dite_eq_right hay, dite_eq_right hby] using he))
  let e : (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2) ≃ Fin (chi G) :=
    Fintype.equivFinOfCardEq (by simpa using h)
  let E : G.Coloring (Fin (chi G)) := G.recolorOfEquiv e D
  refine ⟨E, ?_, ?_⟩
  · intro w he
    have hd : D w = D x := e.injective he
    change col w = col x at hd
    by_contra hwx
    by_cases hwy : w = y
    · rw [hwy, col_y, col_x] at hd
      exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj hd)
    · rw [col_other w hwx hwy, col_x] at hd
      cases hd
  · intro w he
    have hd : D w = D y := e.injective he
    change col w = col y at hd
    by_contra hwy
    by_cases hwx : w = x
    · rw [hwx, col_x, col_y] at hd
      exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj hd)
    · rw [col_other w hwx hwy, col_y] at hd
      cases hd

theorem endpoint_critical_iff_singletonClasses (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y) :
    chi (deleteVertices G {x, y}) + 2 = chi G ↔
      ∃ C : G.Coloring (Fin (chi G)), SingletonClass C x ∧ SingletonClass C y := by
  constructor
  · exact exists_singletonClasses_of_endpoint_critical G hadj
  · rintro ⟨C, hx, hy⟩
    exact endpoint_critical_of_singletonClasses G hadj C hx hy

end DoubleCritical
end

-- DoubleCritical.Extension
section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

def extensionGraph (J : SimpleGraph V) (N : A → Set V) : SimpleGraph (V ⊕ A) where
  Adj
    | Sum.inl x, Sum.inl y => J.Adj x y
    | Sum.inl x, Sum.inr a => x ∈ N a
    | Sum.inr a, Sum.inl x => x ∈ N a
    | Sum.inr _, Sum.inr _ => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact J.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro x
    cases x with
    | inl x => exact J.loopless.irrefl x
    | inr _ => exact id

def IsExtension (J : SimpleGraph V) (N : A → Set V) : Prop :=
  Nonempty A ∧ (∀ a : A, (N a).Nonempty) ∧ VertexCritical J ∧
    chi (extensionGraph J N) = chi J + 1 ∧
    ∀ (a : A) (z : V), z ∈ N a →
      chi (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}) + 2 =
        chi (extensionGraph J N)

def Blocked {J : SimpleGraph V} (C : J.Coloring (Fin (chi J))) (N : A → Set V) (a : A) : Prop :=
  ∀ c : Fin (chi J), ∃ z : V, z ∈ N a ∧ C z = c

def Served {J : SimpleGraph V} {α : Type*} (C : J.Coloring α) (Q : Set V) : Prop :=
  ∃ v : V, ∀ w : V, C w = C v → w ∈ Q

def ServedAfterDeletion {J : SimpleGraph V} {X : Set V} {α : Type*}
    (C : (deleteVertices J X).Coloring α) (Q : Set V) : Prop :=
  ∃ v : (Xᶜ : Set V), ∀ w : (Xᶜ : Set V), C w = C v → w.val ∈ Q

theorem blocked_iff_not_served {J : SimpleGraph V} [Finite V]
    (C : J.Coloring (Fin (chi J))) (N : A → Set V) (a : A) :
    Blocked C N a ↔ ¬ Served C (N a)ᶜ := by
  classical
  constructor
  · intro hb hs
    obtain ⟨v, hv⟩ := hs
    obtain ⟨z, hz, he⟩ := hb (C v)
    exact (hv z he) hz
  · intro hn c
    by_contra hno
    obtain ⟨v, hv⟩ := optimal_surjective J C c
    apply hn
    refine ⟨v, ?_⟩
    intro w hw hN
    exact hno ⟨w, hN, hw.trans hv⟩

theorem exists_blocked_of_extra_color (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (hextra : chi (extensionGraph J N) = chi J + 1)
    (C : J.Coloring (Fin (chi J))) : ∃ a : A, Blocked C N a := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  by_contra hn
  have hav : ∀ a : A, ∃ c : Fin (chi J), ∀ z : V, z ∈ N a → C z ≠ c := by
    intro a
    by_contra hno
    apply hn
    refine ⟨a, ?_⟩
    intro c
    by_contra hnoz
    apply hno
    exact ⟨c, fun z hz he => hnoz ⟨z, hz, he⟩⟩
  choose col hcol using hav
  let D : (extensionGraph J N).Coloring (Fin (chi J)) :=
    SimpleGraph.Coloring.mk (Sum.elim C col) (by
      intro x y hadj he
      cases x with
      | inl x =>
        cases y with
        | inl y => exact C.valid hadj he
        | inr a => exact hcol a x hadj he
      | inr a =>
        cases y with
        | inl y => exact hcol a y hadj he.symm
        | inr b => exact hadj)
  have hle := (chi_le_iff_colorable (extensionGraph J N) (chi J)).mpr ⟨D⟩
  omega

noncomputable def restoreOne (J : SimpleGraph V) (z : V) {α : Type*}
    (C : (deleteVertices J {z}).Coloring α) : J.Coloring (α ⊕ Fin 1) := by
  classical
  let col : V → α ⊕ Fin 1 :=
    fun x => if h : x = z then Sum.inr 0 else Sum.inl (C ⟨x, by simpa using h⟩)
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  by_cases hx : x = z <;> by_cases hy : y = z
  · exact J.ne_of_adj hadj (hx.trans hy.symm)
  · simp [col, hx, hy] at he
  · simp [col, hx, hy] at he
  · change col x = col y at he
    have hcx : col x = Sum.inl (C ⟨x, by simpa using hx⟩) := by
      simp only [col, dite_eq_right hx]
    have hcy : col y = Sum.inl (C ⟨y, by simpa using hy⟩) := by
      simp only [col, dite_eq_right hy]
    rw [hcx, hcy] at he
    exact C.valid (v:=⟨x, by simpa using hx⟩) (w:=⟨y, by simpa using hy⟩)
      hadj (Sum.inl.inj he)

def extensionOldRetained (a : A) (z : V) (x : ({z}ᶜ : Set V)) :
    ({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A)) :=
  ⟨Sum.inl x.val, by
    have hx : x.val ≠ z := fun e => x.property (Set.mem_singleton_iff.mpr e)
    intro hm
    rcases Set.mem_insert_iff.mp hm with he | he
    · cases he
    · exact hx (Sum.inl.inj (Set.mem_singleton_iff.mp he))⟩

def extensionNewRetained (a : A) (z : V) (b : A) (hb : b ≠ a) :
    ({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A)) :=
  ⟨Sum.inr b, by simp [hb]⟩

theorem exists_optimal_blocking_only (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (h : IsExtension J N) (a : A) :
    ∃ C : J.Coloring (Fin (chi J)), Blocked C N a ∧
      ∀ b : A, b ≠ a → ¬ Blocked C N b := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨z, hz⟩ := h.2.1 a
  let _ := Fintype.ofFinite ↥({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A))
  have hcrit := h.2.2.1.2 z
  have hextra := h.2.2.2.1
  have hdel := h.2.2.2.2 a z hz
  let t := chi (deleteVertices J {z})
  have heq : chi (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}) = t := by
    dsimp [t]
    omega
  have hcolor : (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}).Colorable t := by
    rw [← heq]
    exact colorable_chi _
  obtain ⟨D⟩ := hcolor
  let Cminus : (deleteVertices J {z}).Coloring (Fin t) :=
    SimpleGraph.Coloring.mk (fun x => D (extensionOldRetained a z x)) (fun hadj => D.valid hadj)
  have hsurj : Function.Surjective Cminus := optimal_surjective (deleteVertices J {z}) Cminus
  let Cplus := restoreOne J z Cminus
  let e : (Fin t ⊕ Fin 1) ≃ Fin (chi J) :=
    Fintype.equivFinOfCardEq (by simpa [t] using hcrit)
  let C := J.recolorOfEquiv e Cplus
  have hnot : ∀ b : A, b ≠ a → ¬ Blocked C N b := by
    intro b hb hblock
    let c := D (extensionNewRetained a z b hb)
    obtain ⟨w, hwN, hwc⟩ := hblock (e (Sum.inl c))
    change e (Cplus w) = e (Sum.inl c) at hwc
    have hc : Cplus w = Sum.inl c := e.injective hwc
    change (if he : w = z then Sum.inr (0 : Fin 1)
        else Sum.inl (Cminus ⟨w, by simpa using he⟩)) = Sum.inl c at hc
    have hwz : w ≠ z := by
      intro he
      subst w
      rw [dite_eq_left rfl] at hc
      cases hc
    have hwcol : Cminus ⟨w, by simpa using hwz⟩ = c := by
      rw [dite_eq_right hwz] at hc
      exact Sum.inl.inj hc
    exact D.valid
      (show (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}).Adj
        (extensionOldRetained a z ⟨w, by simpa using hwz⟩)
        (extensionNewRetained a z b hb) from hwN)
      hwcol
  obtain ⟨b, hb⟩ := exists_blocked_of_extra_color J N hextra C
  have hba : b = a := by by_contra hne; exact hnot b hne hb
  exact ⟨C, hba ▸ hb, hnot⟩

end DoubleCritical
end

-- DoubleCritical.DisplayedServing
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_special_singleton_served (π : P) (X : Finset V)
    {z : V} (hz : z ∈ D.special π \ X) :
    ServedAfterDeletion (D.displayedDeletionColoring π X) ({z} : Set V) := by
  classical
  let v : ((X : Set V)ᶜ : Set V) := ⟨z,(Finset.mem_sdiff.mp hz).2⟩
  refine ⟨v,?_⟩
  intro w he
  have hv : D.displayedDeletionColoring π X v = Sum.inl (⟨z,hz⟩ : ↥(D.special π \ X : Finset V)) := by
    change (if h : z ∈ D.special π then
      Sum.inl (⟨z,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = _
    rw [dite_eq_left (Finset.mem_sdiff.mp hz).1]
  rw [hv] at he
  change (if h : w.val ∈ D.special π then
    Sum.inl (⟨w.val,Finset.mem_sdiff.mpr ⟨h,w.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = _ at he
  by_cases hw : w.val ∈ D.special π
  · rw [dite_eq_left hw] at he
    have he' : (⟨w.val,Finset.mem_sdiff.mpr ⟨hw,w.property⟩⟩ : ↥(D.special π \ X : Finset V)) = ⟨z,hz⟩ :=
      Sum.inl.inj he
    exact Set.mem_singleton_iff.mpr (congrArg (fun z : ↥(D.special π \ X : Finset V) => z.val) he')
  · rw [dite_eq_right hw] at he
    exact (Sum.inr_ne_inl he).elim

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_bin_color (π : P) (X : Finset V)
    (b : B) (v : ((X : Set V)ᶜ : Set V)) (hv : v.val ∈ D.bin π b) :
    D.displayedDeletionColoring π X v = Sum.inr b := by
  classical
  have hvs : v.val ∉ D.special π := fun he => Finset.disjoint_left.mp (D.specialBinDisjoint π b) he hv
  have hu := D.unique_bin_of_ordinary π hvs
  have hchosen := Classical.choose_spec (ExistsUnique.exists hu)
  have he : Classical.choose (ExistsUnique.exists hu)=b := hu.unique hchosen hv
  change (if h : v.val ∈ D.special π then
    Sum.inl (⟨v.val,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = Sum.inr b
  rw [dite_eq_right hvs,he]

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_color_in_bin (π : P) (X : Finset V)
    (b : B) (v : ((X : Set V)ᶜ : Set V))
    (hcol : D.displayedDeletionColoring π X v=Sum.inr b) :
    v.val ∈ D.bin π b := by
  classical
  change (if h : v.val ∈ D.special π then
    Sum.inl (⟨v.val,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = Sum.inr b at hcol
  by_cases hvs : v.val ∈ D.special π
  · rw [dite_eq_left hvs] at hcol
    exact (Sum.inl_ne_inr hcol).elim
  · rw [dite_eq_right hvs] at hcol
    have he : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hvs))=b :=
      Sum.inr.inj hcol
    have hchosen := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hvs))
    exact he ▸ hchosen

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_bin_remainder_served (π : P) (X : Finset V)
    (b : B) (hne : (D.bin π b \ X).Nonempty) :
    ServedAfterDeletion (D.displayedDeletionColoring π X) ((D.bin π b \ X : Finset V) : Set V) := by
  obtain ⟨z,hz⟩ := hne
  let v : ((X : Set V)ᶜ : Set V) := ⟨z,(Finset.mem_sdiff.mp hz).2⟩
  refine ⟨v,?_⟩
  intro w he
  have hv := D.displayed_bin_color π X b v (Finset.mem_sdiff.mp hz).1
  exact Finset.mem_sdiff.mpr ⟨D.displayed_color_in_bin π X b w (he.trans hv),w.property⟩

omit [Fintype P] [DecidableEq B] in
include H in
theorem displayed_target_labels_served (ρ : P) (X : Finset V) (hX : X.card≤h)
    {L : Finset V} (hL : L ∈ D.targetTransversal ρ X) :
    ServedAfterDeletion (D.displayedDeletionColoring ρ X) (L : Set V) := by
  classical
  rcases Finset.mem_union.mp hL with hrem | hspecial
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hrem
    have hc := D.remainder_card_ge H ρ X hX (L:=D.bin ρ b \ X) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    have hq := H.largeParameters.2
    exact D.displayed_bin_remainder_served ρ X b (Finset.card_pos.mp (by omega))
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hspecial
    simpa only [Finset.coe_singleton] using D.displayed_special_singleton_served ρ X hz

include H in

theorem displayed_optimal_card [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card) :
    Fintype.card (↥(D.special π \ X : Finset V) ⊕ B) = chi (deleteVertices D.graph (X : Set V)) := by
  rw [Fintype.card_sum,Fintype.card_coe,H.binCount,D.displayedDeletionCard H π X,
    D.deletion_chi_exact H hs X hX,hmax]
  have hr := D.recognitionCount_le H X
  rw [hmax] at hr
  omega

include H in
noncomputable def displayedOptimum [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card) :
    (deleteVertices D.graph (X : Set V)).Coloring (Fin (chi (deleteVertices D.graph (X : Set V)))) :=
  (deleteVertices D.graph (X : Set V)).recolorOfEquiv
    (Fintype.equivFinOfCardEq (D.displayed_optimal_card H hs π X hX hmax)) (D.displayedDeletionColoring π X)

theorem served_by_displayed_optimum [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card)
    (L : Set V) (hL : ServedAfterDeletion (D.displayedDeletionColoring π X) L) :
    ServedAfterDeletion (D.displayedOptimum H hs π X hX hmax) L := by
  obtain ⟨v,hv⟩ := hL
  refine ⟨v,?_⟩
  intro w he
  let e := Fintype.equivFinOfCardEq (D.displayed_optimal_card H hs π X hX hmax)
  unfold displayedOptimum at he
  change e (D.displayedDeletionColoring π X w) = e (D.displayedDeletionColoring π X v) at he
  exact hv w (e.injective he)

end DoubleCritical.PhaseData
end

-- DoubleCritical.LabelPadding
section
namespace DoubleCritical.ProductIsolation

abbrev PaddedLabel (L : Type*) := L ⊕ (Fin 2 × L)

def padBlock {L : Type*} [Fintype L] (B : Finset L) : Finset (PaddedLabel L) :=
  B.disjSum Finset.univ

theorem card_padBlock {L : Type*} [Fintype L] (B : Finset L) :
    (padBlock B).card = B.card + 2 * Fintype.card L := by
  simp [padBlock]

theorem padBlock_bounds {L : Type*} [Fintype L] (B : Finset L) :
    2 * Fintype.card L ≤ (padBlock B).card ∧
      (padBlock B).card ≤ 3 * Fintype.card L := by
  have h := B.card_le_univ
  rw [card_padBlock]
  omega

def Transversal {I L : Type*} (B : I → Finset L) (D : Set L) : Prop :=
  ∀ i, ∃ l ∈ B i, l ∈ D

def liftLabels {L : Type*} (D : Set L) : Set (PaddedLabel L) :=
  Set.ofPred (fun l => match l with
    | Sum.inl x => x ∈ D
    | Sum.inr _ => False)

def padServed {L : Type*} (served : L → Prop) : PaddedLabel L → Prop
  | Sum.inl l => served l
  | Sum.inr _ => False

theorem lift_transversal {I L : Type*} [Fintype L]
    {B : I → Finset L} {D : Set L} (h : Transversal B D) :
    Transversal (fun i => padBlock (B i)) (liftLabels D) := by
  intro i
  obtain ⟨l,hl,hd⟩ := h i
  exact ⟨Sum.inl l, by simpa [padBlock] using hl,
    by simpa only [liftLabels, Set.mem_ofPred_eq] using hd⟩

theorem dummy_singleton_transversal {I L : Type*} [Fintype L]
    (B : I → Finset L) (d : Fin 2 × L) :
    Transversal (fun i => padBlock (B i)) {Sum.inr d} := by
  intro i
  exact ⟨Sum.inr d, by simp [padBlock], by simp⟩

theorem pad_block_obstruction {L : Type*} [Fintype L] {B : Finset L}
    {served : L → Prop} (h : ∀ l∈B, ¬ served l) :
    ∀ l∈padBlock B, ¬ padServed served l := by
  intro l hl
  cases l with
  | inl x => exact h x (by simpa [padBlock] using hl)
  | inr x => simp [padServed]

theorem lift_served_except {L : Type*} {D : Set L} {l : L} {served : L → Prop}
    (h : ∀ x∈D, x≠l → served x) :
    ∀ y∈liftLabels D, y≠Sum.inl l → padServed served y := by
  intro y hy hne
  cases y with
  | inl x =>
    exact h x (by simpa only [liftLabels, Set.mem_ofPred_eq] using hy)
      (fun e => hne (congrArg Sum.inl e))
  | inr x => simp only [liftLabels, Set.mem_ofPred_eq] at hy

theorem dummy_served_except {L : Type*} (d : Fin 2 × L) (served : L → Prop) :
    ∀ y∈({Sum.inr d} : Set (PaddedLabel L)), y≠Sum.inr d → padServed served y := by
  intro y hy hne
  exact False.elim (hne (by simpa using hy))

theorem exists_least_odd_power (N : ℕ) (hN : 2 < N) :
    ∃ j : ℕ, 3 ≤ j ∧ j  %  2 = 1 ∧ N ≤ 2^j ∧ 2^j < 4*N ∧
      ∀ k : ℕ, k % 2=1 → N≤2^k → j≤k := by
  classical
  let q := fun j : ℕ => j % 2=1 ∧ N≤2^j
  have hex : ∃ j, q j := by
    refine ⟨2*N+1, ?_, ?_⟩
    · omega
    · exact le_of_lt (lt_of_le_of_lt (by omega : N≤2*N+1) Nat.lt_two_pow_self)
  let j := Nat.find hex
  have hj : q j := Nat.find_spec hex
  have h3 : 3≤j := by
    by_contra hn
    have hk : j=1 := by have := hj.1; omega
    have hsmall : N≤2 := by simpa [hk] using hj.2
    omega
  have prev : ¬ q (j-2) := Nat.find_min hex (by omega)
  have hprev : 2^(j-2)<N := by
    exact lt_of_not_ge (fun h => prev ⟨by have := hj.1; omega,h⟩)
  have he : 2^j = 4*2^(j-2) := by
    conv_lhs => rw [show j=(j-2)+2 by omega, pow_add]
    simp [Nat.mul_comm]
  have hu : 2^j<4*N := by rw [he]; omega
  exact ⟨j,h3,hj.1,hj.2,hu,fun k hk h => Nat.find_min' hex ⟨hk,h⟩⟩

theorem padded_alphabet_arithmetic (s b Q c : ℕ) (hs : 0<s) (hb : 0<b)
    (hQ : 3*s*(b+3)≤Q) (hc : 2*s≤c ∧ c≤3*s) :
    let ell := Q/(3*s)
    b+3≤ell ∧ Q/2≤2*s*ell ∧ 2*s*ell≤c*ell ∧ c*ell≤3*s*ell ∧ 3*s*ell≤Q := by
  dsimp only
  let ell := Q/(3*s)
  have hd : 0<3*s := by omega
  have hlow : b+3≤ell := by
    apply (Nat.le_div_iff_mul_le hd).2
    simpa [Nat.mul_comm] using hQ
  have hm : Q % (3*s)<3*s := Nat.mod_lt _ hd
  have hl3 : 3≤ell := by omega
  have hr : Q % (3*s)≤ s*ell := by
    exact (le_of_lt hm).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left s hl3)
  have hdiv : Q % (3*s)+(3*s)*ell=Q := Nat.mod_add_div Q (3*s)
  have hupper : 3*s*ell≤Q := by omega
  have hhalf : Q≤4*s*ell := by nlinarith only [hr,hdiv]
  have hhalf' : Q/2≤2*s*ell := by
    have he : 4*s*ell = 2*(2*s*ell) := by ring
    rw [he] at hhalf
    omega
  exact ⟨hlow,hhalf',Nat.mul_le_mul_right ell hc.1,Nat.mul_le_mul_right ell hc.2,hupper⟩

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.RequestConditions
section
namespace DoubleCritical.ProductIsolation

structure RequestConditions {V L I : Type*} (F : SimpleGraph V) (X : Set V)
    (B : I → Finset L) (Q : L → Set V) : Prop where
  proper : ∀ l, (Q l)ᶜ.Nonempty
  block_nonempty : ∀ i, (B i).Nonempty
  obstruction : ∀ C : F.Coloring (Fin (chi F)),
    ∃ i : I, ∀ l∈B i, ¬ Served C (Q l)
  target : ∃ C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))),
    ∃ D : Set L, Transversal B D ∧ ∀ l∈D, ServedAfterDeletion C (Q l)
  incidences : ∀ l z, z∉Q l →
    ∃ D : Set L, l∈D ∧ Transversal B D ∧
      ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
        ∀ k∈D, k≠l → ServedAfterDeletion C (Q k)

def padAllowed {V L : Type*} (Q : L → Set V) : PaddedLabel L → Set V
  | Sum.inl l => Q l
  | Sum.inr _ => ∅

theorem not_served_empty {V A : Type*} {F : SimpleGraph V}
    (C : F.Coloring A) : ¬ Served C (∅ : Set V) := by
  rintro ⟨v,hv⟩
  exact hv v rfl

theorem not_served_after_empty {V A : Type*} {F : SimpleGraph V} {X : Set V}
    (C : (deleteVertices F X).Coloring A) :
    ¬ ServedAfterDeletion C (∅ : Set V) := by
  rintro ⟨v,hv⟩
  exact hv v rfl

theorem padding_preserves_requests {V L I : Type*} [Finite V] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I → Finset L} {Q : L → Set V}
    (hV : Nonempty V) (h : RequestConditions F X B Q) :
    RequestConditions F X (fun i => padBlock (B i)) (padAllowed Q) := by
  classical
  constructor
  · intro l
    cases l with
    | inl l => exact h.proper l
    | inr d =>
      obtain ⟨v⟩ := hV
      exact ⟨v,by simp [padAllowed]⟩
  · intro i
    obtain ⟨l,hl⟩ := h.block_nonempty i
    exact ⟨Sum.inl l,by simpa [padBlock] using hl⟩
  · intro C
    obtain ⟨i,hi⟩ := h.obstruction C
    refine ⟨i,?_⟩
    intro l hl
    cases l with
    | inl l => exact hi l (by simpa [padBlock] using hl)
    | inr d => exact not_served_empty C
  · obtain ⟨C,D,hD,hs⟩ := h.target
    refine ⟨C,liftLabels D,lift_transversal hD,?_⟩
    intro l hl
    cases l with
    | inl l => exact hs l hl
    | inr d => exact False.elim hl
  · intro l z hz
    cases l with
    | inl l =>
      obtain ⟨D,hl,hD,C,hs⟩ := h.incidences l z hz
      refine ⟨liftLabels D,hl,lift_transversal hD,C,?_⟩
      intro k hk hne
      cases k with
      | inl k => exact hs k hk (fun e => hne (congrArg Sum.inl e))
      | inr d => exact False.elim hk
    | inr d =>
      obtain ⟨C⟩ := colorable_chi (deleteVertices F {z})
      refine ⟨{Sum.inr d},by simp,dummy_singleton_transversal B d,C,?_⟩
      intro k hk hne
      exact False.elim (hne (by simpa using hk))

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.Lemma52
section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation
universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (S : D.Separators H) (ρ : P) (X : Finset V)

noncomputable abbrev Labels := D.allowedLabels ρ X
noncomputable abbrev ObstructionIndices := D.allObstructions ρ X

noncomputable def indexedObstruction (i : D.ObstructionIndices ρ X) : Finset (D.Labels ρ X) := by
  classical
  exact Finset.univ.filter (fun l => l.val ∈ i.val)

def allowedSet (l : D.Labels ρ X) : Set V := l.val

omit [DecidableEq B] [Nonempty P] in
theorem allObstructions_allowed (i : D.ObstructionIndices ρ X) :
    i.val ⊆ D.allowedLabels ρ X := by
  classical
  have hi := i.property
  rcases Finset.mem_union.mp hi with ho | ht
  · obtain ⟨π,_,he⟩ := Finset.mem_image.mp ho
    rw [← he]
    exact D.otherObstruction_allowed ρ X π
  · obtain ⟨L,hL,he⟩ := Finset.mem_image.mp ht
    rw [← he]
    exact D.targetObstruction_allowed ρ X hL

omit [DecidableEq B] [Nonempty P] in
theorem lift_hits_transversal (T : Finset (Finset V))
    (h : ∀ A ∈ D.allObstructions ρ X, Hits T A) :
    Transversal (D.indexedObstruction ρ X) {l : D.Labels ρ X | l.val ∈ T} := by
  intro i
  obtain ⟨L,hT,hB⟩ := h i.val i.property
  refine ⟨⟨L,D.allObstructions_allowed ρ X i hB⟩,?_ ,hT⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in

theorem allowed_proper (hp : 2≤p) (l : D.Labels ρ X) :
    (D.allowedSet ρ X l)ᶜ.Nonempty := by
  classical
  have hc : 2 ≤ (D.special ρ).card := by rw [H.specialCard]; exact hp
  have hlt : 1 < (D.special ρ).card := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hlt
  by_cases hxL : x ∈ l.val
  · refine ⟨y,?_⟩
    intro hyL
    exact hxy (D.label_meets_block_once ρ X l.property hxL hyL
      ((D.specialRoot ρ x hx).trans (D.specialRoot ρ y hy).symm))
  · exact ⟨x,hxL⟩

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in

theorem outsideSingletons_nonempty (hs : s=9*p) (hp : 2≤p) (π : P) :
    (D.outsideSingletons π).Nonempty := by
  classical
  have hb : 0 < Fintype.card B := by rw [H.binCount,hs]; omega
  let _ : Nonempty B := Fintype.card_pos_iff.mp hb
  obtain ⟨b⟩ := ‹Nonempty B›
  have hq : 0 < (H.witness π b).card := by rw [H.witnessCard]; have hh := H.largeParameters.2; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hq
  have hv' := H.witnessSubset π b hv
  have hn : v ∉ D.special π := fun he => Finset.disjoint_left.mp (D.specialBinDisjoint π b) he hv'
  exact ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩⟩

omit [DecidableEq B] [Nonempty P] in
include H in
theorem indexedObstruction_nonempty (hs : s=9*p) (hp : 2≤p) (i : D.ObstructionIndices ρ X) :
    (D.indexedObstruction ρ X i).Nonempty := by
  classical
  have h : i.val.Nonempty := by
    have hi := i.property
    rcases Finset.mem_union.mp hi with ho | ht
    · obtain ⟨π,_,he⟩ := Finset.mem_image.mp ho
      obtain ⟨v,hv⟩ := D.outsideSingletons_nonempty H hs hp π
      rw [← he]
      exact ⟨v,Finset.mem_union_left _ hv⟩
    · obtain ⟨L,_,he⟩ := Finset.mem_image.mp ht
      rw [← he]
      exact ⟨L,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩
  obtain ⟨L,hL⟩ := h
  exact ⟨⟨L,D.allObstructions_allowed ρ X i hL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩⟩

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem singleton_recognition_max (π : P) {z : V} (hz : z ∈ D.special π) :
    D.recognitionCount ({z}:Finset V)=(({z}:Finset V) ∩ D.special π).card := by
  classical
  have hr : D.recognitionCount ({z}:Finset V)≤1 := by
    unfold recognitionCount
    apply Finset.sup_le
    intro θ _
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have hl := D.recognitionCount_ge ({z}:Finset V) π
  have hcard : (({z}:Finset V) ∩ D.special π).card=1 := by
    have he : ({z}:Finset V) ∩ D.special π = {z} := by
      apply Finset.inter_eq_left.mpr
      intro x hx
      simpa [Finset.mem_singleton.mp hx] using hz
    rw [he,Finset.card_singleton]
  omega

include H S in

theorem lemma52_requestConditions (hs : s=9*p) (hp : 2≤p) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special ρ).card)
    (hdef : chi (D.graph.induce (X : Set V)) > D.recognitionCount X) :
    RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) := by
  classical
  constructor
  · exact D.allowed_proper H ρ X hp
  · exact D.indexedObstruction_nonempty H ρ X hs hp
  · intro C
    let C' : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin (chi D.graph)) :=
      SimpleGraph.Coloring.mk (fun x => C x.val) (fun h he => C.valid h he)
    have hchi := D.chi_exact H hs
    obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C' hs hchi
    have hex : ∃ A ∈ D.allObstructions ρ X, ∀ L∈A, ¬D.ServesLabel C' L := by
      by_cases hne : π=ρ
      · subst π
        obtain ⟨L,hL,hfail⟩ := D.target_phase_some_request_fails H C' ρ X hm hsp hrep (by simpa [hmax] using hdef)
        refine ⟨D.targetObstruction ρ L,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L,hL,rfl⟩),?_⟩
        intro M hM
        rcases Finset.mem_union.mp hM with ho | hi
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ho
          exact D.outside_singleton_unserved H C' ρ hm hsp hrep (Finset.mem_sdiff.mp hz).2
        · simpa [Finset.mem_singleton.mp hi] using hfail
      · refine ⟨D.otherObstruction ρ X π,Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨π,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩),?_⟩
        exact fun _ hL => D.other_obstruction_unserved H C' ρ π X hne hm hsp hrep hL
    obtain ⟨A,hA,hfail⟩ := hex
    refine ⟨⟨A,hA⟩,?_⟩
    intro l hl hserved
    apply hfail l.val (Finset.mem_filter.mp hl).2
    obtain ⟨v,hv⟩ := hserved
    refine ⟨C v,⟨v,(D.class_emptyDeletion_iff C' v (C v)).mpr rfl⟩,?_⟩
    intro w hw
    exact hv w ((D.class_emptyDeletion_iff C' w (C v)).mp hw)
  · refine ⟨D.displayedOptimum H hs ρ X hX hmax,
      {l : D.Labels ρ X | l.val ∈ D.targetTransversal ρ X},
      D.lift_hits_transversal ρ X _ (D.targetTransversal_hits H S ρ X hX),?_⟩
    intro l hl
    exact D.served_by_displayed_optimum H hs ρ X hX hmax (D.allowedSet ρ X l)
      (D.displayed_target_labels_served H ρ X hX hl)
  · intro l z hz
    obtain ⟨π,_,hzπ,_,hhit⟩ := D.incidenceTransversal_hits H S ρ X l.property z hz
    let Y : Finset V := {z}
    have hY : Y.card≤h := by simpa [Y] using S.hpos
    have hπ := D.singleton_recognition_max π hzπ
    have hYset : (Y : Set V) = {z} := by simp [Y]
    refine ⟨{a : D.Labels ρ X | a.val ∈ D.incidenceTransversal l.val z π},
      Finset.mem_insert_self _ _,D.lift_hits_transversal ρ X _ hhit,?_⟩
    rw [← hYset]
    refine ⟨D.displayedOptimum H hs π Y hY hπ,?_⟩
    intro a ha hne
    rcases Finset.mem_insert.mp ha with he | hm
    · exact (hne (Subtype.ext he)).elim
    · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
      have hserve := D.displayed_special_singleton_served π Y hw
      exact D.served_by_displayed_optimum H hs π Y hY hπ (D.allowedSet ρ X a) (by simpa [allowedSet,← he] using hserve)

omit [DecidableEq B] [Nonempty P] in
include H in
theorem lemma52_cardinal_bounds (hX : X.card≤h) :
    Fintype.card (D.Labels ρ X) ≤ Fintype.card V+h ∧
      Fintype.card (D.ObstructionIndices ρ X) ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  constructor
  · simpa using D.allowedLabels_count_le ρ X hX
  · simpa using D.obstruction_count_le H ρ X hX

end DoubleCritical.PhaseData
end

-- DoubleCritical.BitProperty
section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

theorem extension_chi_le (J : SimpleGraph V) [Finite V] [Finite A] (N : A → Set V) :
    chi (extensionGraph J N) ≤ chi J + 1 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨C⟩ := colorable_chi J
  let D : (extensionGraph J N).Coloring (Fin (chi J) ⊕ Fin 1) :=
    SimpleGraph.Coloring.mk
      (Sum.elim (fun x => Sum.inl (C x)) (fun _ => Sum.inr 0)) (by
        intro x y h he
        cases x with
        | inl x =>
          cases y with
          | inl y => exact C.valid h (Sum.inl.inj he)
          | inr y => cases he
        | inr x =>
          cases y with
          | inl y => cases he
          | inr y => exact h)
  simpa using chi_le_of_coloring (extensionGraph J N) D

theorem extension_chi_eq_of_blocking (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V)
    (h : ∀ C : J.Coloring (Fin (chi J)), ∃ a : A, Blocked C N a) :
    chi (extensionGraph J N) = chi J + 1 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  have hup := extension_chi_le J N
  by_contra hne
  have hle : chi (extensionGraph J N) ≤ chi J := by omega
  obtain ⟨D⟩ := (chi_le_iff_colorable (extensionGraph J N) (chi J)).mp hle
  let C : J.Coloring (Fin (chi J)) :=
    SimpleGraph.Coloring.mk (fun x => D (Sum.inl x)) (fun hadj => D.valid hadj)
  obtain ⟨a, ha⟩ := h C
  obtain ⟨z, hz, he⟩ := ha (D (Sum.inr a))
  exact D.valid (show (extensionGraph J N).Adj (Sum.inl z) (Sum.inr a) from hz) he

def bitNeighborhood (β : V → Bool) (i : Bool) : Set V := {x | β x = i}

def BitProperty (P : SimpleGraph V) (β : V → Bool) : Prop :=
  VertexCritical P ∧ (∀ i : Bool, (bitNeighborhood β i).Nonempty) ∧
  (∀ C : P.Coloring (Fin (chi P)), ∃ i : Bool, Blocked C (bitNeighborhood β) i) ∧
  ∀ (i : Bool) (z : V), β z = i →
    ∃ C : (deleteVertices P {z}).Coloring (Fin (chi (deleteVertices P {z}))),
      ServedAfterDeletion C (bitNeighborhood β i)

theorem bitProperty_extension (P : SimpleGraph V) [Finite V]
    (β : V → Bool) (h : BitProperty P β) :
    IsExtension P (bitNeighborhood β) := by
  classical
  let _ := Fintype.ofFinite V
  have hextra := extension_chi_eq_of_blocking P (bitNeighborhood β) h.2.2.1
  refine ⟨inferInstance, h.2.1, h.1, hextra, ?_⟩
  intro a z haz
  have hz : β z = a := haz
  obtain ⟨C, v, hv⟩ := h.2.2.2 a z hz
  have ht : chi (deleteVertices P {z}) + 2 = chi (extensionGraph P (bitNeighborhood β)) := by
    rw [hextra]
    have hcrit := h.1.2 z
    omega
  apply endpoint_critical_of_colorable (extensionGraph P (bitNeighborhood β)) ht.symm
  let col : ({(Sum.inr a : V ⊕ Bool), Sum.inl z}ᶜ : Set (V ⊕ Bool)) →
      Fin (chi (deleteVertices P {z})) :=
    fun x => match x with
      | ⟨Sum.inl w, hw⟩ => C ⟨w, by
          have hwz : w ≠ z := fun he => hw (by simp [he])
          simpa using hwz⟩
      | ⟨Sum.inr _, _⟩ => C v
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ hadj he
  · have hxz : x ≠ z := fun e => hx (by simp [e])
    have hyz : y ≠ z := fun e => hy (by simp [e])
    exact C.valid (v:=⟨x,by simpa using hxz⟩) (w:=⟨y,by simpa using hyz⟩) hadj he
  · have hyne : y ≠ a := fun e => hy (by simp [e])
    have hxz : x ≠ z := fun e => hx (by simp [e])
    have hc : C ⟨x, by simpa using hxz⟩ = C v := he
    have hpart : β x = a := hv _ hc
    have hedge : β x = y := hadj
    exact hyne (hedge.symm.trans hpart)
  · have hxne : x ≠ a := fun e => hx (by simp [e])
    have hyz : y ≠ z := fun e => hy (by simp [e])
    have hc : C ⟨y, by simpa using hyz⟩ = C v := he.symm
    have hpart : β y = a := hv _ hc
    have hedge : β y = x := hadj
    exact hxne (hedge.symm.trans hpart)
  · exact hadj

end DoubleCritical
end

-- DoubleCritical.PhaseBitProperty
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (T : D.Types H) (S : D.Separators H) (hs : s=9*p)

omit [Fintype P] [DecidableEq B] [Nonempty P] in
def vertexType (x : V) : Bool := T.blockType (D.block x)

omit [Fintype P] [DecidableEq B] in
include hs in
theorem type_nonempty (i : Bool) : (bitNeighborhood (D.vertexType H T) i).Nonempty := by
  classical
  have hb : 0 < Fintype.card B := by rw [H.binCount,hs]; have hp:=T.specialAtLeastTwo; omega
  let _ : Nonempty B := Fintype.card_pos_iff.mp hb
  obtain ⟨π⟩ := ‹Nonempty P›
  obtain ⟨b⟩ := ‹Nonempty B›
  have hw := T.witnessesBoth π b i
  have hn : 0 < ((H.witness π b).filter (fun x => T.blockType (D.block x)=i)).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hn

  exact ⟨x,(Finset.mem_filter.mp hx).2⟩

include H T S hs in
theorem vertexCritical_of_phase_conditions : VertexCritical D.graph := by
  obtain ⟨π⟩ := ‹Nonempty P›
  have hp : 0 < (D.special π).card := by rw [H.specialCard]; have hh:=T.specialAtLeastTwo; omega
  obtain ⟨v,_⟩ := Finset.card_pos.mp hp
  refine ⟨⟨v⟩,?_⟩
  intro z
  obtain ⟨θ,hθ⟩ := T.eachVertexSpecial z
  have hmax := D.singleton_recognition_max θ hθ
  have he : (({z}:Finset V) ∩ D.special θ).card=1 := by
    have hi : ({z}:Finset V) ∩ D.special θ = {z} :=
      Finset.inter_eq_left.mpr (by intro x hx; simpa [Finset.mem_singleton.mp hx] using hθ)
    rw [hi,Finset.card_singleton]
  have hd := D.deletion_chi_exact H hs ({z}:Finset V) (by simpa using S.hpos)
  have hchi := D.chi_exact H hs
  rw [hmax,he] at hd
  have hpos := T.specialAtLeastTwo
  change chi (deleteVertices D.graph {z})+1=chi D.graph
  have hsingleton : (({z}:Finset V):Set V) = {z} := by simp
  rw [← hsingleton]
  omega

include S hs in

theorem bitProperty_of_phase_conditions : BitProperty D.graph (D.vertexType H T) := by
  classical
  refine ⟨D.vertexCritical_of_phase_conditions H T S hs,D.type_nonempty H T hs,?_ ,?_⟩
  · intro C
    let C' : (deleteVertices D.graph ((∅:Finset V):Set V)).Coloring (Fin (chi D.graph)) :=
      SimpleGraph.Coloring.mk (fun x => C x.val) (fun h he => C.valid h he)
    obtain ⟨i,hi⟩ := D.root_type_meets_every_color H T C' hs (D.chi_exact H hs)
    refine ⟨i,?_⟩
    intro c
    obtain ⟨x,hxt,hxc⟩ := hi c
    exact ⟨x,hxt,hxc⟩
  · intro i z hz
    obtain ⟨π,w,hzπ,hwπ,hzw,ht⟩ := D.another_special_same_type H T z
    let X : Finset V := {z}
    have hX : X.card≤h := by simpa [X] using S.hpos
    have hXset : (X : Set V) = {z} := by simp [X]
    rw [← hXset]
    have hmax := D.singleton_recognition_max π hzπ
    have hw : w ∈ D.special π \ X := Finset.mem_sdiff.mpr
      ⟨hwπ,fun he => hzw (Finset.mem_singleton.mp he).symm⟩
    let C := D.displayedOptimum H hs π X hX hmax
    have hserve := D.served_by_displayed_optimum H hs π X hX hmax ({w}:Set V)
      (D.displayed_special_singleton_served π X hw)
    have htype : D.vertexType H T w=i := ht.symm.trans hz
    obtain ⟨v,hv⟩ := hserve
    refine ⟨C,v,?_⟩
    intro a ha
    have he : a.val=w := Set.mem_singleton_iff.mp (hv a ha)
    exact he.symm ▸ htype

end DoubleCritical.PhaseData
end

-- DoubleCritical.Lemma52Contextual
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]

theorem lemma52_contextual (D : PhaseData V P B K) {p s q h : ℕ}
    (H : D.Conditions p s q h) (T : D.Types H) (S : D.Separators H)
    (hs : s=9*p) (X : Finset V) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V)) > loss D.graph (X : Set V)) :
    VertexCritical D.graph ∧ 2 ≤ chi D.graph ∧
      ∃ ρ : P,
        DoubleCritical.ProductIsolation.RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) ∧
        Fintype.card (D.Labels ρ X) ≤ Fintype.card V+h ∧
        Fintype.card (D.ObstructionIndices ρ X) ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  classical
  have hp := T.specialAtLeastTwo
  have hchi : 2 ≤ chi D.graph := by
    rw [D.chi_exact H hs]
    omega
  have hcritical := D.vertexCritical_of_phase_conditions H T S hs
  obtain ⟨ρ,hmax⟩ := D.exists_max_phase X
  rw [D.loss_exact H hs X hX] at hdef
  exact ⟨hcritical,hchi,ρ,D.lemma52_requestConditions H S ρ X hs hp hX hmax hdef,
    D.lemma52_cardinal_bounds H ρ X hX⟩

end DoubleCritical.PhaseData
end

-- DoubleCritical.PrivateCover.BoxInterface
section
namespace DoubleCritical.PrivateCover

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Box (n : ℕ) := Fin n → Option Bool

def Matches {n : ℕ} (b : Box n) (w : Word n) : Prop :=
  ∀ i a, b i=some a → w i=a

def Permits {n : ℕ} (b : Box n) (i : Fin n) (a : Bool) : Prop :=
  b i=none ∨ b i=some a

def PrivateIn {n : ℕ} (C : Finset (Box n)) (b : Box n) (w : Word n) : Prop :=
  Matches b w ∧ ∀ c∈C, c≠b → ¬ Matches c w

theorem matches_permits {n : ℕ} {b : Box n} {w : Word n}
    (h : Matches b w) (i : Fin n) : Permits b i (w i) := by
  cases he : b i with
  | none => exact Or.inl he
  | some a => exact Or.inr ((h i a he).symm ▸ he)

theorem permits_iff_matches {n : ℕ} (b : Box n) (i : Fin n) (a : Bool) :
    Permits b i a ↔ ∃ w : Word n, Matches b w ∧ w i=a := by
  constructor
  · intro h
    let w : Word n := fun k => if k=i then a else (b k).getD false
    refine ⟨w,?_,by simp [w]⟩
    intro k c hk
    by_cases hki : k=i
    · subst k
      rcases h with h | h
      · rw [h] at hk
        contradiction
      · have hc := Option.some.inj (h.symm.trans hk)
        simp [w,hc]
    · simp [w,hki,hk]
  · rintro ⟨w,hw,rfl⟩
    exact matches_permits hw i

def ReportingProperties {n : ℕ} {U : Type*} (ρ : Word n → U) : Prop :=
  (∀ (u : U) (i : Fin n) (a : Bool), ∃ w, ρ w=u ∧ w i=a) ∧
  (∀ a b : U, a≠b → ∃ C : Finset (Box n),
    (∀ w, ρ w≠a ↔ ∃ c∈C, Matches c w) ∧
    (∀ c∈C, ∀ i v, Permits c i v →
      ∃ w : Word n, ρ w=b ∧ w i=v ∧ PrivateIn C c w))

def Lemma31Conclusion (j : ℕ) (U : Type*) : Prop :=
  ∃ n : ℕ, 0<n ∧ n≤96*j ∧ ∃ ρ : Word n → U, ReportingProperties ρ

end DoubleCritical.PrivateCover
end

-- DoubleCritical.SuccessorWinners
section
namespace DoubleCritical.ProductIsolation

def cyclicSucc {ell : ℕ} (i : Fin ell) : Fin ell :=
  ⟨(i.val+1) % ell,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cyclicPred {ell : ℕ} (i : Fin ell) : Fin ell :=
  if h : i.val = 0 then ⟨ell-1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

theorem cyclicSucc_pred {ell : ℕ} (i : Fin ell) : cyclicSucc (cyclicPred i)=i := by
  apply Fin.ext
  unfold cyclicPred
  split
  · rename_i h
    change (ell-1+1) % ell=i.val
    have he : ell-1+1=ell := by have := i.isLt; omega
    rw [he,Nat.mod_self,h]
  · rename_i h
    change (i.val-1+1) % ell=i.val
    have he : i.val-1+1=i.val := by omega
    rw [he,Nat.mod_eq_of_lt i.isLt]

theorem cyclicSucc_ne_self {ell : ℕ} (h : 2≤ell) (i : Fin ell) :
    cyclicSucc i ≠ i := by
  intro e
  have ev : (i.val+1) % ell=i.val := congrArg Fin.val e
  by_cases k : i.val+1<ell
  · rw [Nat.mod_eq_of_lt k] at ev
    omega
  · have hi : i.val+1=ell := by have := i.isLt; omega
    rw [hi,Nat.mod_self] at ev
    omega

theorem cyclicPred_ne_succ {ell : ℕ} (h : 3≤ell) (i : Fin ell) :
    cyclicPred i ≠ cyclicSucc i := by
  intro e
  have ev := congrArg Fin.val e
  unfold cyclicPred cyclicSucc at ev
  split at ev
  · rename_i h0
    change ell-1=(i.val+1) % ell at ev
    rw [h0] at ev
    rw [Nat.mod_eq_of_lt (by omega : 0+1<ell)] at ev
    omega
  · rename_i hn
    change i.val-1=(i.val+1) % ell at ev
    by_cases k : i.val+1<ell
    · rw [Nat.mod_eq_of_lt k] at ev
      omega
    · have hi : i.val+1=ell := by have := i.isLt; omega
      rw [hi,Nat.mod_self] at ev
      omega

theorem cyclic_closed_all {ell : ℕ} (P : Fin ell → Prop)
    (x : Fin ell) (hx : P x)
    (hnext : ∀ i, P i → P (cyclicSucc i)) : ∀ i, P i := by
  have hp : 0<ell := Nat.zero_lt_of_lt x.isLt
  have walk : ∀ k : ℕ, P ⟨(x.val+k) % ell,Nat.mod_lt _ hp⟩ := by
    intro k
    induction k with
    | zero =>
      have e : (⟨(x.val+0) % ell,Nat.mod_lt _ hp⟩ : Fin ell)=x := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt x.isLt]
      exact e.symm ▸ hx
    | succ k ih =>
      have h := hnext _ ih
      have e : cyclicSucc (⟨(x.val+k) % ell,Nat.mod_lt _ hp⟩ : Fin ell) =
          ⟨(x.val+(k+1)) % ell,Nat.mod_lt _ hp⟩ := by
        apply Fin.ext
        change (((x.val+k) % ell)+1) % ell=(x.val+(k+1)) % ell
        rw [Nat.mod_add_mod,Nat.add_assoc]
      exact e ▸ h
  intro i
  let k := ell-x.val+i.val
  have he : (⟨(x.val+k) % ell,Nat.mod_lt _ hp⟩ : Fin ell)=i := by
    apply Fin.ext
    change (x.val+k) % ell=i.val
    have hdate : x.val+k=ell+i.val := by dsimp [k]; have := x.isLt; omega
    rw [hdate,Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]
  exact he ▸ walk k

def Kept {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell) (g : Fin b) : Prop :=
  ¬ ∃ h : Fin b, r h=((r g).1,cyclicSucc (r g).2)

theorem exists_kept_label {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell)
    (hbl : b<ell) (l : L) (hex : ∃ g, (r g).1=l) :
    ∃ g, (r g).1=l ∧ Kept r g := by
  classical
  by_contra hnone
  let Occ := fun i : Fin ell => ∃ g : Fin b, r g=(l,i)
  obtain ⟨g,hg⟩ := hex
  have ho : Occ (r g).2 := ⟨g,Prod.ext hg rfl⟩
  have step : ∀ i, Occ i → Occ (cyclicSucc i) := by
    intro i hi
    obtain ⟨g,hg⟩ := hi
    have hfirst : (r g).1=l := congrArg Prod.fst hg
    have hs : ¬ Kept r g := fun hk => hnone ⟨g,hfirst,hk⟩
    unfold Kept at hs
    obtain ⟨j,hj⟩ := Classical.not_not.mp hs
    exact ⟨j,by simpa [hg] using hj⟩
  have hall := cyclic_closed_all Occ (r g).2 ho step
  let S := (Finset.univ : Finset (Fin b)).image (fun k => (r k).2)
  have hsub : (Finset.univ : Finset (Fin ell)) ⊆ S := by
    intro i _
    obtain ⟨k,hk⟩ := hall i
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,congrArg Prod.snd hk⟩
  have hcard : ell≤S.card := by simpa using Finset.card_le_card hsub
  have hcard' : S.card≤b := by
    simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin b))) (f := fun k => (r k).2))
  omega

theorem isolated_index {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell)
    (he : 3≤ell) (g : Fin b) (l : L) (i : Fin ell)
    (hg : r g=(l,i))
    (hother : ∀ k, k≠g → (r k).1=l → r k=(l,cyclicPred i)) :
    Kept r g ∧ ∀ k, k≠g → (r k).1=l → ¬ Kept r k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    have hk' : r k=(l,cyclicSucc i) := by simpa [hg] using hk
    by_cases eq : k=g
    · subst k
      rw [hg] at hk'
      exact cyclicSucc_ne_self (by omega) i (congrArg Prod.snd hk').symm
    · have hl : (r k).1=l := congrArg Prod.fst hk'
      have hp := hother k eq hl
      exact cyclicPred_ne_succ he i (congrArg Prod.snd (hp.symm.trans hk'))
  · intro k hkg hl hk
    apply hk
    refine ⟨g,?_⟩
    rw [hother k hkg hl,cyclicSucc_pred]
    exact hg

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ProductIsolation
section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

def pointBox {n : ℕ} (w : Word n) : Box n := fun i => some (w i)
def freeBox (n : ℕ) : Box n := fun _ => none

theorem matches_point_iff {n : ℕ} (a b : Word n) :
    Matches (pointBox a) b ↔ b=a := by
  constructor
  · intro h
    funext i
    exact h i (a i) rfl
  · rintro rfl
    intro i v hv
    exact Option.some.inj hv

theorem matches_free {n : ℕ} (w : Word n) : Matches (freeBox n) w := by
  intro i a h
  cases h

theorem permitted_point_eq {n : ℕ} (w : Word n) (i : Fin n) (v : Bool)
    (h : Permits (pointBox w) i v) : w i=v := by
  rcases h with h | h
  · cases h
  · exact Option.some.inj h

theorem exists_permitted {n : ℕ} (B : Box n) (i : Fin n) :
    ∃ v, Permits B i v := by
  cases h : B i with
  | none => exact ⟨false,Or.inl h⟩
  | some v => exact ⟨v,Or.inr h⟩

theorem choose_product_with_bit {b : ℕ} {width : Fin b → ℕ}
    (positive : ∀ g, 0<width g) (B : ∀ g, Box (width g))
    (Good : ∀ g, Word (width g) → Prop)
    (h : ∀ g k v, Permits (B g) k v → ∃ w, Good g w ∧ w k=v)
    (g₀ : Fin b) (i₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (B g₀) i₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      (∀ g, Good g (w g)) ∧ w g₀ i₀=v₀ := by
  classical
  have base : ∀ g, ∃ w, Good g w := by
    intro g
    let i : Fin (width g) := ⟨0,positive g⟩
    obtain ⟨v,hv⟩ := exists_permitted (B g) i
    obtain ⟨w,hw,_⟩ := h g i v hv
    exact ⟨w,hw⟩
  let u : (g : Fin b) → Word (width g) := fun g => Classical.choose (base g)
  have hu : ∀ g, Good g (u g) := fun g => Classical.choose_spec (base g)
  obtain ⟨s,hs,hbit⟩ := h g₀ i₀ v₀ allowed
  let w : (g : Fin b) → Word (width g) :=
    fun g => if e : g=g₀ then e.symm ▸ s else u g
  refine ⟨w,?_,?_⟩
  · intro g
    by_cases e : g=g₀
    · subst g
      simpa [w] using hs
    · simpa [w,e] using hu g
  · simpa [w] using hbit

structure ReportSystem (L : Type*) (b ell : ℕ) (width : Fin b → ℕ) where
  blocks : Fin b → Finset L
  positive : ∀ g, 0 < width g
  report : ∀ g, Word (width g) → L × Fin ell
  sound : ∀ g w, (report g w).1 ∈ blocks g
  fixedBit : ∀ g l, l ∈ blocks g → ∀ i k v,
    ∃ w, report g w=(l,i) ∧ w k=v
  cover : ∀ g, L → Fin ell → Finset (Box (width g))
  cover_exact : ∀ g l, l ∈ blocks g → ∀ i w,
    report g w ≠ (l,cyclicSucc i) ↔ ∃ c∈cover g l i, Matches c w
  private_point : ∀ g l, l ∈ blocks g → ∀ i c, c ∈ cover g l i →
    ∀ k v, Permits c k v →
    ∃ w, report g w=(l,cyclicPred i) ∧ w k=v ∧ PrivateIn (cover g l i) c w

noncomputable def reportSystemOfPrivateCover {L : Type*} {b ell : ℕ}
    {width : Fin b → ℕ} (B : Fin b → Finset L) (hpos : ∀ g, 0<width g)
    (he : 3≤ell)
    (ρ : ∀ g, Word (width g) → {l : L // l∈B g} × Fin ell)
    (hρ : ∀ g, ReportingProperties (ρ g)) : ReportSystem L b ell width := by
  classical
  let r : ∀ g, Word (width g) → L × Fin ell :=
    fun g w => ((ρ g w).1.val,(ρ g w).2)
  have hcov (g : Fin b) (l : L) (h : l∈B g) (i : Fin ell) :
      ∃ C : Finset (Box (width g)),
      (∀ w, ρ g w ≠ ((⟨l,h⟩ : {x : L // x∈B g}),cyclicSucc i) ↔
        ∃ c∈C, Matches c w) ∧
      (∀ c∈C, ∀ k v, Permits c k v →
        ∃ w, ρ g w=((⟨l,h⟩ : {x : L // x∈B g}),cyclicPred i) ∧
          w k=v ∧ PrivateIn C c w) := by
    apply (hρ g).2
    intro e
    exact cyclicPred_ne_succ he i (congrArg Prod.snd e).symm
  let C : ∀ g, L → Fin ell → Finset (Box (width g)) :=
    fun g l i => if h : l∈B g then Classical.choose (hcov g l h i) else ∅
  have lift_eq (g : Fin b) (w : Word (width g)) (l : L) (h : l∈B g) (i : Fin ell) :
      r g w=(l,i) ↔ ρ g w=((⟨l,h⟩ : {x : L // x∈B g}),i) := by
    constructor
    · intro e
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst e
      · exact congrArg (fun x : L × Fin ell => x.2) e
    · intro e
      exact Prod.ext (congrArg (fun x : {x : L // x∈B g} × Fin ell => x.1.val) e)
        (congrArg (fun x : {x : L // x∈B g} × Fin ell => x.2) e)
  refine ⟨B,hpos,r,?_,?_,C,?_,?_⟩
  · intro g w
    exact (ρ g w).1.property
  · intro g l h i k v
    obtain ⟨w,hw,hbit⟩ := (hρ g).1 (⟨l,h⟩,i) k v
    exact ⟨w,(lift_eq g w l h i).2 hw,hbit⟩
  · intro g l h i w
    have hspec := (Classical.choose_spec (hcov g l h i)).1 w
    rw [show C g l i = Classical.choose (hcov g l h i) by simp [C,h]]
    constructor
    · intro hr
      apply hspec.1
      exact fun e => hr ((lift_eq g w l h _).2 e)
    · intro hc e
      exact (hspec.2 hc) ((lift_eq g w l h _).1 e)
  · intro g l h i c hc k v hv
    have hC : C g l i = Classical.choose (hcov g l h i) := by simp [C,h]
    rw [hC] at hc
    obtain ⟨w,hw,hbit,hpriv⟩ :=
      (Classical.choose_spec (hcov g l h i)).2 c hc k v hv
    exact ⟨w,(lift_eq g w l h _).2 hw,hbit,by simpa only [hC] using hpriv⟩

structure Product (b : ℕ) (width : Fin b → ℕ) where
  group : Fin b
  point : Word (width group)
  factors : ∀ g, Box (width g)

def label {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : L :=
  (S.report p.group p.point).1

def index {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : Fin ell :=
  (S.report p.group p.point).2

def Valid {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : Prop :=
  p.factors p.group=pointBox p.point ∧
  (∀ h, h≠p.group → label S p ∈ S.blocks h →
    p.factors h ∈ S.cover h (label S p) (index S p)) ∧
  (∀ h, h≠p.group → label S p ∉ S.blocks h → p.factors h=freeBox (width h))

def Active {b : ℕ} {width : Fin b → ℕ}
    (p : Product b width) (w : ∀ g, Word (width g)) : Prop :=
  ∀ g, Matches (p.factors g) (w g)

theorem active_point {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    {S : ReportSystem L b ell width} {p : Product b width}
    {w : ∀ g, Word (width g)} (hv : Valid S p) (ha : Active p w) :
    w p.group=p.point := by
  have h := ha p.group
  rw [hv.1] at h
  exact (matches_point_iff _ _).1 h

theorem active_kept {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    {p : Product b width} {w : ∀ g, Word (width g)}
    (hv : Valid S p) (ha : Active p w) :
    Kept (fun g => S.report g (w g)) p.group := by
  have hp := active_point hv ha
  intro hx
  obtain ⟨g,hg⟩ := hx
  change S.report g (w g) =
    ((S.report p.group (w p.group)).1, cyclicSucc (S.report p.group (w p.group)).2) at hg
  rw [hp] at hg
  change S.report g (w g)=(label S p,cyclicSucc (index S p)) at hg
  by_cases eq : g=p.group
  · subst g
    rw [hp] at hg
    have e := congrArg Prod.snd hg
    exact cyclicSucc_ne_self (by omega) (index S p) e.symm
  · have hm : label S p ∈ S.blocks g := by
      have hsound := S.sound g (w g)
      rw [hg] at hsound
      exact hsound
    exact ((S.cover_exact g (label S p) hm (index S p) (w g)).2
      ⟨p.factors g,hv.2.1 g eq hm,ha g⟩) hg

theorem exists_active_product {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (w : ∀ g, Word (width g)) (g : Fin b)
    (hk : Kept (fun h => S.report h (w h)) g) :
    ∃ p : Product b width, Valid S p ∧ Active p w ∧
      p.group=g ∧ label S p=(S.report g (w g)).1 := by
  classical
  let l := (S.report g (w g)).1
  let i := (S.report g (w g)).2
  have each : ∀ h : Fin b, ∃ c : Box (width h),
      Matches c (w h) ∧ (h=g → c=pointBox (w h)) ∧
      (h≠g → l∈S.blocks h → c∈S.cover h l i) ∧
      (h≠g → l∉S.blocks h → c=freeBox (width h)) := by
    intro h
    by_cases e : h=g
    · exact ⟨pointBox (w h),(matches_point_iff _ _).2 rfl,fun _ => rfl,
        fun hn => (hn e).elim,fun hn => (hn e).elim⟩
    · by_cases hm : l∈S.blocks h
      · have hneq : S.report h (w h)≠(l,cyclicSucc i) :=
          fun hr => hk ⟨h,hr⟩
        obtain ⟨c,hc,hmatch⟩ := (S.cover_exact h l hm i (w h)).1 hneq
        exact ⟨c,hmatch,fun hn => (e hn).elim,fun _ _ => hc,
          fun _ hn => (hn hm).elim⟩
      · exact ⟨freeBox (width h),matches_free _,fun hn => (e hn).elim,
          fun _ hn => (hm hn).elim,fun _ _ => rfl⟩
  let c : ∀ h, Box (width h) := fun h => Classical.choose (each h)
  have hc := fun h => Classical.choose_spec (each h)
  let p : Product b width := ⟨g,w g,c⟩
  refine ⟨p,⟨(hc g).2.1 rfl,?_,?_⟩,fun h => (hc h).1,rfl,rfl⟩
  · intro h he hm
    exact (hc h).2.2.1 he hm
  · intro h he hm
    exact (hc h).2.2.2 he hm

theorem active_labels_transversal {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (w : ∀ g, Word (width g)) :
    ∀ h : Fin b, ∃ p : Product b width, Valid S p ∧ Active p w ∧
      label S p∈S.blocks h := by
  intro h
  let l := (S.report h (w h)).1
  obtain ⟨g,hg,hk⟩ := exists_kept_label (fun k => S.report k (w k)) hbl l ⟨h,rfl⟩
  obtain ⟨p,hv,ha,_,hl⟩ := exists_active_product S w g hk
  exact ⟨p,hv,ha,by rw [hl,hg]; exact S.sound h (w h)⟩

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.PrivateProduct
section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

theorem active_product_ext {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    {S : ReportSystem L b ell width} {p q : Product b width}
    {w : ∀ g, Word (width g)}
    (hp : Valid S p) (hq : Valid S q) (ap : Active p w) (aq : Active q w)
    (hg : q.group=p.group) (hf : q.factors=p.factors) : q=p := by
  cases p with
  | mk pg px pf =>
    cases q with
    | mk qg qx qf =>
      change qg=pg at hg
      subst qg
      change qf=pf at hf
      subst qf
      have ep := active_point hp ap
      have eq := active_point hq aq
      change w pg=px at ep
      change w pg=qx at eq
      have ee : qx=px := eq.symm.trans ep
      exact congrArg (fun z : Word (width pg) => (⟨pg,z,pf⟩ : Product b width)) ee

theorem isolate_product {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    (p : Product b width) (hv : Valid S p) (D : Set L)
    (hD : ∀ h : Fin b, ∃ l∈S.blocks h, l∈D)
    (hl : label S p∈D)
    (g₀ : Fin b) (k₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (p.factors g₀) k₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      Active p w ∧ (∀ g, (S.report g (w g)).1∈D) ∧
      (∀ q : Product b width, Valid S q → Active q w → label S q=label S p → q=p) ∧
      w g₀ k₀=v₀ := by
  classical
  let l := label S p
  let i := index S p
  let Good : ∀ g, Word (width g) → Prop := fun h x =>
    Matches (p.factors h) x ∧
      (h≠p.group → l∈S.blocks h →
        S.report h x=(l,cyclicPred i) ∧
          PrivateIn (S.cover h l i) (p.factors h) x) ∧
      (h≠p.group → l∉S.blocks h → (S.report h x).1∈D)
  have each : ∀ (g : Fin b) (k : Fin (width g)) (v : Bool),
      Permits (p.factors g) k v → ∃ w, Good g w ∧ w k=v := by
    intro g k v hvbit
    by_cases eq : g=p.group
    · subst g
      rw [hv.1] at hvbit
      refine ⟨p.point,⟨?_,fun h => (h rfl).elim,fun h => (h rfl).elim⟩,
        permitted_point_eq _ _ _ hvbit⟩
      rw [hv.1]
      exact (matches_point_iff _ _).2 rfl
    · by_cases hm : l∈S.blocks g
      · obtain ⟨w,hw,hbit,hpriv⟩ :=
          S.private_point g l hm i (p.factors g) (hv.2.1 g eq hm) k v hvbit
        exact ⟨w,⟨hpriv.1,fun _ _ => ⟨hw,hpriv⟩,fun _ hn => (hn hm).elim⟩,hbit⟩
      · obtain ⟨x,hx,hxd⟩ := hD g
        obtain ⟨w,hw,hbit⟩ := S.fixedBit g x hx i k v
        refine ⟨w,⟨?_,fun _ hn => (hm hn).elim,fun _ _ => ?_⟩,hbit⟩
        · rw [hv.2.2 g eq hm]
          exact matches_free _
        · simpa [hw] using hxd
  obtain ⟨w,hgood,hbit⟩ :=
    choose_product_with_bit S.positive p.factors Good each g₀ k₀ v₀ allowed
  have ha : Active p w := fun g => (hgood g).1
  have hpoint := active_point hv ha
  let reports := fun g => S.report g (w g)
  have hrp : reports p.group=(l,i) := by
    change S.report p.group (w p.group)=(l,i)
    rw [hpoint]
    rfl
  have hcomp : ∀ g, g≠p.group → (reports g).1=l → reports g=(l,cyclicPred i) := by
    intro g hne hlabel
    have hm : l∈S.blocks g := by
      rw [←hlabel]
      exact S.sound g (w g)
    exact ((hgood g).2.1 hne hm).1
  have hlabels : ∀ g, (reports g).1∈D := by
    intro g
    by_cases eq : g=p.group
    · subst g
      simpa [hrp] using hl
    · by_cases hm : l∈S.blocks g
      · have hr := ((hgood g).2.1 eq hm).1
        change (S.report g (w g)).1∈D
        simpa [hr] using hl
      · exact (hgood g).2.2 eq hm
  have hir := isolated_index reports he p.group l i hrp hcomp
  refine ⟨w,ha,hlabels,?_,hbit⟩
  intro q hq aq hlq
  have hqp := active_point hq aq
  have hlabelq : (reports q.group).1=l := by
    change (S.report q.group (w q.group)).1=l
    rw [hqp]
    exact hlq
  have hkg := active_kept S he hq aq
  have hg : q.group=p.group := by
    by_contra hn
    exact (hir.2 q.group hn hlabelq) hkg
  have hiq : index S q=i := by
    unfold index
    rw [←hqp,hg,hpoint]
    rfl
  have hfac : q.factors=p.factors := by
    funext h
    by_cases hh : h=p.group
    · subst h
      have fq : q.factors q.group=pointBox (w q.group) := by
        rw [hqp]
        exact hq.1
      have fp : p.factors p.group=pointBox (w p.group) := by
        rw [hpoint]
        exact hv.1
      rw [hg] at fq
      exact fq.trans fp.symm
    · have hhq : h≠q.group := by simpa [hg] using hh
      by_cases hm : l∈S.blocks h
      · have hmq : label S q∈S.blocks h := by simpa [hlq] using hm
        have mq := hq.2.1 h hhq hmq
        have mq' : q.factors h ∈ S.cover h l i := by simpa [hlq,hiq] using mq
        have priv := ((hgood h).2.1 hh hm).2
        by_contra hn
        exact (priv.2 (q.factors h) mq' hn) (aq h)
      · have hmq : label S q∉S.blocks h := by simpa [hlq] using hm
        exact (hq.2.2 h hhq hmq).trans (hv.2.2 h hh hm).symm
  exact active_product_ext hv hq ha aq hg hfac

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ProductTarget
section
namespace DoubleCritical.ProductIsolation
open DoubleCritical.PrivateCover

theorem inactive_disagreement {b : ℕ} {width : Fin b → ℕ}
    (p : Product b width) (w : ∀ g, Word (width g)) (h : ¬ Active p w) :
    ∃ (g : Fin b) (k : Fin (width g)) (v : Bool),
      p.factors g k=some v ∧ w g k≠v := by
  classical
  by_contra hn
  apply h
  intro g k v hv
  by_contra hne
  exact hn ⟨g,k,v,hv,hne⟩

theorem target_word {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 0<ell) (D : Set L)
    (hD : ∀ g, ∃ l∈S.blocks g, l∈D) :
    ∃ w : (g : Fin b) → Word (width g),
      (∀ g, (S.report g (w g)).1∈D) ∧
      ∀ p : Product b width, Valid S p → Active p w → label S p∈D := by
  classical
  have each : ∀ g, ∃ w, (S.report g w).1∈D := by
    intro g
    obtain ⟨l,hl,hd⟩ := hD g
    let i : Fin ell := ⟨0,he⟩
    let k : Fin (width g) := ⟨0,S.positive g⟩
    obtain ⟨w,hw,_⟩ := S.fixedBit g l hl i k false
    exact ⟨w,by simpa [hw] using hd⟩
  let w : (g : Fin b) → Word (width g) := fun g => Classical.choose (each g)
  have hgood : ∀ g, (S.report g (w g)).1∈D := fun g => Classical.choose_spec (each g)
  refine ⟨w,hgood,?_⟩
  intro p hv ha
  have hpoint := active_point hv ha
  simpa [label,hpoint] using hgood p.group

theorem incidence_word {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    (p : Product b width) (hv : Valid S p) (D : Set L)
    (hD : ∀ h, ∃ l∈S.blocks h, l∈D) (hl : label S p∈D)
    (g₀ : Fin b) (k₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (p.factors g₀) k₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      Active p w ∧ w g₀ k₀=v₀ ∧
      ∀ q : Product b width, Valid S q → Active q w → q≠p →
        label S q∈D ∧ label S q≠label S p := by
  obtain ⟨w,hp,hDword,hunique,hbit⟩ :=
    isolate_product S he p hv D hD hl g₀ k₀ v₀ allowed
  refine ⟨w,hp,hbit,?_⟩
  intro q hq ha hn
  have hpoint := active_point hq ha
  exact ⟨by simpa [label,hpoint] using hDword q.group,
    fun e => hn (hunique q hq ha e)⟩

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ProductGraph
section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
open DoubleCritical.PrivateCover

def copyJoin {I W : Type*} (P : SimpleGraph W) : SimpleGraph (I×W) where
  Adj x y := x.1≠y.1 ∨ P.Adj x.2 y.2
  symm := by
    constructor
    intro x y h
    rcases h with h|h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (P.adj_symm h)
  loopless := by
    constructor
    intro x h
    rcases h with h|h
    · exact h rfl
    · exact P.loopless.irrefl x.2 h

def copyRestrict {I W A : Type*} {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring A) (i : I) : P.Coloring A :=
  SimpleGraph.Coloring.mk (fun x => C (i,x)) (fun h => C.valid (Or.inr h))

def copyPalette {I W A : Type*} [Fintype W] [DecidableEq A] {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring A) (i : I) : Finset A :=
  Finset.univ.image (copyRestrict C i)

theorem copyPalettes_disjoint {I W A : Type*} [Fintype W] [DecidableEq A]
    {P : SimpleGraph W} (C : (copyJoin (I:=I) P).Coloring A) {i j : I} (hne : i≠j) :
    Disjoint (copyPalette C i) (copyPalette C j) := by
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
  exact C.valid (show (copyJoin P).Adj (i,x) (j,y) from Or.inl hne) (hx.trans hy.symm)

theorem chi_copyJoin {I W : Type*} [Fintype I] [Fintype W] (P : SimpleGraph W) :
    chi (copyJoin (I:=I) P) = Fintype.card I*chi P := by
  classical
  apply le_antisymm
  · obtain ⟨C⟩ := colorable_chi P
    let D : (copyJoin (I:=I) P).Coloring (I×Fin (chi P)) :=
      SimpleGraph.Coloring.mk (fun x => (x.1,C x.2)) (by
        intro x y hadj he
        rcases hadj with h|h
        · exact h (congrArg (fun t : I × Fin (chi P) => t.1) he)
        · exact C.valid h (congrArg (fun t : I × Fin (chi P) => t.2) he))
    simpa using chi_le_of_coloring (copyJoin (I:=I) P) D
  · obtain ⟨C⟩ := colorable_chi (copyJoin (I:=I) P)
    have hlocal i : chi P ≤ (copyPalette C i).card :=
      chi_le_used_palette P (copyRestrict C i)
    have hpair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (copyPalette C) := by
      intro i _ j _ hne
      exact copyPalettes_disjoint C hne
    have hu := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hpair
    have hle := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (copyPalette C))
    have hsum (s : Finset I) : (∑ _i∈s,chi P) ≤ ∑ i∈s,(copyPalette C i).card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        exact Nat.add_le_add (hlocal i) ih
    have hsum0 := hsum (Finset.univ : Finset I)
    rw [hu] at hle
    simp at hle hsum0
    exact hsum0.trans hle

theorem optimal_copy_palette {I W : Type*} [Fintype I] [Fintype W]
    {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring (Fin (chi (copyJoin (I:=I) P)))) (i : I) :
    (copyPalette C i).card=chi P := by
  classical
  have hl (j : I) : chi P ≤ (copyPalette C j).card :=
    chi_le_used_palette P (copyRestrict C j)
  have hpair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (copyPalette C) := by
    intro a _ b _ hne
    exact copyPalettes_disjoint C hne
  have hU := Finset.card_biUnion (s:= (Finset.univ : Finset I)) hpair
  have hle := Finset.card_le_univ ((Finset.univ : Finset I).biUnion (copyPalette C))
  rw [hU,Fintype.card_fin] at hle
  have hle' := hle.trans_eq (chi_copyJoin (I:=I) P)
  apply le_antisymm _ (hl i)
  by_contra hn
  have hsum (s : Finset I) : (∑ _j∈s,chi P) ≤ ∑ j∈s,(copyPalette C j).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact Nat.add_le_add (hl j) ih
  let S := (Finset.univ : Finset I).erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  have hU' : insert i S = (Finset.univ : Finset I) := Finset.insert_erase (Finset.mem_univ _)
  have hsmall := hsum S
  have hstrict : chi P < (copyPalette C i).card := Nat.lt_of_not_ge hn
  have hs : (∑ j ∈ (Finset.univ : Finset I), chi P) <
      ∑ j ∈ (Finset.univ : Finset I),(copyPalette C j).card := by
    rw [←hU',Finset.sum_insert hi,Finset.sum_insert hi]
    omega
  simp at hs
  omega

theorem intact_bit_has_class {W : Type*} [Finite W] {P : SimpleGraph W} {β : W→Bool}
    (h : BitProperty P β) (i : Bool) :
    ∃ C : P.Coloring (Fin (chi P)), Served C (bitNeighborhood β i) := by
  classical
  obtain ⟨z,hz⟩ := h.2.1 i
  obtain ⟨C,v,hv⟩ := h.2.2.2 i z hz
  let Cp := restoreOne P z C
  let e : (Fin (chi (deleteVertices P {z})) ⊕ Fin 1) ≃ Fin (chi P) :=
    Fintype.equivFinOfCardEq (by simpa using h.1.2 z)
  let D := P.recolorOfEquiv e Cp
  refine ⟨D,z,?_⟩
  intro w he
  have hc : Cp w=Cp z := e.injective he
  by_cases hw : w=z
  · simpa [hw] using hz
  · change (if h : w=z then Sum.inr (0 : Fin 1)
        else Sum.inl (C ⟨w, by simpa using h⟩)) =
      (if h : z=z then Sum.inr (0 : Fin 1)
        else Sum.inl (C ⟨z, by simp at h⟩)) at hc
    rw [dite_eq_right hw,dite_eq_left rfl] at hc
    cases hc

abbrev Slots {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :=
  (Σ g : Fin b,Fin (width g)) ⊕ Fin extra

abbrev OldVertices (V W E : Type*) {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :=
  V ⊕ ((Slots width extra×W) ⊕ E)

def productBase {V W E : Type*} {b : ℕ} (width : Fin b→ℕ) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) :
    SimpleGraph (OldVertices V W E width extra) :=
  join F (join (copyJoin (I:=Slots width extra) P) H)

abbrev ProductVertex {L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) := {p : Product b width // Valid S p}

noncomputable instance productFinite (b : ℕ) (width : Fin b→ℕ) :
    Finite (Product b width) := by
  let f : Product b width → ((Σ g : Fin b,Word (width g)) × (∀ g,Box (width g))) :=
    fun p => (⟨p.group,p.point⟩,p.factors)
  apply Finite.of_injective f
  intro p q e
  rcases p with ⟨g,w,F⟩
  rcases q with ⟨h,u,G⟩
  simp [f] at e
  obtain ⟨⟨eg,ep⟩,ef⟩ := e
  subst h
  have ew : w=u := eq_of_heq ep
  subst u
  subst G
  rfl

def productNeighbors {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) : Set (OldVertices V W E width extra) :=
  Set.ofPred (fun x : OldVertices V W E width extra => match x with
    | Sum.inl v => v∉Q (label S p.val)
    | Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) =>
        (p.val.factors g k = none) ∨ p.val.factors g k=some (β x)
    | Sum.inr (Sum.inl (Sum.inr _,_)) => True
    | Sum.inr (Sum.inr _) => True)

def realizedGraph {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) :
    SimpleGraph (OldVertices V W E width extra ⊕ ProductVertex S) :=
  extensionGraph (productBase width extra F P H)
    (productNeighbors (E:=E) S Q β extra)

theorem product_has_neighbor {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (proper : ∀ l,(Q l)ᶜ.Nonempty) (p : ProductVertex S) :
    (productNeighbors (E:=E) S Q β extra p).Nonempty := by
  obtain ⟨v,hv⟩ := proper (label S p.val)
  refine ⟨Sum.inl v,?_⟩
  change v∉Q (label S p.val)
  exact hv

theorem inactive_bit_nonadjacent {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) (w : ∀ g,Word (width g)) (hp : ¬ Active p.val w) :
    ∃ (g : Fin b) (k : Fin (width g)), ∀ x : W, β x=w g k →
      (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) : OldVertices V W E width extra)∉
        productNeighbors S Q β extra p := by
  obtain ⟨g,k,v,hfix,hne⟩ := inactive_disagreement p.val w hp
  refine ⟨g,k,?_⟩
  intro x hx
  change ¬(p.val.factors g k=none ∨ p.val.factors g k=some (β x))
  rw [hfix,hx]
  rintro (h|h)
  · cases h
  · exact hne (Option.some.inj h).symm

theorem active_bit_adjacent {V W E L : Type*} {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (p : ProductVertex S) (w : ∀ g,Word (width g)) (hp : Active p.val w)
    (g : Fin b) (k : Fin (width g)) (x : W) (hx : β x=w g k) :
    (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) : OldVertices V W E width extra)∈
        productNeighbors S Q β extra p := by
  change p.val.factors g k=none ∨ p.val.factors g k=some (β x)
  cases h : p.val.factors g k with
  | none => exact Or.inl rfl
  | some v =>
    have hv := hp g k v h
    exact Or.inr (congrArg some (hv.symm.trans hx.symm))

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.Relabel
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

def deleteIso (e : G ≃g H) (X : Set V) :
    deleteVertices G X ≃g deleteVertices H (e '' X) :=
  e.induce (by
    refine ⟨?_, e.toEquiv.injective.injOn, ?_⟩
    · intro x hx hx'
      obtain ⟨y, hy, he⟩ := hx'
      exact hx (e.toEquiv.injective he ▸ hy)
    · intro y hy
      obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
      refine ⟨x, ?_, rfl⟩
      intro hx
      exact hy ⟨x, hx, rfl⟩)

theorem image_pair (e : G ≃g H) (x y : V) :
    e '' ({x, y} : Set V) = {e x, e y} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h : w = x ∨ w = y := by simpa using hw
    rcases h with rfl | rfl <;> simp
  · intro hz
    have h : z = e x ∨ z = e y := by simpa using hz
    rcases h with rfl | rfl
    · exact ⟨x, by simp, rfl⟩
    · exact ⟨y, by simp, rfl⟩

theorem chi_delete_pair_congr [Finite V] [Finite W] (e : G ≃g H) (x y : V) :
    chi (deleteVertices G {x, y}) = chi (deleteVertices H {e x, e y}) := by
  have h := chi_congr (deleteIso e ({x, y} : Set V))
  rw [image_pair] at h
  exact h

theorem doubleCritical_of_iso [Finite V] [Finite W] (e : G ≃g H)
    (h : IsDoubleCritical G) : IsDoubleCritical H := by
  refine ⟨e.connected_iff.mp h.1, ?_⟩
  intro a b hab
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective a
  obtain ⟨y, rfl⟩ := e.toEquiv.surjective b
  change chi (deleteVertices H {e x, e y}) + 2 = chi H
  rw [← chi_delete_pair_congr e x y, ← chi_congr e]
  exact h.2 x y (e.map_adj_iff.mp hab)

theorem noncomplete_of_iso (e : G ≃g H) (h : G ≠ ⊤) : H ≠ ⊤ := by
  intro hH
  apply h
  ext x y
  change G.Adj x y ↔ x ≠ y
  constructor
  · exact G.ne_of_adj
  · intro hxy
    apply e.map_adj_iff.mp
    have htop (a b : W) (hne : a ≠ b) : H.Adj a b := by
      rw [hH, SimpleGraph.top_adj]
      exact hne
    exact htop (e x) (e y) (fun he => hxy (e.toEquiv.injective he))

theorem universal_congr (e : G ≃g H) (x : V) :
    G.IsUniversal x ↔ H.IsUniversal (e x) := by
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective y
    apply e.map_adj_iff.mpr
    exact h (fun h' => hy (congrArg e h'))
  · intro h z hz
    apply e.map_adj_iff.mp
    exact h (fun h' => hz (e.toEquiv.injective h'))

theorem counterexampleAt_of_finite (G : SimpleGraph V) [Finite V] (k : ℕ)
    (h : IsDoubleCritical G) (hn : G ≠ ⊤) (hk : chi G = k) :
    CounterexampleAt k := by
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n := n) rfl
  let e : G ≃g H := G.overFinIso (n := n) rfl
  exact ⟨n, H, doubleCritical_of_iso e h, noncomplete_of_iso e hn,
    (chi_congr e).symm.trans hk⟩

end DoubleCritical
end

-- DoubleCritical.CopyJoinLoss
section
namespace DoubleCritical.ProductIsolation

abbrev OtherCopies {I : Type*} (i : I) := {j : I // j ≠ i}

def splitCopyEquiv {I V : Type*} [DecidableEq I] (i : I) :
    I × V ≃ V ⊕ (OtherCopies i × V) where
  toFun z := if h : z.1 = i then Sum.inl z.2 else Sum.inr (⟨z.1,h⟩,z.2)
  invFun z := match z with
    | Sum.inl x => (i,x)
    | Sum.inr (j,x) => (j.val,x)
  left_inv := by
    rintro ⟨j,x⟩
    by_cases h : j=i
    · subst j
      simp
    · simp [h]
  right_inv := by
    rintro (x | ⟨j,x⟩)
    · simp
    · simp [j.property]

def splitCopyIso {I V : Type*} [DecidableEq I] (F : SimpleGraph V) (i : I) :
    copyJoin (I:=I) F ≃g join F (copyJoin (I:=OtherCopies i) F) where
  toEquiv := splitCopyEquiv i
  map_rel_iff' := by
    rintro ⟨j,x⟩ ⟨k,y⟩
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j
      subst k
      simp [splitCopyEquiv,join,copyJoin]
    · subst j
      simp [splitCopyEquiv,join,copyJoin,hk,Ne.symm hk]
    · subst k
      simp [splitCopyEquiv,join,copyJoin,hj]
    · simp [splitCopyEquiv,join,copyJoin,hj,hk,Subtype.ext_iff]

theorem splitCopyIso_left {I V : Type*} [DecidableEq I] (F : SimpleGraph V)
    (i : I) (x : V) :
    splitCopyIso F i (i,x) = Sum.inl x := by
  simp [splitCopyIso,splitCopyEquiv]

theorem splitCopyIso_right {I V : Type*} [DecidableEq I] (F : SimpleGraph V)
    (i j : I) (x : V) (h : j ≠ i) :
    splitCopyIso F i (j,x) = Sum.inr (⟨j,h⟩,x) := by
  simp [splitCopyIso,splitCopyEquiv,h]

theorem copyJoin_delete_singleton {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (z : I×V) :
    chi (deleteVertices (copyJoin F) {z}) + 1 = chi (copyJoin (I:=I) F) := by
  classical
  rcases z with ⟨i,x⟩
  let e := splitCopyIso F i
  have he := chi_congr (deleteIso e ({(i,x)} : Set (I×V)))
  have hs : e '' ({(i,x)} : Set (I×V)) = {Sum.inl x} := by
    rw [Set.image_singleton]
    congr 1
    exact splitCopyIso_left F i x
  rw [hs,chi_delete_join_singleton_left] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  have hc := hF.2 x
  omega

theorem vertexCritical_copyJoin {I V : Type*} [Fintype I] [Fintype V]
    [Nonempty I] (F : SimpleGraph V) (hF : VertexCritical F) :
    VertexCritical (copyJoin (I:=I) F) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨v⟩ := hF.1
  exact ⟨⟨(i,v)⟩,copyJoin_delete_singleton F hF⟩

theorem copyJoin_loss_same_copy {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (i : I) (x y : V) :
    loss (copyJoin F) {(i,x),(i,y)} = loss F {x,y} := by
  classical
  let e := splitCopyIso F i
  have he := chi_delete_pair_congr e (i,x) (i,y)
  rw [show e (i,x)=Sum.inl x from splitCopyIso_left F i x,
    show e (i,y)=Sum.inl y from splitCopyIso_left F i y,
    chi_delete_join_pair_left] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  unfold loss
  omega

theorem copyJoin_loss_cross_copy {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (i j : I) (x y : V) (h : j ≠ i) :
    loss (copyJoin F) {(i,x),(j,y)} = 2 := by
  classical
  let e := splitCopyIso F i
  have he := chi_delete_pair_congr e (i,x) (j,y)
  rw [show e (i,x)=Sum.inl x from splitCopyIso_left F i x,
    show e (j,y)=Sum.inr (⟨j,h⟩,y) from splitCopyIso_right F i j y h,
    chi_delete_join_pair_cross] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  have hc := hF.2 x
  have hr := copyJoin_delete_singleton F hF ((⟨j,h⟩ : OtherCopies i),y)
  unfold loss
  omega

theorem copyJoin_loss_one_targets {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (u v : I×V)
    (hadj : (copyJoin F).Adj u v) (hl : loss (copyJoin F) {u,v}=1) :
    ∃ i x y, u=(i,x) ∧ v=(i,y) ∧ F.Adj x y ∧ loss F {x,y}=1 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  by_cases h : j=i
  · subst j
    refine ⟨i,x,y,rfl,rfl,?_,?_⟩
    · rcases hadj with h|h
      · exact False.elim (h rfl)
      · exact h
    · rw [← copyJoin_loss_same_copy F i x y]
      exact hl
  · have hc := copyJoin_loss_cross_copy F hF i j x y h
    omega

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.OuterTargets
section
namespace DoubleCritical.ProductIsolation

def LossOneEdges {V : Type*} (J : SimpleGraph V) :=
  {a : V × V // J.Adj a.1 a.2 ∧ loss J {a.1,a.2}=1}

def MarkTargets {M : Type*} (H : SimpleGraph M) (r : Set M → ℕ) :=
  {X : Set M // r X < chi (H.induce X)}

abbrev OuterTargets {V M : Type*} (J : SimpleGraph V) (H : SimpleGraph M)
    (r : Set M → ℕ) :=
  LossOneEdges J ⊕ MarkTargets H r

def outerTargetSet {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ} :
    OuterTargets J H r → Set V
  | Sum.inl e => {e.val.1,e.val.2}
  | Sum.inr m => marks '' m.val

theorem outerTargets_cover_edges {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ}
    (x y : V) (ha : J.Adj x y) (hl : loss J {x,y}=1) :
    ∃ q : OuterTargets J H r, outerTargetSet marks q={x,y} :=
  ⟨Sum.inl ⟨(x,y),ha,hl⟩,rfl⟩

theorem outerTargets_cover_marks {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ}
    (X : Set M) (hx : r X<chi (H.induce X)) :
    ∃ q : OuterTargets J H r, outerTargetSet marks q=marks '' X :=
  ⟨Sum.inr ⟨X,hx⟩,rfl⟩

noncomputable instance {V : Type*} [Finite V] (J : SimpleGraph V) :
    Fintype (LossOneEdges J) := by
  change Fintype {a : V × V // J.Adj a.1 a.2 ∧ loss J {a.1,a.2}=1}
  exact Fintype.ofFinite _

noncomputable instance {M : Type*} [Fintype M]
    (H : SimpleGraph M) (r : Set M → ℕ) :
    Fintype (MarkTargets H r) := by
  classical
  change Fintype {X : Set M // r X < chi (H.induce X)}
  exact Fintype.ofFinite _

theorem outerTargets_card_le {V M : Type*} [Fintype V] [Fintype M]
    (J : SimpleGraph V) (H : SimpleGraph M) (r : Set M→ℕ) :
    Fintype.card (OuterTargets J H r) ≤
      (Fintype.card V)^2 + 2^(Fintype.card M) := by
  classical
  have he : Fintype.card (LossOneEdges J) ≤ Fintype.card (V×V) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hm : Fintype.card (MarkTargets H r) ≤ Fintype.card (Set M) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_prod,← pow_two] at he
  rw [Fintype.card_set] at hm
  rw [Fintype.card_sum]
  exact Nat.add_le_add he hm

theorem outer_loss_one_edge_same_factor {I W : Type*}
    [Fintype I] [Fintype W] {F : SimpleGraph W} (hF : VertexCritical F)
    (e : LossOneEdges (copyJoin (I:=I) F)) :
    ∃ i x y, e.val.1=(i,x) ∧ e.val.2=(i,y) ∧
      F.Adj x y ∧ loss F {x,y}=1 :=
  copyJoin_loss_one_targets F hF e.val.1 e.val.2 e.property.1 e.property.2

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.MarkedJoinPreservation
section
namespace DoubleCritical

universe u v w
variable {L : Type u} {V : Type v} {W : Type w}
variable [Finite V] [Finite W]

def MarkedProfile (H : SimpleGraph L) (G : SimpleGraph V)
    (e : L↪V) (r : Set L→ℕ) : Prop :=
  (∀ x y,H.Adj x y ↔ G.Adj (e x) (e y)) ∧
    ∀ X : Set L,loss G (e '' X)=r X

def markInJoin (e : L↪V) : L↪(V⊕W) := e.trans Function.Embedding.inl

omit [Finite V] [Finite W] in
theorem mark_in_join_image (e : L↪V) (X : Set L) :
    markInJoin (W:=W) e '' X=joinVertexSet (e '' X) (∅:Set W) := by
  ext z
  cases z with
  | inl v =>
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,Sum.inl.inj he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,congrArg Sum.inl he⟩
  | inr w =>
    constructor
    · rintro ⟨x,hx,he⟩
      cases he
    · exact False.elim

theorem loss_join_marked_left (G : SimpleGraph V) (K : SimpleGraph W)
    (e : L↪V) (X : Set L) :
    loss (join G K) (markInJoin (W:=W) e '' X)=loss G (e '' X) := by
  rw [mark_in_join_image,loss_join]
  have h0 : loss K (∅:Set W)=0 := by rw [loss,chi_delete_empty,Nat.sub_self]
  rw [h0,Nat.add_zero]

theorem marked_profile_join_left (H : SimpleGraph L) (G : SimpleGraph V) (K : SimpleGraph W)
    (e : L↪V) (r : Set L→ℕ) (hp : MarkedProfile H G e r) :
    MarkedProfile H (join G K) (markInJoin (W:=W) e) r := by
  refine ⟨hp.1,?_⟩
  intro X
  rw [loss_join_marked_left]
  exact hp.2 X

end DoubleCritical
end

-- DoubleCritical.LinearLevels
section
open scoped BigOperators
namespace DoubleCritical.LinearLevels

universe u
variable {E : Type u} [Field E]
abbrev Word (d : ℕ) (E : Type u) := Fin d → E

def eval {d : ℕ} (c x : Word d E) : E := ∑ j, c j * x j

abbrev Rest {d : ℕ} (i : Fin d) (E : Type u) := {j : Fin d // j ≠ i} → E

def restrict {d : ℕ} (i : Fin d) (x : Word d E) : Rest i E := fun j => x j.val

def restSum {d : ℕ} (c : Word d E) (i : Fin d) (r : Rest i E) : E :=
  ∑ j ∈ Finset.univ.erase i, if h : j ≠ i then c j * r ⟨j,h⟩ else 0

def restore {d : ℕ} (c : Word d E) (i : Fin d) (a : E) (r : Rest i E) : Word d E :=
  fun j => if h : j=i then a-restSum c i r else r ⟨j,h⟩

theorem eval_split {d : ℕ} (c x : Word d E) (i : Fin d) :
    eval c x = restSum c i (restrict i x) + c i*x i := by
  unfold eval restSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  simp [restrict,hne]

theorem restSum_restore {d : ℕ} (c : Word d E) (i : Fin d) (a : E) (r : Rest i E) :
    restSum c i (restrict i (restore c i a r)) = restSum c i r := by
  unfold restSum
  apply Finset.sum_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  simp [restrict,restore,hne]

theorem restore_level {d : ℕ} (c : Word d E) (i : Fin d) (hc : c i=1)
    (a : E) (r : Rest i E) : eval c (restore c i a r)=a := by
  have hr : restore c i a r i = a - restSum c i r := by simp [restore]
  calc
    eval c (restore c i a r) = restSum c i r + (a - restSum c i r) := by
      rw [eval_split _ _ i,restSum_restore,hc,one_mul,hr]
    _ = a := by ring

def levelEquiv {d : ℕ} (c : Word d E) (i : Fin d) (hc : c i=1) (a : E) :
    {x : Word d E // eval c x=a} ≃ Rest i E where
  toFun x := restrict i x.val
  invFun r := ⟨restore c i a r,restore_level c i hc a r⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j=i
    · subst j
      have he := eval_split c x.val i
      rw [x.property,hc,one_mul] at he
      change restore c i a (restrict i x.val) i = x.val i
      calc
        _ = a - restSum c i (restrict i x.val) := by simp [restore]
        _ = x.val i := (sub_eq_iff_eq_add).2 (he.trans (add_comm _ _))
    · simp [restore,restrict,hj]
  right_inv r := by
    funext j
    simp [restrict,restore,j.property]

omit [Field E] in
theorem rest_card {d : ℕ} [Fintype E] (i : Fin d) :
    Fintype.card (Rest i E) = Fintype.card E ^ (d-1) := by
  classical
  have h : Fintype.card {j : Fin d // j=i}=1 := Fintype.card_subtype_eq i
  have h' := Fintype.card_subtype_compl (fun j : Fin d => j=i)
  rw [h,Fintype.card_fin] at h'
  rw [Fintype.card_fun,h']

theorem level_card {d : ℕ} [Fintype E] [DecidableEq E] (c : Word d E) (i : Fin d)
    (hc : c i=1) (a : E) :
    Fintype.card {x : Word d E // eval c x=a}=Fintype.card E^(d-1) := by
  rw [Fintype.card_congr (levelEquiv c i hc a),rest_card]

theorem pivot_unique {d : ℕ} (c x y : Word d E) (i : Fin d) (hc : c i=1)
    (hoff : ∀ j, j≠i → x j=y j) (he : eval c x=eval c y) : x i=y i := by
  have hr : restrict i x=restrict i y := by funext j; exact hoff j.val j.property
  rw [eval_split c x i, eval_split c y i,hc,one_mul,one_mul,hr] at he
  exact add_left_cancel he

end DoubleCritical.LinearLevels
end

-- DoubleCritical.TwoLinearLevels
section
open scoped BigOperators
namespace DoubleCritical.LinearLevels

universe u
variable {E : Type u} [Field E]

abbrev RestTwo {d : ℕ} (i j : Fin d) (E : Type u) :=
  {l : Fin d // l≠i ∧ l≠j} → E

def restrictTwo {d : ℕ} (i j : Fin d) (x : Word d E) : RestTwo i j E :=
  fun l => x l.val

theorem restSum_eq_except_zero {d : ℕ} (g x y : Word d E) (i j : Fin d)
    (hzero : g i=0) (hoff : ∀ l, l≠i → l≠j → x l=y l) :
    restSum g j (restrict j x)=restSum g j (restrict j y) := by
  unfold restSum
  apply Finset.sum_congr rfl
  intro l hl
  have hlj := (Finset.mem_erase.mp hl).1
  by_cases hli : l=i
  · subst l
    simp [restrict,hzero,hlj]
  · simp [restrict,hlj,hoff l hli hlj]

theorem two_pivots_unique {d : ℕ} (c g x y : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1)
    (hoff : ∀ l, l≠i → l≠j → x l=y l)
    (hc : eval c x=eval c y) (hg : eval g x=eval g y) : x=y := by
  have _ : i≠j := hij
  have hrest := restSum_eq_except_zero g x y i j hgi hoff
  have hj : x j=y j := by
    rw [eval_split g x j,eval_split g y j,hgj,one_mul,one_mul,hrest] at hg
    exact add_left_cancel hg
  have hi : x i=y i := pivot_unique c x y i hci (by
    intro l hl
    by_cases hlj : l=j
    · simpa [hlj] using hj
    · exact hoff l hl hlj) hc
  funext l
  by_cases hli : l=i
  · simpa [hli] using hi
  · by_cases hlj : l=j
    · simpa [hlj] using hj
    · exact hoff l hli hlj

theorem restrictTwo_injective_on_levels {d : ℕ} (c g : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1) (a b : E) :
    Function.Injective (fun x : {x : Word d E // eval c x=a ∧ eval g x=b} =>
      restrictTwo i j x.val) := by
  intro x y he
  apply Subtype.ext
  apply two_pivots_unique c g _ _ hij hci hgi hgj
  · intro l hli hlj
    exact congrFun he ⟨l,hli,hlj⟩
  · exact x.property.1.trans y.property.1.symm
  · exact x.property.2.trans y.property.2.symm

omit [Field E] in
theorem restTwo_card {d : ℕ} [Fintype E] (i j : Fin d) (hij : i≠j) :
    Fintype.card (RestTwo i j E)=Fintype.card E^(d-2) := by
  classical
  have he : (Finset.univ.filter (fun l : Fin d => l≠i ∧ l≠j)) =
      (Finset.univ.erase i).erase j := by
    ext l
    simp [and_comm]
  have hc : Fintype.card {l : Fin d // l≠i ∧ l≠j}=d-2 := by
    rw [Fintype.card_subtype,he]
    calc
      _ = d-1-1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
        rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      _ = d-2 := Nat.sub_sub d 1 1
  rw [Fintype.card_fun,hc]

theorem two_level_card_le {d : ℕ} [Fintype E] [DecidableEq E] (c g : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1) (a b : E) :
    Fintype.card {x : Word d E // eval c x=a ∧ eval g x=b} ≤ Fintype.card E^(d-2) := by
  rw [← restTwo_card i j hij]
  exact Fintype.card_le_of_injective _ (restrictTwo_injective_on_levels c g hij hci hgi hgj a b)

end DoubleCritical.LinearLevels
end

