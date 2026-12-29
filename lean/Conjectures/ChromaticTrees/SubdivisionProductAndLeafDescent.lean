import Mathlib
import Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Paths
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Descent
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Descent
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Connected

/-
Shuhao Yan (@top-ace), Nankai University, 2026
Four structural reductions for the chromatic symmetric function of a tree
Version 1.0.0, https://doi.org/10.5281/zenodo.25647288
https://github.com/top-ace/stanley-tree-reductions

MIT License

Copyright (c) 2026 Shuhao Yan

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
namespace SubdivisionProductLeafBridge

open SimpleGraph Finset
open scoped Classical

lemma comp_block_eq {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) :
    ForestSignature.block H (H.connectedComponentMk v) = StanleyRed.Cuts.block H v := by
  ext u
  simp only [ForestSignature.block, StanleyRed.Cuts.block, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact (SimpleGraph.ConnectedComponent.exact h).symm
  · intro h
    exact SimpleGraph.ConnectedComponent.sound h.symm

lemma comp_block_inj {n : ℕ} (H : SimpleGraph (Fin n)) :
    Function.Injective (ForestSignature.block H) := by
  intro c₁ c₂ h
  induction c₁ using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
    have hv : v ∈ ForestSignature.block H (H.connectedComponentMk v) := by
      simp [ForestSignature.block]
    rw [h] at hv
    simp only [ForestSignature.block, mem_filter, mem_univ, true_and] at hv
    exact hv

lemma comp_image_blocks {n : ℕ} (H : SimpleGraph (Fin n)) :
    (univ : Finset H.ConnectedComponent).image (ForestSignature.block H) =
      StanleyRed.Cuts.blocks H := by
  ext B
  simp only [mem_image, mem_univ, true_and, StanleyRed.Cuts.blocks]
  constructor
  · rintro ⟨c, rfl⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact ⟨v, (comp_block_eq H v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨H.connectedComponentMk v, comp_block_eq H v⟩

lemma mon_blocks_eq_mono {n : ℕ} (H : SimpleGraph (Fin n)) :
    StanleyRed.Cuts.mon (StanleyRed.Cuts.blocks H) =
      StanleyRed.Subdivision.mono
        ((univ : Finset H.ConnectedComponent).val.map (ForestSignature.sizeC H)) := by
  rw [← comp_image_blocks H, StanleyRed.Cuts.mon, prod_image (fun a _ b _ h => comp_block_inj H h)]
  unfold StanleyRed.Subdivision.mono ForestSignature.sizeC
  simp only [Finset.prod, Multiset.map_map, Function.comp_def]

lemma delete_compl_eq_spanG {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Sym2 (Fin n))}
    (hS : S ⊆ G.edgeFinset) :
    G.deleteEdges ↑(G.edgeFinset \ S) = ForestSignature.spanG S := by
  ext u v
  simp only [SimpleGraph.deleteEdges_adj, mem_coe, mem_sdiff, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, ForestSignature.spanG, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨by by_contra hns; exact hnot ⟨hadj, hns⟩, G.ne_of_adj hadj⟩
  · rintro ⟨hmem, hne⟩
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hS hmem)
    exact ⟨hadj, fun h => h.2 hmem⟩

lemma cutU_eq_sum_shape {n : ℕ} (G : SimpleGraph (Fin n)) :
    StanleyRed.Cuts.cutU G =
      ∑ S ∈ G.edgeFinset.powerset, StanleyRed.Subdivision.mono (ForestSignature.shape S) := by
  unfold StanleyRed.Cuts.cutU
  refine Finset.sum_bij' (fun D _ => G.edgeFinset \ D) (fun S _ => G.edgeFinset \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro D _
    exact mem_powerset.mpr sdiff_subset
  · intro S _
    exact mem_powerset.mpr sdiff_subset
  · intro D hD
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hD)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro D hD
    have hsub : G.edgeFinset \ D ⊆ G.edgeFinset := sdiff_subset
    have heq : G.deleteEdges ↑D = ForestSignature.spanG (G.edgeFinset \ D) := by
      have h1 := delete_compl_eq_spanG G hsub
      rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hD)] at h1
    rw [heq, mon_blocks_eq_mono]
    unfold ForestSignature.shape
    refine congrArg StanleyRed.Subdivision.mono
      (congrArg (Multiset.map _) (congrArg Finset.val ?_))
    ext c
    simp

lemma coeff_cutU_eq_countS {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ →₀ ℕ) :
    (StanleyRed.Cuts.cutU G).coeff f = (ForestSignature.countS G f.toMultiset : ℚ) := by
  rw [cutU_eq_sum_shape, MvPolynomial.coeff_sum]
  simp_rw [StanleyRed.Subdivision.mono_is_monomial, MvPolynomial.coeff_monomial]
  have hiff : ∀ S : Finset (Sym2 (Fin n)),
      (ForestSignature.shape S).toFinsupp = f ↔ ForestSignature.shape S = f.toMultiset := by
    intro S
    constructor
    · intro h
      rw [← h, Multiset.toFinsupp_toMultiset]
    · intro h
      rw [h, Finsupp.toMultiset_toFinsupp]
  simp_rw [hiff]
  unfold ForestSignature.countS
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma same_iff_cutU {n m : ℕ} {T : SimpleGraph (Fin n)} {T' : SimpleGraph (Fin m)}
    (hT : T.IsTree) (hT' : T'.IsTree) :
    UniformPendant.same T T' ↔ StanleyRed.Cuts.cutU T = StanleyRed.Cuts.cutU T' := by
  constructor
  · intro hsame
    have hnm : n = m := ForestSignature.same_order (G := T) (H := T') hsame
    subst hnm
    have hrec := ForestSignature.recover hT hT' hsame
    ext f
    rw [coeff_cutU_eq_countS, coeff_cutU_eq_countS, hrec f.toMultiset]
  · intro hcut
    have hnm : n = m := by
      have hcard := StanleyRed.equal_order hT hT' hcut
      simpa only [Fintype.card_fin] using hcard
    subst hnm
    apply ForestSignature.converse hT hT'
    intro μ
    have hcf : (StanleyRed.Cuts.cutU T).coeff μ.toFinsupp =
        (StanleyRed.Cuts.cutU T').coeff μ.toFinsupp := by rw [hcut]
    rw [coeff_cutU_eq_countS, coeff_cutU_eq_countS, Multiset.toFinsupp_toMultiset] at hcf
    exact Nat.cast_injective hcf

lemma rooted_prod_eq {r q : ℕ} (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q) :
    (SimpleGraph.fromRel fun a b : Fin r × Fin q =>
      (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r0 ∧ b.2 = r0)) =
    StanleyRed.ProductGraph.product G B r0 := by
  ext a b
  simp only [SimpleGraph.fromRel_adj, StanleyRed.ProductGraph.product_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, B.adj_symm h2⟩
      · exact Or.inr ⟨G.adj_symm h1, h3, h2⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · intro heq
      rw [heq] at h2
      exact B.loopless.irrefl _ h2
    · intro heq
      rw [heq] at h1
      exact G.loopless.irrefl _ h1

lemma frontier_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Finset V) :
    G.edgeFinset.filter (fun e => ∃ u ∈ c, ∃ v ∉ c, e = s(u, v)) =
      StanleyRed.Cards.Subsets.frontier G c := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_filter, StanleyRed.Cards.Subsets.frontier_iff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨hadj, u, hu, v, hv, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨hu, hv⟩⟩
      · exact ⟨hadj, Or.inr ⟨hv, hu⟩⟩
    · rintro ⟨hadj, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨hadj, a, ha, b, hb, rfl⟩
      · exact ⟨hadj, b, hb, a, ha, Sym2.eq_swap⟩

end SubdivisionProductLeafBridge
end

set_option maxHeartbeats 800000 in
theorem Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let IsEqualSubdivision {n r : ℕ} (b : ℕ) (T : SimpleGraph (Fin n)) (G : SimpleGraph (Fin r)) : Prop :=
    ∃ (old : Fin r → Fin n) (point : G.edgeSet → ℕ → Fin n) (src dst : G.edgeSet → Fin r),
      (∀ e : G.edgeSet, s(src e, dst e) = e.1) ∧
      (∀ e : G.edgeSet, point e 0 = old (src e)) ∧
      (∀ e : G.edgeSet, point e b = old (dst e)) ∧
      Function.Bijective (fun z : Fin r ⊕ (G.edgeSet × Fin (b - 1)) =>
        match z with
        | Sum.inl v => old v
        | Sum.inr (e, i) => point e (i.1 + 1)) ∧
      (∀ s : Sym2 (Fin n), s ∈ T.edgeSet ↔
        ∃ (e : G.edgeSet) (i : ℕ), i < b ∧ s = s(point e i, point e (i + 1)))
  let rootedProduct {r q : ℕ} (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q) :
      SimpleGraph (Fin r × Fin q) :=
    SimpleGraph.fromRel fun a b =>
      (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r0 ∧ b.2 = r0)
  let frontier {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Finset V) :
      Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∃ u ∈ c, ∃ v ∉ c, e = s(u, v))
  let connectedA {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℚ :=
    ∑ c ∈ Finset.univ.filter (fun c : Finset V => (G.induce (c : Set V)).Connected),
      Polynomial.C ((2 / 3 : ℚ) ^ (frontier G c).card) * Polynomial.X ^ c.card
  exact
    (∀ (n m r b : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) (G : SimpleGraph (Fin r)),
      2 ≤ b → 2 ≤ r → T.IsTree → T'.IsTree → G.IsTree →
      IsEqualSubdivision b T G → OrdinaryCSFEq T T' →
      r < n ∧
      ∃ G' : SimpleGraph (Fin r),
        G'.IsTree ∧ IsEqualSubdivision b T' G' ∧ OrdinaryCSFEq G G' ∧
        (Nonempty (T ≃g T') ↔ Nonempty (G ≃g G'))) ∧
    (∀ (n m r q : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m))
        (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q),
      2 ≤ r → 2 ≤ q → T.IsTree → T'.IsTree → G.IsTree → B.IsTree →
      Nonempty (T ≃g rootedProduct G B r0) → OrdinaryCSFEq T T' →
      r < n ∧
      ∃ G' : SimpleGraph (Fin r),
        G'.IsTree ∧ Nonempty (T' ≃g rootedProduct G' B r0) ∧ OrdinaryCSFEq G G' ∧
        (Nonempty (T ≃g T') ↔ Nonempty (G ≃g G'))) ∧
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      2 ≤ n → T.IsTree → T'.IsTree → OrdinaryCSFEq T T' →
      (Nonempty (T ≃g T') ↔
        ∃ (v : Fin n) (w : Fin m),
          T.degree v = 1 ∧ T'.degree w = 1 ∧
          connectedA (T.induce ({v} : Set (Fin n))ᶜ) =
            connectedA (T'.induce ({w} : Set (Fin m))ᶜ)))) := by
  classical
  intro chromSymPoly OrdinaryCSFEq IsEqualSubdivision rootedProduct frontier connectedA
  have hsame_iff : ∀ {a b : ℕ} (X : SimpleGraph (Fin a)) (Y : SimpleGraph (Fin b)),
      OrdinaryCSFEq X Y ↔ UniformPendant.same X Y := by
    intro a b X Y
    constructor
    · intro h k
      convert h k using 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;> split_ifs <;> rfl
    · intro h k
      convert h k using 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;> split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n m r b T T' G hb hr hT hT' hG hsub hcsf
    haveI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    obtain ⟨old, point, src, dst, hends, hstart, hfin, hbij, hedges⟩ := hsub
    let p : StanleyRed.Subdivision.Routes b T G :=
      ⟨old, point, src, dst, hends, hstart, hfin,
        by convert hbij using 1; funext z; cases z <;> rfl, hedges⟩
    have hs : StanleyRed.Subdivision.IsSubdivision b T G :=
      (StanleyRed.Subdivision.subdivision_iff_routes hb hG).mpr ⟨p⟩
    have hsize := hs.size hb
    simp only [Fintype.card_fin] at hsize
    have hrn : r < n := by
      have hmul : 2 * (r - 1) ≤ b * (r - 1) := Nat.mul_le_mul_right (r - 1) hb
      omega
    have hU : StanleyRed.Cuts.cutU T = StanleyRed.Cuts.cutU T' :=
      (SubdivisionProductLeafBridge.same_iff_cutU hT hT').mp ((hsame_iff T T').mp hcsf)
    have hnm : n = m := by
      have hcard := StanleyRed.equal_order hT hT' hU
      simpa only [Fintype.card_fin] using hcard
    have hrec1 : StanleyRed.Subdivision.HasSource b r T :=
      ⟨Fin r, inferInstance, G, hG, Fintype.card_fin r, hs⟩
    have hnum := (StanleyRed.Subdivision.recognition hb (by omega : 1 ≤ r) hT
      (by simpa only [Fintype.card_fin] using hsize)).mp hrec1
    rw [hU] at hnum
    obtain ⟨W', instW', H, _, hw, hs'⟩ :=
      (StanleyRed.Subdivision.recognition hb (by omega : 1 ≤ r) hT'
        (by simp [← hnm, hsize])).mpr hnum
    obtain ⟨v', w', x, hRepH, hRepT'⟩ := hs'
    have hxord : x.order = r := hRepH.agrees.2.1.symm.trans hw
    obtain ⟨G', vG', hRepG'⟩ := StanleyRed.ProductGraph.finite_rep hxord
    haveI : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
    have hG' : G'.IsTree := hRepG'.agrees.1
    have hsG' : StanleyRed.Subdivision.IsSubdivision b T' G' := ⟨v', vG', x, hRepG', hRepT'⟩
    obtain ⟨q⟩ := (StanleyRed.Subdivision.subdivision_iff_routes hb hG').mp hsG'
    have hsub' : IsEqualSubdivision b T' G' :=
      ⟨q.old, q.point, q.src, q.dst, q.ends, q.start, q.finish,
        by convert q.slots using 1; funext z; cases z <;> rfl, q.edges⟩
    have hUG : StanleyRed.Cuts.cutU G = StanleyRed.Cuts.cutU G' := hs.descend_U hsG' hb hU
    have hcsfG : OrdinaryCSFEq G G' :=
      (hsame_iff G G').mpr ((SubdivisionProductLeafBridge.same_iff_cutU hG hG').mpr hUG)
    exact ⟨hrn, G', hG', hsub', hcsfG, p.iso_iff q hb hG hG'⟩
  · intro n m r q T T' G B r0 hr hq hT hT' hG hB hiso hcsf
    have hrpG : rootedProduct G B r0 = StanleyRed.ProductGraph.product G B r0 :=
      SubdivisionProductLeafBridge.rooted_prod_eq G B r0
    rw [hrpG] at hiso
    obtain ⟨e⟩ := hiso
    have hnrq : n = r * q := by
      have hc := Fintype.card_congr e.toEquiv
      simpa only [Fintype.card_fin, Fintype.card_prod] using hc
    have hrn : r < n := by
      have hmul : r * 2 ≤ r * q := Nat.mul_le_mul_left r hq
      omega
    have hU : StanleyRed.Cuts.cutU T = StanleyRed.Cuts.cutU T' :=
      (SubdivisionProductLeafBridge.same_iff_cutU hT hT').mp ((hsame_iff T T').mp hcsf)
    have hnm : n = m := by
      have hcard := StanleyRed.equal_order hT hT' hU
      simpa only [Fintype.card_fin] using hcard
    have hprod : StanleyRed.ProductGraph.HasProduct T B r0 r := ⟨G, hG, ⟨e⟩⟩
    have hmem := hprod.mem hT hB
    rw [hU] at hmem
    have hcardT' : Fintype.card (Fin m) = Fintype.card (Fin q) * r := by
      simp only [Fintype.card_fin, ← hnm, hnrq, Nat.mul_comm]
    have hprod' := (StanleyRed.ProductGraph.self_certify hT' hB r0 hr hcardT').mp hmem
    obtain ⟨G', hG', ⟨f⟩⟩ := hprod'
    have hrpG' : rootedProduct G' B r0 = StanleyRed.ProductGraph.product G' B r0 :=
      SubdivisionProductLeafBridge.rooted_prod_eq G' B r0
    have hiso' : Nonempty (T' ≃g rootedProduct G' B r0) := by
      rw [hrpG']
      exact ⟨f⟩
    obtain ⟨v0⟩ := hT.connected.nonempty
    obtain ⟨w0⟩ := hT'.connected.nonempty
    have hUG : StanleyRed.Cuts.cutU G = StanleyRed.Cuts.cutU G' := by
      have h1 : StanleyRed.Decoration.project (Fintype.card (Fin q)) (StanleyRed.Cuts.cutU T) =
          StanleyRed.Cuts.cutU G := by
        rw [StanleyRed.Cuts.iso_U e v0, StanleyRed.ProductGraph.project_product hG hB]
      have h2 : StanleyRed.Decoration.project (Fintype.card (Fin q)) (StanleyRed.Cuts.cutU T') =
          StanleyRed.Cuts.cutU G' := by
        rw [StanleyRed.Cuts.iso_U f w0, StanleyRed.ProductGraph.project_product hG' hB]
      rw [← h1, ← h2, hU]
    have hcsfG : OrdinaryCSFEq G G' :=
      (hsame_iff G G').mpr ((SubdivisionProductLeafBridge.same_iff_cutU hG hG').mpr hUG)
    refine ⟨hrn, G', hG', hiso', hcsfG, ?_⟩
    constructor
    · exact StanleyRed.ProductGraph.quotient_unique hG hG' hB e f
    · rintro ⟨d⟩
      exact ⟨(e.trans (StanleyRed.ProductGraph.liftIso d B r0)).trans f.symm⟩
  · intro n m T T' hn hT hT' hcsf
    have hU : StanleyRed.Cuts.cutU T = StanleyRed.Cuts.cutU T' :=
      (SubdivisionProductLeafBridge.same_iff_cutU hT hT').mp ((hsame_iff T T').mp hcsf)
    have hleaf := StanleyRed.Cards.Subsets.leaf_iff hT hT' hU
      (by simpa only [Fintype.card_fin] using (by omega : 1 < n))
    have hAeq : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
        connectedA H = StanleyRed.Cards.Subsets.connectedA H := by
      intro V _ _ H
      dsimp only [connectedA]
      unfold StanleyRed.Cards.Subsets.connectedA
      refine Finset.sum_congr (by ext c; simp) fun c _ => ?_
      rw [show frontier H c = StanleyRed.Cards.Subsets.frontier H c from
        SubdivisionProductLeafBridge.frontier_eq H c]
    have hAeq2 : ∀ {V : Type} (i1 i2 : Fintype V) (d1 : DecidableEq V) (H : SimpleGraph V),
        @connectedA V i1 d1 H = @StanleyRed.Cards.Subsets.connectedA V i2 H := by
      intro V i1 i2 d1 H
      cases Subsingleton.elim i1 i2
      exact @hAeq V i1 d1 H
    rw [hleaf]
    constructor
    · rintro ⟨v, w, hv, hw, heq⟩
      refine ⟨v, w, (T.degree_eq_one_iff_existsUnique_adj (v := v)).mpr hv,
        (T'.degree_eq_one_iff_existsUnique_adj (v := w)).mpr hw, ?_⟩
      exact (hAeq2 _ _ _ _).trans (heq.trans (hAeq2 _ _ _ _).symm)
    · rintro ⟨v, w, hv, hw, heq⟩
      refine ⟨v, w, (T.degree_eq_one_iff_existsUnique_adj (v := v)).mp hv,
        (T'.degree_eq_one_iff_existsUnique_adj (v := w)).mp hw, ?_⟩
      exact (hAeq2 _ _ _ _).symm.trans (heq.trans (hAeq2 _ _ _ _))
