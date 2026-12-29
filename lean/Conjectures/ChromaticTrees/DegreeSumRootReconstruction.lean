import Mathlib
import Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine

import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14

open Finset ForestSignature SimpleGraph StanleyM3 Polynomial
open scoped Classical
noncomputable section
namespace DSRR
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {A : Finset (Fin n)}

def region (G : SimpleGraph (Fin n)) (r : Fin n) (D : Finset (Sym2 (Fin n))) :=
  Cuts.block (G.deleteEdges ↑D) r

lemma rooted (G : SimpleGraph (Fin n)) (r : Fin n) (D : Finset (Sym2 (Fin n))) :
    r ∈ region G r D := Cuts.mem_block.mpr .rfl

lemma block_full {H : SimpleGraph (Fin n)} (h : H.IsAcyclic) (r : Fin n) :
    full H (Cuts.block H r) := by
  have e : Cuts.block H r = ForestSignature.block H (H.connectedComponentMk r) := by
    ext v
    rw [ForestSignature.mem_block]
    change v ∈ Cuts.block H r ↔ _
    rw [Cuts.mem_block]
    exact ⟨fun h => ConnectedComponent.sound h.symm, fun h => (ConnectedComponent.exact h).symm⟩
  rw [e]
  exact full_block h (H.connectedComponentMk r)

lemma saturated (hg : G.IsTree) (r : Fin n) (D : Finset (Sym2 (Fin n))) :
    full G (region G r D) ∧ Disjoint D (internal G (region G r D)) := by
  let H := G.deleteEdges ↑D
  let B := region G r D
  have le : H ≤ G := fun _ _ h => h.1
  have ac : H.IsAcyclic := hg.isAcyclic.anti le
  have a : full H B := block_full ac r
  have sub : internal H B ⊆ internal G B := by
    intro x hx
    obtain ⟨hx, p⟩ := mem_filter.mp hx
    rw [show H = G.deleteEdges ↑D from rfl, edgeFinset_deleteEdges] at hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,p⟩
  have b := forest_bound hg.isAcyclic (show B.Nonempty from ⟨r, rooted G r D⟩)
  unfold full at a
  have eq := eq_of_subset_of_card_le sub (by omega)
  change full G B ∧ Disjoint D (internal G B)
  constructor
  · unfold full
    rwa [← eq]
  rw [← eq]
  apply Finset.disjoint_left.mpr
  intro x hx h
  have t := (mem_filter.mp h).1
  rw [show H = G.deleteEdges ↑D from rfl, edgeFinset_deleteEdges] at t
  exact (mem_sdiff.mp t).2 hx

lemma region_iff (hg : G.IsTree) (ha : full G A) (hr : r ∈ A)
    (D : Finset (Sym2 (Fin n))) : region G r D = A ↔
      boundary G A ⊆ D ∧ Disjoint D (internal G A) := by
  constructor
  · rintro rfl
    refine ⟨?_, (saturated hg r D).2⟩
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨h, t⟩ := bd_pair.mp he
      by_contra hn
      have uv : (G.deleteEdges ↑D).Adj u v := ⟨h,fun q => hn q.1⟩
      rcases t with ⟨hu,hv⟩ | ⟨hv,hu⟩
      · exact hv (Cuts.mem_block.mpr ((Cuts.mem_block.mp hu).trans uv.reachable))
      · exact hu (Cuts.mem_block.mpr ((Cuts.mem_block.mp hv).trans uv.symm.reachable))
  rintro ⟨hd,hi⟩
  have sub : region G r D ⊆ A := by
    have cl {u v} (p : (G.deleteEdges ↑D).Walk u v) : u ∈ A → v ∈ A := by
      induction p with
      | nil => exact id
      | @cons u w v h p ih =>
        intro hA
        apply ih
        by_contra hw
        exact h.2 ⟨hd (bd_pair.mpr ⟨h.1, Or.inl ⟨hA,hw⟩⟩),h.1.ne⟩
    intro v hv
    obtain ⟨p⟩ := Cuts.mem_block.mp hv
    exact cl p hr
  by_contra ne
  obtain ⟨v,hv,ho⟩ := (saturated hg r D).1.next ha hg.isAcyclic sub ne
  obtain ⟨hn,hp⟩ := out_in.mp ho
  obtain ⟨u,hu,he⟩ := near_pos.mp hp
  have edge : (G.deleteEdges ↑D).Adj v u :=
    ⟨he,fun h => Finset.disjoint_left.mp hi h.1 (in_pair.mpr ⟨he,hv,sub hu⟩)⟩
  exact hn (Cuts.mem_block.mpr ((Cuts.mem_block.mp hu).trans edge.symm.reachable))

def massCut (n : ℕ) (A : Finset (Fin n)) (D : Finset (Sym2 (Fin n))) : ℚ[X] :=
  X ^ D.card * (1-X) ^ (n - A.card - D.card)

lemma partition {V : Type} [Fintype V] (H : SimpleGraph V) (r : V) :
    (Cuts.block H r).card + ∑ c ∈ Cuts.others H r, c.card = Fintype.card V :=
  (add_sum_erase _ (fun c : Finset V => c.card) (Cuts.block_mem H r)).trans (Cuts.size_blocks H)

lemma weight (hg : G.IsTree) (r : Fin n) {D : Finset (Sym2 (Fin n))}
    (hd : D ⊆ G.edgeFinset) (j : ℕ) (hj : j ≤ n) :
    Connected.geo (layer (Cuts.mon (Cuts.others (G.deleteEdges ↑D) r)) (n-j)) =
      if (region G r D).card = j then massCut n (region G r D) D else 0 := by
  let H := G.deleteEdges ↑D
  let B := Cuts.others H r
  have hcard : B.card = D.card := Centroid.card_others_cut hg hd r
  have hs : (region G r D).card + ∑ c ∈ B, c.card = n := by
    have h := partition H r
    rw [Fintype.card_fin] at h
    exact h
  have ht : (∑ c ∈ B, (c.card - 1)) + B.card = ∑ c ∈ B, c.card := by
    have one : B.card = ∑ _c ∈ B, (1 : ℕ) := by simp
    rw [one]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    obtain ⟨v,_,rfl⟩ := Cuts.mem_others.mp hc
    exact Nat.sub_add_cancel (card_pos.mpr ⟨v,Cuts.mem_block.mpr .rfl⟩)
  change Connected.geo (layer (Cuts.mon B) (n-j)) = _
  rw [layer,Cuts.mon_pure,coeff_C_mul_X_pow]
  by_cases h : (region G r D).card = j
  · rw [if_pos h, if_pos (by omega)]
    unfold Cuts.mon massCut
    rw [map_prod]
    have hp (c : Finset (Fin n)) : Connected.geo (StanleyM3.p c.card) =
        X * (1-X)^(c.card-1) := by simp [Connected.geo,StanleyM3.p]
    simp_rw [hp]
    rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,hcard,
      show (∑ c ∈ B, (c.card - 1)) = n - (region G r D).card - D.card by omega]
  · rw [if_neg h, if_neg (by omega),map_zero]

lemma fiber (hg : G.IsTree) (ha : full G A) (hr : r ∈ A) :
    (∑ D ∈ G.edgeFinset.powerset.filter (fun D => region G r D = A), massCut n A D) =
      (X : ℚ[X]) ^ (boundary G A).card := by
  let B := boundary G A
  let I := internal G A
  let E := G.edgeFinset \ (B ∪ I)
  have bi : Disjoint B I := by
    apply Finset.disjoint_left.mpr
    intro e h k
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp h).2.2
    exact hv' ((mem_filter.mp k).2 v hv)
  have bs : B ⊆ G.edgeFinset := filter_subset _ _
  have isub : I ⊆ G.edgeFinset := filter_subset _ _
  have count : E.card + B.card + A.card = n := by
    have sub := union_subset bs isub
    have h := card_le_card sub
    have c := hg.card_edgeFinset
    rw [Fintype.card_fin] at c
    change I.card + 1 = A.card at ha
    unfold E
    rw [card_sdiff_of_subset sub,card_union_of_disjoint bi]
    rw [card_union_of_disjoint bi] at h
    omega
  have dj {K} (hk : K ⊆ E) : Disjoint B K := by
    exact Finset.disjoint_left.mpr fun _ hb h => (mem_sdiff.mp (hk h)).2 (mem_union_left _ hb)
  have total : (∑ K ∈ E.powerset, (X : ℚ[X])^K.card * (1-X)^(E \ K).card) = 1 := by
    have t := Finset.prod_add (fun _ => (X : ℚ[X])) (fun _ => 1-X) E
    simpa [show (X : ℚ[X]) + (1-X) = 1 by ring] using t.symm
  symm
  calc
    _ = ∑ K ∈ E.powerset, (X : ℚ[X])^B.card * (X^K.card * (1-X)^(E \ K).card) := by
      rw [← mul_sum,total,mul_one]
    _ = _ := by
      apply sum_bij (fun K _ => B ∪ K)
      · intro K hk
        have sub := mem_powerset.mp hk
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset bs ?_), (region_iff hg ha hr _).mpr ?_⟩
        · exact fun _ h => (mem_sdiff.mp (sub h)).1
        refine ⟨subset_union_left,Finset.disjoint_left.mpr ?_⟩
        intro e he hi
        rcases mem_union.mp he with h | h
        · exact Finset.disjoint_left.mp bi h hi
        exact (mem_sdiff.mp (sub h)).2 (mem_union_right _ hi)
      · intro K hk L hl eq
        have a := dj (mem_powerset.mp hk)
        have b := dj (mem_powerset.mp hl)
        ext e
        by_cases h : e ∈ B
        · exact iff_of_false (Finset.disjoint_left.mp a h) (Finset.disjoint_left.mp b h)
        simpa [h] using (show e ∈ B ∪ K ↔ e ∈ B ∪ L by rw [eq])
      · intro D hd
        obtain ⟨he,h⟩ := mem_filter.mp hd
        obtain ⟨hb,hi⟩ := (region_iff hg ha hr D).mp h
        refine ⟨D \ B,mem_powerset.mpr ?_,union_sdiff_of_subset hb⟩
        intro e h
        obtain ⟨hd,hb⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨mem_powerset.mp he hd,fun t => (mem_union.mp t).elim hb
          (Finset.disjoint_left.mp hi hd)⟩
      · intro K hk
        have sub := mem_powerset.mp hk
        rw [massCut, card_union_of_disjoint (dj sub),pow_add,card_sdiff_of_subset sub,
          show n - A.card - (B.card + K.card) = E.card - K.card by omega,mul_assoc]

def cells (G : SimpleGraph (Fin n)) (j b : ℕ) :=
  univ.filter fun A : Finset (Fin n) =>
    A.card = j ∧ (boundary G A).card = b ∧ (internal G A).card = j-1

def marked (G : SimpleGraph (Fin n)) (r : Fin n) (j b : ℕ) :=
  (cells G j b).filter fun A => r ∈ A

lemma entry {x : RTree} (hx : Cuts.Represents G r x) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ n) (b : ℕ) :
    ((Connected.S x).coeff j).coeff b = ((marked G r j b).card : ℚ) := by
  obtain ⟨hg,ho,hp,_⟩ := hx.agrees
  rw [Fintype.card_fin] at ho
  have step : (Connected.S x).coeff j =
      ∑ D ∈ G.edgeFinset.powerset, if (region G r D).card = j then
        massCut n (region G r D) D else 0 := by
    rw [Connected.S_coeff x (by omega),← ho,← hp,Cuts.cutP,layer,map_sum,finsetSum_coeff,map_sum]
    exact sum_congr rfl fun D hD => weight hg r (mem_powerset.mp hD) j hj'
  let V := univ.filter fun A : Finset (Fin n) => full G A ∧ r ∈ A
  have toV : ∀ D ∈ G.edgeFinset.powerset, region G r D ∈ V := fun D _ =>
    mem_filter.mpr ⟨mem_univ _, (saturated hg r D).1, rooted G r D⟩
  have row : (Connected.S x).coeff j =
      ∑ A ∈ V, if A.card = j then (X : ℚ[X])^(boundary G A).card else 0 := by
    rw [step,← sum_fiberwise_of_maps_to toV]
    apply sum_congr rfl
    intro A hA
    obtain ⟨_,ha,hr⟩ := mem_filter.mp hA
    by_cases h : A.card = j
    · rw [if_pos h,← fiber hg ha hr]
      apply sum_congr rfl
      intro D hd
      rw [(mem_filter.mp hd).2,if_pos h]
    rw [if_neg h]
    apply sum_eq_zero
    intro D hd
    rw [(mem_filter.mp hd).2,if_neg h]
  rw [row,finsetSum_coeff]
  have ec : marked G r j b = V.filter (fun A => A.card = j ∧ b = (boundary G A).card) := by
    ext A
    unfold marked cells
    dsimp only [V]
    rw [mem_filter,mem_filter,mem_filter,mem_filter]
    simp only [mem_univ,true_and,full]
    constructor
    · rintro ⟨⟨h,k,l⟩,hr⟩
      exact ⟨⟨by omega,hr⟩,h,k.symm⟩
    rintro ⟨⟨l,hr⟩,h,k⟩
    exact ⟨⟨h,k.symm,by omega⟩,hr⟩
  rw [ec,← sum_boole]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = j
  · simp [h,coeff_X_pow]
  simp [h]

lemma incidence (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∑ v ∈ A, G.degree v = 2 * (internal G A).card + (boundary G A).card := by
  have point (v : Fin n) : G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
    rw [← card_incidenceFinset_eq_degree,sum_boole,Nat.cast_id]
    congr 1
    ext e
    rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
    rfl
  unfold internal boundary
  simp_rw [point]
  rw [sum_comm]
  have boole (P : Sym2 (Fin n) → Prop) [DecidablePred P] :
      (G.edgeFinset.filter P).card = ∑ e ∈ G.edgeFinset, if P e then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [boole,boole,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have ne := ((G.mem_edgeSet).mp (mem_edgeFinset.mp he)).ne
    have e1 (w : Fin n) : (if w ∈ s(u,v) then 1 else 0 : ℕ) =
        (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
      by_cases h : w = u
      · simp [h,ne]
      simp [Sym2.mem_iff,h]
    simp_rw [e1]
    rw [sum_add_distrib]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
      simp [Sym2.mem_iff,hu,hv]

lemma row_eval (x : RTree) :
    (∑ i ∈ range (x.order+1), ((Connected.S x).coeff i).comp (1-X) * X^i) = (X : ℚ[X]) := by
  have h : (Connected.S x).eval (1-X) = 1-X := by
    rw [Connected.S_eq,eval_mul,eval_X,Connected.branchProduct_mass,mul_one]
  rw [eval_eq_sum_range,Connected.S_degree] at h
  have q := congrArg (fun p : ℚ[X] => p.comp (1-X)) h
  simp only [Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
    Polynomial.one_comp,Polynomial.X_comp,sub_sub_cancel] at q
  exact q

lemma determine {x y : RTree} (ho : x.order = n) (ho' : y.order = n)
    (sparse : ∀ j, 1 ≤ j → j ≤ n → ∀ b c,
      ((Connected.S x).coeff j).coeff b ≠ ((Connected.S y).coeff j).coeff b →
      ((Connected.S x).coeff j).coeff c ≠ ((Connected.S y).coeff j).coeff c → b = c) : x = y := by
  apply Connected.S_injective
  apply Polynomial.ext
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases lo : j = 0
    · rw [lo,Connected.S_zero,Connected.S_zero]
    by_cases hi : j ≤ n
    · have eq := (row_eval x).trans (row_eval y).symm
      rw [ho,ho',← sub_eq_zero,← sum_sub_distrib] at eq
      have t := congrArg (fun p : ℚ[X] => p.coeff j) eq
      simp only [finsetSum_coeff,coeff_zero] at t
      rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))] at t
      · simp only [coeff_sub,coeff_mul_X_pow',le_refl,if_true,Nat.sub_self,
          coeff_zero_eq_eval_zero,eval_comp,eval_sub,eval_one,eval_X,sub_zero] at t
        rw [← eval_sub] at t
        by_contra bad
        obtain ⟨b,hb⟩ : ∃ b, ((Connected.S x).coeff j).coeff b ≠
            ((Connected.S y).coeff j).coeff b := by
          by_contra! he
          exact bad (Polynomial.ext he)
        let f := (Connected.S x).coeff j - (Connected.S y).coeff j
        have single : f = C (f.coeff b) * X^b := by
          apply Polynomial.ext
          intro i
          rw [coeff_C_mul_X_pow]
          by_cases e : i = b
          · simp [e]
          rw [if_neg e]
          have same := not_ne_iff.mp (mt (fun h => sparse j (by omega) hi i b h hb) e)
          simp [f,same]
        change f.eval 1 = 0 at t
        rw [single,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at t
        exact bad (sub_eq_zero.mp (show f = 0 by rw [single,t,map_zero,zero_mul]))
      · intro i _ ne
        rcases lt_or_gt_of_ne ne with lt | gt
        · rw [ih i lt,sub_self,coeff_zero]
        simp only [coeff_sub,coeff_mul_X_pow',if_neg (not_le.mpr gt),sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Connected.S_degree,ho]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [Connected.S_degree,ho']; omega)]

lemma pair {T U : SimpleGraph (Fin n)} {r s : Fin n} (hs : EqStats T U)
    (h : U.degree s = T.degree r) :
    ∃ e : Fin n ≃ Fin n, e s = r ∧ ∀ v, T.degree (e v) = U.degree v := by
  have card (d : ℕ) : Fintype.card {v // U.degree v = d} = Fintype.card {v // T.degree v = d} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact (hs.degrees (· = d)).symm
  let f (d : ℕ) := Fintype.equivOfCardEq (card d)
  let e : Fin n ≃ Fin n := Equiv.ofFiberEquiv
    (f := fun v : Fin n => U.degree v) (g := fun v : Fin n => T.degree v) f
  have he (v : Fin n) : T.degree (e v) = U.degree v :=
    Equiv.ofFiberEquiv_map (f := fun w : Fin n => U.degree w) (g := fun w : Fin n => T.degree w) f v
  refine ⟨e.trans (Equiv.swap (e s) r),by simp,?_⟩
  intro v
  change T.degree (Equiv.swap (e s) r (e v)) = U.degree v
  have same : T.degree (e s) = T.degree r := (he s).trans h
  apply Eq.trans _ (he v)
  generalize e v = w
  by_cases a : w = e s
  · subst w
    rw [Equiv.swap_apply_left]
    exact same.symm
  by_cases b : w = r
  · subst w
    rw [Equiv.swap_apply_right]
    exact same
  rw [Equiv.swap_apply_of_ne_of_ne a b]

end DSRR
open DSRR

theorem Conjectures.ChromaticTrees.DegreeSumRootReconstruction : (by
  classical
  let coloringPolynomial {p : ℕ} (tree : SimpleGraph (Fin p)) (colors : ℕ) :
      MvPolynomial (Fin colors) ℤ :=
    ∑ label : Fin p → Fin colors,
      if (∀ u v, tree.Adj u v → label u ≠ label v)
      then ∏ u, MvPolynomial.X (label u)
      else 0
  let ambiguous {n : ℕ} (tree : SimpleGraph (Fin n)) (root : Fin n)
      (size total : ℕ) : Prop :=
    let hasSum := fun (vertices : Finset (Fin n)) =>
      vertices.card = size ∧ (∑ v ∈ vertices, tree.degree v) = total
    let inside := fun (vertices : Finset (Fin n)) =>
      (tree.edgeFinset.filter fun edge => ∀ endpoint ∈ edge, endpoint ∈ vertices).card
    (∃ chosen, hasSum chosen ∧ root ∈ chosen) ∧
    (∃ omitted, hasSum omitted ∧ root ∉ omitted) ∧
    (∃ support, hasSum support ∧ inside support = size - 1)
  let recoverable {n : ℕ} (tree : SimpleGraph (Fin n)) (root : Fin n) : Prop :=
    ∀ size, 1 ≤ size → size ≤ n → ∀ a b,
      ambiguous tree root size a → ambiguous tree root size b → a = b
  exact ∀ (n m : ℕ) (tree : SimpleGraph (Fin n)) (other : SimpleGraph (Fin m))
      (root : Fin n),
    2 ≤ n → tree.IsTree → other.IsTree →
    (∀ colors, coloringPolynomial tree colors = coloringPolynomial other colors) →
    recoverable tree root →
    (∃ image : Fin m, other.degree image = tree.degree root) ∧
    (∀ image : Fin m, other.degree image = tree.degree root →
      ∃ iso : tree ≃g other, iso root = image)) := by
  classical
  intro coloringPolynomial ambiguous recoverable n m T U r hn ht hu hc hr
  have hnm := same_order (G := T) (H := U) hc
  subst m
  have hs := stats ht hu (recover ht hu hc)
  have hdg (d : ℕ) := hs.degrees (· = d)
  constructor
  · have hp : 0 < (univ.filter fun v => T.degree v = T.degree r).card :=
      card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [hdg] at hp
    obtain ⟨s, h⟩ := card_pos.mp hp
    exact ⟨s, (mem_filter.mp h).2⟩
  intro s hsr
  have uniqueRow (j b c : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n)
      (hb : ambiguous T r j (2 * (j - 1) + b))
      (hd : ambiguous T r j (2 * (j - 1) + c)) : b = c := by
    exact Nat.add_left_cancel (hr j hj hj' _ _ hb hd)
  obtain ⟨e,er,ed⟩ := DSRR.pair hs hsr
  obtain ⟨x,hx⟩ := Cuts.from_graph T r ht
  obtain ⟨y,hy⟩ := Cuts.from_graph U s hu
  have ox : x.order = n := by simpa using hx.agrees.2.1.symm
  have oy : y.order = n := by simpa using hy.agrees.2.1.symm
  have diff (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) (b : ℕ)
      (ne : ((Connected.S x).coeff j).coeff b ≠ ((Connected.S y).coeff j).coeff b) :
      ambiguous T r j (2 * (j-1) + b) := by
    rw [entry hx hj hj',entry hy hj hj'] at ne
    have neq : (marked T r j b).card ≠ (marked U s j b).card := fun h => ne (by rw [h])
    have allEq : (cells T j b).card = (cells U j b).card := hs.gen j b (j-1)
    let P := fun (A : Finset (Fin n)) => A.card = j ∧ ∑ v ∈ A, T.degree v = 2*(j-1)+b
    have good (A) (ha : A ∈ cells T j b) : P A := by
      obtain ⟨_,a,c,d⟩ := mem_filter.mp ha
      exact ⟨a,by rw [incidence,c,d]⟩
    have lift (A) (ha : A ∈ cells U j b) : P (A.map e.toEmbedding) := by
      obtain ⟨_,a,c,d⟩ := mem_filter.mp ha
      refine ⟨by rw [card_map,a],?_⟩
      rw [sum_map]
      simp only [Equiv.toEmbedding_apply,ed]
      rw [incidence,c,d]
    have mem (A : Finset (Fin n)) : r ∈ A.map e.toEmbedding ↔ s ∈ A := by
      rw [← er]
      exact mem_map' e.toEmbedding
    have support : (cells T j b).Nonempty := by
      apply card_pos.mp
      have h := card_le_card (show marked T r j b ⊆ cells T j b from filter_subset _ _)
      have k := card_le_card (show marked U s j b ⊆ cells U j b from filter_subset _ _)
      omega
    obtain ⟨A,hA⟩ := support
    refine ⟨?_,?_,A,good A hA,(mem_filter.mp hA).2.2.2⟩
    · by_contra no
      have avoid (Z) (hz : P Z) : r ∉ Z := fun h => no ⟨Z,hz,h⟩
      have a : marked T r j b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Z hz
        exact avoid Z (good Z (mem_filter.mp hz).1) (mem_filter.mp hz).2
      have c : marked U s j b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Z hz
        exact avoid _ (lift Z (mem_filter.mp hz).1) ((mem Z).mpr (mem_filter.mp hz).2)
      exact neq (by rw [a,c])
    · by_contra no
      have contain (Z) (hz : P Z) : r ∈ Z := by
        by_contra h
        exact no ⟨Z,hz,h⟩
      have a : marked T r j b = cells T j b :=
        filter_true_of_mem fun Z hz => contain Z (good Z hz)
      have c : marked U s j b = cells U j b :=
        filter_true_of_mem fun Z hz => (mem Z).mp (contain _ (lift Z hz))
      exact neq (by rw [a,c,allEq])
  have eq : x = y := determine ox oy fun j hj hj' b c hb hd =>
    uniqueRow j b c hj hj' (diff j hj hj' b hb) (diff j hj hj' c hd)
  subst y
  exact hx.iso hy
