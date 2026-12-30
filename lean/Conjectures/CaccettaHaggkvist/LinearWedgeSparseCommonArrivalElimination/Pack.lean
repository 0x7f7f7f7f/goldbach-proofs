import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

-- Walk concatenation adapted from our private FourD.link in DenseFourTargetElimination, task 694.
omit [Fintype V] in
private theorem pack_link {a b : ℕ} {x y z : V} (h : walk D a x y) (k : walk D b y z) :
    walk D (a+b) x z := by
  obtain ⟨f, hfx, hfy, hf⟩ := h
  obtain ⟨g, hgy, hgz, hg⟩ := k
  let u (i : ℕ) := if i < a then f i else g (i-a)
  have left (i : ℕ) (hi : i ≤ a) : u i = f i := by
    rcases hi.eq_or_lt with rfl | hl
    · simp [u, hgy, hfy]
    · exact ite_eq_left hl
  have right (i : ℕ) (hi : a ≤ i) : u i = g (i-a) := ite_eq_right (not_lt.mpr hi)
  refine ⟨u, (left 0 (by omega)).trans hfx, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, hgz]
  · intro i hi
    by_cases hia : i < a
    · rw [left _ hia.le, left _ hia]
      exact hf i hia
    · rw [right _ (by omega), right _ (by omega), show i + 1 - a = i - a + 1 by omega]
      exact hg _ (by omega)

private theorem pack_mem {B : Finset V} {v : V} {j k : ℕ}
    (h : v ∈ G D j B) (hle : j ≤ k) : v ∈ J D k B := by
  obtain ⟨hu, t, ht, hh⟩ := mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1
  exact mem_filter.mpr ⟨hu, t, ht.trans_le hle, hh⟩

private theorem pack_layers {B : Finset V} (hl : checkLayers D r H B i) :
    i*r ≤ ((Icc 1 i).biUnion (fun j => G D j B)).card + 9*i := by
  have step {j k : ℕ} (h : j < k) : Disjoint (G D j B) (G D k B) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (pack_mem hv (by omega))
  have hd : (↑(Icc 1 i) : Set ℕ).PairwiseDisjoint (fun j => G D j B) := by
    intro j _ k _ hne
    rcases hne.lt_or_gt with h|h
    · exact step h
    · exact (step h).symm
  have he := sum_le_sum (s := Icc 1 i) (f := fun _ => r)
    (g := fun j => (G D j B).card + 9) (fun j hj => (hl.2.1 j hj).1)
  rw [card_biUnion hd, Nat.mul_comm 9]
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel] using he

private theorem pack_first {B : Finset V} {x z v : V} (hv : B ⊆ row D v)
    (hx : x ∈ G D 1 B) (hz : reach D x z i) : reach D v z (i+1) := by
  obtain ⟨_, t, ht, y, hy, f, hf, hg, _⟩ := mem_filter.mp (pack_mem hx le_rfl)
  have hyx : y = x := by
    rw [show t = 0 by omega] at hg
    exact hf.symm.trans hg
  have he : D v x := (mem_filter.mp (hv (hyx ▸ hy))).2
  have hw : walk D 1 v x := by
    refine ⟨fun n => if n = 0 then v else x, rfl, rfl, ?_⟩
    intro n hn
    rw [show n = 0 by omega]
    exact he
  obtain ⟨n, hn, h⟩ := hz
  obtain ⟨_, hn'⟩ := mem_Icc.mp hn
  exact ⟨1+n, mem_Icc.mpr ⟨by omega, by omega⟩, pack_link hw h⟩

private theorem pack_tail {Z : Finset V} (hs : surplus D w r T H)
    (ha : ∀ Z n, A w n Z ≤ P D M n Z) (ht : i ≤ T) (hi : 1 ≤ i)
    (hz : 1 ≤ Z.card) (hz' : Z.card ≤ r) :
    (i-1)*r + Z.card ≤ (J D i Z).card + M.card := by
  have hu := (hs Z hz hz' i i hi le_rfl (by omega)).1
  have hb : A w i Z ≤ M.card := (ha Z i).trans (card_filter_le _ _)
  unfold u at hu
  omega

theorem pack (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q) (hi : q/100 ≤ i) (hi' : i ≤ q/50) (hc : 1000*C ≤ q)
    (ht : q - i ≤ T) (hm : 10*M.card ≤ q)
    (hs : surplus D w r T H) (ha : ∀ Z n, A w n Z ≤ P D M n Z)
    (hno : ∀ v n, 1 ≤ n → n ≤ q → ¬ walk D n v v)
    {F Z : Finset V} (hf : q+1 ≤ F.card)
    (hfull : (F.filter (fun v => ¬ (extOut D F ⊆ row D v))).card ≤ C)
    (hret : Disjoint F (J D (T+2) (extOut D F)))
    (hl : checkLayers D r H (extOut D F) i)
    (hz : q/3 ≤ Z.card) (hz' : Z.card ≤ r)
    (hall : ∀ z ∈ Z, ∀ j ∈ Icc 1 i, ∀ x ∈ G D j (extOut D F), reach D x z (i+1))
    (hone : ∀ z ∈ Z, ∃ x ∈ G D 1 (extOut D F), reach D x z i) :
    q*r+1 ≤ Fintype.card V
    := by
  -- The packing needs only the upper bound on the number of layers.
  have _bounds := And.intro hr (And.intro hH hi)
  let B := extOut D F
  let E := F.filter (fun v => B ⊆ row D v)
  let W := (Icc 1 i).biUnion (fun j => G D j B)
  have he : q + 1 ≤ E.card + C := by
    refine hf.trans ?_
    rw [← card_filter_add_card_filter_not (s := F) (fun v => B ⊆ row D v)]
    exact Nat.add_le_add_left hfull _
  have hw : i*r ≤ W.card + 9*i := pack_layers hl
  have hj := pack_tail hs ha ht (by omega) (by omega) hz'
  have hd : Disjoint E W := by
    refine disjoint_left.mpr fun v hv hvw => ?_
    obtain ⟨j, hj', hvj⟩ := mem_biUnion.mp hvw
    have hj' := (mem_Icc.mp hj').2
    exact disjoint_left.mp hret (mem_filter.mp hv).1 (pack_mem hvj (by omega))
  have hd' : Disjoint (E ∪ W) (J D (q-i) Z) := by
    refine disjoint_left.mpr fun v hv hvj => ?_
    obtain ⟨_, t, htt, z, hzz, hwalk⟩ := mem_filter.mp hvj
    have hvz : reach D v z (i+1) := by
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨x, hx, hxz⟩ := hone z hzz
        exact pack_first (mem_filter.mp hv).2 hx hxz
      · obtain ⟨j, hj', hvj'⟩ := mem_biUnion.mp hv
        exact hall z hzz j hj' v hvj'
    obtain ⟨n, hn, hnz⟩ := hvz
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    exact hno v (n+t) (by omega) (by omega) (pack_link hnz hwalk)
  have htotal := card_le_univ ((E ∪ W) ∪ J D (q-i) Z)
  rw [card_union_of_disjoint hd', card_union_of_disjoint hd] at htotal
  have ident : q*r = (q-i-1)*r + i*r + r := by
    rw [← Nat.add_mul, ← Nat.succ_mul, show (q-i-1+i).succ = q by omega]
  omega

end SparseD
