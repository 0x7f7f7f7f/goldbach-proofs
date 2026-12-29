import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder

noncomputable section
open scoped Classical
open EIC
namespace ACG

section
variable {K : Type} [Field K] {f : V8 K →ₗ[K] Space K} {a : L}

private theorem oriented_rt (d : Bool) (ha : Rt a) : Rt (oriented d a) := by
  cases d
  · exact rt_neg ha
  · exact ha

private theorem simple_image (hf : Model K f) (d : Bool) (i : I) :
    ∃ c : K, c ≠ 0 ∧ f (SX K d i) = c • rv K (oriented d (e i)) := by
  cases d
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by rw [neg_one_smul]; exact hf.2.1 i⟩
  · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hf.1 i⟩

private theorem normalized_preimage {d : Bool} {v : V8 K} {c : K} (hv : Piece K d a v)
    (hc : c ≠ 0) (h : f v = c • rv K (oriented d a)) :
    ∃ w, Piece K d a w ∧ f w = rv K (oriented d a) := by
  refine ⟨c⁻¹ • v, Piece.smul _ hv, ?_⟩
  rw [map_smul, h, inv_smul_smul₀ hc]

private theorem grow_preimage (hf : Model K f) (d : Bool) (ha : Rt a) (i : I)
    (hb : Rt (a - e i)) {v : V8 K} (hv : Piece K d (a - e i) v)
    (h : f v = rv K (oriented d (a - e i))) :
    ∃ w, Piece K d a w ∧ f w = rv K (oriented d a) := by
  have hsum : oriented d (e i) + oriented d (a - e i) = oriented d a := by
    cases d
    · change -(e i) + -(a - e i) = -a
      rw [← neg_add, add_sub_cancel]
    · exact add_sub_cancel (e i) a
  have hrt : Rt (oriented d (e i) + oriented d (a - e i)) := by
    rw [hsum]
    exact oriented_rt d ha
  have hne : oriented d (a - e i) ≠ -oriented d (e i) := by
    intro he
    exact rt_ne_zero hrt (by rw [he, add_neg_cancel])
  obtain ⟨c, hc, he⟩ := simple_image hf d i
  have hg : Piece K d a ⁅SX K d i, v⁆ := by
    simpa only [add_sub_cancel] using Piece.grow i hv
  refine normalized_preimage hg (mul_ne_zero hc (sign_ne_zero K
    (oriented d (e i)) (oriented d (a - e i)))) ?_
  rw [hf.2.2.2, he, h, ad_smul, LinearMap.smul_apply, ad_rv K (oriented_rt d (rt_e i)),
    rootOp_rv K (oriented_rt d (rt_e i)) (oriented_rt d hb), ite_eq_right hne, ite_eq_left hrt,
    hsum, mul_smul]

private theorem preimage_by_height (hf : Model K f) (d : Bool) (n : ℕ)
    (ha : Rt a) (hp : Positive a) (hn : ht a ≤ n) :
    ∃ v, Piece K d a v ∧ f v = rv K (oriented d a) := by
  induction n generalizing a with
  | zero =>
    have := hp.ht_pos
    omega
  | succ n ih =>
    by_cases h : ∃ i, a = e i
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨c, hc, he⟩ := simple_image hf d i
      exact normalized_preimage (Piece.one i) hc he
    obtain ⟨i, hr, hb⟩ := simple_sub ha hp (not_exists.mp h)
    have hl : ht (a - e i) ≤ n := by rw [ht_sub_simple]; omega
    obtain ⟨v, hv, he⟩ := ih hr hb hl
    exact grow_preimage hf d ha i hr hv he

end

theorem piece_preimage {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) (d : Bool) {a : L} (ha : Rt a) (hpos : Positive a) :
    ∃ v, Piece K d a v ∧ f v = rv K (oriented d a) :=
  preimage_by_height hf d (ht a).toNat ha hpos (Int.self_le_toNat _)

end ACG
