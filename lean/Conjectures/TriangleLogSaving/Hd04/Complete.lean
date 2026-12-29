import Conjectures.TriangleLogSaving.Hd04.Merge

open Filter Real Finset
noncomputable section
namespace HD04

private lemma grow_pow (a b : ℕ) (h : b ≠ 0) : a ≤ a^b :=
  Nat.le_self_pow h a

/- Choose the slope range, the separation and the cutoff window first.
The finitely many possible multipliers are then fixed for the entire tail. -/
set_option maxHeartbeats 900000 in
theorem complete (β : ℝ) (hp : 0 < β) (hb : β < 1/8) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧ Cell.Claim β δ n := by
  obtain ⟨Z,ε,A,hZ,hε,hA,hpool⟩ := harvest
  obtain ⟨R,hr,K,L,hK,hL,hsc⟩ := (hpool.and (tune Z hZ ε hε)).exists
  let k := L*Z
  have hk : 4 ≤ k := hZ.trans (Nat.le_mul_of_pos_left _ hL)
  refine ⟨ratio Z L A, ratio_pos hZ hL hA, ?_⟩
  intro N
  have hh : ∀ᶠ Y : ℕ in atTop, Nonempty (Batch Y Z (K*Y^125) R ε A) ∧
      (∃ P : ℕ, P.Prime ∧ Scale Y k (k*Y^125) P) ∧
      limitJ Y β (75*k) ∧ L*width Z ≤ Y ∧ max N 4 ≤ Y :=
    (hr K hK).and ((Scale.eventually k k hk le_rfl).and
      ((joint_limit β hp hb (75*k)).and
        ((eventually_ge_atTop _).and (eventually_ge_atTop _))))
  obtain ⟨Y,⟨b⟩,⟨P,_,s⟩,hg,hw',hn⟩ := hh.exists
  obtain ⟨ℓ,m,F,hℓ,hℓ',hm,hm',he,hsub,hcard,hf⟩ :=
    concentrate b s.hy hA hsc
  have hY := grow_pow Y 2000 (by decide)
  have hmin : max N 4 ≤ ℓ*m :=
    hn.trans (hY.trans (hm.trans (Nat.le_mul_of_pos_left _ hℓ)))
  refine ⟨ℓ*m,hmin,he.mul_left ℓ,?_⟩
  refine b.combine s (Nat.mul_le_mul_right Z hℓ') hg hℓ
    ((Nat.mul_le_mul_right _ hℓ').trans hw') hm hm' F hsub hf ?_
  exact realize (k := 2000) hZ hL hA s.hy b.size hcard hm' hℓ'

end HD04
